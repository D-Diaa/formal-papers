module

public import PaperLib.Probability.VariationalSPDE.EnergyStability
public import PaperLib.Probability.VariationalSPDE.SteklovLimits

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Solution Variational Itô Difference Energy Identity

This module proves the Krylov–Rozovskii / Liu–Röckner two-solution difference variational Itô
energy identity `ProbabilityTheory.HasVariationalDifferenceEnergy` for any two solutions
`(u₁, X₁)` and `(u₂, X₂)` of a coercive-monotone variational SPDE on a separable Gelfand triple:

* `ProbabilityTheory.IsVariationalSPDESolution.hasVariationalDifferenceEnergy_of_coerciveMonotone`:
  for any coercive-monotone admissible variational SPDE on `[0, T]` and any two variational
  solutions `(u₁, X₁)` and `(u₂, X₂)`, their difference satisfies
  `HasVariationalDifferenceEnergy`.

The proof assembles the Steklov mollification limits for the difference process
`Y = X₁ - X₂ = b + I`: telescoping squared-norm averages (`tendsto_steklov_telescoping`),
variational drift pairings (`tendsto_steklov_drift`), cylindrical scalar inner integrals
(`tendsto_steklov_inner_wiener_inMeasure`), Hilbert–Schmidt quadratic variation
(`tendsto_steklov_norm_sq_wiener_L1`), vanishing of squared drift increments
(`tendsto_steklov_drift_sq_inMeasure`), and Young absorption of the drift–martingale cross term.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

section DifferenceEnergyHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Addition of two sequences of real-valued random variables converging in measure. -/
private lemma tendstoInMeasure_add [IsFiniteMeasure P] {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h₁ h₂ ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h₁ (ε / 2) (by positivity)) (δ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (h₂ (ε / 2) (by positivity)) (δ / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hcover : {ω | ε ≤ ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    simp only [Set.mem_ofPred_eq] at hω
    have htri : ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖ ≤
        ‖f₁ n ω - g₁ ω‖ + ‖f₂ n ω - g₂ ω‖ := by
      have heq : (f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω) = (f₁ n ω - g₁ ω) + (f₂ n ω - g₂ ω) := by ring
      rw [heq]; exact norm_add_le _ _
    linarith
  have hlt₁ : P.real {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} < δ / 2 := by
    have h0 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
  have hlt₂ : P.real {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖} < δ / 2 := by
    have h0 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
  calc P.real {ω | ε ≤ ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖}
      ≤ P.real ({ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖}) :=
        measureReal_mono hcover
    _ ≤ P.real {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} + P.real {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖} :=
        measureReal_union_le _ _
    _ < δ := by linarith

/-- Constant scalar multiplication preserves convergence in measure for real random variables. -/
private lemma tendstoInMeasure_const_mul [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop g) (c : ℝ) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop (fun ω ↦ c * g ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    have hzero (n : ℕ) : P.real {ω | ε ≤ ‖(0 : ℝ) * f n ω - 0 * g ω‖} = 0 := by
      have hemp : {ω | ε ≤ ‖(0 : ℝ) * f n ω - 0 * g ω‖} = ∅ := by
        ext ω; simp [not_le.mpr hε]
      rw [hemp, measureReal_empty]
    simp_rw [hzero]; exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hsub (n : ℕ) : {ω | ε ≤ ‖c * f n ω - c * g ω‖} = {ω | ε / |c| ≤ ‖f n ω - g ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ← mul_sub, Real.norm_eq_abs, abs_mul, div_le_iff₀' hc_pos]
    simp_rw [hsub]
    exact hf (ε / |c|) (by positivity)

/-- `L¹(P)` convergence implies convergence in measure for real random variables. -/
private lemma tendstoInMeasure_of_tendsto_L1 [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ |f n ω - g ω|) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε * δ) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hlt : ∫ ω, |f n ω - g ω| ∂P < ε * δ := by
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint n) ε
  have hset : {ω | ε ≤ ‖f n ω - g ω‖} = {ω | ε ≤ |f n ω - g ω|} := by
    ext ω; simp [Real.norm_eq_abs]
  rw [hset]
  exact lt_of_mul_lt_mul_left (hmarkov.trans_lt hlt) hε.le

/-- Continuity of the cumulative set integral `t ↦ ∫ s in [0, t], g s` on `Set.Iic T` for any
function `g` integrable on `[0, T]`. -/
private lemma continuousOn_setIntegral_Icc {T : ℝ≥0} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Icc (0 : ℝ) t, g s) (Set.Iic T) := by
  have hg_iv : IntervalIntegrable g volume (0 : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr hg
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Set.Icc (0 : ℝ) T) := by
    simpa only [Set.uIcc_of_le T.coe_nonneg] using
      intervalIntegral.continuousOn_primitive_interval' hg_iv left_mem_uIcc
  exact (hprim.comp (s := Set.Iic T) NNReal.continuous_coe.continuousOn
    fun t (ht : t ≤ T) ↦ ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ by
      dsimp only [Function.comp_apply]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- Elementary `rpow` inequality `(a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q)` for `a, b ≥ 0`, `q > 0`. -/
private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ q ≤ (2 * max a b) ^ q :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hq.le
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (le_max_of_le_left ha)] at h1
  have h2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb q]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) q))

/-- Continuity of the time-increment map `r ↦ J (r + h).toNNReal ω - J r.toNNReal ω` on
`[0, t - h]` for a process `J` continuous on `[0, T]`. -/
private lemma continuousOn_increment_Icc_diff {H : Type*} [NormedAddCommGroup H]
    {T t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh : 0 < h) {J : ℝ≥0 → Ω → H} {ω : Ω}
    (hJ : ContinuousOn (fun s ↦ J s ω) (Set.Iic T)) :
    ContinuousOn (fun r : ℝ ↦ J (r + h).toNNReal ω - J r.toNNReal ω)
      (Set.Icc (0 : ℝ) ((t : ℝ) - h)) :=
  (hJ.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const)).continuousOn
    fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by dsimp; linarith [hr.2])).trans htT).sub
    (hJ.comp continuous_real_toNNReal.continuousOn
      fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh])).trans htT)

/-- Young-absorption vanishing in measure of the Steklov drift–martingale cross term
`h_n⁻¹ ∫_0^{t - h_n} 2 ⟪b(r + h_n) - b(r), I(r + h_n) - I(r)⟫ dr → 0`. -/
private lemma tendsto_steklov_cross_inMeasure {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I b : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hb_cont : ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ b s ω) (Set.Iic T))
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_lt : ∀ n, h n < (t : ℝ))
    (hB2 : TendstoInMeasure P
      (fun n ω ↦ (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let B2 (n : ℕ) (ω : Ω) : ℝ :=
    (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2
  let Q (n : ℕ) (ω : Ω) : ℝ :=
    (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2
  let X (n : ℕ) (ω : Ω) : ℝ :=
    (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
      2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
        I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ
  set E_Φ : ℝ := ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
  have hEΦ_nn : 0 ≤ E_Φ :=
    integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let γ : ℝ := ((ε / 2) * (δ / 2)) / (E_Φ + 1)
  have hγ : 0 < γ := by positivity
  have hγE : γ * E_Φ < (ε / 2) * (δ / 2) := by
    have h1 : E_Φ < E_Φ + 1 := lt_add_one E_Φ
    calc γ * E_Φ < γ * (E_Φ + 1) := mul_lt_mul_of_pos_left h1 hγ
      _ = (ε / 2) * (δ / 2) := by dsimp only [γ]; field_simp [show E_Φ + 1 ≠ 0 by positivity]
  have hB2_sc := tendstoInMeasure_const_mul hB2 γ⁻¹
  rw [tendstoInMeasure_iff_measureReal_norm] at hB2_sc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hB2_sc (ε / 2) (by positivity)) (δ / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hpt (ω : Ω) : |X n ω| ≤ γ⁻¹ * B2 n ω + γ * Q n ω := by
    have hcb := continuousOn_increment_Icc_diff htT (hh_pos n) (hb_cont ω)
    have hcI := continuousOn_increment_Icc_diff htT (hh_pos n)
      (hI.hasContinuousSupMoment.continuousOn_path ω)
    have hiX : IntegrableOn (fun r : ℝ ↦
        2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
      (continuousOn_const.mul (hcb.inner hcI)).integrableOn_Icc
    have hiB : IntegrableOn (fun r : ℝ ↦
        ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
      (((continuous_pow 2).comp continuous_norm).comp_continuousOn hcb).integrableOn_Icc
    have hiQ : IntegrableOn (fun r : ℝ ↦
        ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
      (((continuous_pow 2).comp continuous_norm).comp_continuousOn hcI).integrableOn_Icc
    have hint_le : |∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
        2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
          I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ| ≤
        γ⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) +
          γ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hiB.const_mul γ⁻¹) (hiQ.const_mul γ)]
      refine abs_integral_le_integral_abs.trans
        (setIntegral_mono_on hiX.abs ((hiB.const_mul γ⁻¹).add (hiQ.const_mul γ))
          measurableSet_Icc fun r _ ↦ ?_)
      set x := b (r + h n).toNNReal ω - b r.toNNReal ω
      set y := I (r + h n).toNNReal ω - I r.toNNReal ω
      have hcs : |2 * ⟪x, y⟫_ℝ| ≤ 2 * (‖x‖ * ‖y‖) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by positivity)
      have hsq : 0 ≤ (‖x‖ - γ * ‖y‖) ^ 2 := sq_nonneg _
      have hmul : 2 * γ * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + γ ^ 2 * ‖y‖ ^ 2 := by nlinarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hγ.le)
      have heq1 : γ⁻¹ * (2 * γ * (‖x‖ * ‖y‖)) = 2 * (‖x‖ * ‖y‖) := by field_simp [hγ.ne']
      have heq2 : γ⁻¹ * (‖x‖ ^ 2 + γ ^ 2 * ‖y‖ ^ 2) = γ⁻¹ * ‖x‖ ^ 2 + γ * ‖y‖ ^ 2 := by
        field_simp [hγ.ne']
      linarith
    have hrew : (h n)⁻¹ * (γ⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) +
          γ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2)) =
        γ⁻¹ * B2 n ω + γ * Q n ω := by dsimp only [B2, Q]; ring
    dsimp only [X]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n))]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (hh_pos n).le)).trans_eq hrew
  have hQ_int := integral_steklov_norm_sq_wiener_le hβ hI htT (hh_pos n) (hh_lt n)
  have hbadQ : P.real {ω | ε / 2 ≤ γ * Q n ω} < δ / 2 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ mul_nonneg hγ.le (mul_nonneg (inv_nonneg.mpr (hh_pos n).le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)))
      (hQ_int.1.const_mul γ) (ε / 2)
    have hint_lt : ∫ ω, γ * Q n ω ∂P < (ε / 2) * (δ / 2) := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hQ_int.2 hγ.le).trans_lt hγE
    exact lt_of_mul_lt_mul_left (hmarkov.trans_lt hint_lt) (by positivity)
  have hbadB : P.real {ω | ε / 2 ≤ γ⁻¹ * B2 n ω} < δ / 2 := by
    have h0 := hN n hn
    have hB_nn (ω : Ω) : 0 ≤ γ⁻¹ * B2 n ω :=
      mul_nonneg (inv_nonneg.mpr hγ.le) (mul_nonneg (inv_nonneg.mpr (hh_pos n).le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
    have hset : {ω | ε / 2 ≤ ‖γ⁻¹ * B2 n ω - γ⁻¹ * 0‖} = {ω | ε / 2 ≤ γ⁻¹ * B2 n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, mul_zero, sub_zero, Real.norm_of_nonneg (hB_nn ω)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, hset] at h0
    exact h0
  have hcover : {ω | ε ≤ ‖X n ω - 0‖} ⊆
      {ω | ε / 2 ≤ γ⁻¹ * B2 n ω} ∪ {ω | ε / 2 ≤ γ * Q n ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
    linarith [hpt ω]
  calc P.real {ω | ε ≤ ‖X n ω - 0‖}
      ≤ P.real ({ω | ε / 2 ≤ γ⁻¹ * B2 n ω} ∪ {ω | ε / 2 ≤ γ * Q n ω}) := measureReal_mono hcover
    _ ≤ P.real {ω | ε / 2 ≤ γ⁻¹ * B2 n ω} + P.real {ω | ε / 2 ≤ γ * Q n ω} :=
        measureReal_union_le _ _
    _ < δ := by linarith

end DifferenceEnergyHelpers

/-! ### Main two-solution variational Itô difference energy theorem -/

section DifferenceEnergyMain

/-- **Krylov–Rozovskii / Liu–Röckner Two-Solution Variational Itô Difference Energy**:
under coercive-monotone admissibility on a separable Gelfand triple `ι : V →L[ℝ] H`, any two
variational SPDE solutions `(u₁, X₁)` and `(u₂, X₂)` on `[0, T]` satisfy
`ProbabilityTheory.HasVariationalDifferenceEnergy`. -/
theorem IsVariationalSPDESolution.hasVariationalDifferenceEnergy_of_coerciveMonotone
    {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p : ℝ} {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f) :
    HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂ := by
  have hβ := hadm.isNormalCylindricalBrownian
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hι_dense := hadm.denseRange_embed
  have hp1 : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq_pos : 0 < q := hpq.symm.pos
  rcases hsol₁.exists_wiener_and_energy with ⟨I₁, _, hI₁, _, hweak₁, _⟩
  rcases hsol₂.exists_wiener_and_energy with ⟨I₂, _, hI₂, _, hweak₂, _⟩
  let Y (s : ℝ≥0) (ω : Ω) : H := X₁ s ω - X₂ s ω
  let Φ (s : ℝ≥0) (ω : Ω) : U →L[ℝ] H := B s ω (u₁ s ω) - B s ω (u₂ s ω)
  let I (s : ℝ≥0) (ω : Ω) : H := I₁ s ω - I₂ s ω
  let b (s : ℝ≥0) (ω : Ω) : H := Y s ω - I s ω
  let w (s : ℝ≥0) (ω : Ω) : V := u₁ s ω - u₂ s ω
  let Ystar (s : ℝ≥0) (ω : Ω) : StrongDual ℝ V := A s ω (u₁ s ω) - A s ω (u₂ s ω)
  have hY : HasContinuousSupMoment ℱ P T 2 Y :=
    hsol₁.hasContinuousSupMoment_X.sub hsol₂.hasContinuousSupMoment_X
  have hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I := hI₁.sub hβ hI₂
  obtain ⟨M, hM⟩ := exists_isCylindricalInnerIntegral hβ e T hY
    hI.isStronglyProgressiveOn (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hb_cont (ω : Ω) : ContinuousOn (fun s : ℝ≥0 ↦ b s ω) (Set.Iic T) :=
    (hY.continuousOn_path ω).sub (hI.hasContinuousSupMoment.continuousOn_path ω)
  have hb_adapt (s : ℝ≥0) (hs : s ≤ T) : StronglyMeasurable[ℱ s] (b s) :=
    (hY.stronglyAdapted hs).sub (hI.hasContinuousSupMoment.stronglyAdapted hs)
  have hu_memLp {X₀' : Ω → H} {u' : ℝ≥0 → Ω → V} {X' : ℝ≥0 → Ω → H}
      (hsol' : IsVariationalSPDESolution ℱ P β e T ι A B p X₀' u' X') :
      ∀ᵐ ω ∂P, MemLp (fun s : ℝ ↦ u' s.toNNReal ω) (ENNReal.ofReal p)
        (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    filter_upwards [hsol'.ae_integrableOn_norm_rpow] with ω hω
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ u' s.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      ((hsol'.isStronglyProgressiveOn_u.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]; exact Set.indicator_of_mem hs _)
    rw [← integrable_norm_rpow_iff hsm (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
    exact hω
  have hw_mem : ∀ᵐ ω ∂P, MemLp (fun s : ℝ ↦ w s.toNNReal ω) (ENNReal.ofReal p)
      (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    filter_upwards [hu_memLp hsol₁, hu_memLp hsol₂] with ω h1 h2
    exact h1.sub h2
  have hYstar_weak : ∀ ω : Ω, ∀ v : V,
      AEStronglyMeasurable (fun s : ℝ ↦ Ystar s.toNNReal ω v)
        (volume.restrict (Set.Icc (0 : ℝ) T)) := fun ω v ↦ by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ Ystar s ω v) :=
      (hadm.isStronglyProgressiveOn_drift_comp hsol₁.isStronglyProgressiveOn_u v).sub
        (hadm.isStronglyProgressiveOn_drift_comp hsol₂.isStronglyProgressiveOn_u v)
    exact ((hprog.stronglyMeasurable_indicator_Icc.comp_measurable
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        dsimp only [Function.comp_apply, id_eq]; exact Set.indicator_of_mem hs _)
  have hYstar_norm : ∀ᵐ ω ∂P, MemLp (fun s : ℝ ↦ ‖Ystar s.toNNReal ω‖) (ENNReal.ofReal q)
      (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hsol₁.ae_integrableOn_norm_rpow,
      hsol₂.ae_integrableOn_norm_rpow] with ω hf hu₁ hu₂
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ ‖Ystar s.toNNReal ω‖)
        (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      (aemeasurable_norm_strongDual (hYstar_weak ω)).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hsm (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le]
    have hdom : IntegrableOn (fun s : ℝ ↦
        2 ^ q * ((2 * f s.toNNReal ω + Cgrow * ‖u₁ s.toNNReal ω‖ ^ p) +
          Cgrow * ‖u₂ s.toNNReal ω‖ ^ p)) (Set.Icc (0 : ℝ) T) :=
      (((hf.const_mul 2).add (hu₁.const_mul Cgrow)).add (hu₂.const_mul Cgrow)).const_mul (2 ^ q)
    refine hdom.mono'
      (((continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
        hsm.norm).congr (Eventually.of_forall fun _ ↦ by
          dsimp only [Function.comp_apply]; rw [abs_of_nonneg (norm_nonneg _)]))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Ystar s.toNNReal ω‖ ≤
        ‖A s.toNNReal ω (u₁ s.toNNReal ω)‖ + ‖A s.toNNReal ω (u₂ s.toNNReal ω)‖ :=
      norm_sub_le _ _
    have hpow := (Real.rpow_le_rpow (norm_nonneg _) htri hq_pos.le).trans
      (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hq_pos)
    have hg₁ := hadm.growth_bound hsT ω (u₁ s.toNNReal ω)
    have hg₂ := hadm.growth_bound hsT ω (u₂ s.toNNReal ω)
    exact hpow.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) q))
  have hpair_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ Ystar s.toNNReal ω (w s.toNNReal ω)) (Set.Icc (0 : ℝ) T) := by
    filter_upwards [hw_mem, hYstar_norm] with ω hωw hωYn
    exact integrableOn_strongDual_apply hpq hωw (hYstar_weak ω) hωYn
  have hY_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Y s.toNNReal ω = ι (w s.toNNReal ω) := by
    filter_upwards [hsol₁.ae_ae_eq_embed, hsol₂.ae_ae_eq_embed] with ω h1 h2
    filter_upwards [h1, h2] with s hs1 hs2
    simp only [Y, w, ι.map_sub, hs1, hs2]
  have hweak : ∀ᵐ ω ∂P, ∀ v : V, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ (T : ℝ) →
      ⟪ι v, b s.toNNReal ω - b r.toNNReal ω⟫_ℝ =
        ∫ u in Set.Icc r s, Ystar u.toNNReal ω v := by
    obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense V
    have hweak_D₀ : ∀ᵐ ω ∂P, ∀ v ∈ D₀, ∀ t ≤ T,
        (⟪X₁ t ω, ι v⟫_ℝ = ⟪X₀₁ ω, ι v⟫_ℝ +
            (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₁ u.toNNReal ω) v) + ⟪I₁ t ω, ι v⟫_ℝ) ∧
        (⟪X₂ t ω, ι v⟫_ℝ = ⟪X₀₂ ω, ι v⟫_ℝ +
            (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₂ u.toNNReal ω) v) + ⟪I₂ t ω, ι v⟫_ℝ) ∧
        IntegrableOn (fun u : ℝ ↦ A u.toNNReal ω (u₁ u.toNNReal ω) v) (Set.Icc (0 : ℝ) T) ∧
        IntegrableOn (fun u : ℝ ↦ A u.toNNReal ω (u₂ u.toNNReal ω) v) (Set.Icc (0 : ℝ) T) := by
      rw [ae_ball_iff hD₀_cnt]
      intro v _
      filter_upwards [hweak₁ v, hweak₂ v, hsol₁.ae_integrableOn_drift_apply v,
        hsol₂.ae_integrableOn_drift_apply v] with ω hw1 hw2 hi1 hi2 t ht
      exact ⟨hw1 t ht, hw2 t ht, hi1, hi2⟩
    filter_upwards [hYstar_norm, hweak_D₀] with ω hωYn hωD
    have hμT_fin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (sub_pos.mpr hp1)]; linarith
    have hYn_L1 : IntegrableOn (fun u : ℝ ↦ ‖Ystar u.toNNReal ω‖) (Set.Icc (0 : ℝ) T) :=
      hωYn.integrable (ENNReal.one_le_ofReal.mpr hq_gt.le)
    have hYv_int (v : V) :
        IntegrableOn (fun u : ℝ ↦ Ystar u.toNNReal ω v) (Set.Icc (0 : ℝ) T) :=
      (hYn_L1.mul_const ‖v‖).mono' (hYstar_weak ω v)
        ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ (Ystar u.toNNReal ω).le_opNorm v)
    have hweak_mem {v : V} (hv : v ∈ D₀) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) :
        ⟪ι v, b s.toNNReal ω - b r.toNNReal ω⟫_ℝ =
          ∫ u in Set.Icc r s, Ystar u.toNNReal ω v := by
      have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs
      have hr_nn : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hrs.trans hs)
      obtain ⟨h1s, h2s, hi1, hi2⟩ := hωD v hv s.toNNReal hs_nn
      obtain ⟨h1r, h2r, _, _⟩ := hωD v hv r.toNNReal hr_nn
      have hdiff (t : ℝ≥0) (ht : t ≤ T) :
          (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₁ u.toNNReal ω) v) -
            (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₂ u.toNNReal ω) v) =
            ∫ u in Set.Icc (0 : ℝ) t, Ystar u.toNNReal ω v := by
        have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
          Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
        rw [← integral_sub (hi1.mono_set hsub) (hi2.mono_set hsub)]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ rfl
      have hbt (t : ℝ≥0) (ht : t ≤ T)
          (ht1 : ⟪X₁ t ω, ι v⟫_ℝ = ⟪X₀₁ ω, ι v⟫_ℝ +
            (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₁ u.toNNReal ω) v) + ⟪I₁ t ω, ι v⟫_ℝ)
          (ht2 : ⟪X₂ t ω, ι v⟫_ℝ = ⟪X₀₂ ω, ι v⟫_ℝ +
            (∫ u in Set.Icc (0 : ℝ) t, A u.toNNReal ω (u₂ u.toNNReal ω) v) + ⟪I₂ t ω, ι v⟫_ℝ) :
          ⟪b t ω, ι v⟫_ℝ = ⟪X₀₁ ω - X₀₂ ω, ι v⟫_ℝ +
            ∫ u in Set.Icc (0 : ℝ) t, Ystar u.toNNReal ω v := by
        have hbi : ⟪b t ω, ι v⟫_ℝ =
            (⟪X₁ t ω, ι v⟫_ℝ - ⟪X₂ t ω, ι v⟫_ℝ) - (⟪I₁ t ω, ι v⟫_ℝ - ⟪I₂ t ω, ι v⟫_ℝ) := by
          simp only [b, Y, I, inner_sub_left]
        rw [hbi, ht1, ht2, inner_sub_left, ← hdiff t ht]; ring
      have hbs := hbt s.toNNReal hs_nn h1s h2s
      have hbr := hbt r.toNNReal hr_nn h1r h2r
      rw [real_inner_comm, inner_sub_left, hbs, hbr]
      have hsub_s : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right hs
      have hsplit : (∫ u in Set.Icc (0 : ℝ) s, Ystar u.toNNReal ω v) =
          (∫ u in Set.Icc (0 : ℝ) r, Ystar u.toNNReal ω v) +
            ∫ u in Set.Icc r s, Ystar u.toNNReal ω v := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hr.trans hrs),
          ← intervalIntegral.integral_of_le hr, ← intervalIntegral.integral_of_le hrs]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
            ((hYv_int v).mono_set (Set.Icc_subset_Icc_right (hrs.trans hs))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
            ((hYv_int v).mono_set (Set.Icc_subset_Icc hr hs)))).symm
      rw [Real.coe_toNNReal s (hr.trans hrs), Real.coe_toNNReal r hr, hsplit]; ring
    intro v r s hr hrs hs
    obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp (hD₀_dense v)
    have hsub_rs : Set.Icc r s ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc hr hs
    have hlhs : Tendsto (fun n ↦ ⟪ι (vn n), b s.toNNReal ω - b r.toNNReal ω⟫_ℝ) atTop
        (𝓝 ⟪ι v, b s.toNNReal ω - b r.toNNReal ω⟫_ℝ) :=
      ((continuous_id.inner continuous_const).comp ι.continuous).tendsto v |>.comp hvn_lim
    have hrhs : Tendsto (fun n ↦ ∫ u in Set.Icc r s, Ystar u.toNNReal ω (vn n)) atTop
        (𝓝 (∫ u in Set.Icc r s, Ystar u.toNNReal ω v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set J := ∫ u in Set.Icc r s, ‖Ystar u.toNNReal ω‖
      have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvn_lim (ε / (J + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub ((hYv_int (vn n)).mono_set hsub_rs)
        ((hYv_int v).mono_set hsub_rs)]
      have hsub_eq (u : ℝ) :
          Ystar u.toNNReal ω (vn n) - Ystar u.toNNReal ω v = Ystar u.toNNReal ω (vn n - v) :=
        (map_sub _ _ _).symm
      simp_rw [hsub_eq]
      have hle : |∫ u in Set.Icc r s, Ystar u.toNNReal ω (vn n - v)| ≤
          J * ‖vn n - v‖ := by
        rw [← integral_mul_const]
        refine abs_integral_le_integral_abs.trans
          (setIntegral_mono_on (((hYv_int (vn n - v)).mono_set hsub_rs).abs)
            ((hYn_L1.mono_set hsub_rs).mul_const ‖vn n - v‖) measurableSet_Icc fun u _ ↦ ?_)
        exact (Ystar u.toNNReal ω).le_opNorm (vn n - v)
      have hdn : ‖vn n - v‖ < ε / (J + 1) := by
        rw [← dist_eq_norm]; exact hN n hn
      calc |∫ u in Set.Icc r s, Ystar u.toNNReal ω (vn n - v)|
          ≤ J * ‖vn n - v‖ := hle
        _ ≤ (J + 1) * ‖vn n - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (J + 1) * (ε / (J + 1)) := mul_lt_mul_of_pos_left hdn (by positivity)
        _ = ε := by field_simp [show J + 1 ≠ 0 by positivity]
    exact tendsto_nhds_unique hlhs
      (hrhs.congr fun n ↦ (hweak_mem (hvn_mem n) hr hrs hs).symm)
  have hfixed : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖Y t ω‖ ^ 2 = ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
      2 * (∫ s in Set.Icc (0 : ℝ) t, Ystar s.toNNReal ω (w s.toNNReal ω)) +
      2 * M t ω + ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    intro t htT
    by_cases ht0 : t = 0
    · subst ht0
      filter_upwards [hsol₁.ae_eval_zero_eq hι_dense, hsol₂.ae_eval_zero_eq hι_dense] with ω h1 h2
      simp only [Y, h1, h2, hM.eval_zero ω, NNReal.coe_zero, integral_Icc_eq_integral_Ioc,
        Set.Ioc_self, setIntegral_empty, mul_zero, add_zero]
    · have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
      let h (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 2)
      have hh_pos (n : ℕ) : 0 < h n := by dsimp only [h]; positivity
      have hh_lt (n : ℕ) : h n < (t : ℝ) := by
        dsimp only [h]
        exact div_lt_self ht_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hh_lim : Tendsto h atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, h]
      have hh_nhds : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
          (Eventually.of_forall hh_pos)
      let L (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          (‖Y (r + h n).toNNReal ω‖ ^ 2 - ‖Y r.toNNReal ω‖ ^ 2)
      let D1 (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ
      let S1 (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ
      let Q (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2
      let B2 (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2
      let X (n : ℕ) (ω : Ω) : ℝ :=
        (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
          2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
            I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ
      have hL_eq (n : ℕ) (ω : Ω) :
          L n ω = 2 * D1 n ω + 2 * S1 n ω + Q n ω + B2 n ω + X n ω := by
        have hcY0 : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω)
            (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
          (hY.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
            fun r hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
        have hcb := continuousOn_increment_Icc_diff htT (hh_pos n) (hb_cont ω)
        have hcI := continuousOn_increment_Icc_diff htT (hh_pos n)
          (hI.hasContinuousSupMoment.continuousOn_path ω)
        let sI := Set.Icc (0 : ℝ) ((t : ℝ) - h n)
        have hiD1 : IntegrableOn (fun r : ℝ ↦
            ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ) sI :=
          (hcY0.inner (𝕜 := ℝ) hcb).integrableOn_Icc
        have hiS1 : IntegrableOn (fun r : ℝ ↦
            ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) sI :=
          (hcY0.inner (𝕜 := ℝ) hcI).integrableOn_Icc
        have hiQ : IntegrableOn (fun r : ℝ ↦
            ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) sI :=
          (((continuous_pow 2).comp continuous_norm).comp_continuousOn hcI).integrableOn_Icc
        have hiB2 : IntegrableOn (fun r : ℝ ↦
            ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) sI :=
          (((continuous_pow 2).comp continuous_norm).comp_continuousOn hcb).integrableOn_Icc
        have hiX : IntegrableOn (fun r : ℝ ↦
            2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
              I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) sI :=
          (continuousOn_const.mul (hcb.inner (𝕜 := ℝ) hcI)).integrableOn_Icc
        have hi12 : IntegrableOn (fun r : ℝ ↦
            2 * ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ +
              2 * ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) sI :=
          (hiD1.const_mul 2).add (hiS1.const_mul 2)
        have hi123 : IntegrableOn (fun r : ℝ ↦
            2 * ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ +
              2 * ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ +
              ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) sI := hi12.add hiQ
        have hi1234 : IntegrableOn (fun r : ℝ ↦
            2 * ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ +
              2 * ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ +
              ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2 +
              ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) sI := hi123.add hiB2
        have hsum_int :
            ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
              (‖Y (r + h n).toNNReal ω‖ ^ 2 - ‖Y r.toNNReal ω‖ ^ 2) =
            2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
                ⟪Y r.toNNReal ω, b (r + h n).toNNReal ω - b r.toNNReal ω⟫_ℝ) +
              2 * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
                ⟪Y r.toNNReal ω, I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ) +
              (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
                ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) +
              (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
                ‖b (r + h n).toNNReal ω - b r.toNNReal ω‖ ^ 2) +
              ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
                2 * ⟪b (r + h n).toNNReal ω - b r.toNNReal ω,
                  I (r + h n).toNNReal ω - I r.toNNReal ω⟫_ℝ := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hiD1.const_mul 2) (hiS1.const_mul 2),
            ← integral_add hi12 hiQ, ← integral_add hi123 hiB2, ← integral_add hi1234 hiX]
          refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
          set y₀ := Y r.toNNReal ω
          set δb := b (r + h n).toNNReal ω - b r.toNNReal ω
          set δI := I (r + h n).toNNReal ω - I r.toNNReal ω
          have hy1 : Y (r + h n).toNNReal ω = y₀ + (δb + δI) := by
            simp only [y₀, δb, δI, b]; abel
          rw [hy1, norm_add_sq_real, norm_add_sq_real, inner_add_right]
          ring
        dsimp only [L, D1, S1, Q, B2, X]
        rw [hsum_int]; ring
      have hL_im : TendstoInMeasure P L atTop (fun ω ↦ ‖Y t ω‖ ^ 2 - ‖Y 0 ω‖ ^ 2) := by
        refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
        · refine AEStronglyMeasurable.const_mul ?_ (h n)⁻¹
          refine aestronglyMeasurable_setIntegral_Icc_of_continuousOn (sub_pos.mpr (hh_lt n))
            (fun r hr ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
          · have h1 : (r + h n).toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
            have h2 : r.toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
            exact (((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
                ((hY.stronglyAdapted h1).mono (ℱ.le _))).sub
              (((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
                ((hY.stronglyAdapted h2).mono (ℱ.le _)))
          · have h1 : ContinuousOn (fun r : ℝ ↦ Y (r + h n).toNNReal ω)
                (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
              (hY.continuousOn_path ω).comp
                (continuous_real_toNNReal.comp (continuous_id.add continuous_const)).continuousOn
                fun r hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
            have h2 : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω)
                (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
              (hY.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn fun r hr ↦
                (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
            exact (((continuous_pow 2).comp continuous_norm).comp_continuousOn h1).sub
              (((continuous_pow 2).comp continuous_norm).comp_continuousOn h2)
        · have hg_cont : ContinuousOn (fun r : ℝ ↦ ‖Y r.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) t) :=
            ((continuous_pow 2).comp continuous_norm).comp_continuousOn
              ((hY.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
                fun _ hr ↦ (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT)
          have hlim := (tendsto_steklov_telescoping ht_pos hg_cont).comp hh_nhds
          simpa only [L, Function.comp_def, Real.toNNReal_coe, Real.toNNReal_zero] using hlim
      have hD1_im : TendstoInMeasure P D1 atTop
          (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, Ystar s.toNNReal ω (w s.toNNReal ω)) := by
        refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
        · refine AEStronglyMeasurable.const_mul ?_ (h n)⁻¹
          refine aestronglyMeasurable_setIntegral_Icc_of_continuousOn (sub_pos.mpr (hh_lt n))
            (fun r hr ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
          · have h1 : (r + h n).toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
            have h2 : r.toNNReal ≤ T :=
              (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
            exact ((hY.stronglyAdapted h2).mono (ℱ.le _)).inner
              (((hb_adapt _ h1).mono (ℱ.le _)).sub ((hb_adapt _ h2).mono (ℱ.le _)))
          · have hcY0 : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω)
                (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
              (hY.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn fun r hr ↦
                (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
            exact hcY0.inner (continuousOn_increment_Icc_diff htT (hh_pos n) (hb_cont ω))
        · filter_upwards [hw_mem, hYstar_norm, hY_ae, hweak] with ω hωw hωYn hωY hωwk
          have hres : Measure.restrict volume (Set.Icc (0 : ℝ) t) ≤
              Measure.restrict volume (Set.Icc (0 : ℝ) T) := Measure.restrict_mono hsub_t le_rfl
          have hlim := (tendsto_steklov_drift hpq ht_pos (hωw.mono_measure hres)
            (fun u ↦ (hYstar_weak ω u).mono_measure hres) (hωYn.mono_measure hres)
            (ae_mono hres hωY)
            (fun u r s hr hrs hst ↦ hωwk u r s hr hrs (hst.trans (NNReal.coe_le_coe.mpr htT)))
            (α := 0) ⟨le_rfl, zero_le_one⟩).comp hh_nhds
          simpa only [D1, Function.comp_def, zero_mul, add_zero] using hlim
      have hS1_im : TendstoInMeasure P S1 atTop (M t) :=
        tendsto_steklov_inner_wiener_inMeasure hβ hI hY hM htT hh_pos hh_lt hh_lim
      have hQ_im : TendstoInMeasure P Q atTop
          (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
        have hBI_int : Integrable (fun ω ↦
            ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
          integrable_setIntegral_Icc_le htT
            (hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn
              (fun s hs ω ↦ hI.isHilbertSchmidt hs ω))
            (fun _ _ _ ↦ sq_nonneg _) hI.ae_integrableOn_hilbertSchmidtNorm_sq
            hI.integrable_integral_hilbertSchmidtNorm_sq
        refine tendstoInMeasure_of_tendsto_L1 (fun n ↦ ?_)
          (tendsto_steklov_norm_sq_wiener_L1 hβ hI htT hh_pos hh_lt hh_lim)
        exact ((integral_steklov_norm_sq_wiener_le hβ hI htT (hh_pos n) (hh_lt n)).1.sub
          hBI_int).abs
      have hB2_im : TendstoInMeasure P B2 atTop (fun _ ↦ (0 : ℝ)) :=
        tendsto_steklov_drift_sq_inMeasure hβ hι_dense hpq hI hY (fun _ _ _ ↦ rfl)
          hw_mem (Eventually.of_forall hYstar_weak) hYstar_norm hY_ae hweak htT
          hh_pos hh_lt hh_lim
      have hX_im : TendstoInMeasure P X atTop (fun _ ↦ (0 : ℝ)) :=
        tendsto_steklov_cross_inMeasure hβ hI hb_cont htT hh_pos hh_lt hB2_im
      have hRHS_im := tendstoInMeasure_add
        (tendstoInMeasure_add
          (tendstoInMeasure_add
            (tendstoInMeasure_add (tendstoInMeasure_const_mul hD1_im 2)
              (tendstoInMeasure_const_mul hS1_im 2)) hQ_im) hB2_im) hX_im
      have hL_im2 : TendstoInMeasure P L atTop (fun ω ↦
          2 * (∫ s in Set.Icc (0 : ℝ) t, Ystar s.toNNReal ω (w s.toNNReal ω)) +
            2 * M t ω + (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            0 + 0) :=
        hRHS_im.congr_left fun n ↦ Eventually.of_forall fun ω ↦ (hL_eq n ω).symm
      have hae_eq := tendstoInMeasure_ae_unique hL_im hL_im2
      filter_upwards [hae_eq, hsol₁.ae_eval_zero_eq hι_dense, hsol₂.ae_eval_zero_eq hι_dense]
        with ω hω h1 h2
      have hY0 : Y 0 ω = X₀₁ ω - X₀₂ ω := by simp only [Y, h1, h2]
      rw [hY0] at hω
      linarith
  refine ⟨hpair_int, M, hM, ?_⟩
  have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
  obtain ⟨q_seq, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  filter_upwards [ae_all_iff.mpr fun n ↦ hfixed (q_seq n) (q_seq n).2,
    hpair_int, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hωp hωΦ t htT
  have hcont_L : ContinuousOn (fun s : ℝ≥0 ↦ ‖Y s ω‖ ^ 2) (Set.Iic T) :=
    ((continuous_pow 2).comp continuous_norm).comp_continuousOn (hY.continuousOn_path ω)
  have hcont_R : ContinuousOn (fun s : ℝ≥0 ↦ ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
      2 * (∫ r in Set.Icc (0 : ℝ) s, Ystar r.toNNReal ω (w r.toNNReal ω)) +
      2 * M s ω + ∫ r in Set.Icc (0 : ℝ) s, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Iic T) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_setIntegral_Icc hωp))).add
      (continuousOn_const.mul (hM.hasContinuousSupMoment.continuousOn_path ω))).add
      (continuousOn_setIntegral_Icc hωΦ)
  exact congrFun (hq_dense.equalizer hcont_L.domRestrict hcont_R.domRestrict (funext hω)) ⟨t, htT⟩

end DifferenceEnergyMain

end ProbabilityTheory
