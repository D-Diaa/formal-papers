module

public import PaperLib.Analysis.HerzSpace.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential

import PaperLib.Analysis.HerzSpace.Maximal
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Li–Yang Riesz Potential Boundedness on Herz Spaces

This module establishes the Li–Yang Hardy–Littlewood–Sobolev Riesz potential boundedness
theorem (`thm:herz-riesz-potential`(i)) on homogeneous and inhomogeneous Herz
spaces over a nontrivial finite-dimensional real normed space `E` equipped with an additive Haar
measure `μ`:

* Boundedness of `TauCeti.rieszPotential` and its Banach-valued Bochner-integral realization
  `x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ` from $\dot{K}_p^{\alpha, q_0}$ to
  $\dot{K}_{p^*}^{\alpha, q_1}$ and from $K_p^{\alpha, q_0}$ to $K_{p^*}^{\alpha, q_1}$ for
  $0 < \lambda < n$, $1 < p < n / \lambda$, $1 / p^* = 1 / p - \lambda / n$,
  $0 < q_0 \le q_1 \le \infty$, and $\lambda - n / p < \alpha < n - n / p$.

See `PaperLib.Analysis.HerzSpace.RieszPotentialSharpness` for the matching power-law and
logarithmic-tail sharpness counterexamples (`thm:herz-riesz-potential`(ii)) at all forbidden and
endpoint weight exponents.

## Main declarations

* `MeasureTheory.exists_eHomHerzNorm_rieszPotential_le`,
  `MeasureTheory.exists_eInhomHerzNorm_rieszPotential_le`,
  `MeasureTheory.exists_eHomHerzNorm_integral_rieszKernel_le`,
  `MeasureTheory.exists_eInhomHerzNorm_integral_rieszKernel_le`,
  `MeasureTheory.MemHomHerz.rieszPotential`,
  `MeasureTheory.MemInhomHerz.rieszPotential`,
  `MeasureTheory.MemHomHerz.integral_rieszKernel`,
  `MeasureTheory.MemInhomHerz.integral_rieszKernel`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Sublinearity, Off-Diagonal Kernel Bounds, and HLS Helpers for `rieszPotential` -/

section RieszHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F]

private lemma rieszPotential_tsum_le {ι : Type*} [Countable ι] (μ : Measure E) (lam : ℝ)
    {u : ι → E → ℝ≥0∞} (hu : ∀ i, AEMeasurable (u i) μ) (x : E) :
    TauCeti.rieszPotential μ lam (fun y ↦ ∑' i, u i y) x ≤
      ∑' i, TauCeti.rieszPotential μ lam (u i) x := by
  have hk : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (lam - finrank ℝ E) := by fun_prop
  simp only [TauCeti.rieszPotential_def, eNorm_eq_self]
  have hmul (y : E) : ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ∑' i, u i y =
      ∑' i, ‖x - y‖ₑ ^ (lam - finrank ℝ E) * u i y := ENNReal.tsum_mul_left.symm
  simp_rw [hmul]
  exact (lintegral_tsum fun i ↦ hk.aemeasurable.mul (hu i)).le

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma rieszPotential_indicator_le_of_dist (μ : Measure E) {lam : ℝ}
    (hlam : lam ≤ finrank ℝ E) {S : Set E} (hS : MeasurableSet S) (g : E → ℝ≥0∞) {x : E}
    {d : ℝ} (hd : 0 < d) (hdist : ∀ y ∈ S, d ≤ ‖x - y‖) :
    TauCeti.rieszPotential μ lam (S.indicator g) x ≤
      ENNReal.ofReal (d ^ (lam - finrank ℝ E)) * ∫⁻ y in S, g y ∂μ := by
  rw [TauCeti.rieszPotential_def]
  have heq : (fun y ↦ ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ‖S.indicator g y‖ₑ) =
      S.indicator fun y ↦ ‖x - y‖ₑ ^ (lam - finrank ℝ E) * g y := by
    ext y; by_cases hy : y ∈ S <;> simp [hy]
  rw [heq, lintegral_indicator hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun y hy ↦ mul_le_mul_left ?_ _
  have hnorm_pos : 0 < ‖x - y‖ := hd.trans_le (hdist y hy)
  have h1 : ‖x - y‖ₑ = ENNReal.ofReal ‖x - y‖ := by
    rw [← eNorm_norm, Real.eNorm_of_nonneg hnorm_pos.le]
  rw [h1, ENNReal.ofReal_rpow_of_pos hnorm_pos]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hd (hdist y hy) (sub_nonpos.mpr hlam))

private lemma rieszPotential_offDiag_eLpNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam : lam < finrank ℝ E)
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) {s t m : ℤ}
    (hμS : μ S ≤ ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1))
    (hμT : μ T ≤ ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1))
    (hdist : ∀ x ∈ T, ∀ y ∈ S, (2 : ℝ) ^ m ≤ ‖x - y‖)
    {p p_star : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star (μ.restrict T) ≤
      (μ (Metric.ball 0 1) ^ (1 - lam / finrank ℝ E) *
        ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - finrank ℝ E) +
          ((s : ℝ) * (1 - 1 / p.toReal) + (t : ℝ) * (1 / p_star.toReal)) * finrank ℝ E))) *
        eLpNorm f p (μ.restrict S) := by
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  have h1p : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr (div_le_one_of_le₀ hpr.le hpr_pos.le)
  have hpsr : 0 < p_star.toReal := ENNReal.toReal_pos hps0 hps_top
  let n : ℝ := (finrank ℝ E : ℝ)
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  have hω_exp : (1 - 1 / p.toReal) + 1 / p_star.toReal = 1 - lam / n := by
    dsimp [n]; rw [hp_star]; ring
  have hω_mul : ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p_star.toReal) = ω ^ (1 - lam / n) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1p (by positivity), hω_exp]
  let c_pt : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n))) * ∫⁻ y in S, ‖f y‖ₑ ∂μ
  have hpt_on (x : E) (hx : x ∈ T) :
      TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ) x ≤ c_pt := by
    refine (rieszPotential_indicator_le_of_dist μ hlam.le hS _ (zpow_pos two_pos m)
      (hdist x hx)).trans_eq ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
  have hI_meas : AEMeasurable (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) μ :=
    TauCeti.aemeasurable_rieszPotential (by simpa only [eNorm_eq_self] using hf.eNorm.indicator hS)
  have hpt_eLp :
      eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star (μ.restrict T) ≤
        eLpNorm (fun _ : E ↦ c_pt) p_star (μ.restrict T) := by
    refine eLpNorm_mono_eNorm_ae hI_meas.restrict.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hT] with x hx
    simpa only [eNorm_eq_self] using hpt_on x hx
  have hL1_le : ∫⁻ y in S, ‖f y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
        eLpNorm f p (μ.restrict S) :=
    setLIntegral_le_of_measure_le μ hμS hp.le hf
  have hconst_le := eLpNorm_const_le_of_measure_le μ hμT hps0 hps_top c_pt
  have hc_pt_le : c_pt ≤ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n))) *
      ((ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
        eLpNorm f p (μ.restrict S)) := mul_le_mul_right hL1_le _
  have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n))) *
      ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) ^ (1 - 1 / p.toReal) *
      ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) ^ (1 / p_star.toReal) =
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n) +
        ((s : ℝ) * (1 - 1 / p.toReal) + (t : ℝ) * (1 / p_star.toReal)) * n)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 2; ring
  calc eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star (μ.restrict T)
    _ ≤ c_pt * (ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) * ω) ^ (1 / p_star.toReal) :=
        hpt_eLp.trans hconst_le
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n))) *
          ((ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
            eLpNorm f p (μ.restrict S))) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) * ω) ^ (1 / p_star.toReal) :=
        mul_le_mul_left hc_pt_le _
    _ = (ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p_star.toReal)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (lam - n))) *
            ENNReal.ofReal ((2 : ℝ) ^ ((s : ℝ) * n)) ^ (1 - 1 / p.toReal) *
            ENNReal.ofReal ((2 : ℝ) ^ ((t : ℝ) * n)) ^ (1 / p_star.toReal)) *
          eLpNorm f p (μ.restrict S) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring
    _ = _ := by rw [hω_mul, h2_pow]

private lemma exists_hls_ennreal [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam0 : 0 < lam)
    {p p_star : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E) :
    ∃ H : ℝ≥0, 0 < H ∧ (1 ≤ p_star) ∧
      ∀ g : E → ℝ≥0∞,
        eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ H * eLpNorm g p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr1
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hps_inv_pos : 0 < 1 / p_star.toReal := by
    rw [hp_star, sub_pos, div_lt_div_iff₀ hn_pos hpr_pos]
    have hmul := (lt_div_iff₀ hlam0).mp hp_n
    linarith
  have hpsr_pos : 0 < p_star.toReal := one_div_pos.mp hps_inv_pos
  have hps_inv_lt : 1 / p_star.toReal < 1 / p.toReal := by
    rw [hp_star]; linarith [div_pos hlam0 hn_pos]
  have hpr_lt_psr : p.toReal < p_star.toReal :=
    (one_div_lt_one_div hpsr_pos hpr_pos).mp hps_inv_lt
  have hps1 : 1 ≤ p_star := by
    have h1 : 1 < p_star.toReal := hpr1.trans hpr_lt_psr
    rw [← ENNReal.ofReal_toReal hps_top]
    exact ENNReal.one_le_ofReal.mpr h1.le
  let p_nn : ℝ≥0 := p.toNNReal
  let q_nn : ℝ≥0 := p_star.toNNReal
  have hp_coe : (p_nn : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hq_coe : (q_nn : ℝ≥0∞) = p_star := ENNReal.coe_toNNReal hps_top
  have hp_nn1 : 1 < p_nn := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, ENNReal.coe_toNNReal_eq_toReal]; exact hpr1
  have hpq_nn : (q_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - lam / finrank ℝ E := by
    simpa only [p_nn, q_nn, ENNReal.coe_toNNReal_eq_toReal, one_div] using hp_star
  obtain ⟨H₀, hH₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) μ hlam0 hp_nn1 hpq_nn
  refine ⟨H₀ + 1, add_pos_of_nonneg_of_pos H₀.coe_nonneg zero_lt_one, hps1, fun g ↦ ?_⟩
  have h0 : eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ H₀ * eLpNorm g p μ := by
    simpa only [hp_coe, hq_coe] using hH₀ g
  exact h0.trans (mul_le_mul_left (by exact_mod_cast (le_self_add : H₀ ≤ H₀ + 1)) _)

end RieszHelpers

/-! ### 2. Li–Yang Riesz Potential Boundedness (`thm:herz-riesz-potential`(i)) -/

section RieszBoundedness

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
private lemma eLpNorm_rieszPotential_indicator_le (μ : Measure E) {lam : ℝ} {p p_star : ℝ≥0∞}
    {H : ℝ≥0}
    (hH : ∀ g : E → ℝ≥0∞,
      eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ H * eLpNorm g p μ)
    {S T : Set E} (hS : MeasurableSet S) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star (μ.restrict T) ≤
      (H : ℝ≥0∞) * eLpNorm f p (μ.restrict S) := by
  calc eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star (μ.restrict T)
    _ ≤ eLpNorm (TauCeti.rieszPotential μ lam (S.indicator fun y ↦ ‖f y‖ₑ)) p_star μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ (H : ℝ≥0∞) * eLpNorm (S.indicator fun y ↦ ‖f y‖ₑ) p μ := hH _
    _ = (H : ℝ≥0∞) * eLpNorm f p (μ.restrict S) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, eLpNorm_eNorm _ hf.restrict]

/-- **Hardy–Littlewood–Sobolev Riesz potential boundedness on homogeneous Herz spaces**: for
`0 < lam < finrank ℝ E`, `1 < p < ∞` with `p.toReal < finrank ℝ E / lam`,
`1 / p_star.toReal = 1 / p.toReal - lam / n`, `0 < q₀ ≤ q₁ ≤ ∞`, and
`lam - n / p.toReal < α < n - n / p.toReal`, there exists `C : ℝ≥0` (`0 < C`) such that
`eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) ≤ C * eHomHerzNorm μ α p q₀ f`
for every `AEStronglyMeasurable f μ`. -/
theorem exists_eHomHerzNorm_rieszPotential_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) ≤
        C * eHomHerzNorm μ α p q₀ f := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let θ₁ : ℝ := n - n / p.toReal - α
  let θ₂ : ℝ := n / p_star.toReal + α
  have hθ₁ : 0 < θ₁ := sub_pos.mpr hα_high
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_ne]
  have hθ₂ : 0 < θ₂ := by dsimp [θ₂]; rw [hps_mul]; linarith
  obtain ⟨H, _, hps1, hH⟩ := exists_hls_ennreal μ hlam0 hp hp_top hp_n hps_top hp_star
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  let C_off : ℝ≥0∞ := ω ^ (1 - lam / n) * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam)))
  let C_diag : ℝ≥0∞ := (H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ |α|)
  have hC_off : C_off ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hlam_n.le))
      measure_ball_lt_top.ne)
    ENNReal.ofReal_ne_top
  have hC_diag : C_diag ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  obtain ⟨C, hC_pos, hthree⟩ := eHomHerzNorm_le_of_three_zone (E := E) (μ := μ) (α := α)
    (r := p_star) (q := q₀) hps1 hps_top hq₀ hθ₁ hθ₂ hC_off hC_diag
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  refine (eHomHerzNorm_le_of_exponent_le hq₀ hq _ _ _ _).trans ?_
  let u : ℤ → E → ℝ≥0∞ := fun j ↦
    TauCeti.rieszPotential μ lam ((herzShell E j).indicator fun y ↦ ‖f y‖ₑ)
  let ε : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E j))
  have hu_meas (j : ℤ) : AEMeasurable (u j) μ := TauCeti.aemeasurable_rieszPotential
    (by simpa only [eNorm_eq_self] using hf.eNorm.indicator (measurableSet_herzShell j))
  have hTf_meas : AEMeasurable (TauCeti.rieszPotential μ lam f) μ :=
    TauCeti.aemeasurable_rieszPotential hf.eNorm
  have hpt (x : E) : TauCeti.rieszPotential μ lam f x ≤ ∑' j : ℤ, u j x := by
    let g : ℤ → E → ℝ≥0∞ := fun j ↦ (herzShell E j).indicator fun y ↦ ‖f y‖ₑ
    have hae_eq : ∀ᵐ y ∂μ, ‖f y‖ₑ = ∑' j : ℤ, g j y := by
      filter_upwards [show ∀ᵐ y ∂μ, y ∈ ({0} : Set E)ᶜ by
        simp [ae_iff, measure_singleton]] with y hy
      rw [← iUnion_herzShell_eq_compl_zero] at hy
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hy
      rw [tsum_eq_single j₀ fun j hj ↦ by
        simp [g, Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial hj).symm hj₀]]
      simp [g, hj₀]
    rw [TauCeti.rieszPotential_congr_ae (f := f) (g := fun y ↦ ∑' j : ℤ, g j y)
      (hae_eq.mono fun _ hy ↦ by simp [hy])]
    exact rieszPotential_tsum_le μ lam (fun j ↦ hf.eNorm.indicator (measurableSet_herzShell j)) x
  have h_in (k j : ℤ) (hjk : j ≤ k - 2) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (u j) p_star (μ.restrict (herzShell E k)) ≤
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) * ε j := by
    have hoff := rieszPotential_offDiag_eLpNorm_le μ hlam_n (measurableSet_herzShell j)
      (measurableSet_herzShell k)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ j)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ k)
      (fun x hx y hy ↦ dist_herzShell_inner hjk hx hy) hp hp_top hps0 hps_top hp_star hf
    have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
          ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) *
          ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2
      have hkp : (k : ℝ) * (1 / p_star.toReal) * n = (k : ℝ) * (n / p.toReal - lam) := by
        rw [mul_assoc, one_div_mul_eq_div, hps_mul]
      rw [add_mul ((j : ℝ) * _) ((k : ℝ) * _) n, hkp]; dsimp [θ₁]; push_cast; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm (u j) p_star (μ.restrict (herzShell E k))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ((ω ^ (1 - lam / n) *
              ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
                ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
              eLpNorm f p (μ.restrict (herzShell E j))) := mul_le_mul_right hoff _
      _ = ω ^ (1 - lam / n) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
                ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
            eLpNorm f p (μ.restrict (herzShell E j)) := by ring
      _ = C_off * ENNReal.ofReal ((2 : ℝ) ^ (((j - k : ℤ) : ℝ) * θ₁)) * ε j := by
          rw [h2_pow]; dsimp [C_off, ε]; ring
  have h_diag (k j : ℤ) (hkj1 : k - 1 ≤ j) (hkj2 : j ≤ k + 1) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (u j) p_star (μ.restrict (herzShell E k)) ≤
        C_diag * ε j := by
    have hpow_le : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ |α|) * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have hkj_abs : |(k : ℝ) - (j : ℝ)| ≤ 1 := abs_le.mpr
        ⟨by linarith [show (j : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast hkj2],
         by linarith [show (k : ℝ) - 1 ≤ (j : ℝ) by exact_mod_cast hkj1]⟩
      have hmul : ((k : ℝ) - (j : ℝ)) * α ≤ |(k : ℝ) - (j : ℝ)| * |α| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      linarith [hmul, mul_le_mul_of_nonneg_right hkj_abs (abs_nonneg α)]
    have hu_eLp := eLpNorm_rieszPotential_indicator_le μ hH
      (T := herzShell E k) (measurableSet_herzShell j) hf
    exact (mul_le_mul' hpow_le hu_eLp).trans_eq (by dsimp [C_diag, ε]; ring)
  have h_out (k j : ℤ) (hkj : k + 2 ≤ j) :
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm (u j) p_star (μ.restrict (herzShell E k)) ≤
        C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) * ε j := by
    have hoff := rieszPotential_offDiag_eLpNorm_le μ hlam_n (measurableSet_herzShell j)
      (measurableSet_herzShell k)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ j)
      (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
        measure_herzShell_le μ k)
      (fun x hx y hy ↦ by
        simpa only [norm_sub_rev] using dist_herzShell_inner (by omega : k ≤ j - 2) hy hx)
      hp hp_top hps0 hps_top hp_star hf
    have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        ENNReal.ofReal ((2 : ℝ) ^ (((j - 2 : ℤ) : ℝ) * (lam - n) +
          ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * α)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 2
      have hjp : (j : ℝ) * (1 - 1 / p.toReal) * n = (j : ℝ) * (n - lam - n / p_star.toReal) := by
        have h1 : n / p.toReal = n / p_star.toReal + lam := by linarith [hps_mul]
        have h2 : (1 - 1 / p.toReal) * n = n - n / p.toReal := by ring
        rw [mul_assoc, h2, h1]; ring
      rw [add_mul ((j : ℝ) * _) ((k : ℝ) * _) n, hjp, mul_assoc (k : ℝ), one_div_mul_eq_div]
      dsimp [θ₂]; push_cast; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm (u j) p_star (μ.restrict (herzShell E k))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ((ω ^ (1 - lam / n) *
              ENNReal.ofReal ((2 : ℝ) ^ (((j - 2 : ℤ) : ℝ) * (lam - n) +
                ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
              eLpNorm f p (μ.restrict (herzShell E j))) := mul_le_mul_right hoff _
      _ = ω ^ (1 - lam / n) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              ENNReal.ofReal ((2 : ℝ) ^ (((j - 2 : ℤ) : ℝ) * (lam - n) +
                ((j : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
            eLpNorm f p (μ.restrict (herzShell E j)) := by ring
      _ = C_off * ENNReal.ofReal ((2 : ℝ) ^ (((k - j : ℤ) : ℝ) * θ₂)) * ε j := by
          rw [h2_pow]; dsimp [C_off, ε]; ring
  have hmain := hthree (TauCeti.rieszPotential μ lam f) u ε hTf_meas hu_meas hpt h_in h_diag h_out
  simpa only [eHomHerzNorm_eq_eFamLpNorm, eSeqLpNorm_eq_eLpNorm_count,
    ← eFamLpNorm_eq_eLpNorm_count] using hmain

private lemma rieszPotential_ball_zero_tail_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ : ℝ≥0∞} (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) {H : ℝ≥0}
    (hH : ∀ g : E → ℝ≥0∞,
      eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ H * eLpNorm g p μ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eFamLpNorm q₀ (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
          p_star (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
      (((H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)) +
        μ (Metric.ball (0 : E) 1) ^ (1 - lam / finrank ℝ E) *
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ((finrank ℝ E : ℝ) - lam)))) *
        eFamLpNorm q₀ fun m : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-((finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal - α))) ^
            (m + 1)) *
        eLpNorm f p (μ.restrict (herzBall E 0)) := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr finrank_pos).ne'
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_ne]
  let θ₁ : ℝ := n - n / p.toReal - α
  let r₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-θ₁))
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  let c₀ : ℝ≥0∞ := (H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (α + θ₁)) +
    ω ^ (1 - lam / n) * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam)))
  have hθ₁_eq : α + θ₁ = n - n / p.toReal := by dsimp [θ₁]; ring
  have hterm (m : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
          p_star (μ.restrict (herzShell E ((m : ℤ) + 1))) ≤
        c₀ * eLpNorm f p (μ.restrict (herzBall E 0)) * r₁ ^ (m + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · have hle_diag := eLpNorm_rieszPotential_indicator_le μ hH
        (T := herzShell E 1) (measurableSet_herzBall 0) hf
      have h1_le : ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) * (H : ℝ≥0∞) ≤
          c₀ * r₁ ^ (0 + 1) := by
        have hpow : ENNReal.ofReal ((2 : ℝ) ^ α) * (H : ℝ≥0∞) =
            ((H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (α + θ₁))) * r₁ ^ (0 + 1) := by
          simp only [pow_one, zero_add, r₁]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
            show α + θ₁ + -θ₁ = α by ring, mul_comm]
        simpa using hpow.le.trans (mul_le_mul_left (le_self_add : _ ≤ c₀) _)
      calc ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
              p_star (μ.restrict (herzShell E 1))
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) * (H : ℝ≥0∞)) *
              eLpNorm f p (μ.restrict (herzBall E 0)) := by
            rw [mul_assoc]; exact mul_le_mul_right hle_diag _
        _ ≤ (c₀ * r₁ ^ (0 + 1)) * eLpNorm f p (μ.restrict (herzBall E 0)) :=
            mul_le_mul_left h1_le _
        _ = _ := by ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let k : ℤ := (m : ℤ) + 1
      have hμB0 : μ (herzBall E 0) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1) := by
        simp [herzBall_def]
      have hoff := rieszPotential_offDiag_eLpNorm_le μ hlam_n (measurableSet_herzBall 0)
        (measurableSet_herzShell k) (s := 0) hμB0
        (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
          measure_herzShell_le μ k)
        (fun x hx y hy ↦ dist_herzBall_zero_herzShell (by omega) hx hy)
        hp hp_top hps0 hps_top hp_star hf
      have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
            (((0 : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) =
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) * r₁ ^ (m + 1) := by
        have hr₁_pow : r₁ ^ (m + 1) = ENNReal.ofReal ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * θ₁)) := by
          dsimp [r₁]; rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le]; congr 2; ring
        rw [hr₁_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 2
        have hkp : (k : ℝ) * (1 / p_star.toReal) * n = (k : ℝ) * (n / p.toReal - lam) := by
          rw [mul_assoc, one_div_mul_eq_div, hps_mul]
        rw [Int.cast_zero, zero_mul, zero_add, hkp]
        dsimp [k, θ₁]; push_cast; ring
      calc ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0).indicator fun y ↦ ‖f y‖ₑ))
              p_star (μ.restrict (herzShell E k))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
              ((ω ^ (1 - lam / n) *
                ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
                  (((0 : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
                eLpNorm f p (μ.restrict (herzBall E 0))) := mul_le_mul_right hoff _
        _ = ω ^ (1 - lam / n) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
                ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
                  (((0 : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
              eLpNorm f p (μ.restrict (herzBall E 0)) := by ring
        _ = (ω ^ (1 - lam / n) * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam)))) * r₁ ^ (m + 1) *
              eLpNorm f p (μ.restrict (herzBall E 0)) := by rw [h2_pow]; ring
        _ ≤ c₀ * eLpNorm f p (μ.restrict (herzBall E 0)) * r₁ ^ (m + 1) := by
            rw [mul_right_comm]
            exact mul_le_mul_left (mul_le_mul_left (le_add_self : _ ≤ c₀) _) _
  have hcm := eFamLpNorm_const_mul q₀ (c₀ * eLpNorm f p (μ.restrict (herzBall E 0)))
    (fun m : ℕ ↦ r₁ ^ (m + 1))
  rw [ite_eq_right hq₀.ne'] at hcm
  refine (eFamLpNorm_mono hterm).trans (hcm.le.trans_eq ?_)
  dsimp only [c₀, r₁, ω, n]; rw [hθ₁_eq, mul_right_comm]

private lemma rieszPotential_tail_ball_zero_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ : ℝ≥0∞} (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hps1 : 1 ≤ p_star) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) {H : ℝ≥0}
    (hH : ∀ g : E → ℝ≥0∞,
      eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ H * eLpNorm g p μ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ))
        p_star (μ.restrict (herzBall E 0)) ≤
      ((μ (Metric.ball (0 : E) 1) ^ (1 - lam / finrank ℝ E) *
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ((finrank ℝ E : ℝ) - lam))) +
        (H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / p_star.toReal))) *
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((finrank ℝ E : ℝ) / p_star.toReal + α))) ^ (m + 1)) *
        eFamLpNorm q₀ (fun m : ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr finrank_pos).ne'
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_ne]
  let θ₂ : ℝ := n / p_star.toReal + α
  let r₂ : ℝ := (2 : ℝ) ^ (-θ₂)
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  let c_inf : ℝ≥0∞ := ω ^ (1 - lam / n) * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) +
    (H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α))
  have hθ₂_eq : θ₂ - α = n / p_star.toReal := by dsimp [θ₂]; ring
  let B := eFamLpNorm q₀ fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))
  let u_inf : ℕ → E → ℝ≥0∞ := fun m ↦
    TauCeti.rieszPotential μ lam ((herzShell E ((m : ℤ) + 1)).indicator fun y ↦ ‖f y‖ₑ)
  have huinf_meas (m : ℕ) : AEMeasurable (u_inf m) μ := TauCeti.aemeasurable_rieszPotential
    (by simpa only [eNorm_eq_self] using hf.eNorm.indicator (measurableSet_herzShell _))
  have hpt_inf (x : E) :
      TauCeti.rieszPotential μ lam ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) x ≤
        ∑' m : ℕ, u_inf m x := by
    let h_shell : ℕ → E → ℝ≥0∞ := fun m ↦ (herzShell E ((m : ℤ) + 1)).indicator fun y ↦ ‖f y‖ₑ
    have hae_inf (y : E) :
        ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) y = ∑' m : ℕ, h_shell m y := by
      by_cases hy : y ∈ (herzBall E 0)ᶜ
      · have hyU : y ∈ ⋃ m : ℕ, herzShell E ((m : ℤ) + 1) := by
          rwa [iUnion_herzShell_succ_eq_compl_herzBall_zero]
        obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hyU
        rw [tsum_eq_single m₀ fun m hm ↦ by
          have hne : (m : ℤ) + 1 ≠ (m₀ : ℤ) + 1 := by omega
          have hdisj := pairwiseDisjoint_herzShell (E := E) trivial trivial hne
          simp [h_shell, Set.disjoint_left.mp hdisj.symm hm₀]]
        simp [h_shell, hy, hm₀]
      · have h0 (m : ℕ) : h_shell m y = 0 := Set.indicator_of_notMem (fun hm ↦ hy <| by
          rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero]
          exact subset_iUnion (fun k : ℕ ↦ herzShell E ((k : ℤ) + 1)) m hm) _
        simp [hy, h0]
    simp_rw [show ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ) = fun y ↦ ∑' m : ℕ, h_shell m y
      from funext hae_inf]
    exact rieszPotential_tsum_le μ lam
      (fun m ↦ hf.eNorm.indicator (measurableSet_herzShell _)) x
  have hterm_B0 (m : ℕ) : eLpNorm (u_inf m) p_star (μ.restrict (herzBall E 0)) ≤
      c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B := by
    have hB_m : ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1))) ≤ B :=
      le_eFamLpNorm hq₀ (fun i : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((i : ℤ) + 1)))) m
    rcases eq_or_ne m 0 with rfl | hm0
    · have hle_m0 := eLpNorm_rieszPotential_indicator_le μ hH
        (T := herzBall E 0) (measurableSet_herzShell 1) hf
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α)) * ENNReal.ofReal r₂ ^ (0 + 1) *
          ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) = 1 := by
        simp only [pow_one, zero_add, Nat.cast_one, one_mul, r₂]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          show (θ₂ - α) + (-θ₂) + α = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
      calc eLpNorm (u_inf 0) p_star (μ.restrict (herzBall E 0))
        _ ≤ (H : ℝ≥0∞) * (1 * eLpNorm f p (μ.restrict (herzShell E 1))) := by
            simpa only [u_inf, Nat.cast_zero, zero_add, one_mul] using hle_m0
        _ = ((H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (θ₂ - α))) * ENNReal.ofReal r₂ ^ (0 + 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) * α)) *
                eLpNorm f p (μ.restrict (herzShell E 1))) := by rw [← h1]; ring
        _ ≤ c_inf * ENNReal.ofReal r₂ ^ (0 + 1) * B :=
            mul_le_mul' (mul_le_mul_left (le_add_self : _ ≤ c_inf) _) hB_m
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let j : ℤ := (m : ℤ) + 1
      have hμB0 : μ (herzBall E 0) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * finrank ℝ E)) * μ (Metric.ball 0 1) := by
        simp [herzBall_def]
      have hoff := rieszPotential_offDiag_eLpNorm_le μ hlam_n (measurableSet_herzShell j)
        (measurableSet_herzBall 0) (t := 0)
        (by simpa only [← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
          measure_herzShell_le μ j) hμB0
        (fun x hx y hy ↦ by
          simpa only [norm_sub_rev] using dist_herzBall_zero_herzShell (by omega) hy hx)
        hp hp_top hps0 hps_top hp_star hf
      have h2_pow : ENNReal.ofReal ((2 : ℝ) ^ (((j - 2 : ℤ) : ℝ) * (lam - n) +
            ((j : ℝ) * (1 - 1 / p.toReal) + ((0 : ℤ) : ℝ) * (1 / p_star.toReal)) * n)) =
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) * ENNReal.ofReal r₂ ^ (m + 1) *
            ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) := by
        have hr₂_pow : ENNReal.ofReal r₂ ^ (m + 1) =
            ENNReal.ofReal ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * θ₂)) := by
          dsimp [r₂]; rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le]; congr 2; ring
        rw [hr₂_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 2
        have hjp : (j : ℝ) * (1 - 1 / p.toReal) * n = (j : ℝ) * (n - lam - n / p_star.toReal) := by
          have h1 : n / p.toReal = n / p_star.toReal + lam := by linarith [hps_mul]
          have h2 : (1 - 1 / p.toReal) * n = n - n / p.toReal := by ring
          rw [mul_assoc, h2, h1]; ring
        rw [Int.cast_zero, zero_mul, add_zero, hjp]; dsimp [j, θ₂]; push_cast; ring
      calc eLpNorm (u_inf m) p_star (μ.restrict (herzBall E 0))
        _ ≤ (ω ^ (1 - lam / n) * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam)))) *
              ENNReal.ofReal r₂ ^ (m + 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
                eLpNorm f p (μ.restrict (herzShell E j))) := by
            refine hoff.trans_eq ?_
            rw [h2_pow]; ring
        _ ≤ c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B :=
            mul_le_mul' (mul_le_mul_left (le_self_add : _ ≤ c_inf) _) hB_m
  have hMinf_meas :
      AEMeasurable (TauCeti.rieszPotential μ lam ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ)) μ :=
    TauCeti.aemeasurable_rieszPotential
      (by simpa only [eNorm_eq_self] using hf.eNorm.indicator (measurableSet_herzBall 0).compl)
  calc eLpNorm (TauCeti.rieszPotential μ lam ((herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ))
        p_star (μ.restrict (herzBall E 0))
    _ ≤ eLpNorm (fun x ↦ ∑' m : ℕ, u_inf m x) p_star (μ.restrict (herzBall E 0)) :=
        eLpNorm_mono_eNorm hMinf_meas.restrict.aestronglyMeasurable
          fun x ↦ by simpa only [eNorm_eq_self] using hpt_inf x
    _ ≤ ∑' m : ℕ, eLpNorm (u_inf m) p_star (μ.restrict (herzBall E 0)) :=
        eLpNorm_tsum_nat_le hps1 hps_top fun m ↦ (huinf_meas m).restrict
    _ ≤ ∑' m : ℕ, c_inf * ENNReal.ofReal r₂ ^ (m + 1) * B := tsum_le_tsum hterm_B0
    _ = _ := by
        simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        dsimp only [c_inf, r₂, θ₂, ω, n]; rw [hθ₂_eq]

/-- **Hardy–Littlewood–Sobolev Riesz potential boundedness on inhomogeneous Herz spaces**: for
`0 < lam < finrank ℝ E`, `1 < p < ∞` with `p.toReal < finrank ℝ E / lam`,
`1 / p_star.toReal = 1 / p.toReal - lam / n`, `0 < q₀ ≤ q₁ ≤ ∞`, and
`lam - n / p.toReal < α < n - n / p.toReal`, there exists `C : ℝ≥0` (`0 < C`) such that
`eInhomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) ≤ C * eInhomHerzNorm μ α p q₀ f`
for every `AEStronglyMeasurable f μ`. -/
theorem exists_eInhomHerzNorm_rieszPotential_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) ≤
        C * eInhomHerzNorm μ α p q₀ f := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_ne]
  have hθ₁ : 0 < n - n / p.toReal - α := sub_pos.mpr hα_high
  have hθ₂ : 0 < n / p_star.toReal + α := by rw [hps_mul]; linarith
  obtain ⟨H, _, hps1, hH⟩ := exists_hls_ennreal μ hlam0 hp hp_top hp_n hps_top hp_star
  obtain ⟨C_hom, _, hChom⟩ := exists_eHomHerzNorm_rieszPotential_le (F := ℝ≥0∞) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ le_rfl hα_low hα_high
  let r₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(n - n / p.toReal - α)))
  have hr₁_lt : r₁ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ₁))
  let r₂ : ℝ := (2 : ℝ) ^ (-(n / p_star.toReal + α))
  have hr₂_lt : ENNReal.ofReal r₂ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ₂))
  let S₂ : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal r₂ ^ (m + 1)
  have hS₂_lt : S₂ < ∞ := by
    rw [show S₂ = ENNReal.ofReal r₂ * (1 - ENNReal.ofReal r₂)⁻¹ from
      ENNReal.tsum_geometric_add_one (ENNReal.ofReal r₂)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr₂_lt))
  have hω_rpow : μ (Metric.ball (0 : E) 1) ^ (1 - lam / n) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hlam_n.le))
      measure_ball_lt_top.ne
  obtain ⟨C, hC_pos, hwrap⟩ := eInhomHerzNorm_le_of_core_tail (E := E) (F := F) (μ := μ)
    (α := α) (p := p) (r := p_star) (q := q₀) hps1 ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top hω_rpow ENNReal.ofReal_ne_top⟩)
      (eFamLpNorm_geom_succ_lt_top hr₁_lt hq₀).ne)
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hω_rpow ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩)
      hS₂_lt.ne)
    ENNReal.coe_ne_top
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  refine (eInhomHerzNorm_le_of_exponent_le hq₀ hq _ _ _ _).trans ?_
  let g₀ : E → ℝ≥0∞ := (herzBall E 0).indicator fun y ↦ ‖f y‖ₑ
  let g_inf : E → ℝ≥0∞ := (herzBall E 0)ᶜ.indicator fun y ↦ ‖f y‖ₑ
  have hg₀_meas : AEMeasurable g₀ μ := hf.eNorm.indicator (measurableSet_herzBall 0)
  have hginf_meas : AEMeasurable g_inf μ := hf.eNorm.indicator (measurableSet_herzBall 0).compl
  have hpt_split (x : E) :
      TauCeti.rieszPotential μ lam f x ≤
        TauCeti.rieszPotential μ lam g₀ x + TauCeti.rieszPotential μ lam g_inf x := by
    have heq : (fun y ↦ ‖f y‖ₑ) = g₀ + g_inf := by
      ext y; by_cases hy : y ∈ herzBall E 0 <;> simp [g₀, g_inf, hy]
    rw [← TauCeti.rieszPotential_enorm, heq]
    exact TauCeti.rieszPotential_add_le (by simpa only [eNorm_eq_self] using hg₀_meas) x
  have hg₀_B0 :
      eLpNorm (TauCeti.rieszPotential μ lam g₀) p_star (μ.restrict (herzBall E 0)) ≤
        (H : ℝ≥0∞) * eLpNorm f p (μ.restrict (herzBall E 0)) :=
    eLpNorm_rieszPotential_indicator_le μ hH (measurableSet_herzBall 0) hf
  have hginf_tail : eFamLpNorm q₀ (fun m : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam g_inf) p_star
          (μ.restrict (herzShell E ((m : ℤ) + 1)))) ≤
      (C_hom : ℝ≥0∞) * eFamLpNorm q₀ (fun m : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((m : ℤ) + 1)))) :=
    (eFamLpNorm_tail_le_eHomHerzNorm μ α p_star q₀ _).trans
      ((hChom g_inf hginf_meas.aestronglyMeasurable).trans
        (mul_le_mul_right (eHomHerzNorm_compl_ball_zero_le μ α p q₀ hf) _))
  exact hwrap (TauCeti.rieszPotential μ lam f) (TauCeti.rieszPotential μ lam g₀)
    (TauCeti.rieszPotential μ lam g_inf) f
    (TauCeti.aemeasurable_rieszPotential hf.eNorm) hpt_split hg₀_B0
    (rieszPotential_ball_zero_tail_le μ hlam_n hp hp_top hps0 hps_top hp_star hq₀ hH hf)
    (rieszPotential_tail_ball_zero_le μ hlam_n hp hp_top hps1 hps0 hps_top hp_star hq₀ hH hf)
    hginf_tail

omit [Nontrivial E] in
private lemma aestronglyMeasurable_integral_rieszKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    (lam : ℝ) {f : E → G} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ) μ := by
  have hk : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (lam - finrank ℝ E) := by fun_prop
  exact AEStronglyMeasurable.integral_prod_right'
    (f := fun z : E × E ↦ ‖z.1 - z.2‖ ^ (lam - finrank ℝ E) • f z.2)
    (hk.aestronglyMeasurable.smul hf.comp_snd)

/-- **Bochner-integral Riesz potential boundedness on homogeneous Herz spaces**: for Banach-valued
`f : E → G`, `x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ` satisfies the same homogeneous Herz
estimate. -/
theorem exists_eHomHerzNorm_integral_rieszKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → G, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p_star q₁ (fun x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ) ≤
        C * eHomHerzNorm μ α p q₀ f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eHomHerzNorm_rieszPotential_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  refine (eHomHerzNorm_mono_ae (aestronglyMeasurable_integral_rieszKernel μ lam hf)
    (.of_forall fun x ↦ ?_)).trans (hC f hf)
  simpa only [eNorm_eq_self] using
    TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ lam f x

/-- **Bochner-integral Riesz potential boundedness on inhomogeneous Herz spaces**. -/
theorem exists_eInhomHerzNorm_integral_rieszKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → G, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p_star q₁ (fun x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ) ≤
        C * eInhomHerzNorm μ α p q₀ f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eInhomHerzNorm_rieszPotential_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  refine (eInhomHerzNorm_mono_ae (aestronglyMeasurable_integral_rieszKernel μ lam hf)
    (.of_forall fun x ↦ ?_)).trans (hC f hf)
  simpa only [eNorm_eq_self] using
    TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ lam f x

omit [NormedSpace ℝ G] in
/-- Membership mapping for `TauCeti.rieszPotential` (homogeneous Herz spaces). -/
theorem MemHomHerz.rieszPotential {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)
    {f : E → G} (hf : MemHomHerz μ α p q₀ f) :
    MemHomHerz μ α p_star q₁ (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) := by
  obtain ⟨C, _, hC⟩ := exists_eHomHerzNorm_rieszPotential_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hmeas : AEStronglyMeasurable (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) μ :=
    (TauCeti.aemeasurable_rieszPotential hf.1.eNorm).ennreal_toReal.aestronglyMeasurable
  refine ⟨hmeas, (eHomHerzNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    ((hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

omit [NormedSpace ℝ G] in
/-- Membership mapping for `TauCeti.rieszPotential` (inhomogeneous Herz spaces). -/
theorem MemInhomHerz.rieszPotential {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)
    {f : E → G} (hf : MemInhomHerz μ α p q₀ f) :
    MemInhomHerz μ α p_star q₁ (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) := by
  obtain ⟨C, _, hC⟩ := exists_eInhomHerzNorm_rieszPotential_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hmeas : AEStronglyMeasurable (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) μ :=
    (TauCeti.aemeasurable_rieszPotential hf.1.eNorm).ennreal_toReal.aestronglyMeasurable
  refine ⟨hmeas, (eInhomHerzNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    ((hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

/-- Membership mapping for the Bochner-integral Riesz potential (homogeneous Herz spaces). -/
theorem MemHomHerz.integral_rieszKernel {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)
    {f : E → G} (hf : MemHomHerz μ α p q₀ f) :
    MemHomHerz μ α p_star q₁ (fun x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ) := by
  obtain ⟨C, _, hC⟩ := exists_eHomHerzNorm_integral_rieszKernel_le (G := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  exact ⟨aestronglyMeasurable_integral_rieszKernel μ lam hf.1,
    (hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩

/-- Membership mapping for the Bochner-integral Riesz potential (inhomogeneous Herz spaces). -/
theorem MemInhomHerz.integral_rieszKernel {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)
    {f : E → G} (hf : MemInhomHerz μ α p q₀ f) :
    MemInhomHerz μ α p_star q₁ (fun x ↦ ∫ y, ‖x - y‖ ^ (lam - finrank ℝ E) • f y ∂μ) := by
  obtain ⟨C, _, hC⟩ := exists_eInhomHerzNorm_integral_rieszKernel_le (G := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  exact ⟨aestronglyMeasurable_integral_rieszKernel μ lam hf.1,
    (hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩

end RieszBoundedness

end MeasureTheory
