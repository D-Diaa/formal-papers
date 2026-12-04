module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Martingale.Basic

/-!
# Continuous-Time BDG Inequality and Extended-Norm Convolution Estimates

standard Lean axioms Burkholder–Davis–Gundy $L^p$ moment inequality ($p > 0$) for scalar
cylindrical Wiener
integrals (`ProbabilityTheory.IsCylindricalWienerIntegral`) proved via finite dyadic-grid
martingale differences, Burkholder's good-$\lambda$ inequality, and layer-cake integration,
together with extended-nonnegative Hölder/Tonelli convolution estimates used in the parabolic
Sobolev–Hölder embedding.

## Main declarations

* `ProbabilityTheory.lintegral_mul_rpow_le`: extended-nonnegative Hölder/Jensen power bound.
* `ProbabilityTheory.lintegral_tsum_sq_weighted_rpow_le`: $\ell^2$-valued kernel-average bound.
* `ProbabilityTheory.lintegral_conv_rpow_le`: spatial convolution $L^p$ bound in `ℝ≥0∞`.
* `ProbabilityTheory.lintegral_tsum_sq_conv_rpow_le`: $\ell^2$-valued spatial convolution bound.
* `ProbabilityTheory.lintegral_enorm_sub_rpow_le_bdg`: BDG $L^p$ inequality on any subinterval
  `[t₀, t₁] ⊆ [0, T]` for any `IsCylindricalWienerIntegral`.
-/

@[expose] public section

open MeasureTheory Filter Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Extended-nonnegative Hölder and convolution bounds -/

section ENNRealHolder

/-- Extended-nonnegative weighted power inequality: for `1 ≤ p`, a.e. measurable `K, F : α → ℝ≥0∞`,
$(\int K \cdot F)^p \le (\int K)^{p - 1} \cdot \int K \cdot F^p$. -/
theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {K F : α → ℝ≥0∞}
    (hK : AEMeasurable K μ) (hF : AEMeasurable F μ) :
    (∫⁻ x, K x * F x ∂μ) ^ p ≤
      (∫⁻ x, K x ∂μ) ^ (p - 1) * (∫⁻ x, K x * F x ^ p ∂μ) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]
    have h1 : p - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', h1]
    ring
  have hsplit : ∀ x, K x * F x = (K x ^ (1 / p) * F x) * K x ^ (1 / q) := fun x ↦ by
    rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity)
      (by positivity)]
    have hexp : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    rw [hexp, ENNReal.rpow_one]
  calc (∫⁻ x, K x * F x ∂μ) ^ p
      = (∫⁻ x, (K x ^ (1 / p) * F x) * K x ^ (1 / q) ∂μ) ^ p := by simp_rw [hsplit]
    _ ≤ ((∫⁻ x, (K x ^ (1 / p) * F x) ^ p ∂μ) ^ (1 / p) *
          (∫⁻ x, (K x ^ (1 / q)) ^ q ∂μ) ^ (1 / q)) ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
          ((hK.pow_const _).mul hF) (hK.pow_const _)
    _ = (∫⁻ x, K x * F x ^ p ∂μ) * (∫⁻ x, K x ∂μ) ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        have hqp : 1 / q * p = p - 1 := by
          dsimp only [q]
          have h1 : p - 1 ≠ 0 := by linarith
          field_simp [hp0.ne', h1]
        rw [hqp]
        congr 1
        · refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        · congr 1
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one]
    _ = (∫⁻ x, K x ∂μ) ^ (p - 1) * (∫⁻ x, K x * F x ^ p ∂μ) := mul_comm _ _

/-- Extended-nonnegative $\ell^2$-valued kernel-average inequality: for `2 ≤ p`, a.e. measurable
nonnegative kernel `K`, and sequence `G : ℕ → α → ℝ≥0∞`,
$(\sum_k (\int K \cdot G_k)^2)^{p/2} \le (\int K)^{p - 1} \cdot \int K \cdot (\sum_k G_k^2)^{p/2}$.
-/
theorem lintegral_tsum_sq_weighted_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 ≤ p) {K : α → ℝ≥0∞} {G : ℕ → α → ℝ≥0∞}
    (hK : AEMeasurable K μ) (hG : ∀ k, AEMeasurable (G k) μ) :
    (∑' k : ℕ, (∫⁻ x, K x * G k x ∂μ) ^ (2 : ℝ)) ^ (p / 2) ≤
      (∫⁻ x, K x ∂μ) ^ (p - 1) *
        (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ^ (p / 2) ∂μ) := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hcs : ∀ k, (∫⁻ x, K x * G k x ∂μ) ^ (2 : ℝ) ≤
      (∫⁻ x, K x ∂μ) * (∫⁻ x, K x * G k x ^ (2 : ℝ) ∂μ) := fun k ↦ by
    have h := lintegral_mul_rpow_le (by norm_num : (1 : ℝ) ≤ 2) hK (hG k)
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hsum : ∑' k : ℕ, (∫⁻ x, K x * G k x ∂μ) ^ (2 : ℝ) ≤
      (∫⁻ x, K x ∂μ) * (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ∂μ) := by
    have hKG_m : ∀ k, AEMeasurable (fun x ↦ K x * G k x ^ (2 : ℝ)) μ :=
      fun k ↦ hK.mul ((hG k).pow_const _)
    calc ∑' k : ℕ, (∫⁻ x, K x * G k x ∂μ) ^ (2 : ℝ)
        ≤ ∑' k : ℕ, (∫⁻ x, K x ∂μ) * (∫⁻ x, K x * G k x ^ (2 : ℝ) ∂μ) :=
          tsum_le_tsum hcs
      _ = (∫⁻ x, K x ∂μ) * ∑' k : ℕ, ∫⁻ x, K x * G k x ^ (2 : ℝ) ∂μ := by
          rw [ENNReal.tsum_mul_left]
      _ = (∫⁻ x, K x ∂μ) * ∫⁻ x, ∑' k : ℕ, K x * G k x ^ (2 : ℝ) ∂μ := by
          rw [lintegral_tsum hKG_m]
      _ = (∫⁻ x, K x ∂μ) * ∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ∂μ := by
          simp_rw [ENNReal.tsum_mul_left]
  have hmeas_sum : AEMeasurable (fun x ↦ ∑' k : ℕ, G k x ^ (2 : ℝ)) μ :=
    AEMeasurable.tsum fun k ↦ (hG k).pow_const _
  calc (∑' k : ℕ, (∫⁻ x, K x * G k x ∂μ) ^ (2 : ℝ)) ^ (p / 2)
      ≤ ((∫⁻ x, K x ∂μ) * (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ∂μ)) ^ (p / 2) :=
        ENNReal.rpow_le_rpow hsum hp2_pos.le
    _ = (∫⁻ x, K x ∂μ) ^ (p / 2) *
          (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ∂μ) ^ (p / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp2_pos.le
    _ ≤ (∫⁻ x, K x ∂μ) ^ (p / 2) *
          ((∫⁻ x, K x ∂μ) ^ (p / 2 - 1) *
            (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ^ (p / 2) ∂μ)) := by
        gcongr
        exact lintegral_mul_rpow_le hp2 hK hmeas_sum
    _ = (∫⁻ x, K x ∂μ) ^ (p - 1) *
          (∫⁻ x, K x * (∑' k : ℕ, G k x ^ (2 : ℝ)) ^ (p / 2) ∂μ) := by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (p / 2) (p / 2 - 1) hp2_pos.le (by linarith),
          show p / 2 + (p / 2 - 1) = p - 1 by ring]

/-- Spatial convolution $L^p$ inequality in `ℝ≥0∞` via Hölder and Tonelli. -/
theorem lintegral_conv_rpow_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] {p : ℝ} (hp : 1 ≤ p) {K F : E → ℝ≥0∞}
    (hK : Measurable K) (hF : AEMeasurable F μ) :
    ∫⁻ x, (∫⁻ y, K (x - y) * F y ∂μ) ^ p ∂μ ≤
      (∫⁻ z, K z ∂μ) ^ p * (∫⁻ y, F y ^ p ∂μ) := by
  have hKshift : ∀ x, ∫⁻ y, K (x - y) ∂μ = ∫⁻ z, K z ∂μ := fun x ↦ by
    have h1 : ∫⁻ y, K (x - y) ∂μ = ∫⁻ y, K (-(y - x)) ∂μ :=
      lintegral_congr fun y ↦ by rw [neg_sub]
    rw [h1, lintegral_sub_right_eq_self (fun z ↦ K (-z)) x, lintegral_neg_eq_self K]
  have hstep : ∀ x, (∫⁻ y, K (x - y) * F y ∂μ) ^ p ≤
      (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, K (x - y) * F y ^ p ∂μ := fun x ↦ by
    rw [← hKshift x]
    exact lintegral_mul_rpow_le hp (hK.comp (measurable_const.sub measurable_id)).aemeasurable hF
  have hmeas_prod : AEMeasurable (fun q : E × E ↦ K (q.1 - q.2) * F q.2 ^ p) (μ.prod μ) :=
    (hK.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
      ((hF.comp_snd (μ := μ)).pow_const p)
  calc ∫⁻ x, (∫⁻ y, K (x - y) * F y ∂μ) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ z, K z ∂μ) ^ (p - 1) * (∫⁻ y, K (x - y) * F y ^ p ∂μ) ∂μ :=
        lintegral_mono hstep
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ x, ∫⁻ y, K (x - y) * F y ^ p ∂μ ∂μ := by
        rw [lintegral_const_mul'']
        exact hmeas_prod.lintegral_prod_right'
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, ∫⁻ x, K (x - y) * F y ^ p ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, (∫⁻ z, K z ∂μ) * F y ^ p ∂μ := by
        congr 1; refine lintegral_congr fun y ↦ ?_
        have hKy : AEMeasurable (fun x ↦ K (x - y)) μ :=
          (hK.comp (measurable_id.sub measurable_const)).aemeasurable
        rw [lintegral_mul_const'' _ hKy, lintegral_sub_right_eq_self K y]
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ((∫⁻ z, K z ∂μ) * ∫⁻ y, F y ^ p ∂μ) := by
        rw [lintegral_const_mul'' _ (hF.pow_const p)]
    _ = (∫⁻ z, K z ∂μ) ^ p * (∫⁻ y, F y ^ p ∂μ) := by
        rw [← mul_assoc]
        conv_lhs =>
          arg 1; arg 2; rw [← ENNReal.rpow_one (∫⁻ z, K z ∂μ)]
        rw [← ENNReal.rpow_add_of_nonneg (p - 1) 1 (by linarith) zero_le_one, sub_add_cancel]

/-- Spatial $\ell^2$-sequence convolution $L^p$ inequality in `ℝ≥0∞` for `2 ≤ p`. -/
theorem lintegral_tsum_sq_conv_rpow_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] {p : ℝ} (hp : 2 ≤ p) {K : E → ℝ≥0∞} {G : ℕ → E → ℝ≥0∞}
    (hK : Measurable K) (hG : ∀ k, AEMeasurable (G k) μ) :
    ∫⁻ x, (∑' k : ℕ, (∫⁻ y, K (x - y) * G k y ∂μ) ^ (2 : ℝ)) ^ (p / 2) ∂μ ≤
      (∫⁻ z, K z ∂μ) ^ p * (∫⁻ y, (∑' k : ℕ, G k y ^ (2 : ℝ)) ^ (p / 2) ∂μ) := by
  have hKshift : ∀ x, ∫⁻ y, K (x - y) ∂μ = ∫⁻ z, K z ∂μ := fun x ↦ by
    have h1 : ∫⁻ y, K (x - y) ∂μ = ∫⁻ y, K (-(y - x)) ∂μ :=
      lintegral_congr fun y ↦ by rw [neg_sub]
    rw [h1, lintegral_sub_right_eq_self (fun z ↦ K (-z)) x, lintegral_neg_eq_self K]
  set F : E → ℝ≥0∞ := fun y ↦ (∑' k : ℕ, G k y ^ (2 : ℝ)) ^ (p / 2)
  have hF : AEMeasurable F μ := (AEMeasurable.tsum fun k ↦ (hG k).pow_const _).pow_const _
  have hstep : ∀ x, (∑' k : ℕ, (∫⁻ y, K (x - y) * G k y ∂μ) ^ (2 : ℝ)) ^ (p / 2) ≤
      (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, K (x - y) * F y ∂μ := fun x ↦ by
    rw [← hKshift x]
    exact lintegral_tsum_sq_weighted_rpow_le hp
      (hK.comp (measurable_const.sub measurable_id)).aemeasurable hG
  have hmeas_prod : AEMeasurable (fun q : E × E ↦ K (q.1 - q.2) * F q.2) (μ.prod μ) :=
    (hK.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul (hF.comp_snd (μ := μ))
  calc ∫⁻ x, (∑' k : ℕ, (∫⁻ y, K (x - y) * G k y ∂μ) ^ (2 : ℝ)) ^ (p / 2) ∂μ
      ≤ ∫⁻ x, (∫⁻ z, K z ∂μ) ^ (p - 1) * (∫⁻ y, K (x - y) * F y ∂μ) ∂μ :=
        lintegral_mono hstep
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ x, ∫⁻ y, K (x - y) * F y ∂μ ∂μ := by
        rw [lintegral_const_mul'']
        exact hmeas_prod.lintegral_prod_right'
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, ∫⁻ x, K (x - y) * F y ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ∫⁻ y, (∫⁻ z, K z ∂μ) * F y ∂μ := by
        congr 1; refine lintegral_congr fun y ↦ ?_
        have hKy : AEMeasurable (fun x ↦ K (x - y)) μ :=
          (hK.comp (measurable_id.sub measurable_const)).aemeasurable
        rw [lintegral_mul_const'' _ hKy, lintegral_sub_right_eq_self K y]
    _ = (∫⁻ z, K z ∂μ) ^ (p - 1) * ((∫⁻ z, K z ∂μ) * ∫⁻ y, F y ∂μ) := by
        rw [lintegral_const_mul'' _ hF]
    _ = (∫⁻ z, K z ∂μ) ^ p * (∫⁻ y, F y ∂μ) := by
        rw [← mul_assoc]
        conv_lhs =>
          arg 1; arg 2; rw [← ENNReal.rpow_one (∫⁻ z, K z ∂μ)]
        rw [← ENNReal.rpow_add_of_nonneg (p - 1) 1 (by linarith) zero_le_one, sub_add_cancel]

end ENNRealHolder

/-! ### Continuous-time BDG inequality for cylindrical Wiener integrals -/

section ContinuousBDG

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Scaling identity on `(0, ∞)` for `lintegral`: for `c > 0` and measurable `f`,
`∫⁻ u in Ioi 0, f (c * u) = ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioi 0, f v`. -/
private lemma setLIntegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u in Ioi (0 : ℝ), f (c * u) = ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioi (0 : ℝ), f v := by
  have hind : ∀ u : ℝ, Set.indicator (Ioi (0 : ℝ)) (fun u ↦ f (c * u)) u =
      Set.indicator (Ioi (0 : ℝ)) f (c * u) := fun u ↦ by
    by_cases hu : 0 < u
    · simp [Set.indicator_of_mem, hu, mul_pos hc hu]
    · have hcu : ¬ (0 < c * u) := fun h ↦ hu ((mul_pos_iff_of_pos_left hc).mp h)
      simp [Set.indicator_of_notMem, hu, hcu]
  calc ∫⁻ u in Ioi (0 : ℝ), f (c * u)
      = ∫⁻ u, Set.indicator (Ioi (0 : ℝ)) (fun u ↦ f (c * u)) u :=
        (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ u, Set.indicator (Ioi (0 : ℝ)) f (c * u) := lintegral_congr hind
    _ = ∫⁻ v, Set.indicator (Ioi (0 : ℝ)) f v ∂(Measure.map (c * ·) volume) :=
        (lintegral_map (hf.indicator measurableSet_Ioi) (measurable_const_mul c)).symm
    _ = ENNReal.ofReal |c⁻¹| * ∫⁻ v, Set.indicator (Ioi (0 : ℝ)) f v := by
        rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ v in Ioi (0 : ℝ), f v := by
        rw [abs_of_pos (inv_pos.mpr hc), lintegral_indicator measurableSet_Ioi]

/-- Layer-cake consequence of Burkholder's good-$\lambda$ inequality for pointwise nonnegative
measurable `X, Y : Ω → ℝ` on a probability space. -/
private lemma lintegral_rpow_le_of_good_lambda {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hX_m : AEMeasurable X P) (hY_m : AEMeasurable Y P)
    (hgood : ∀ ⦃lam gam : ℝ⦄, 0 < lam → 0 < gam →
      P {ω | 2 * lam < X ω ∧ Y ω ≤ gam * lam} ≤
        ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω}) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + p * (p + 5) / 2)) *
        ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P := by
  set gam : ℝ := (2 : ℝ) ^ (-(p + 3) / 2)
  have hgam_pos : 0 < gam := Real.rpow_pos_of_pos two_pos _
  have hgam_sq : 4 * gam ^ 2 * (2 : ℝ) ^ p = 1 / 2 := by
    have h1 : gam ^ 2 = (2 : ℝ) ^ (-(p + 3)) := by
      dsimp only [gam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    rw [h1, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show (2 : ℝ) + -(p + 3) + p = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
  have hconst_eq : 2 * (2 / gam) ^ p = (2 : ℝ) ^ (1 + p * (p + 5) / 2) := by
    have h2g : 2 / gam = (2 : ℝ) ^ ((p + 5) / 2) := by
      dsimp only [gam]
      rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      congr 1; ring
    rw [h2g, ← Real.rpow_mul two_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  have htrunc : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (min (X ω) (2 * ((n : ℝ) + 1)) ^ p) ∂P ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 + p * (p + 5) / 2)) *
          ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    set X_R : Ω → ℝ := fun ω ↦ min (X ω) (2 * R)
    have hXR_nn : ∀ ω, 0 ≤ X_R ω := fun ω ↦ le_min (hX_nn ω) (by positivity)
    have hXR_m : AEMeasurable X_R P := hX_m.min aemeasurable_const
    have hI_fin : ∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P ≠ ⊤ := by
      refine ne_of_lt ((lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hXR_nn ω) (min_le_right _ _) hp.le)).trans_lt ?_)
      simp [ENNReal.ofReal_lt_top]
    have hpoint : ∀ u ∈ Ioi (0 : ℝ),
        P {ω | u < X_R ω ^ p} ≤
          ENNReal.ofReal (4 * gam ^ 2) * P {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p} +
            P {ω | (gam / 2) ^ p * u < Y ω ^ p} := by
      intro u hu
      have hu0 : 0 < u := hu
      by_cases huR : (2 * R) ^ p ≤ u
      · have hemp : {ω | u < X_R ω ^ p} = ∅ := by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false]
          exact not_lt.mpr ((Real.rpow_le_rpow (hXR_nn ω) (min_le_right _ _) hp.le).trans huR)
        rw [hemp, measure_empty]; exact zero_le
      · push Not at huR
        set lam : ℝ := u ^ p⁻¹ / 2
        have hlam_pos : 0 < lam := by positivity
        have h2lam_pow : (2 * lam) ^ p = u := by
          dsimp only [lam]; rw [mul_div_cancel₀ _ two_ne_zero, ← Real.rpow_mul hu0.le,
            inv_mul_cancel₀ hp.ne', Real.rpow_one]
        have hlam_lt : lam < R := by
          have h1 : 2 * lam < 2 * R := by
            by_contra hge; push Not at hge
            exact huR.not_ge (h2lam_pow ▸ Real.rpow_le_rpow (by positivity) hge hp.le)
          linarith
        have hsub1 : {ω | u < X_R ω ^ p} ⊆
            {ω | 2 * lam < X ω ∧ Y ω ≤ gam * lam} ∪ {ω | gam * lam < Y ω} := by
          intro ω hω
          have h2lt : 2 * lam < X ω := by
            by_contra hle; push Not at hle
            have hle' : X_R ω ≤ 2 * lam := (min_le_left _ _).trans hle
            exact hω.not_ge ((Real.rpow_le_rpow (hXR_nn ω) hle' hp.le).trans_eq h2lam_pow)
          by_cases hY : Y ω ≤ gam * lam
          · exact Or.inl ⟨h2lt, hY⟩
          · exact Or.inr (lt_of_not_ge hY)
        have hsub2 : {ω | lam < X ω} ⊆ {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p} := by
          intro ω hω
          have hmin : lam < X_R ω := lt_min hω (by linarith)
          have hlpow : (2 : ℝ) ^ (-p) * u = lam ^ p := by
            dsimp only [lam]
            rw [Real.div_rpow (Real.rpow_nonneg hu0.le _) zero_le_two,
              ← Real.rpow_mul hu0.le, inv_mul_cancel₀ hp.ne', Real.rpow_one,
              Real.rpow_neg two_pos.le, div_eq_inv_mul]
          rw [hlpow]
          exact Real.rpow_lt_rpow hlam_pos.le hmin hp
        have hsub3 : {ω | gam * lam < Y ω} ⊆ {ω | (gam / 2) ^ p * u < Y ω ^ p} := by
          intro ω hω
          have hgpow : (gam / 2) ^ p * u = (gam * lam) ^ p := by
            rw [← h2lam_pow, ← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; ring
          rw [hgpow]
          exact Real.rpow_lt_rpow (by positivity) hω hp
        have hterm1 : P {ω | 2 * lam < X ω ∧ Y ω ≤ gam * lam} ≤
            ENNReal.ofReal (4 * gam ^ 2) * P {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p} :=
          (hgood hlam_pos hgam_pos).trans (mul_le_mul_of_nonneg_left (measure_mono hsub2) zero_le)
        exact (measure_mono hsub1).trans ((measure_union_le _ _).trans
          (add_le_add hterm1 (measure_mono hsub3)))
    have hXR_lc :=
      lintegral_eq_lintegral_meas_lt P (.of_forall fun ω ↦ Real.rpow_nonneg (hXR_nn ω) p)
        (hXR_m.pow_const p)
    have hY_lc :=
      lintegral_eq_lintegral_meas_lt P (.of_forall fun ω ↦ Real.rpow_nonneg (hY_nn ω) p)
        (hY_m.pow_const p)
    have hfX_meas : Measurable (fun v : ℝ ↦ P {ω | v < X_R ω ^ p}) :=
      Antitone.measurable fun a b hab ↦ measure_mono fun ω hω ↦ lt_of_le_of_lt hab hω
    have hfY_meas : Measurable (fun v : ℝ ↦ P {ω | v < Y ω ^ p}) :=
      Antitone.measurable fun a b hab ↦ measure_mono fun ω hω ↦ lt_of_le_of_lt hab hω
    have h_int : ∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P ≤
        ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) +
          ENNReal.ofReal ((2 / gam) ^ p) * (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) := by
      rw [hXR_lc, hY_lc]
      have hterm1_m : AEMeasurable (fun u : ℝ ↦ ENNReal.ofReal (4 * gam ^ 2) *
          P {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p}) (volume.restrict (Ioi (0 : ℝ))) :=
        (measurable_const.mul (hfX_meas.comp (measurable_const_mul _))).aemeasurable
      calc ∫⁻ u in Ioi (0 : ℝ), P {ω | u < X_R ω ^ p}
          ≤ ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal (4 * gam ^ 2) *
              P {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p} +
              P {ω | (gam / 2) ^ p * u < Y ω ^ p}) :=
            setLIntegral_mono' measurableSet_Ioi hpoint
        _ = ENNReal.ofReal (4 * gam ^ 2) *
              (∫⁻ u in Ioi (0 : ℝ), P {ω | (2 : ℝ) ^ (-p) * u < X_R ω ^ p}) +
              (∫⁻ u in Ioi (0 : ℝ), P {ω | (gam / 2) ^ p * u < Y ω ^ p}) := by
            rw [lintegral_add_left' hterm1_m,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (4 * gam ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-p))⁻¹ * ∫⁻ v in Ioi (0 : ℝ), P {ω | v < X_R ω ^ p}) +
              ENNReal.ofReal ((gam / 2) ^ p)⁻¹ * ∫⁻ v in Ioi (0 : ℝ), P {ω | v < Y ω ^ p} := by
            rw [setLIntegral_Ioi_comp_mul_left (Real.rpow_pos_of_pos two_pos _) hfX_meas,
              setLIntegral_Ioi_comp_mul_left (Real.rpow_pos_of_pos (by positivity) _) hfY_meas]
        _ = ENNReal.ofReal (1 / 2) * (∫⁻ v in Ioi (0 : ℝ), P {ω | v < X_R ω ^ p}) +
              ENNReal.ofReal ((2 / gam) ^ p) * (∫⁻ v in Ioi (0 : ℝ), P {ω | v < Y ω ^ p}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_neg two_pos.le, neg_neg, hgam_sq,
              ← Real.inv_rpow (by positivity), inv_div]
    have hhalf_eq : ∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P =
        ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) +
          ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
    have hhalf_ne : ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin
    have hsub : ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) ≤
        ENNReal.ofReal ((2 / gam) ^ p) * (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) := by
      have h_int' :
          ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) +
            ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) ≤
          ENNReal.ofReal (1 / 2) * (∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) +
            ENNReal.ofReal ((2 / gam) ^ p) * (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) :=
        hhalf_eq.symm.trans_le h_int
      exact (ENNReal.add_le_add_iff_left hhalf_ne).mp h_int'
    calc ∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * ∫⁻ ω, ENNReal.ofReal (X_R ω ^ p) ∂P) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal 2 *
            (ENNReal.ofReal ((2 / gam) ^ p) * ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + p * (p + 5) / 2)) *
            ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, hconst_eq]
  have hmono : Monotone fun n : ℕ ↦ fun ω ↦ ENNReal.ofReal (min (X ω) (2 * ((n : ℝ) + 1)) ^ p) := by
    intro m n hmn ω
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (hX_nn ω) (by positivity))
      (min_le_min_left _ ?_) hp.le)
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hsup : ∀ ω, ENNReal.ofReal (X ω ^ p) =
      ⨆ n : ℕ, ENNReal.ofReal (min (X ω) (2 * ((n : ℝ) + 1)) ^ p) := fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (le_min (hX_nn ω) (by positivity)) (min_le_left _ _) hp.le))
    obtain ⟨n, hn⟩ := exists_nat_gt (X ω)
    refine le_iSup_of_le n ?_
    rw [min_eq_left (by linarith [hX_nn ω])]
  have hmeas_n : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (min (X ω) (2 * ((n : ℝ) + 1)) ^ p)) P := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable ((hX_m.min aemeasurable_const).pow_const p)
  simp_rw [hsup]
  rw [lintegral_iSup' hmeas_n (.of_forall fun ω m n hmn ↦ hmono hmn ω)]
  exact iSup_le htrunc

/-- Auxiliary quadratic-increment orthogonality on a subinterval `[s, t] ⊆ [0, T]` for any
`IsCylindricalWienerIntegral`. -/
private lemma integral_sq_sub_eq_bracket_sub {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {E : Set Ω} (hE : MeasurableSet[ℱ s] E) :
    ∫ ω in E, (I t ω - I s ω) ^ 2 ∂P =
      ∫ ω in E, (cylindricalBracket Φ t ω - cylindricalBracket Φ s ω) ∂P := by
  have hs : s ≤ T := hst.trans ht
  have hIt_sq : Integrable (fun ω ↦ (I t ω) ^ 2) P := (hI.memLp ht).integrable_sq
  have hIs_sq : Integrable (fun ω ↦ (I s ω) ^ 2) P := (hI.memLp hs).integrable_sq
  have hAt : Integrable (cylindricalBracket Φ t) P := hI.integrable_bracket ht
  have hAs : Integrable (cylindricalBracket Φ s) P := hI.integrable_bracket hs
  have hIsIt : Integrable (fun ω ↦ I s ω * I t ω) P := (hI.memLp hs).integrable_mul (hI.memLp ht)
  have hIsIs : Integrable (fun ω ↦ I s ω * I s ω) P := (hI.memLp hs).integrable_mul (hI.memLp hs)
  have hIt_int : Integrable (I t) P := (hI.memLp ht).integrable (by norm_num)
  have hM1 : ∫ ω in E, (I t ω ^ 2 - cylindricalBracket Φ t ω) ∂P =
      ∫ ω in E, (I s ω ^ 2 - cylindricalBracket Φ s ω) ∂P := by
    calc ∫ ω in E, (I t ω ^ 2 - cylindricalBracket Φ t ω) ∂P
        = ∫ ω in E, P[(fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ t ω) | ℱ s] ω ∂P :=
          (setIntegral_condExp (ℱ.le s) (hIt_sq.sub hAt) hE).symm
      _ = ∫ ω in E, (I s ω ^ 2 - cylindricalBracket Φ s ω) ∂P :=
          setIntegral_congr_ae (ℱ.le s _ hE)
            ((hI.condExp_sq_sub_bracket_eq hst ht).mono fun _ h _ ↦ h)
  have hM2 : ∫ ω in E, I s ω * (I t ω - I s ω) ∂P = 0 := by
    have hce : P[(fun ω ↦ I s ω * I t ω) | ℱ s] =ᵐ[P] fun ω ↦ I s ω * I s ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hI.stronglyMeasurable hs) hIsIt
        hIt_int, hI.condExp_eq hst ht] with ω h1 h2
      change P[I s * I t | ℱ s] ω = I s ω * I s ω
      rw [h1, Pi.mul_apply, h2]
    have hmul : ∫ ω in E, I s ω * I t ω ∂P = ∫ ω in E, I s ω * I s ω ∂P := by
      calc ∫ ω in E, I s ω * I t ω ∂P
          = ∫ ω in E, P[(fun ω ↦ I s ω * I t ω) | ℱ s] ω ∂P :=
            (setIntegral_condExp (ℱ.le s) hIsIt hE).symm
        _ = ∫ ω in E, I s ω * I s ω ∂P :=
            setIntegral_congr_ae (ℱ.le s _ hE) (hce.mono fun _ h _ ↦ h)
    have hsub : (fun ω ↦ I s ω * (I t ω - I s ω)) = fun ω ↦ I s ω * I t ω - I s ω * I s ω := by
      ext ω; ring
    rw [hsub, integral_sub hIsIt.integrableOn hIsIs.integrableOn, hmul, sub_self]
  have halg : ∀ ω, (I t ω - I s ω) ^ 2 - (cylindricalBracket Φ t ω - cylindricalBracket Φ s ω) =
      ((I t ω ^ 2 - cylindricalBracket Φ t ω) - (I s ω ^ 2 - cylindricalBracket Φ s ω)) -
        2 * (I s ω * (I t ω - I s ω)) := fun ω ↦ by ring
  have hItAt : Integrable (fun ω ↦ I t ω ^ 2 - cylindricalBracket Φ t ω) P := hIt_sq.sub hAt
  have hIsAs : Integrable (fun ω ↦ I s ω ^ 2 - cylindricalBracket Φ s ω) P := hIs_sq.sub hAs
  have hsub1 : Integrable (fun ω ↦
      (I t ω ^ 2 - cylindricalBracket Φ t ω) - (I s ω ^ 2 - cylindricalBracket Φ s ω)) P :=
    hItAt.sub hIsAs
  have h2cross : Integrable (fun ω ↦ 2 * (I s ω * (I t ω - I s ω))) P :=
    ((hIsIt.sub hIsIs).const_mul 2).congr (.of_forall fun ω ↦ by dsimp; ring)
  have hdiff0 : ∫ ω in E, ((I t ω - I s ω) ^ 2 -
      (cylindricalBracket Φ t ω - cylindricalBracket Φ s ω)) ∂P = 0 := by
    simp_rw [halg]
    rw [integral_sub hsub1.integrableOn h2cross.integrableOn,
      integral_sub hItAt.integrableOn hIsAs.integrableOn, hM1, sub_self,
      integral_const_mul, hM2, mul_zero, sub_self]
  have hsq_sub : Integrable (fun ω ↦ (I t ω - I s ω) ^ 2) P :=
    ((hI.memLp ht).sub (hI.memLp hs)).integrable_sq
  have hbr_sub : Integrable (fun ω ↦ cylindricalBracket Φ t ω - cylindricalBracket Φ s ω) P :=
    hAt.sub hAs
  rw [integral_sub hsq_sub.integrableOn hbr_sub.integrableOn] at hdiff0
  exact sub_eq_zero.mp hdiff0

/-- Orthogonality of martingale differences on a finite increasing grid in `[0, T]`. -/
private lemma integral_sq_sum_indicator_diff_eq {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    {m : ℕ} {s : ℕ → ℝ≥0} (hs_mono : Monotone s) (hs_le : ∀ j ≤ m, s j ≤ T)
    {E : ℕ → Set Ω} (hE : ∀ j < m, MeasurableSet[ℱ (s j)] (E j)) :
    ∫ ω, (∑ j ∈ Finset.range m, (E j).indicator (fun ω ↦ I (s (j + 1)) ω - I (s j) ω) ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range m,
        ∫ ω in E j, (cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω) ∂P := by
  let D : ℕ → Ω → ℝ := fun j ω ↦ (E j).indicator (fun ω ↦ I (s (j + 1)) ω - I (s j) ω) ω
  have hD_lp : ∀ j ∈ Finset.range m, MemLp (D j) 2 P := fun j hj ↦ by
    have hj' : j < m := Finset.mem_range.mp hj
    exact ((hI.memLp (hs_le (j + 1) hj')).sub (hI.memLp (hs_le j hj'.le))).indicator
      (ℱ.le (s j) _ (hE j hj')).nullMeasurableSet
  have hcross : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i < j →
      ∫ ω, D i ω * D j ω ∂P = 0 := by
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp hi
    have hj' : j < m := Finset.mem_range.mp hj
    have hDi_sm : StronglyMeasurable[ℱ (s j)] (D i) := by
      have hle : ℱ (s (i + 1)) ≤ ℱ (s j) := ℱ.mono (hs_mono hij)
      have hle0 : ℱ (s i) ≤ ℱ (s j) := ℱ.mono (hs_mono hij.le)
      exact (((hI.stronglyMeasurable (hs_le (i + 1) hi')).mono hle).sub
        ((hI.stronglyMeasurable (hs_le i hi'.le)).mono hle0)).indicator (hle0 _ (hE i hi'))
    have hdiff_lp : MemLp (fun ω ↦ I (s (j + 1)) ω - I (s j) ω) 2 P :=
      (hI.memLp (hs_le (j + 1) hj')).sub (hI.memLp (hs_le j hj'.le))
    have hmul_int : Integrable (fun ω ↦ D i ω * (I (s (j + 1)) ω - I (s j) ω)) P :=
      (hD_lp i hi).integrable_mul hdiff_lp
    have hprod_eq : (fun ω ↦ D i ω * D j ω) =
        (E j).indicator (fun ω ↦ D i ω * (I (s (j + 1)) ω - I (s j) ω)) := by
      ext ω; dsimp only [D]; by_cases hω : ω ∈ E j <;> simp [hω]
    rw [hprod_eq, integral_indicator (ℱ.le (s j) _ (hE j hj'))]
    have hce_diff : P[(fun ω ↦ I (s (j + 1)) ω - I (s j) ω) | ℱ (s j)] =ᵐ[P] 0 := by
      have h1_int : Integrable (I (s (j + 1))) P :=
        (hI.memLp (hs_le (j + 1) hj')).integrable (by norm_num)
      have h0_int : Integrable (I (s j)) P :=
        (hI.memLp (hs_le j hj'.le)).integrable (by norm_num)
      have hce0 : P[I (s j) | ℱ (s j)] = I (s j) :=
        condExp_of_stronglyMeasurable (ℱ.le (s j)) (hI.stronglyMeasurable (hs_le j hj'.le)) h0_int
      filter_upwards [condExp_sub h1_int h0_int (ℱ (s j)),
        hI.condExp_eq (hs_mono (Nat.le_succ j)) (hs_le (j + 1) hj')] with ω hsub h1
      change P[I (s (j + 1)) - I (s j) | ℱ (s j)] ω = 0
      rw [hsub, Pi.sub_apply, h1, hce0, sub_self]
    have hce_mul : P[(fun ω ↦ D i ω * (I (s (j + 1)) ω - I (s j) ω)) | ℱ (s j)] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hDi_sm hmul_int
        (hdiff_lp.integrable (by norm_num)), hce_diff] with ω h1 h2
      change P[D i * (fun ω ↦ I (s (j + 1)) ω - I (s j) ω) | ℱ (s j)] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    calc ∫ ω in E j, D i ω * (I (s (j + 1)) ω - I (s j) ω) ∂P
        = ∫ ω in E j, P[(fun ω ↦ D i ω * (I (s (j + 1)) ω - I (s j) ω)) | ℱ (s j)] ω ∂P :=
          (setIntegral_condExp (ℱ.le (s j)) hmul_int (hE j hj')).symm
      _ = ∫ ω in E j, (0 : ℝ) ∂P :=
          setIntegral_congr_ae (ℱ.le (s j) _ (hE j hj')) (hce_mul.mono fun _ h _ ↦ h)
      _ = 0 := by simp
  have hexp : ∀ ω, (∑ j ∈ Finset.range m, D j ω) ^ 2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, D i ω * D j ω := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
  change ∫ ω, (∑ j ∈ Finset.range m, D j ω) ^ 2 ∂P = _
  simp_rw [hexp]
  have hprod_int : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
      Integrable (fun ω ↦ D i ω * D j ω) P := fun i hi j hj ↦
    (hD_lp i hi).integrable_mul (hD_lp j hj)
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hprod_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hprod_int i hi j hj, Finset.sum_eq_single i]
  · have hsq_eq : (fun ω ↦ D i ω * D i ω) =
        (E i).indicator (fun ω ↦ (I (s (i + 1)) ω - I (s i) ω) ^ 2) := by
      ext ω; dsimp only [D]; by_cases hω : ω ∈ E i <;> simp [hω, sq]
    have hi' : i < m := Finset.mem_range.mp hi
    rw [hsq_eq, integral_indicator (ℱ.le (s i) _ (hE i hi'))]
    exact integral_sq_sub_eq_bracket_sub hI (hs_mono (Nat.le_succ i))
      (hs_le (i + 1) hi') (hE i hi')
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [show (fun ω ↦ D i ω * D j ω) = fun ω ↦ D j ω * D i ω by ext ω; ring]
      exact hcross j hj i hi hlt
    · exact hcross i hi j hj hgt
  · intro hni; exact absurd hi hni

/-- Continuity of `t ↦ cylindricalBracket Φ t ω` on `[0, T]` whenever the bracket density is
integrable on `(0, T]`. -/
private lemma continuousOn_cylindricalBracket_of_integrableOn {Φ : ℝ≥0 → Ω → ℕ → ℝ} {T : ℝ≥0}
    {ω : Ω} (hint : IntegrableOn (fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2) (Ioc (0 : ℝ≥0) T) nnvolume) :
    ContinuousOn (fun t : ℝ≥0 ↦ cylindricalBracket Φ t ω) (Icc 0 T) := by
  let g : ℝ≥0 → ℝ := fun r ↦ ∑' k : ℕ, (Φ r ω k) ^ 2
  have hsingle : ∀ t : ℝ≥0, nnvolume ({t} : Set ℝ≥0) = 0 := fun t ↦ by
    rw [TauCeti.nnvolume_apply, Set.image_singleton, Real.volume_singleton]
  refine ContinuousOn.congr (f := fun t : ℝ≥0 ↦ ∫ r in Ioc (0 : ℝ≥0) T,
      (Ioc (0 : ℝ≥0) t).indicator g r ∂nnvolume) ?_ fun t ht ↦ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    rw [ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ g r)
      (.of_forall fun s ↦ (hint.indicator measurableSet_Ioc).aestronglyMeasurable)
      (.of_forall fun s ↦ .of_forall fun r ↦ ?_) hint ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦
        sq_nonneg _) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) r
    · have hne : ∀ᵐ r ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)), r ≠ t.1 := by
        rw [ae_iff]; simp only [not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hsingle t.1).le) zero_le
      filter_upwards [hne] with r hr
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hmem : ∀ᶠ s : Icc (0 : ℝ≥0) T in 𝓝 t, r < s.1 :=
          (continuous_subtype_val (p := fun x : ℝ≥0 ↦ x ∈ Icc (0 : ℝ≥0) T)).continuousAt.eventually
            (isOpen_Ioi.mem_nhds hlt)
        refine tendsto_const_nhds.congr' (hmem.mono fun s hs ↦ ?_)
        by_cases hr0 : 0 < r
        · simp [Set.indicator_of_mem, hr0, hs.le, hlt.le]
        · simp [Set.indicator_of_notMem, hr0]
      · have hnot : ∀ᶠ s : Icc (0 : ℝ≥0) T in 𝓝 t, s.1 < r :=
          (continuous_subtype_val (p := fun x : ℝ≥0 ↦ x ∈ Icc (0 : ℝ≥0) T)).continuousAt.eventually
            (isOpen_Iio.mem_nhds hgt)
        refine tendsto_const_nhds.congr' (hnot.mono fun s hs ↦ ?_)
        simp [Set.indicator_of_notMem, hs.not_ge, hgt.not_ge]
  · dsimp only
    rw [cylindricalBracket_apply, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]

/-- Dyadic grid point on `[t₀, t₁]` at level `n` and index `j`. -/
private noncomputable def dyadicGrid (t₀ t₁ : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  t₀ + ((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * (t₁ - t₀)

private lemma dyadicGrid_le {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    dyadicGrid t₀ t₁ n j ≤ t₁ := by
  dsimp only [dyadicGrid]
  have hdiv : ((j : ℝ≥0) / (2 ^ n : ℝ≥0)) ≤ 1 :=
    div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ≥0)).mpr hj) zero_le
  calc t₀ + ((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * (t₁ - t₀)
      ≤ t₀ + 1 * (t₁ - t₀) := by gcongr
    _ = t₁ := by rw [one_mul, add_tsub_cancel_of_le ht01]

private lemma dyadicGrid_mono (t₀ t₁ : ℝ≥0) (n : ℕ) : Monotone (dyadicGrid t₀ t₁ n) := by
  intro i j hij
  dsimp only [dyadicGrid]
  gcongr

private lemma dyadicGrid_zero (t₀ t₁ : ℝ≥0) (n : ℕ) : dyadicGrid t₀ t₁ n 0 = t₀ := by
  simp [dyadicGrid]

private lemma dyadicGrid_end {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁) (n : ℕ) :
    dyadicGrid t₀ t₁ n (2 ^ n) = t₁ := by
  dsimp only [dyadicGrid]
  have h2 : (2 ^ n : ℝ≥0) ≠ 0 := pow_ne_zero n two_ne_zero
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self h2, one_mul, add_tsub_cancel_of_le ht01]

/-- Purely deterministic lower bound for the stopped martingale transform on a finite grid:
if `max |N_j| > 2 λ`, `B_m ≤ (γ λ)^2`, and every step jump `|N_{j+1} - N_j| ≤ λ / 2`, then
the stopped sum between the first exceedance of `λ` and `2 λ` has square `≥ (λ / 2)^2`. -/
private lemma dyadic_good_lambda_lower_bound {m : ℕ} {N B : ℕ → ℝ} {lam gam : ℝ}
    (hlam : 0 < lam) (hN0 : N 0 = 0)
    (hB_le : ∀ i ≤ m, B i ≤ (gam * lam) ^ 2)
    (h2lam : 2 * lam < ⨆ j : Fin (m + 1), |N j|)
    (hjN : (⨆ j : Fin m, |N (j + 1) - N j|) ≤ lam / 2) :
    (lam / 2) ^ 2 ≤
      (∑ j ∈ Finset.range m,
        if (∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧
            (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
        then N (j + 1) - N j else 0) ^ 2 := by
  have hex_b : ∃ i, i ≤ m ∧ 2 * lam < |N i| := by
    by_contra hnone; push Not at hnone
    exact h2lam.not_ge (ciSup_le fun j ↦ hnone j.1 (Nat.lt_succ_iff.mp j.2))
  classical
  let b : ℕ := Nat.find hex_b
  have hb_spec : b ≤ m ∧ 2 * lam < |N b| := Nat.find_spec hex_b
  have hb_min : ∀ i < b, |N i| ≤ 2 * lam := fun i hi ↦
    not_lt.mp fun hlt ↦ Nat.find_min hex_b hi ⟨hi.le.trans hb_spec.1, hlt⟩
  have hex_a : ∃ i, i ≤ m ∧ lam < |N i| := ⟨b, hb_spec.1, by linarith [hb_spec.2]⟩
  let a : ℕ := Nat.find hex_a
  have ha_spec : a ≤ m ∧ lam < |N a| := Nat.find_spec hex_a
  have ha_min : ∀ i < a, |N i| ≤ lam := fun i hi ↦
    not_lt.mp fun hlt ↦ Nat.find_min hex_a hi ⟨hi.le.trans ha_spec.1, hlt⟩
  have ha_pos : 0 < a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero h0
    have := ha_spec.2; rw [ha0, hN0, abs_zero] at this; linarith
  have hab : a ≤ b := Nat.find_le ⟨hb_spec.1, by linarith [hb_spec.2]⟩
  have hcond : ∀ j < m,
      ((∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧
        (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)) ↔ a ≤ j ∧ j < b := fun j hj ↦ by
    constructor
    · rintro ⟨⟨i, hij, hi⟩, h2, _⟩
      refine ⟨(Nat.find_le ⟨hij.trans hj.le, hi⟩).trans hij, ?_⟩
      by_contra hge; push Not at hge
      exact hb_spec.2.not_ge (h2 b hge)
    · rintro ⟨haj, hjb⟩
      exact ⟨⟨a, haj, ha_spec.2⟩, fun i hij ↦ hb_min i (hij.trans_lt hjb),
        fun i hij ↦ hB_le i (hij.trans hj.le)⟩
  have hsum_eq : (∑ j ∈ Finset.range m,
        if (∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧
            (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
        then N (j + 1) - N j else 0) = N b - N a := by
    have h1 : (∑ j ∈ Finset.range m,
          if (∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧
              (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
          then N (j + 1) - N j else 0) =
        ∑ j ∈ Finset.Ico a b, (N (j + 1) - N j) := by
      rw [← Finset.sum_subset (s₁ := Finset.Ico a b) (s₂ := Finset.range m)
        (fun j hj ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hb_spec.1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left ((hcond j ((Finset.mem_Ico.mp hj).2.trans_le hb_spec.1)).mpr
          (Finset.mem_Ico.mp hj))]
      · intro j hj hnot
        exact ite_eq_right fun hc ↦
          hnot (Finset.mem_Ico.mpr ((hcond j (Finset.mem_range.mp hj)).mp hc))
    rw [h1, Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub N, Finset.sum_range_sub N]
    ring
  have hNa_le : |N a| ≤ 3 / 2 * lam := by
    have ham : a - 1 < m := by omega
    have hstep_le : |N a - N (a - 1)| ≤ lam / 2 := by
      have ha1 : (a - 1) + 1 = a := Nat.sub_add_cancel ha_pos
      rw [← ha1]
      exact (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨a - 1, ham⟩ le_rfl).trans hjN
    have hprev : |N (a - 1)| ≤ lam := ha_min (a - 1) (Nat.sub_lt ha_pos one_pos)
    have htri : |N a| ≤ |N (a - 1)| + |N a - N (a - 1)| := by
      simpa using abs_add_le (N (a - 1)) (N a - N (a - 1))
    linarith
  have hdiff_gt : lam / 2 ≤ |N b - N a| := by
    have htri : |N b| ≤ |N b - N a| + |N a| := by simpa using abs_add_le (N b - N a) (N a)
    linarith [hb_spec.2]
  rw [hsum_eq]
  simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hdiff_gt 2

/-- Purely deterministic upper bound for the stopped bracket sum on a finite grid. -/
private lemma dyadic_good_lambda_bracket_upper {m : ℕ} (hm : 0 < m)
    {N B : ℕ → ℝ} {lam gam : ℝ}
    (hB0 : B 0 = 0) (hB_mono : ∀ i j, i ≤ j → j ≤ m → B i ≤ B j) :
    (∑ j ∈ Finset.range m,
        if (∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧
            (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
        then B (j + 1) - B j else 0) ≤
      (if lam < ⨆ j : Fin (m + 1), |N j| then (gam * lam) ^ 2 else 0) +
        ⨆ j : Fin m, (B (j + 1) - B j) := by
  classical
  let Pj : ℕ → Prop := fun j ↦
    (∃ i ≤ j, lam < |N i|) ∧ (∀ i ≤ j, |N i| ≤ 2 * lam) ∧ (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
  have hjump_nn : 0 ≤ ⨆ j : Fin m, (B (j + 1) - B j) :=
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hm⟩
      (sub_nonneg.mpr (hB_mono 0 1 (Nat.zero_le 1) hm))
  by_cases hex : ∃ j < m, Pj j
  · have hgt : lam < ⨆ j : Fin (m + 1), |N j| := by
      rcases hex with ⟨j, hj, ⟨⟨i, hij, hi⟩, _, _⟩⟩
      exact hi.trans_le (le_ciSup_of_le (Set.finite_range _).bddAbove
        ⟨i, Nat.lt_succ_of_le (hij.trans hj.le)⟩ le_rfl)
    rw [ite_eq_left hgt]
    have hne : (Finset.filter Pj (Finset.range m)).Nonempty := by
      rcases hex with ⟨j, hj, hPj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hPj⟩⟩
    let c : ℕ := (Finset.filter Pj (Finset.range m)).max' hne
    have hc_mem : c ∈ Finset.filter Pj (Finset.range m) := Finset.max'_mem _ hne
    have hc_lt : c < m := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
    have hc_P : Pj c := (Finset.mem_filter.mp hc_mem).2
    have hle_c : ∀ j ∈ Finset.range m, Pj j → j ≤ c := fun j hj hPj ↦
      Finset.le_max' _ j (Finset.mem_filter.mpr ⟨hj, hPj⟩)
    have hsum_le : (∑ j ∈ Finset.range m, if Pj j then B (j + 1) - B j else 0) ≤
        ∑ j ∈ Finset.range (c + 1), (B (j + 1) - B j) := by
      calc (∑ j ∈ Finset.range m, if Pj j then B (j + 1) - B j else 0)
          ≤ ∑ j ∈ Finset.range m, if j ∈ Finset.range (c + 1) then B (j + 1) - B j else 0 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hnn : 0 ≤ B (j + 1) - B j :=
              sub_nonneg.mpr (hB_mono j (j + 1) (Nat.le_succ j) (Finset.mem_range.mp hj))
            by_cases hPj : Pj j
            · rw [ite_eq_left hPj,
                ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_c j hj hPj)))]
            · rw [ite_eq_right hPj]; split_ifs <;> linarith
        _ = ∑ j ∈ Finset.range (c + 1), (B (j + 1) - B j) := by
            rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hc_lt))]
            · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj
            · intro j _ hnot; exact ite_eq_right hnot
    have htele : ∑ j ∈ Finset.range (c + 1), (B (j + 1) - B j) =
        B c + (B (c + 1) - B c) := by
      rw [Finset.sum_range_sub B, hB0]; ring
    have hBc : B c ≤ (gam * lam) ^ 2 := hc_P.2.2 c le_rfl
    have hstep : B (c + 1) - B c ≤ ⨆ j : Fin m, (B (j + 1) - B j) :=
      le_ciSup_of_le (Set.finite_range _).bddAbove ⟨c, hc_lt⟩ le_rfl
    linarith
  · push Not at hex
    have h0 : (∑ j ∈ Finset.range m, if Pj j then B (j + 1) - B j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hex j (Finset.mem_range.mp hj))
    rw [h0]
    have hif_nn : 0 ≤ if lam < ⨆ j : Fin (m + 1), |N j| then (gam * lam) ^ 2 else 0 := by
      split_ifs <;> positivity
    linarith

/-- Single dyadic-level good-$\lambda$ bound for a cylindrical Wiener integral on `[t₀, t₁]`. -/
private lemma good_lambda_dyadic_step {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    {lam gam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ENNReal.ofReal ((lam / 2) ^ 2) *
        P {ω | 2 * lam < (⨆ j : Fin (2 ^ n + 1), |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|) ∧
          Real.sqrt (max 0 (cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω)) ≤ gam * lam ∧
          (⨆ j : Fin (2 ^ n), |I (dyadicGrid t₀ t₁ n (j + 1)) ω -
            I (dyadicGrid t₀ t₁ n j) ω|) ≤ lam / 2} ≤
      ENNReal.ofReal ((gam * lam) ^ 2) *
          P {ω | lam < ⨆ j : Fin (2 ^ n + 1), |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|} +
        ENNReal.ofReal (∫ ω, (⨆ j : Fin (2 ^ n),
          (cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
            cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω)) ∂P) := by
  set m : ℕ := 2 ^ n
  have hm_pos : 0 < m := pow_pos two_pos n
  set s : ℕ → ℝ≥0 := dyadicGrid t₀ t₁ n
  have hs_T : ∀ j ≤ m, s j ≤ T := fun j hj ↦ (dyadicGrid_le ht01 n hj).trans ht1
  have hs_0 : s 0 = t₀ := dyadicGrid_zero t₀ t₁ n
  have hs_m : s m = t₁ := dyadicGrid_end ht01 n
  have hI_meas : ∀ t ≤ T, Measurable (I t) := fun t ht ↦
    ((hI.stronglyMeasurable ht).mono (ℱ.le t)).measurable
  set Xn : Ω → ℝ := fun ω ↦ ⨆ j : Fin (m + 1), |I (s j) ω - I t₀ ω|
  set Y : Ω → ℝ := fun ω ↦ Real.sqrt (max 0 (cylindricalBracket Φ t₁ ω -
    cylindricalBracket Φ t₀ ω))
  set jumpN : Ω → ℝ := fun ω ↦ ⨆ j : Fin m, |I (s (j + 1)) ω - I (s j) ω|
  set jumpB : Ω → ℝ := fun ω ↦ ⨆ j : Fin m,
    (cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω)
  have hXn_meas : Measurable Xn := Measurable.iSup fun j ↦
    continuous_abs.measurable.comp
      ((hI_meas _ (hs_T j (Nat.lt_succ_iff.mp j.2))).sub (hI_meas _ (ht01.trans ht1)))
  have hY_meas : AEMeasurable Y P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_const.max ((hI.integrable_bracket ht1).aemeasurable.sub
        (hI.integrable_bracket (ht01.trans ht1)).aemeasurable))
  -- Construct `ℱ (s j)`-measurable versions `Btilde j` agreeing a.e. with `A (s j) - A t₀`.
  let Atilde : ℕ → Ω → ℝ := fun j ω ↦
    (I (s j) ω) ^ 2 - P[(fun ω' ↦ (I T ω') ^ 2 - cylindricalBracket Φ T ω') | ℱ (s j)] ω
  let Btilde : ℕ → Ω → ℝ := fun j ω ↦ Atilde j ω - Atilde 0 ω
  have hAtilde_sm : ∀ j ≤ m, StronglyMeasurable[ℱ (s j)] (Atilde j) := fun j hj ↦
    ((hI.stronglyMeasurable (hs_T j hj)).pow 2).sub stronglyMeasurable_condExp
  have hBtilde_sm : ∀ j ≤ m, StronglyMeasurable[ℱ (s j)] (Btilde j) := fun j hj ↦
    (hAtilde_sm j hj).sub
      ((hAtilde_sm 0 (Nat.zero_le m)).mono (ℱ.mono (dyadicGrid_mono t₀ t₁ n (Nat.zero_le j))))
  have hBtilde_ae : ∀ᵐ ω ∂P, ∀ j ≤ m,
      Btilde j ω = cylindricalBracket Φ (s j) ω - cylindricalBracket Φ t₀ ω := by
    have hall : ∀ j ∈ Finset.range (m + 1),
        Btilde j =ᵐ[P] fun ω ↦ cylindricalBracket Φ (s j) ω - cylindricalBracket Φ t₀ ω :=
      fun j hj ↦ by
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        filter_upwards [hI.condExp_sq_sub_bracket_eq (hs_T j hj') le_rfl,
          hI.condExp_sq_sub_bracket_eq (hs_T 0 (Nat.zero_le m)) le_rfl] with ω h1 h0
        dsimp only [Btilde, Atilde]; rw [hs_0] at h0 ⊢; linarith
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hall] with ω hω j hj
    exact hω j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let N : ℕ → Ω → ℝ := fun j ω ↦ I (s j) ω - I t₀ ω
  have hN_sm : ∀ j ≤ m, StronglyMeasurable[ℱ (s j)] (N j) := fun j hj ↦
    (hI.stronglyMeasurable (hs_T j hj)).sub
      ((hI.stronglyMeasurable (ht01.trans ht1)).mono
        (ℱ.mono (by rw [← hs_0]; exact dyadicGrid_mono t₀ t₁ n (Nat.zero_le j))))
  let E : ℕ → Set Ω := fun j ↦
    {ω | (∃ i ≤ j, lam < |N i ω|) ∧ (∀ i ≤ j, |N i ω| ≤ 2 * lam) ∧
      (∀ i ≤ j, Btilde i ω ≤ (gam * lam) ^ 2)}
  have hE_meas : ∀ j < m, MeasurableSet[ℱ (s j)] (E j) := fun j hj ↦ by
    have h1 : MeasurableSet[ℱ (s j)] {ω | ∃ i ≤ j, lam < |N i ω|} := by
      rw [show {ω | ∃ i ≤ j, lam < |N i ω|} = ⋃ i ∈ Finset.range (j + 1), {ω | lam < |N i ω|} by
        ext ω; simp]
      refine Finset.measurableSet_biUnion _ fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((hN_sm i (hij.trans hj.le)).mono (ℱ.mono (dyadicGrid_mono t₀ t₁ n hij))).measurable)
    have h2 : MeasurableSet[ℱ (s j)] {ω | ∀ i ≤ j, |N i ω| ≤ 2 * lam} := by
      rw [show {ω | ∀ i ≤ j, |N i ω| ≤ 2 * lam} =
          ⋂ i ∈ Finset.range (j + 1), {ω | |N i ω| ≤ 2 * lam} by ext ω; simp]
      refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact measurableSet_le (continuous_abs.measurable.comp
        ((hN_sm i (hij.trans hj.le)).mono (ℱ.mono (dyadicGrid_mono t₀ t₁ n hij))).measurable)
        measurable_const
    have h3 : MeasurableSet[ℱ (s j)] {ω | ∀ i ≤ j, Btilde i ω ≤ (gam * lam) ^ 2} := by
      rw [show {ω | ∀ i ≤ j, Btilde i ω ≤ (gam * lam) ^ 2} =
          ⋂ i ∈ Finset.range (j + 1), {ω | Btilde i ω ≤ (gam * lam) ^ 2} by ext ω; simp]
      refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact measurableSet_le
        ((hBtilde_sm i (hij.trans hj.le)).mono (ℱ.mono (dyadicGrid_mono t₀ t₁ n hij))).measurable
        measurable_const
    exact h1.inter (h2.inter h3)
  let Xm : Ω → ℝ := fun ω ↦
    ∑ j ∈ Finset.range m, (E j).indicator (fun ω ↦ I (s (j + 1)) ω - I (s j) ω) ω
  have hB_mono_ae : ∀ᵐ ω ∂P, ∀ i j, i ≤ j → j ≤ m →
      cylindricalBracket Φ (s i) ω ≤ cylindricalBracket Φ (s j) ω := by
    filter_upwards [hI.ae_integrableOn_tsum_sq] with ω hint i j hij hj
    rw [cylindricalBracket_apply, cylindricalBracket_apply]
    exact setIntegral_mono_set (hint.mono_set (Ioc_subset_Ioc_right (hs_T j hj)))
      (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (.of_forall (Ioc_subset_Ioc_right (dyadicGrid_mono t₀ t₁ n hij)))
  have hXm_int : Integrable (fun ω ↦ (Xm ω) ^ 2) P := by
    have hterm : ∀ j ∈ Finset.range m,
        MemLp ((E j).indicator (fun ω ↦ I (s (j + 1)) ω - I (s j) ω)) 2 P := fun j hj ↦
      ((hI.memLp (hs_T (j + 1) (Finset.mem_range.mp hj))).sub
        (hI.memLp (hs_T j (Finset.mem_range.mp hj).le))).indicator
        (ℱ.le (s j) _ (hE_meas j (Finset.mem_range.mp hj))).nullMeasurableSet
    have hsum_lp : MemLp (∑ j ∈ Finset.range m,
        (E j).indicator (fun ω ↦ I (s (j + 1)) ω - I (s j) ω)) 2 P :=
      Finset.sum_induction _ (fun f ↦ MemLp f 2 P) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero hterm
    exact (hsum_lp.ae_eq (.of_forall fun ω ↦ Finset.sum_apply ω _ _)).integrable_sq
  set G : Set Ω := {ω | 2 * lam < Xn ω ∧ Y ω ≤ gam * lam ∧ jumpN ω ≤ lam / 2}
  have hXm_lower : ∀ᵐ ω ∂P, ω ∈ G → (lam / 2) ^ 2 ≤ (Xm ω) ^ 2 := by
    filter_upwards [hBtilde_ae, hB_mono_ae] with ω hBt hBm ⟨h2lam, hY, hjN⟩
    have hB_le : ∀ i ≤ m, Btilde i ω ≤ (gam * lam) ^ 2 := fun i hi ↦ by
      rw [hBt i hi]
      have hle1 : cylindricalBracket Φ (s i) ω - cylindricalBracket Φ t₀ ω ≤
          cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω := by
        have h1 := hBm i m hi le_rfl; rw [hs_m] at h1; linarith
      have hsq : max 0 (cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω) ≤
          (gam * lam) ^ 2 := by
        have hsq' := Real.sq_sqrt (le_max_left (0 : ℝ) (cylindricalBracket Φ t₁ ω -
          cylindricalBracket Φ t₀ ω))
        have hYsq : (Y ω) ^ 2 ≤ (gam * lam) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2
        linarith
      exact hle1.trans ((le_max_right _ _).trans hsq)
    have hdet := dyadic_good_lambda_lower_bound (m := m) (N := fun j ↦ N j ω)
      (B := fun j ↦ Btilde j ω) hlam (by simp [N, hs_0]) hB_le h2lam
      (by simpa [jumpN, N] using hjN)
    refine hdet.trans_eq (congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ ?_))
    by_cases hEj : ω ∈ E j
    · rw [Set.indicator_of_mem hEj, ite_eq_left (show (∃ i ≤ j, lam < |N i ω|) ∧
        (∀ i ≤ j, |N i ω| ≤ 2 * lam) ∧ (∀ i ≤ j, Btilde i ω ≤ (gam * lam) ^ 2) from hEj)]
      dsimp only [N]; ring
    · rw [Set.indicator_of_notMem hEj, ite_eq_right (show ¬ ((∃ i ≤ j, lam < |N i ω|) ∧
        (∀ i ≤ j, |N i ω| ≤ 2 * lam) ∧ (∀ i ≤ j, Btilde i ω ≤ (gam * lam) ^ 2)) from hEj)]
  have hbr_upper : ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.range m, (E j).indicator
          (fun ω ↦ cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω) ω ≤
        {ω' | lam < Xn ω'}.indicator (fun _ ↦ (gam * lam) ^ 2) ω + jumpB ω := by
    filter_upwards [hBtilde_ae, hB_mono_ae] with ω hBt hBm
    let B : ℕ → ℝ := fun j ↦ cylindricalBracket Φ (s j) ω - cylindricalBracket Φ t₀ ω
    have hdet := dyadic_good_lambda_bracket_upper hm_pos (N := fun j ↦ N j ω) (B := B)
      (lam := lam) (gam := gam) (by simp [B, hs_0]) (fun i j hij hj ↦ by
        dsimp only [B]; linarith [hBm i j hij hj])
    have hL : ∑ j ∈ Finset.range m, (E j).indicator
          (fun ω ↦ cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω) ω =
        ∑ j ∈ Finset.range m,
          if (∃ i ≤ j, lam < |N i ω|) ∧ (∀ i ≤ j, |N i ω| ≤ 2 * lam) ∧
              (∀ i ≤ j, B i ≤ (gam * lam) ^ 2)
          then B (j + 1) - B j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have hiff : ω ∈ E j ↔ (∃ i ≤ j, lam < |N i ω|) ∧ (∀ i ≤ j, |N i ω| ≤ 2 * lam) ∧
          (∀ i ≤ j, B i ≤ (gam * lam) ^ 2) := by
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun i hij ↦ ?_⟩
        · dsimp only [B]; rw [← hBt i (hij.trans hj'.le)]; exact h3 i hij
        · rw [hBt i (hij.trans hj'.le)]; exact h3 i hij
      by_cases hEj : ω ∈ E j
      · rw [Set.indicator_of_mem hEj, ite_eq_left (hiff.mp hEj)]; dsimp only [B]; ring
      · rw [Set.indicator_of_notMem hEj, ite_eq_right (mt hiff.mpr hEj)]
    have hR : (if lam < ⨆ j : Fin (m + 1), |N j ω| then (gam * lam) ^ 2 else 0) +
          (⨆ j : Fin m, (B (j + 1) - B j)) =
        {ω' | lam < Xn ω'}.indicator (fun _ ↦ (gam * lam) ^ 2) ω + jumpB ω := by
      refine congrArg₂ (· + ·) ?_ (iSup_congr fun j ↦ by dsimp only [B]; ring)
      by_cases hlt : lam < Xn ω
      · rw [Set.indicator_of_mem hlt, ite_eq_left hlt]
      · rw [Set.indicator_of_notMem hlt, ite_eq_right hlt]
    rw [hL, ← hR]; exact hdet
  have hjumpB_int : Integrable jumpB P := by
    have hbm : ∀ j : Fin m, Integrable
        (fun ω ↦ cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω) P :=
      fun j ↦ (hI.integrable_bracket (hs_T (j + 1) j.2)).sub
        (hI.integrable_bracket (hs_T j j.2.le))
    have hae : AEStronglyMeasurable jumpB P :=
      (AEMeasurable.iSup fun j : Fin m ↦ (hbm j).aemeasurable).aestronglyMeasurable
    refine Integrable.mono' ((hI.integrable_bracket ht1).sub
        (hI.integrable_bracket (ht01.trans ht1))) hae ?_
    filter_upwards [hB_mono_ae] with ω hBm
    have hnn : 0 ≤ jumpB ω :=
      le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hm_pos⟩
        (sub_nonneg.mpr (hBm 0 1 (Nat.zero_le 1) hm_pos))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    change jumpB ω ≤ cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω
    refine ciSup_le fun j ↦ ?_
    have h1 := hBm (j + 1) m j.2 le_rfl
    have h0 := hBm 0 j (Nat.zero_le _) j.2.le
    rw [hs_m] at h1; rw [hs_0] at h0; linarith
  let gB : ℕ → Ω → ℝ := fun j ω ↦
    (E j).indicator (fun ω ↦ cylindricalBracket Φ (s (j + 1)) ω - cylindricalBracket Φ (s j) ω) ω
  have hgB_int : ∀ j ∈ Finset.range m, Integrable (gB j) P := fun j hj ↦
    ((hI.integrable_bracket (hs_T (j + 1) (Finset.mem_range.mp hj))).sub
      (hI.integrable_bracket (hs_T j (Finset.mem_range.mp hj).le))).indicator
        (ℱ.le (s j) _ (hE_meas j (Finset.mem_range.mp hj)))
  have hXm_eq_br : ∫ ω, (Xm ω) ^ 2 ∂P = ∫ ω, (∑ j ∈ Finset.range m, gB j ω) ∂P := by
    rw [integral_sq_sum_indicator_diff_eq hI (dyadicGrid_mono t₀ t₁ n) hs_T hE_meas,
      integral_finsetSum _ hgB_int]
    refine Finset.sum_congr rfl fun j hj ↦
      (integral_indicator (ℱ.le (s j) _ (hE_meas j (Finset.mem_range.mp hj)))).symm
  have hG_meas : NullMeasurableSet G P := by
    have h1 : MeasurableSet {ω | 2 * lam < Xn ω} := measurableSet_lt measurable_const hXn_meas
    have h2 : NullMeasurableSet {ω | Y ω ≤ gam * lam} P := hY_meas.nullMeasurable measurableSet_Iic
    have h3 : MeasurableSet {ω | jumpN ω ≤ lam / 2} :=
      measurableSet_le (Measurable.iSup fun j : Fin m ↦
        continuous_abs.measurable.comp
          ((hI_meas _ (hs_T (j + 1) j.2)).sub (hI_meas _ (hs_T j j.2.le)))) measurable_const
    exact h1.nullMeasurableSet.inter (h2.inter h3.nullMeasurableSet)
  have hcheb : (lam / 2) ^ 2 * P.real G ≤ ∫ ω, (Xm ω) ^ 2 ∂P := by
    calc (lam / 2) ^ 2 * P.real G
        = ∫ ω, G.indicator (fun _ ↦ (lam / 2) ^ 2) ω ∂P := by
          rw [integral_indicator₀ hG_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (Xm ω) ^ 2 ∂P := by
          refine integral_mono_ae ((integrable_const _).indicator₀ hG_meas) hXm_int ?_
          filter_upwards [hXm_lower] with ω hω
          by_cases hGω : ω ∈ G
          · rw [Set.indicator_of_mem hGω]; exact hω hGω
          · rw [Set.indicator_of_notMem hGω]; exact sq_nonneg _
  have hbr_int_le : ∫ ω, (Xm ω) ^ 2 ∂P ≤
      (gam * lam) ^ 2 * P.real {ω | lam < Xn ω} + ∫ ω, jumpB ω ∂P := by
    rw [hXm_eq_br]
    have hset_m : MeasurableSet {ω | lam < Xn ω} := measurableSet_lt measurable_const hXn_meas
    calc ∫ ω, (∑ j ∈ Finset.range m, gB j ω) ∂P
        ≤ ∫ ω, ({ω' | lam < Xn ω'}.indicator (fun _ ↦ (gam * lam) ^ 2) ω + jumpB ω) ∂P :=
          integral_mono_ae (integrable_finsetSum _ hgB_int)
            (((integrable_const _).indicator hset_m).add hjumpB_int) hbr_upper
      _ = (gam * lam) ^ 2 * P.real {ω | lam < Xn ω} + ∫ ω, jumpB ω ∂P := by
          rw [integral_add ((integrable_const _).indicator hset_m) hjumpB_int,
            integral_indicator_const _ hset_m, smul_eq_mul, mul_comm]
  have hjb_nn : 0 ≤ ∫ ω, jumpB ω ∂P :=
    integral_nonneg_of_ae (hB_mono_ae.mono fun ω hBm ↦
      le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hm_pos⟩
        (sub_nonneg.mpr (hBm 0 1 (Nat.zero_le 1) hm_pos)))
  have hof := ENNReal.ofReal_le_ofReal (hcheb.trans hbr_int_le)
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add (by positivity) hjb_nn,
    ENNReal.ofReal_mul (sq_nonneg _), ofReal_measureReal, ofReal_measureReal] at hof
  exact hof

/-- Good-$\lambda$ inequality on `[t₀, t₁] ⊆ [0, T]` for the running maximum of a cylindrical
Wiener integral increment `N t ω = I t ω - I t₀ ω` and square-root bracket increment
`Y ω = √(max 0 (A t₁ ω - A t₀ ω))`. -/
private lemma good_lambda_cylindricalWienerIntegral {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T) :
    let X : Ω → ℝ := fun ω ↦ ⨆ n : ℕ, ⨆ j : Fin (2 ^ n + 1),
      |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|
    let Y : Ω → ℝ := fun ω ↦ Real.sqrt (max 0 (cylindricalBracket Φ t₁ ω -
      cylindricalBracket Φ t₀ ω))
    (∀ ω, 0 ≤ X ω) ∧ (∀ ω, 0 ≤ Y ω) ∧ AEMeasurable X P ∧ AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, |I t₁ ω - I t₀ ω| ≤ X ω) ∧
      ∀ ⦃lam gam : ℝ⦄, 0 < lam → 0 < gam →
        P {ω | 2 * lam < X ω ∧ Y ω ≤ gam * lam} ≤
          ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} := by
  let Xn : ℕ → Ω → ℝ := fun n ω ↦ ⨆ j : Fin (2 ^ n + 1), |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|
  let X : Ω → ℝ := fun ω ↦ ⨆ n : ℕ, Xn n ω
  let Y : Ω → ℝ := fun ω ↦ Real.sqrt (max 0 (cylindricalBracket Φ t₁ ω -
    cylindricalBracket Φ t₀ ω))
  have hXn_nonneg : ∀ n ω, 0 ≤ Xn n ω := fun n ω ↦ by
    dsimp only [Xn]
    exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, Nat.succ_pos _⟩ (abs_nonneg _)
  have hXn_mono : ∀ ω, Monotone (fun n ↦ Xn n ω) := by
    intro ω n m hnm
    have hstep : ∀ k, Xn k ω ≤ Xn (k + 1) ω := fun k ↦ by
      dsimp only [Xn]
      refine ciSup_le fun j ↦ ?_
      have hj2 : 2 * j.1 < 2 ^ (k + 1) + 1 := by
        have := j.2; rw [pow_succ]; omega
      refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨2 * j.1, hj2⟩ ?_
      have hs_eq : dyadicGrid t₀ t₁ (k + 1) (2 * j.1) = dyadicGrid t₀ t₁ k j.1 := by
        dsimp only [dyadicGrid]; congr 2
        push_cast; rw [pow_succ']; field_simp
      rw [hs_eq]
    exact monotone_nat_of_le_succ hstep hnm
  have hI_meas : ∀ t ≤ T, Measurable (I t) := fun t ht ↦
    ((hI.stronglyMeasurable ht).mono (ℱ.le t)).measurable
  have hXn_meas : ∀ n, Measurable (Xn n) := fun n ↦ Measurable.iSup fun j ↦
    continuous_abs.measurable.comp
      ((hI_meas _ ((dyadicGrid_le ht01 n (Nat.lt_succ_iff.mp j.2)).trans ht1)).sub
        (hI_meas _ (ht01.trans ht1)))
  have hX_meas : Measurable X := Measurable.iSup hXn_meas
  have hY_meas : AEMeasurable Y P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_const.max ((hI.integrable_bracket ht1).aemeasurable.sub
        (hI.integrable_bracket (ht01.trans ht1)).aemeasurable))
  have hX_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ Xn n ω) := by
    filter_upwards [hI.ae_continuousOn] with ω hcont
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨M + |I t₀ ω|, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ciSup_le fun j ↦ ?_
    have hj_mem : dyadicGrid t₀ t₁ n j ∈ Icc 0 T :=
      ⟨zero_le, (dyadicGrid_le ht01 n (Nat.lt_succ_iff.mp j.2)).trans ht1⟩
    calc |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|
        ≤ |I (dyadicGrid t₀ t₁ n j) ω| + |I t₀ ω| := abs_sub _ _
      _ ≤ M + |I t₀ ω| := by gcongr; simpa [Real.norm_eq_abs] using hM _ hj_mem
  have hX_nonneg : ∀ ω, 0 ≤ X ω := fun ω ↦ by
    by_cases hb : BddAbove (Set.range fun n ↦ Xn n ω)
    · exact le_ciSup_of_le hb 0 (hXn_nonneg 0 ω)
    · simp [X, Real.iSup_of_not_bddAbove hb]
  have hX_ge_end : ∀ᵐ ω ∂P, |I t₁ ω - I t₀ ω| ≤ X ω := by
    filter_upwards [hX_bdd] with ω hb
    calc |I t₁ ω - I t₀ ω|
        = |I (dyadicGrid t₀ t₁ 0 (2 ^ 0)) ω - I t₀ ω| := by rw [dyadicGrid_end ht01 0]
      _ ≤ Xn 0 ω := le_ciSup_of_le (Set.finite_range _).bddAbove ⟨2 ^ 0, by omega⟩ le_rfl
      _ ≤ X ω := le_ciSup hb 0
  refine ⟨hX_nonneg, fun _ ↦ Real.sqrt_nonneg _, hX_meas.aemeasurable, hY_meas, hX_ge_end, ?_⟩
  intro lam gam hlam hgam
  let jumpN : ℕ → Ω → ℝ := fun n ω ↦ ⨆ j : Fin (2 ^ n),
    |I (dyadicGrid t₀ t₁ n (j + 1)) ω - I (dyadicGrid t₀ t₁ n j) ω|
  let jumpB : ℕ → Ω → ℝ := fun n ω ↦ ⨆ j : Fin (2 ^ n),
    (cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
      cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω)
  have hmesh : Tendsto (fun n : ℕ ↦ ((t₁ - t₀ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((t₁ - t₀ : ℝ≥0) : ℝ)
  have hs_dist : ∀ n (j : Fin (2 ^ n)),
      dist (dyadicGrid t₀ t₁ n (j + 1)) (dyadicGrid t₀ t₁ n j) =
        ((t₁ - t₀ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n := fun n j ↦ by
    rw [NNReal.dist_eq]
    dsimp only [dyadicGrid]
    push_cast
    have hdiff : ((t₀ : ℝ) + ((j.1 : ℝ) + 1) / (2 : ℝ) ^ n * ((t₁ - t₀ : ℝ≥0) : ℝ)) -
        ((t₀ : ℝ) + (j.1 : ℝ) / (2 : ℝ) ^ n * ((t₁ - t₀ : ℝ≥0) : ℝ)) =
        ((t₁ - t₀ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
  have hjumpN_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ jumpN n ω) atTop (𝓝 0) := by
    filter_upwards [hI.ae_continuousOn] with ω hcont
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmesh) δ hδ
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hdist_lt : ((t₁ - t₀ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n < δ := by
      have h := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hnn : 0 ≤ jumpN n ω := le_ciSup_of_le (Set.finite_range _).bddAbove
      ⟨0, pow_pos two_pos n⟩ (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hlt : ∀ j : Fin (2 ^ n),
        |I (dyadicGrid t₀ t₁ n (j + 1)) ω - I (dyadicGrid t₀ t₁ n j) ω| < ε := fun j ↦ by
      have h1 : dyadicGrid t₀ t₁ n (j + 1) ∈ Icc 0 T :=
        ⟨zero_le, (dyadicGrid_le ht01 n j.2).trans ht1⟩
      have h0 : dyadicGrid t₀ t₁ n j ∈ Icc 0 T :=
        ⟨zero_le, (dyadicGrid_le ht01 n j.2.le).trans ht1⟩
      simpa [Real.dist_eq] using hδ_uc _ h1 _ h0 (by rw [hs_dist n j]; exact hdist_lt)
    have hfin : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
      ⟨⟨0, pow_pos two_pos n⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (2 ^ n) ↦
        |I (dyadicGrid t₀ t₁ n (j + 1)) ω - I (dyadicGrid t₀ t₁ n j) ω|) hfin
    exact (ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j)).trans_lt (hlt j₀)
  have hjumpB_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ jumpB n ω) atTop (𝓝 0) := by
    filter_upwards [hI.ae_integrableOn_tsum_sq] with ω hint
    have hcont := continuousOn_cylindricalBracket_of_integrableOn hint
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmesh) δ hδ
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hdist_lt : ((t₁ - t₀ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n < δ := by
      have h := hN₀ n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hbm : ∀ j : Fin (2 ^ n),
        0 ≤ cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
          cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω :=
      fun j ↦ sub_nonneg.mpr (setIntegral_mono_set
        (hint.mono_set (Ioc_subset_Ioc_right ((dyadicGrid_le ht01 n j.2).trans ht1)))
        (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
        (.of_forall (Ioc_subset_Ioc_right (dyadicGrid_mono t₀ t₁ n (Nat.le_succ j.1)))))
    have hnn : 0 ≤ jumpB n ω := le_ciSup_of_le (Set.finite_range _).bddAbove
      ⟨0, pow_pos two_pos n⟩ (hbm ⟨0, pow_pos two_pos n⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hlt : ∀ j : Fin (2 ^ n),
        cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
          cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω < ε := fun j ↦ by
      have h1 : dyadicGrid t₀ t₁ n (j + 1) ∈ Icc 0 T :=
        ⟨zero_le, (dyadicGrid_le ht01 n j.2).trans ht1⟩
      have h0 : dyadicGrid t₀ t₁ n j ∈ Icc 0 T :=
        ⟨zero_le, (dyadicGrid_le ht01 n j.2.le).trans ht1⟩
      have h := hδ_uc _ h1 _ h0 (by rw [hs_dist n j]; exact hdist_lt)
      rwa [Real.dist_eq, abs_of_nonneg (hbm j)] at h
    have hfin : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
      ⟨⟨0, pow_pos two_pos n⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (2 ^ n) ↦
        cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
          cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω) hfin
    exact (ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j)).trans_lt (hlt j₀)
  have hjumpB_int_zero : Tendsto (fun n ↦ ∫ ω, jumpB n ω ∂P) atTop (𝓝 0) := by
    have h0 : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω) ?_
      ((hI.integrable_bracket ht1).sub (hI.integrable_bracket (ht01.trans ht1))) ?_ hjumpB_tendsto
    · intro n
      have hbm : ∀ j : Fin (2 ^ n), Integrable
          (fun ω ↦ cylindricalBracket Φ (dyadicGrid t₀ t₁ n (j + 1)) ω -
            cylindricalBracket Φ (dyadicGrid t₀ t₁ n j) ω) P :=
        fun j ↦ (hI.integrable_bracket ((dyadicGrid_le ht01 n j.2).trans ht1)).sub
          (hI.integrable_bracket ((dyadicGrid_le ht01 n j.2.le).trans ht1))
      exact (AEMeasurable.iSup fun j : Fin (2 ^ n) ↦ (hbm j).aemeasurable).aestronglyMeasurable
    · intro n
      filter_upwards [hI.ae_integrableOn_tsum_sq] with ω hint
      have hmono : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
          cylindricalBracket Φ a ω ≤ cylindricalBracket Φ b ω := fun a b hab hb ↦
        setIntegral_mono_set (hint.mono_set (Ioc_subset_Ioc_right hb))
          (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
          (.of_forall (Ioc_subset_Ioc_right hab))
      have hnn : 0 ≤ jumpB n ω := le_ciSup_of_le (Set.finite_range _).bddAbove
        ⟨0, pow_pos two_pos n⟩ (sub_nonneg.mpr (hmono _ _ (dyadicGrid_mono t₀ t₁ n (Nat.zero_le 1))
          ((dyadicGrid_le ht01 n Nat.one_le_two_pow).trans ht1)))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine ciSup_le fun j ↦ ?_
      have h1 := hmono (dyadicGrid t₀ t₁ n (j + 1)) t₁ (dyadicGrid_le ht01 n j.2) ht1
      have h0j : t₀ ≤ dyadicGrid t₀ t₁ n j :=
        (dyadicGrid_zero t₀ t₁ n).symm.trans_le (dyadicGrid_mono t₀ t₁ n (Nat.zero_le _))
      have h2 := hmono t₀ (dyadicGrid t₀ t₁ n j) h0j ((dyadicGrid_le ht01 n j.2.le).trans ht1)
      linarith
  set A : Set Ω := {ω | 2 * lam < X ω ∧ Y ω ≤ gam * lam}
  set Gn : ℕ → Set Ω := fun n ↦ {ω | 2 * lam < Xn n ω ∧ Y ω ≤ gam * lam ∧ jumpN n ω ≤ lam / 2}
  have hAe_ev : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ n in atTop, ω ∈ Gn n := by
    filter_upwards [hX_bdd, hjumpN_tendsto] with ω hb hjN ⟨h2lam, hY⟩
    have hex : ∃ N₁, 2 * lam < Xn N₁ ω := by
      by_contra hnone; push Not at hnone
      exact h2lam.not_ge (ciSup_le hnone)
    obtain ⟨N₁, hN₁⟩ := hex
    have hj_ev : ∀ᶠ n in atTop, jumpN n ω ≤ lam / 2 := by
      have hlt : ∀ᶠ n in atTop, jumpN n ω < lam / 2 :=
        hjN.eventually (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < lam / 2))
      exact hlt.mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop N₁, hj_ev] with n hn hj
    exact ⟨hN₁.trans_le (hXn_mono ω hn), hY, hj⟩
  have hA_le_liminf : P A ≤ liminf (fun n ↦ P (Gn n)) atTop := by
    have hGn_m : ∀ n, NullMeasurableSet (Gn n) P := fun n ↦
      (measurableSet_lt measurable_const (hXn_meas n)).nullMeasurableSet.inter
        ((hY_meas.nullMeasurable measurableSet_Iic).inter
          (measurableSet_le (Measurable.iSup fun j : Fin (2 ^ n) ↦
            continuous_abs.measurable.comp
              ((hI_meas _ ((dyadicGrid_le ht01 n j.2).trans ht1)).sub
                (hI_meas _ ((dyadicGrid_le ht01 n j.2.le).trans ht1))))
            measurable_const).nullMeasurableSet)
    have hA_m : NullMeasurableSet A P :=
      (measurableSet_lt measurable_const hX_meas).nullMeasurableSet.inter
        (hY_meas.nullMeasurable measurableSet_Iic)
    have hind : (fun ω ↦ A.indicator (1 : Ω → ℝ≥0∞) ω) ≤ᵐ[P]
        fun ω ↦ liminf (fun n ↦ (Gn n).indicator (1 : Ω → ℝ≥0∞) ω) atTop := by
      filter_upwards [hAe_ev] with ω hω
      by_cases hAω : ω ∈ A
      · rw [Set.indicator_of_mem hAω, Pi.one_apply]
        have h1 : ∀ᶠ n in atTop, (Gn n).indicator (1 : Ω → ℝ≥0∞) ω = 1 :=
          (hω hAω).mono fun n hn ↦ by rw [Set.indicator_of_mem hn, Pi.one_apply]
        rw [liminf_congr h1, liminf_const]
      · rw [Set.indicator_of_notMem hAω]; exact zero_le
    calc P A
        = ∫⁻ ω, A.indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
          rw [lintegral_indicator_one₀ hA_m]
      _ ≤ ∫⁻ ω, liminf (fun n ↦ (Gn n).indicator (1 : Ω → ℝ≥0∞) ω) atTop ∂P :=
          lintegral_mono_ae hind
      _ ≤ liminf (fun n ↦ ∫⁻ ω, (Gn n).indicator (1 : Ω → ℝ≥0∞) ω ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ aemeasurable_const.indicator₀ (hGn_m n)
      _ = liminf (fun n ↦ P (Gn n)) atTop := by
          simp_rw [lintegral_indicator_one₀ (hGn_m _)]
  have hXn_le_X : ∀ n, P {ω | lam < Xn n ω} ≤ P {ω | lam < X ω} := fun n ↦ by
    have hae : {ω | lam < Xn n ω} ≤ᵐ[P] {ω | lam < X ω} := by
      filter_upwards [hX_bdd] with ω hb hlt
      exact hlt.trans_le (le_ciSup hb n)
    exact measure_mono_ae hae
  have hbound_n : ∀ n, P (Gn n) ≤
      ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} +
        ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ * ENNReal.ofReal (∫ ω, jumpB n ω ∂P) := fun n ↦ by
    have hstep : ENNReal.ofReal ((lam / 2) ^ 2) * P (Gn n) ≤
        ENNReal.ofReal ((gam * lam) ^ 2) * P {ω | lam < X ω} +
          ENNReal.ofReal (∫ ω, jumpB n ω ∂P) :=
      (good_lambda_dyadic_step hI ht01 ht1 hlam n).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hXn_le_X n) zero_le) le_rfl)
    calc P (Gn n)
        = ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ * (ENNReal.ofReal ((lam / 2) ^ 2) * P (Gn n)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ *
            (ENNReal.ofReal ((gam * lam) ^ 2) * P {ω | lam < X ω} +
              ENNReal.ofReal (∫ ω, jumpB n ω ∂P)) :=
          mul_le_mul_of_nonneg_left hstep zero_le
      _ = ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} +
            ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ * ENNReal.ofReal (∫ ω, jumpB n ω ∂P) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show ((lam / 2) ^ 2)⁻¹ * (gam * lam) ^ 2 = 4 * gam ^ 2 by field_simp [hlam.ne']; ring]
  have hlim_rhs : Tendsto (fun n ↦
      ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} +
        ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ * ENNReal.ofReal (∫ ω, jumpB n ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω})) := by
    have hmul : Tendsto (fun n ↦ ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ *
        ENNReal.ofReal (∫ ω, jumpB n ω ∂P)) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_ofReal.tendsto 0).comp hjumpB_int_zero)
        (Or.inr ENNReal.ofReal_ne_top))
    simpa using tendsto_const_nhds.add hmul
  calc P A
      ≤ liminf (fun n ↦ P (Gn n)) atTop := hA_le_liminf
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} +
          ENNReal.ofReal ((lam / 2) ^ 2)⁻¹ * ENNReal.ofReal (∫ ω, jumpB n ω ∂P)) atTop :=
        liminf_le_liminf (.of_forall hbound_n) (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (4 * gam ^ 2) * P {ω | lam < X ω} := hlim_rhs.liminf_eq

/-- **Continuous-time Burkholder–Davis–Gundy inequality** for any scalar cylindrical Wiener
integral `IsCylindricalWienerIntegral ℱ P T β Φ I` on any subinterval `[t₀, t₁] ⊆ [0, T]` and
any real exponent `p > 0`:
$$\int_\Omega |I_{t_1}(\omega) - I_{t_0}(\omega)|^p\,dP \le
  2^{1 + p(p + 5)/2} \int_\Omega
    \Bigl(\int_{(t_0, t_1]} \sum_k \Phi_r(\omega, k)^2\,dr\Bigr)^{p/2} dP.$$
-/
theorem lintegral_enorm_sub_rpow_le_bdg {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {T : ℝ≥0} {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsCylindricalWienerIntegral ℱ P T β Φ I)
    {t₀ t₁ : ℝ≥0} (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖I t₁ ω - I t₀ ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + p * (p + 5) / 2)) *
        ∫⁻ ω, (∫⁻ r in Ioc t₀ t₁, (∑' k : ℕ, ‖Φ r ω k‖ₑ ^ (2 : ℝ)) ∂nnvolume) ^ (p / 2) ∂P := by
  obtain ⟨hX_nn, hY_nn, hX_m, hY_m, hX_ge, hgood⟩ :=
    good_lambda_cylindricalWienerIntegral hI ht01 ht1
  have hbd := lintegral_rpow_le_of_good_lambda hp hX_nn hY_nn hX_m hY_m hgood
  have hL : ∫⁻ ω, ‖I t₁ ω - I t₀ ω‖ₑ ^ p ∂P ≤
      ∫⁻ ω, ENNReal.ofReal
        ((⨆ n : ℕ, ⨆ j : Fin (2 ^ n + 1),
          |I (dyadicGrid t₀ t₁ n j) ω - I t₀ ω|) ^ p) ∂P := by
    refine lintegral_mono_ae (hX_ge.mono fun ω hω ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hω hp.le)
  have hR : ∫⁻ ω, ENNReal.ofReal
        ((Real.sqrt (max 0 (cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω))) ^ p) ∂P ≤
      ∫⁻ ω, (∫⁻ r in Ioc t₀ t₁, (∑' k : ℕ, ‖Φ r ω k‖ₑ ^ (2 : ℝ)) ∂nnvolume) ^ (p / 2) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hI.ae_integrableOn_tsum_sq, hI.ae_summable_sq] with ω hint hsum
    have hdiff : cylindricalBracket Φ t₁ ω - cylindricalBracket Φ t₀ ω =
        ∫ r in Ioc t₀ t₁, (∑' k : ℕ, (Φ r ω k) ^ 2) ∂nnvolume := by
      rw [cylindricalBracket_apply, cylindricalBracket_apply]
      have hunion : Ioc (0 : ℝ≥0) t₁ = Ioc (0 : ℝ≥0) t₀ ∪ Ioc t₀ t₁ :=
        (Set.Ioc_union_Ioc_eq_Ioc zero_le ht01).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right (ht01.trans ht1)))
        (hint.mono_set (Set.Ioc_subset_Ioc zero_le ht1))]
      ring
    have hnn : 0 ≤ ∫ r in Ioc t₀ t₁, (∑' k : ℕ, (Φ r ω k) ^ 2) ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hdiff, max_eq_right hnn, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
      show (1 / 2 : ℝ) * p = p / 2 by ring,
      ← ENNReal.ofReal_rpow_of_nonneg hnn (half_pos hp).le]
    refine ENNReal.rpow_le_rpow ?_ (half_pos hp).le
    rw [ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set (Set.Ioc_subset_Ioc zero_le ht1))
      (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Ioc zero_le ht1) hsum] with r hr
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hr]
    refine tsum_le_tsum fun k ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  exact hL.trans (hbd.trans (by gcongr))

end ContinuousBDG

end ProbabilityTheory

