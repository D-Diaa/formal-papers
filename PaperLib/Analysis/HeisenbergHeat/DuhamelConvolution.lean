module

public import PaperLib.Analysis.HeisenbergHeat.WeightConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duhamel Space-Time Weight Convolution on Upper Ahlfors Regular Spaces

Space-time integrability and Duhamel convolution decay estimates for Gaussian-bounded kernels on
upper Ahlfors $Q$-regular metric measure spaces $(X, d, \mu)$, together with a priori weighted
forcing bounds in the supercritical, subcritical, and critical regimes and sharp 1D Euclidean
heat-kernel witnesses.

## Main declarations

* `MeasureTheory.integrableOn_duhamel_gaussianKernel_weight`,
  `MeasureTheory.intervalIntegrable_duhamel_gaussianKernel_weight`: integrability on $(0, t)$ and
  $[0, t]$ of $s \mapsto \int_X K(t - s, x, y)(1 + s + d(x_0, y)^2)^{-\alpha}\,d\mu(y)$
  ($\alpha \ge 0$).
* `MeasureTheory.exists_integral_duhamel_gaussianKernel_weight_le_of_lt`,
  `MeasureTheory.exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_lt`: sub-critical and
  supercritical Duhamel bound ($0 < \alpha < 1 + Q / 2$) of order
  $C t (1 + t + d(x_0, x)^2)^{-\alpha}$.
* `MeasureTheory.exists_integral_duhamel_gaussianKernel_weight_le_of_eq`,
  `MeasureTheory.exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_eq`: critical Duhamel
  bound ($\alpha = 1 + Q / 2$) of order $C t (1 + t + d(x_0, x)^2)^{-(1 + Q / 2)} \log(e + t)$.
* `MeasureTheory.integrable_gaussianKernel_mul_forcing`,
  `MeasureTheory.intervalIntegrable_duhamel_gaussianKernel_mul_forcing`,
  `MeasureTheory.abs_intervalIntegral_duhamel_gaussianKernel_mul_forcing_le`: integrability and
  comparison bounds for Duhamel integrals with polynomially weighted measurable forcing $F(s, y)$.
* `MeasureTheory.exists_duhamel_apriori_supercritical`,
  `MeasureTheory.exists_duhamel_apriori_subcritical`,
  `MeasureTheory.exists_duhamel_apriori_critical`: uniform a priori weighted forcing bounds.
* `MeasureTheory.exists_intervalIntegral_duhamel_heatKernel_real_critical`,
  `MeasureTheory.not_exists_intervalIntegral_duhamel_heatKernel_real_critical_without_log`:
  concrete 1D Euclidean heat-kernel instantiation ($Q = 1$, $\alpha = 3 / 2$) and sharpness of
  $\log(e + t)$.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Elementary Analytic and Measure-Theoretic Helpers -/

section Helpers

private lemma div_rpow_eq_mul_rpow_neg {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / b) ^ p = a ^ p * b ^ (-p) := by rw [Real.div_rpow ha hb, div_eq_mul_inv, Real.rpow_neg hb]

private lemma mul_rpow_eq_rpow_one_add {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (1 + p) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma lintegral_Ioo_split_mid {f : ℝ → ℝ≥0∞} {t : ℝ} :
    ∫⁻ s in Ioo 0 t, f s ≤ (∫⁻ s in Ioo 0 (t / 2), f s) + ∫⁻ s in Ioo (t / 2) t, f s := by
  have hsub : Ioo 0 t \ {t / 2} ⊆ Ioo 0 (t / 2) ∪ Ioo (t / 2) t := fun s ⟨⟨h0, h1⟩, hne⟩ ↦
    (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩)
  rw [← setLIntegral_congr (sdiff_ae_eq_self.mpr
    (measure_mono_null inter_subset_right (measure_singleton (t / 2))))]
  exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)

private lemma lintegral_Ioo_rpow_neg_eq {γ T₀ : ℝ} (hγ₁ : γ < 1) (hT₀ : 0 < T₀) :
    ∫⁻ s in Ioo 0 T₀, ENNReal.ofReal (s ^ (-γ)) = ENNReal.ofReal (T₀ ^ (1 - γ) / (1 - γ)) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₀.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T₀) (by linarith : -1 < -γ))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 T₀)] fun s : ℝ ↦ s ^ (-γ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT₀.le, integral_rpow (Or.inl (by linarith : -1 < -γ)),
    Real.zero_rpow (by linarith), sub_zero, show -γ + 1 = 1 - γ by ring]

private lemma lintegral_Ioo_add_rpow_le {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫⁻ s in Ioo 0 b, ENNReal.ofReal ((a + s) ^ (-p)) ≤ ENNReal.ofReal (a ^ (1 - p) / (p - 1)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (a + s) ^ (-p)) (Icc 0 b) := fun s hs ↦
    (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      (Or.inl (by linarith [hs.1] : a + s ≠ 0))).continuousWithinAt
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] fun s : ℝ ↦ (a + s) ^ (-p) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
      Real.rpow_nonneg (by linarith [hs.1]) _
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hnn, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-p)) a, add_zero,
    integral_rpow (Or.inr ⟨by linarith,
      by rw [uIcc_of_le (by linarith)]; rintro ⟨h1, _⟩; linarith⟩)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ((a + b) ^ (-p + 1) - a ^ (-p + 1)) / (-p + 1) =
    (a ^ (1 - p) - (a + b) ^ (1 - p)) / (p - 1) by
      rw [show -p + 1 = 1 - p by ring, show (1 - p : ℝ) = -(p - 1) by ring, div_neg]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith)

private lemma lintegral_spacetime_weight_le_of_lt {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Q α : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hα₀ : 0 < α) (hαQ : α < 1 + Q / 2) :
    ∃ γ > 0, γ < 1 ∧ ∃ C > 0, ∀ x₀ : X, ∀ T₀ > 0, ∀ R > 0,
      ∫⁻ s in Ioo 0 T₀,
        ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
          ENNReal.ofReal (C * T₀ ^ (1 - γ) * R ^ (Q - 2 * (α - γ))) := by
  let lo : ℝ := max 0 (α - Q / 2); let hi : ℝ := min 1 α; let γ : ℝ := (lo + hi) / 2
  have hlt : lo < hi := by
    dsimp [lo, hi]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, hα₀⟩, by linarith, by linarith⟩
  have hγ_lo : lo < γ := by dsimp [γ]; linarith
  have hγ_hi : γ < hi := by dsimp [γ]; linarith
  have hγ₀ : 0 < γ := (le_max_left 0 (α - Q / 2)).trans_lt hγ_lo
  have hγ₁ : γ < 1 := hγ_hi.trans_le (min_le_left 1 α)
  let β : ℝ := 2 * (α - γ)
  have hβ₀ : 0 < β := by have := hγ_hi.trans_le (min_le_right 1 α); dsimp [β]; linarith
  have hβQ : β < Q := by have := (le_max_right 0 (α - Q / 2)).trans_lt hγ_lo; dsimp [β]; linarith
  obtain ⟨C₂, hC₂, hL₂⟩ := lintegral_dist_rpow_closedBall_le hμ hβ₀ hβQ
  refine ⟨γ, hγ₀, hγ₁, C₂ / (1 - γ), div_pos hC₂ (sub_pos.mpr hγ₁), fun x₀ T₀ hT₀ R hR ↦ ?_⟩
  have hae_pos : ∀ᵐ y ∂μ, y ∉ closedBall x₀ 0 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hμ.measure_closedBall_zero hQ x₀
  have hinner : ∀ s ∈ Ioo 0 T₀,
      ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (s ^ (-γ)) * ENNReal.ofReal (C₂ * R ^ (Q - β)) := fun s hs ↦ by
    have hae : ∀ᵐ y ∂(μ.restrict (closedBall x₀ R)),
        ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-α)) ≤
          ENNReal.ofReal (s ^ (-γ)) * ENNReal.ofReal (dist x₀ y ^ (-β)) := by
      filter_upwards [ae_restrict_of_ae hae_pos] with y hy
      have hd_pos : 0 < dist x₀ y := by simpa [mem_closedBall, dist_comm, not_le] using hy
      have hpos : 0 < 1 + s + dist x₀ y ^ 2 := by linarith [hs.1, sq_nonneg (dist x₀ y)]
      have h1 : (1 + s + dist x₀ y ^ 2) ^ (-γ) ≤ s ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hs.1 (by linarith [sq_nonneg (dist x₀ y)]) (by linarith)
      have h2 : (1 + s + dist x₀ y ^ 2) ^ (-β / 2) ≤ dist x₀ y ^ (-β) :=
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd_pos) (by linarith [hs.1])
          (by linarith)).trans_eq <| by
            rw [← Real.rpow_natCast (dist x₀ y) 2, ← Real.rpow_mul hd_pos.le]; congr 1; ring
      rw [show (1 + s + dist x₀ y ^ 2) ^ (-α) =
          (1 + s + dist x₀ y ^ 2) ^ (-γ) * (1 + s + dist x₀ y ^ 2) ^ (-β / 2) by
            rw [← Real.rpow_add hpos]; congr 1; dsimp [β]; ring,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul h1 h2 (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hs.1.le _))
    exact ((lintegral_mono_ae hae).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul_right (hL₂ x₀ R hR) _)
  exact ((setLIntegral_mono' measurableSet_Ioo hinner).trans_eq
    (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top)).trans_eq <| by
      rw [lintegral_Ioo_rpow_neg_eq hγ₁ hT₀, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma lintegral_spacetime_weight_le_of_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Q : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) :
    ∃ C > 0, ∀ x₀ : X, ∀ T₀ ≥ 0, ∀ R ≥ 0,
      ∫⁻ s in Ioo 0 T₀,
        ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2))) ∂μ ≤
        ENNReal.ofReal (C * Real.log (Real.exp 1 + R ^ 2)) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  obtain ⟨C_l, hCl, hL_eq⟩ := lintegral_one_add_dist_sq_rpow_closedBall_eq_le hμ hQ
  refine ⟨(2 / Q) * C_l, by positivity, fun x₀ T₀ hT₀ R hR ↦ ?_⟩
  have hmeas : Measurable (fun p : ℝ × X ↦
      ENNReal.ofReal ((1 + p.1 + dist x₀ p.2 ^ 2) ^ (-(1 + Q / 2)))) :=
    ENNReal.measurable_ofReal.comp <| (((measurable_const.add measurable_fst).add
      (((continuous_const.dist continuous_id).measurable.comp
        measurable_snd).pow_const 2)).pow_const _)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ y ∈ closedBall x₀ R,
      ∫⁻ s in Ioo 0 T₀, ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2))) ≤
        ENNReal.ofReal (2 / Q) * ENNReal.ofReal ((1 + dist x₀ y ^ 2) ^ (-Q / 2)) := fun y _ ↦ by
    rw [show (fun s : ℝ ↦ ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2)))) =
        fun s : ℝ ↦ ENNReal.ofReal (((1 + dist x₀ y ^ 2) + s) ^ (-(1 + Q / 2))) by
          ext s; congr 2; ring]
    refine (lintegral_Ioo_add_rpow_le (by linarith) (by positivity) hT₀).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [show (1 : ℝ) - (1 + Q / 2) = -Q / 2 by ring, show (1 + Q / 2 : ℝ) - 1 = Q / 2 by ring]; ring
  exact (((setLIntegral_mono' isClosed_closedBall.measurableSet hinner).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
    (mul_le_mul_right (hL_eq x₀ R hR) _)).trans_eq <| by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma kernel_le_on_lower_half {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hQ : 0 < Q)
    {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo 0 (t / 2)) (x y : X) :
    K (t - s) x y ≤ C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) :=
  (hK.le_rpow (by linarith [hs.2]) x y).trans <| by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hK.C_K_pos.le
    simpa [neg_div] using rpow_neg_le_mul (by linarith [hs.2] : 0 < t - s) ht two_pos
      (by linarith : 0 ≤ Q / 2) (by linarith [hs.2])

private lemma kernel_le_on_lower_half_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hQ : 0 < Q)
    {x₀ x y : X} {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo 0 (t / 2))
    (hy : y ∈ closedBall x₀ (dist x₀ x / 2)) :
    K (t - s) x y ≤
      C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) * Real.exp (-(c_K / 4) * (dist x₀ x ^ 2 / t)) := by
  have hτ : 0 < t - s := by linarith [hs.2]
  have hxy : dist x₀ x / 2 ≤ dist x y := by
    have htri : dist x₀ x ≤ dist x₀ y + dist x y := by simpa [dist_comm] using dist_triangle x₀ y x
    linarith [show dist x₀ y ≤ dist x₀ x / 2 by simpa [mem_closedBall, dist_comm] using hy]
  have hτ_pow : (t - s) ^ (-Q / 2) ≤ (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) := by
    simpa [neg_div] using rpow_neg_le_mul hτ ht two_pos (by linarith : 0 ≤ Q / 2)
      (by linarith [hs.2])
  have hexp : Real.exp (-c_K * dist x y ^ 2 / (t - s)) ≤
      Real.exp (-(c_K / 4) * (dist x₀ x ^ 2 / t)) := Real.exp_le_exp.mpr <| by
    have hsq : dist x₀ x ^ 2 / 4 ≤ dist x y ^ 2 := by nlinarith [dist_nonneg (x := x₀) (y := x)]
    have h1 := div_le_div_of_nonneg_right
      (by nlinarith [hK.c_K_pos] : -c_K * dist x y ^ 2 ≤ -(c_K * (dist x₀ x ^ 2 / 4))) hτ.le
    have h2 : -(c_K * (dist x₀ x ^ 2 / 4)) / (t - s) ≤ -(c_K * (dist x₀ x ^ 2 / 4)) / t := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity [hK.c_K_pos]) hτ (by linarith [hs.1])
    exact (h1.trans h2).trans_eq (by ring)
  exact ((hK.le_gaussian hτ x y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hτ_pow hK.C_K_pos.le) hexp (Real.exp_nonneg _)
    (by positivity [hK.C_K_pos]))).trans_eq (by ring)

private lemma setLIntegral_duhamel_lower_ball_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α A B : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    {x₀ x : X} {t R : ℝ} (hA : 0 ≤ A)
    (hKA : ∀ s ∈ Ioo 0 (t / 2), ∀ y ∈ closedBall x₀ R, K (t - s) x y ≤ A)
    (hst : ∫⁻ s in Ioo 0 (t / 2),
      ∫⁻ y in closedBall x₀ R, ENNReal.ofReal ((1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal B) :
    ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in closedBall x₀ R,
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
      ENNReal.ofReal (A * B) :=
  (((setLIntegral_mono' measurableSet_Ioo fun s hs ↦
    setLIntegral_kernel_mul_le_of_kernel_le isClosed_closedBall.measurableSet hA
      (fun y _ ↦ Real.rpow_nonneg (by linarith [hs.1, sq_nonneg (dist x₀ y)]) _)
      (hKA s hs)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
    (mul_le_mul_right hst _)).trans_eq (ENNReal.ofReal_mul hA).symm

private lemma lintegral_duhamel_compl_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K α : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) {x₀ x : X} {t : ℝ} (ht : 0 < t)
    {S : Set X} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ s ∈ Ioo 0 (t / 2), ∀ y ∈ Sᶜ, (1 + s + dist x₀ y ^ 2) ^ (-α) ≤ B) :
    ∫⁻ s in Ioo 0 (t / 2),
      ∫⁻ y in Sᶜ, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
      ENNReal.ofReal (M₁ * B * t) := by
  have hM₁ := hK.M₁_nonneg
  exact ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦
    setLIntegral_kernel_mul_le_of_weight_le hK (by linarith [hs.2]) x hS.compl hB
      (hw s hs)).trans_eq <| by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

private lemma lintegral_duhamel_upper_half_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Q M₁ C_K c_K α : ℝ} {C_vol : ℝ≥0} {μ : Measure X}
    {K : ℝ → X → X → ℝ} (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q)
    (hα : 0 ≤ α) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t > 0, 1 < t + dist x₀ x ^ 2 →
      ∫⁻ s in Ioo (t / 2) t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C * t * (1 + t + dist x₀ x ^ 2) ^ (-α)) := by
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4))
      (by linarith : 0 ≤ Q / 2 + α)
  have hCvol : (0 : ℝ) < C_vol := hμ.pos; have hCK := hK.C_K_pos; have hM₁ := hK.M₁_nonneg
  let C₁ : ℝ := M₁ * (4 : ℝ) ^ α
  let C₂ : ℝ := C_K * C_e * (C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (4 : ℝ) ^ α + M₁ * (8 : ℝ) ^ α
  let C : ℝ := max C₁ C₂
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x₀ x t ht hlarge ↦ ?_⟩
  let d : ℝ := dist x₀ x
  have hslice_bound : ∀ {B : ℝ}, 0 ≤ B → B ≤ C * (1 + t + d ^ 2) ^ (-α) →
      (∀ s ∈ Ioo (t / 2) t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
          ENNReal.ofReal B) →
      ∫⁻ s in Ioo (t / 2) t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C * t * (1 + t + d ^ 2) ^ (-α)) := fun {B} hB hBC hpt ↦
    ((setLIntegral_mono' measurableSet_Ioo hpt).trans_eq <| by
      rw [setLIntegral_const, Real.volume_Ioo, show t - t / 2 = t / 2 by ring,
        ← ENNReal.ofReal_mul hB]).trans (ENNReal.ofReal_le_ofReal <| by
          have := mul_le_mul_of_nonneg_left (show t / 2 ≤ t by linarith) hB
          have := mul_le_mul_of_nonneg_right hBC ht.le; linarith)
  by_cases hdt : d ^ 2 ≤ t
  · refine hslice_bound (B := C₁ * (1 + t + d ^ 2) ^ (-α)) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)) fun s hs ↦ ?_
    rw [← setLIntegral_univ]
    simpa only [C₁, mul_assoc] using setLIntegral_kernel_mul_le_of_weight_le hK (sub_pos.mpr hs.2)
      x MeasurableSet.univ (B := (4 : ℝ) ^ α * (1 + t + d ^ 2) ^ (-α)) (by positivity) fun y _ ↦
        rpow_neg_le_mul (by linarith [hs.1, sq_nonneg (dist x₀ y)])
          (by positivity : 0 < 1 + t + d ^ 2) (by norm_num : (0 : ℝ) < 4) hα
          (by nlinarith [hs.1, sq_nonneg (dist x₀ y)])
  · push Not at hdt
    have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
    have hdpow := rpow_neg_le_mul (sq_pos_of_pos hd_pos) (by positivity : 0 < 1 + t + d ^ 2)
      (by norm_num : (0 : ℝ) < 4) hα (by linarith)
    refine hslice_bound (B := C₂ * (1 + t + d ^ 2) ^ (-α)) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) fun s hs ↦ ?_
    have hτ_pos : 0 < t - s := sub_pos.mpr hs.2; let S : Set X := closedBall x₀ (d / 2)
    rw [← setLIntegral_univ, ← union_compl_self S]
    refine (lintegral_union_le _ _ _).trans ?_
    have hball : ∫⁻ y in S,
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C_K * C_e * (C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (4 : ℝ) ^ α *
          (1 + t + d ^ 2) ^ (-α)) := by
      have hpt : ∀ y ∈ S, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ≤
          ENNReal.ofReal (C_K * C_e * (d ^ 2) ^ (-Q / 2) * (d ^ 2) ^ (-α)) := fun y hy ↦ by
        have hxy : d / 2 ≤ dist x y := by
          have htri : d ≤ dist x₀ y + dist x y := by simpa [dist_comm] using dist_triangle x₀ y x
          linarith [show dist x₀ y ≤ d / 2 by simpa [S, mem_closedBall, dist_comm] using hy]
        have hsq : d ^ 2 / 4 ≤ dist x y ^ 2 := by nlinarith
        have hexp : Real.exp (-c_K * dist x y ^ 2 / (t - s)) ≤
            Real.exp (-(c_K / 4) * (d ^ 2 / (t - s))) := Real.exp_le_exp.mpr <|
          (div_le_div_of_nonneg_right
            (by nlinarith [hK.c_K_pos] : -c_K * dist x y ^ 2 ≤ -(c_K * (d ^ 2 / 4)))
            hτ_pos.le).trans_eq (by ring)
        have hpow_id : (t - s) ^ (-Q / 2) * (t - s) ^ (-α) =
            (d ^ 2) ^ (-Q / 2) * (d ^ 2) ^ (-α) * (d ^ 2 / (t - s)) ^ (Q / 2 + α) := by
          rw [← Real.rpow_add hτ_pos, div_rpow_eq_mul_rpow_neg (sq_nonneg d) hτ_pos.le,
            ← Real.rpow_add (sq_pos_of_pos hd_pos), ← mul_assoc,
            ← Real.rpow_add (sq_pos_of_pos hd_pos),
            show -Q / 2 + -α + (Q / 2 + α) = 0 by ring, Real.rpow_zero, one_mul]; congr 1; ring
        have h1 : K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ≤
            C_K * (d ^ 2) ^ (-Q / 2) * (d ^ 2) ^ (-α) *
              ((d ^ 2 / (t - s)) ^ (Q / 2 + α) * Real.exp (-(c_K / 4) * (d ^ 2 / (t - s)))) :=
          (mul_le_mul ((hK.le_gaussian hτ_pos x y).trans
            (mul_le_mul_of_nonneg_left hexp (by positivity)))
            (Real.rpow_le_rpow_of_nonpos hτ_pos (by linarith [hs.1, sq_nonneg (dist x₀ y)])
              (neg_nonpos.mpr hα))
            (Real.rpow_nonneg (by linarith [hs.1, sq_nonneg (dist x₀ y)]) _)
            (by positivity)).trans_eq <| by
              linear_combination C_K * Real.exp (-(c_K / 4) * (d ^ 2 / (t - s))) * hpow_id
        exact ENNReal.ofReal_le_ofReal <| h1.trans <| (mul_le_mul_of_nonneg_left
          (hCe_le (d ^ 2 / (t - s)) (by positivity)) (by positivity)).trans_eq (by ring)
      have hμS : μ S ≤ ENNReal.ofReal ((C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (d ^ 2) ^ (Q / 2)) :=
        (hμ.measure_closedBall_le x₀ (half_pos hd_pos)).trans_eq <| by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (half_pos hd_pos),
            ← ENNReal.ofReal_mul C_vol.coe_nonneg]
          congr 1; rw [div_rpow_eq_mul_rpow_neg hd_pos.le zero_le_two, ← Real.rpow_natCast d 2,
            ← Real.rpow_mul hd_pos.le, show ((2 : ℕ) : ℝ) * (Q / 2) = Q by push_cast; ring]; ring
      have hd_cancel : (d ^ 2) ^ (-Q / 2) * (d ^ 2) ^ (Q / 2) = 1 := by
        rw [← Real.rpow_add (sq_pos_of_pos hd_pos), show -Q / 2 + Q / 2 = 0 by ring, Real.rpow_zero]
      refine (((setLIntegral_mono' isClosed_closedBall.measurableSet hpt).trans_eq
        (setLIntegral_const _ _)).trans (mul_le_mul_right hμS _)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal <| (by
        linear_combination C_K * C_e * (C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (d ^ 2) ^ (-α) * hd_cancel :
        C_K * C_e * (d ^ 2) ^ (-Q / 2) * (d ^ 2) ^ (-α) *
            ((C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (d ^ 2) ^ (Q / 2)) =
          C_K * C_e * (C_vol : ℝ) * (2 : ℝ) ^ (-Q) * (d ^ 2) ^ (-α)).trans_le <|
        (mul_le_mul_of_nonneg_left hdpow
          (by positivity : 0 ≤ C_K * C_e * (C_vol : ℝ) * (2 : ℝ) ^ (-Q))).trans_eq (by ring)
    have hcompl : ∫⁻ y in Sᶜ,
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (M₁ * (8 : ℝ) ^ α * (1 + t + d ^ 2) ^ (-α)) := by
      simpa only [mul_assoc] using setLIntegral_kernel_mul_le_of_weight_le hK hτ_pos x
        isClosed_closedBall.measurableSet.compl
        (B := (8 : ℝ) ^ α * (1 + t + d ^ 2) ^ (-α)) (by positivity) fun y hy ↦ by
          have hy' : d / 2 < dist x₀ y := by
            simpa [S, mem_compl_iff, mem_closedBall, dist_comm] using hy
          exact rpow_neg_le_mul (by linarith [hs.1, sq_nonneg (dist x₀ y)]) (by positivity)
            (by norm_num : (0 : ℝ) < 8) hα (by nlinarith [hs.1])
    refine (add_le_add hball hcompl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp [C₂]; ring))

private lemma abs_kernel_mul_forcing_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K α M : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) {x₀ x y : X} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {F : ℝ → X → ℝ}
    (hF_bdd : (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M) :
    |K (t - s) x y * F s y| ≤ M * (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hpos : 0 < 1 + s + dist x₀ y ^ 2 := by linarith [sq_nonneg (dist x₀ y)]
  have hFy : |F s y| ≤ M * (1 + s + dist x₀ y ^ 2) ^ (-α) := by
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos α),
      mul_comm]; exact hF_bdd
  rw [abs_mul, abs_of_nonneg (hK.nonneg hτ x y)]
  exact (mul_le_mul_of_nonneg_left hFy (hK.nonneg hτ x y)).trans_eq (by ring)

private lemma ae_nonneg_duhamel_weight {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {Q M₁ C_K c_K α : ℝ} {μ : Measure X} {K : ℝ → X → X → ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (x₀ x : X) (t : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      0 ≤ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ :=
  (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦
    integral_nonneg fun y ↦ mul_nonneg (hK.nonneg (sub_pos.mpr hs.2) x y)
      (Real.rpow_nonneg (by linarith [hs.1, sq_nonneg (dist x₀ y)]) _)

end Helpers

/-! ### 2. Integrability of the Duhamel Weight Integrand -/

section Integrability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Q M₁ C_K c_K α : ℝ} {C_vol : ℝ≥0} {μ : Measure X} {K : ℝ → X → X → ℝ}

private lemma integrable_duhamel_slice (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hα : 0 ≤ α) (x₀ x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Integrable (fun y ↦ K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) μ ∧
      ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ ≤ M₁ := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hmeas_w : Measurable (fun y : X ↦ (1 + s + dist x₀ y ^ 2) ^ (-α)) :=
    ((continuous_const.add ((continuous_const.dist continuous_id).pow 2)).rpow_const
      (fun y ↦ Or.inl (by linarith [sq_nonneg (dist x₀ y)] : 1 + s + dist x₀ y ^ 2 ≠ 0))).measurable
  have hlint : ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
      ENNReal.ofReal M₁ := by
    rw [← setLIntegral_univ]
    simpa only [mul_one] using setLIntegral_kernel_mul_le_of_weight_le hK hτ x MeasurableSet.univ
      zero_le_one fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [sq_nonneg (dist x₀ y)]) (neg_nonpos.mpr hα)
  exact integrable_and_integral_le_of_lintegral_le
    ((hK.measurable (t - s) x).mul hmeas_w).aestronglyMeasurable
    (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg hτ x y)
      (Real.rpow_nonneg (by linarith [sq_nonneg (dist x₀ y)]) _)) hK.M₁_nonneg hlint

private lemma stronglyMeasurable_duhamel_weight (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (x₀ x : X) (t : ℝ) :
    StronglyMeasurable (fun s ↦ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hmeas_w : Measurable (fun p : ℝ × X ↦ (1 + p.1 + dist x₀ p.2 ^ 2) ^ (-α)) :=
    (((measurable_const.add measurable_fst).add
      (((continuous_const.dist continuous_id).measurable.comp
        measurable_snd).pow_const 2)).pow_const _)
  exact ((hK.measurable_sub t x).mul hmeas_w).stronglyMeasurable.integral_prod_right'

private lemma lintegral_ofReal_duhamel_eq (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hα : 0 ≤ α) (x₀ x : X) (t : ℝ) :
    ∫⁻ s in Ioo 0 t,
        ENNReal.ofReal (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) =
      ∫⁻ s in Ioo 0 t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ :=
  setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    ofReal_integral_eq_lintegral_ofReal (integrable_duhamel_slice hK hα x₀ x hs.1.le hs.2).1
      (ae_of_all _ fun y ↦ mul_nonneg (hK.nonneg (sub_pos.mpr hs.2) x y)
        (Real.rpow_nonneg (by linarith [hs.1, sq_nonneg (dist x₀ y)]) _))

private lemma integral_duhamel_le_of_lintegral_le (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hα : 0 ≤ α)
    (x₀ x : X) {t B : ℝ} (hB : 0 ≤ B)
    (hlint : ∫⁻ s in Ioo 0 t,
      ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal B) :
    ∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) ≤ B :=
  (integrable_and_integral_le_of_lintegral_le
    (stronglyMeasurable_duhamel_weight hμ hK x₀ x t).aestronglyMeasurable
    (ae_nonneg_duhamel_weight hK x₀ x t) hB
    ((lintegral_ofReal_duhamel_eq hK hα x₀ x t).trans_le hlint)).2

/-- For any Gaussian-bounded kernel `K` on an upper Ahlfors regular space and any `α ≥ 0`, the
Duhamel weight integrand `s ↦ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ` is
integrable on `Ioo 0 t` (`t ≥ 0`). -/
theorem integrableOn_duhamel_gaussianKernel_weight (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hα : 0 ≤ α)
    (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ)
      (Ioo 0 t) volume :=
  (integrable_and_integral_le_of_lintegral_le
    (stronglyMeasurable_duhamel_weight hμ hK x₀ x t).aestronglyMeasurable
    (ae_nonneg_duhamel_weight hK x₀ x t) (mul_nonneg hK.M₁_nonneg ht)
    ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦
      ENNReal.ofReal_le_ofReal (integrable_duhamel_slice hK hα x₀ x hs.1.le hs.2).2).trans_eq <| by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hK.M₁_nonneg])).1

/-- Interval integrability on `0..t` (`t ≥ 0`) of the Duhamel weight integrand
`s ↦ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ`. -/
theorem intervalIntegrable_duhamel_gaussianKernel_weight (hμ : IsUpperAhlforsRegularWith Q C_vol μ)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hα : 0 ≤ α)
    (x₀ x : X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ)
      volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    (integrableOn_duhamel_gaussianKernel_weight hμ hK hα x₀ x ht)

end Integrability

/-! ### 3. Sub-Critical and Critical Duhamel Weight Convolution Bounds -/

section DuhamelBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Q M₁ C_K c_K : ℝ} {C_vol : ℝ≥0} {μ : Measure X} {K : ℝ → X → X → ℝ}

private lemma exists_integral_duhamel_of_inner_bounds {α C_a C_b : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hα : 0 ≤ α)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hCa : 0 < C_a) (hCb : 0 < C_b)
    {φ : ℝ → ℝ} (hφ : ∀ t > 0, 1 ≤ φ t)
    (hA : ∀ x₀ x : X, ∀ t > 0, 1 < t + dist x₀ x ^ 2 → dist x₀ x ^ 2 ≤ t →
      ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in closedBall x₀ (Real.sqrt t),
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C_a * t * (1 + t + dist x₀ x ^ 2) ^ (-α) * φ t))
    (hB : ∀ x₀ x : X, ∀ t > 0, 1 < t + dist x₀ x ^ 2 → t < dist x₀ x ^ 2 →
      ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in closedBall x₀ (dist x₀ x / 2),
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C_b * t * (1 + t + dist x₀ x ^ 2) ^ (-α) * φ t)) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t ≥ 0,
      ∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-α) * φ t := by
  have : SigmaFinite μ := hμ.sigmaFinite
  obtain ⟨C_hi, hChi, hhi⟩ := lintegral_duhamel_upper_half_le hμ hQ hα hK
  have hM₁ := hK.M₁_nonneg
  let C_sm : ℝ := M₁ * (2 : ℝ) ^ α; let C_1 : ℝ := C_hi + C_a + M₁ * (2 : ℝ) ^ α
  let C_2 : ℝ := C_hi + C_b + M₁ * (8 : ℝ) ^ α; let C : ℝ := max C_sm (max C_1 C_2)
  refine ⟨C, lt_of_lt_of_le (by positivity) ((le_max_left C_1 C_2).trans (le_max_right _ _)),
    fun x₀ x t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hφ_ge : 1 ≤ φ t := hφ t ht_pos; have hφ_nn : 0 ≤ φ t := by linarith
  refine integral_duhamel_le_of_lintegral_le hμ hK hα x₀ x (by positivity) ?_
  let d : ℝ := dist x₀ x; let W := t * (1 + t + d ^ 2) ^ (-α) * φ t
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have hcomb : ∀ {R c₀ c₁ : ℝ}, 0 ≤ c₀ → 0 < c₁ → C_hi + c₀ + M₁ * c₁ ^ α ≤ C →
      (∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in closedBall x₀ R,
        ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (c₀ * W)) →
      (∀ s ∈ Ioo 0 (t / 2), ∀ y ∈ (closedBall x₀ R)ᶜ,
        1 + t + d ^ 2 ≤ c₁ * (1 + s + dist x₀ y ^ 2)) →
      1 < t + d ^ 2 →
      ∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C * W) := fun {R c₀ c₁} hc₀ hc₁ hC_le hinner hcw hlarge ↦ by
    have hmeas_f : Measurable (fun p : ℝ × X ↦
        ENNReal.ofReal (K (t - p.1) x p.2 * (1 + p.1 + dist x₀ p.2 ^ 2) ^ (-α))) :=
      ENNReal.measurable_ofReal.comp <| (hK.measurable_sub t x).mul <|
        (((measurable_const.add measurable_fst).add
          (((continuous_const.dist continuous_id).measurable.comp
            measurable_snd).pow_const 2)).pow_const _)
    have hlow : ∫⁻ s in Ioo 0 (t / 2),
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (c₀ * W) + ENNReal.ofReal (M₁ * c₁ ^ α * W) := by
      have hSc : ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in (closedBall x₀ R)ᶜ,
          ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
          ENNReal.ofReal (M₁ * c₁ ^ α * W) :=
        (lintegral_duhamel_compl_bound hK ht_pos isClosed_closedBall.measurableSet
          (B := c₁ ^ α * (1 + t + d ^ 2) ^ (-α)) (by positivity) fun s hs y hy ↦
            rpow_neg_le_mul (by linarith [hs.1, sq_nonneg (dist x₀ y)]) (by positivity) hc₁ hα
              (hcw s hs y hy)).trans
          (ENNReal.ofReal_le_ofReal <| (le_mul_of_one_le_right (by positivity) hφ_ge).trans_eq
            (by dsimp [W]; ring))
      have hsp : ∫⁻ s in Ioo 0 (t / 2),
          ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
          (∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in closedBall x₀ R,
            ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ) +
          ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in (closedBall x₀ R)ᶜ,
            ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ := by
        rw [← lintegral_add_left'
          (hmeas_f.lintegral_prod_right' (ν := μ.restrict (closedBall x₀ R))).aemeasurable]
        refine setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ ?_
        rw [← setLIntegral_univ, ← union_compl_self (closedBall x₀ R)]
        exact lintegral_union_le _ _ _
      exact hsp.trans (add_le_add hinner hSc)
    have hupper : ∫⁻ s in Ioo (t / 2) t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
        ENNReal.ofReal (C_hi * W) :=
      (hhi x₀ x t ht_pos hlarge).trans
        (ENNReal.ofReal_le_ofReal <| (le_mul_of_one_le_right (by positivity) hφ_ge).trans_eq
          (by dsimp [W]; ring))
    refine (lintegral_Ioo_split_mid.trans (add_le_add hlow hupper)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  by_cases hsmall : t + d ^ 2 ≤ 1
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ α * (1 + t + d ^ 2) ^ (-α) := by
      simpa using rpow_neg_le_mul zero_lt_one (by positivity : 0 < 1 + t + d ^ 2)
        two_pos hα (by linarith)
    have hslice : ∀ s ∈ Ioo 0 t,
        ∫⁻ y, ENNReal.ofReal (K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α)) ∂μ ≤
          ENNReal.ofReal M₁ := fun s hs ↦ by
      rw [← setLIntegral_univ]
      simpa only [mul_one] using setLIntegral_kernel_mul_le_of_weight_le hK (sub_pos.mpr hs.2)
        x MeasurableSet.univ zero_le_one fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [hs.1, sq_nonneg (dist x₀ y)]) (neg_nonpos.mpr hα)
    refine ((setLIntegral_mono' measurableSet_Ioo hslice).trans_eq <| by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hM₁]).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have h1 : M₁ ≤ C_sm * (1 + t + d ^ 2) ^ (-α) := by
      dsimp [C_sm]; simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hM₁
    exact (((mul_le_mul_of_nonneg_right h1 ht_pos.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_sm _) ht_pos.le)
        (by positivity))).trans (le_mul_of_one_le_right (by positivity) hφ_ge)
  · push Not at hsmall
    by_cases hdt : d ^ 2 ≤ t
    · simpa only [W, mul_assoc] using hcomb hCa.le two_pos
        ((le_max_left C_1 C_2).trans (le_max_right _ _))
        (by simpa only [W, mul_assoc] using hA x₀ x t ht_pos hsmall hdt)
        (fun s hs y hy ↦ by
          have hy' : Real.sqrt t < dist x₀ y := by
            simpa [mem_compl_iff, mem_closedBall, dist_comm] using hy
          have hsq : t < dist x₀ y ^ 2 := by
            rw [← Real.sq_sqrt ht_pos.le]
            exact pow_lt_pow_left₀ hy' (Real.sqrt_nonneg t) two_ne_zero
          linarith [hs.1]) hsmall
    · push Not at hdt
      simpa only [W, mul_assoc] using hcomb hCb.le (by norm_num : (0 : ℝ) < 8)
        ((le_max_right C_1 C_2).trans (le_max_right _ _))
        (by simpa only [W, mul_assoc] using hB x₀ x t ht_pos hsmall hdt)
        (fun s hs y hy ↦ by
          have hy' : d / 2 < dist x₀ y := by
            simpa [mem_compl_iff, mem_closedBall, dist_comm] using hy
          nlinarith [hs.1, dist_nonneg (x := x₀) (y := x)]) hsmall

/-- Sub-critical / supercritical Duhamel weight convolution bound (`0 < α < 1 + Q / 2`):
`∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ)` is bounded by
`C * t * (1 + t + dist x₀ x ^ 2) ^ (-α)` uniformly in `x₀, x : X` and `t ≥ 0`. -/
theorem exists_integral_duhamel_gaussianKernel_weight_le_of_lt {α : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hα₀ : 0 < α)
    (hαQ : α < 1 + Q / 2) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t ≥ 0,
      ∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-α) := by
  obtain ⟨γ, hγ₀, hγ₁, C_st, hCst, hst⟩ := lintegral_spacetime_weight_le_of_lt hμ hQ hα₀ hαQ
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4))
      (by linarith : 0 ≤ Q / 2 + γ)
  have hCK := hK.C_K_pos; let β : ℝ := 2 * (α - γ)
  simpa only [mul_one] using exists_integral_duhamel_of_inner_bounds hμ hQ hα₀.le hK
    (C_a := C_K * (2 : ℝ) ^ (Q / 2 + γ - 1) * C_st * (4 : ℝ) ^ α)
    (C_b := C_K * (2 : ℝ) ^ (Q / 2 + γ - 1 + β - Q) * C_st * C_e * (4 : ℝ) ^ α)
    (by positivity) (by positivity) (φ := fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    (fun x₀ x t ht hlarge hdt ↦ by
      have htpow := rpow_neg_le_mul ht (by positivity : 0 < 1 + t + dist x₀ x ^ 2)
        (by norm_num : (0 : ℝ) < 4) hα₀.le (by linarith)
      have hsqrt_pow : (Real.sqrt t) ^ (Q - β) = t ^ ((Q - β) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
      have ht_exp : t ^ (-Q / 2) * (t / 2) ^ (1 - γ) * t ^ ((Q - β) / 2) =
          (2 : ℝ) ^ (γ - 1) * t * t ^ (-α) := by
        rw [div_rpow_eq_mul_rpow_neg ht.le zero_le_two, show -(1 - γ) = γ - 1 by ring]
        have hcomb : t ^ (-Q / 2) * t ^ (1 - γ) * t ^ ((Q - β) / 2) = t * t ^ (-α) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht, mul_rpow_eq_rpow_one_add ht]
          congr 1; dsimp [β]; ring
        linear_combination (2 : ℝ) ^ (γ - 1) * hcomb
      have h2_exp : (2 : ℝ) ^ (Q / 2) * (2 : ℝ) ^ (γ - 1) = (2 : ℝ) ^ (Q / 2 + γ - 1) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      refine (setLIntegral_duhamel_lower_ball_le (by positivity)
        (fun s hs y _ ↦ kernel_le_on_lower_half hK hQ ht hs x y)
        (hst x₀ (t / 2) (half_pos ht) (Real.sqrt t) (Real.sqrt_pos.mpr ht))).trans ?_
      rw [hsqrt_pow, mul_one]
      exact ENNReal.ofReal_le_ofReal <| (by
        linear_combination C_K * (2 : ℝ) ^ (Q / 2) * C_st * ht_exp +
          C_K * C_st * t * t ^ (-α) * h2_exp :
        C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) * (C_st * (t / 2) ^ (1 - γ) * t ^ ((Q - β) / 2)) =
          C_K * (2 : ℝ) ^ (Q / 2 + γ - 1) * C_st * t * t ^ (-α)).trans_le <|
        (mul_le_mul_of_nonneg_left htpow
          (by positivity : 0 ≤ C_K * (2 : ℝ) ^ (Q / 2 + γ - 1) * C_st * t)).trans_eq (by ring))
    (fun x₀ x t ht hlarge hdt ↦ by
      let d : ℝ := dist x₀ x
      have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
      have hdpow := rpow_neg_le_mul (sq_pos_of_pos hd_pos) (by positivity : 0 < 1 + t + d ^ 2)
        (by norm_num : (0 : ℝ) < 4) hα₀.le (by linarith)
      have hpow_alg : t ^ (-Q / 2) * (t / 2) ^ (1 - γ) * (d / 2) ^ (Q - β) =
          (2 : ℝ) ^ (γ - 1 + β - Q) * t * (d ^ 2) ^ (-α) * (d ^ 2 / t) ^ (Q / 2 + γ) := by
        rw [div_rpow_eq_mul_rpow_neg ht.le zero_le_two,
          div_rpow_eq_mul_rpow_neg hd_pos.le zero_le_two,
          div_rpow_eq_mul_rpow_neg (sq_nonneg d) ht.le]
        have h2c : (2 : ℝ) ^ (-(1 - γ)) * (2 : ℝ) ^ (-(Q - β)) = (2 : ℝ) ^ (γ - 1 + β - Q) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have htc : t ^ (-Q / 2) * t ^ (1 - γ) = t * t ^ (-(Q / 2 + γ)) := by
          rw [← Real.rpow_add ht, mul_rpow_eq_rpow_one_add ht]; congr 1; ring
        have hdc : d ^ (Q - β) = (d ^ 2) ^ (-α) * (d ^ 2) ^ (Q / 2 + γ) := by
          rw [← Real.rpow_add (sq_pos_of_pos hd_pos), ← Real.rpow_natCast d 2,
            ← Real.rpow_mul hd_pos.le]; congr 1; dsimp [β]; ring
        linear_combination (t ^ (-Q / 2) * t ^ (1 - γ)) * d ^ (Q - β) * h2c +
          (2 : ℝ) ^ (γ - 1 + β - Q) * d ^ (Q - β) * htc +
          (2 : ℝ) ^ (γ - 1 + β - Q) * (t * t ^ (-(Q / 2 + γ))) * hdc
      have h2_comb : (2 : ℝ) ^ (Q / 2) * (2 : ℝ) ^ (γ - 1 + β - Q) =
          (2 : ℝ) ^ (Q / 2 + γ - 1 + β - Q) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      refine (setLIntegral_duhamel_lower_ball_le (by positivity)
        (fun s hs y hy ↦ kernel_le_on_lower_half_ball hK hQ ht hs hy)
        (hst x₀ (t / 2) (half_pos ht) (d / 2) (half_pos hd_pos))).trans ?_
      rw [mul_one]; refine ENNReal.ofReal_le_ofReal ?_
      have heq : C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) * Real.exp (-(c_K / 4) * (d ^ 2 / t)) *
          (C_st * (t / 2) ^ (1 - γ) * (d / 2) ^ (Q - β)) =
          C_K * (2 : ℝ) ^ (Q / 2 + γ - 1 + β - Q) * C_st * t * (d ^ 2) ^ (-α) *
            ((d ^ 2 / t) ^ (Q / 2 + γ) * Real.exp (-(c_K / 4) * (d ^ 2 / t))) := by
        linear_combination
          C_K * (2 : ℝ) ^ (Q / 2) * C_st * Real.exp (-(c_K / 4) * (d ^ 2 / t)) * hpow_alg +
          C_K * C_st * t * (d ^ 2) ^ (-α) *
            ((d ^ 2 / t) ^ (Q / 2 + γ) * Real.exp (-(c_K / 4) * (d ^ 2 / t))) * h2_comb
      rw [heq]
      exact ((mul_le_mul_of_nonneg_left (hCe_le (d ^ 2 / t) (by positivity))
        (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hdpow
          (by positivity : 0 ≤ C_K * (2 : ℝ) ^ (Q / 2 + γ - 1 + β - Q) * C_st * C_e * t)).trans_eq
          (by ring)))

/-- Interval-integral form of the sub-critical / supercritical Duhamel weight convolution bound
(`0 < α < 1 + Q / 2`). -/
theorem exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_lt {α : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hα₀ : 0 < α)
    (hαQ : α < 1 + Q / 2) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-α) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_duhamel_gaussianKernel_weight_le_of_lt hμ hQ hα₀ hαQ hK
  exact ⟨C, hC, fun x₀ x t ht ↦ by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]; exact hbound x₀ x t ht⟩

/-- Critical Duhamel weight convolution bound (`α = 1 + Q / 2`):
`∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2)) ∂μ)` is
bounded by `C * t * (1 + t + dist x₀ x ^ 2) ^ (-(1 + Q / 2)) * Real.log (Real.exp 1 + t)`
uniformly in `x₀, x : X` and `t ≥ 0`. -/
theorem exists_integral_duhamel_gaussianKernel_weight_le_of_eq
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t ≥ 0,
      ∫ s in Ioo 0 t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2)) ∂μ) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-(1 + Q / 2)) * Real.log (Real.exp 1 + t) := by
  let α : ℝ := 1 + Q / 2; have hα_pos : 0 < α := by dsimp [α]; linarith
  obtain ⟨C_st, hCst, hst⟩ := lintegral_spacetime_weight_le_of_eq hμ hQ
  obtain ⟨C_e, hCe, hCe_le⟩ :=
    exists_one_add_rpow_mul_exp_neg_le (div_pos hK.c_K_pos (by norm_num : (0 : ℝ) < 4)) (2 + Q / 2)
  have hCK := hK.C_K_pos
  have hlog_ge : ∀ t > 0, 1 ≤ Real.log (Real.exp 1 + t) := fun t ht ↦ by
    nth_rw 1 [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  exact exists_integral_duhamel_of_inner_bounds hμ hQ hα_pos.le hK
    (C_a := C_K * (2 : ℝ) ^ (Q / 2) * C_st * (4 : ℝ) ^ α)
    (C_b := C_K * (2 : ℝ) ^ (Q / 2 + α) * C_st * C_e)
    (by positivity) (by positivity) (φ := fun t ↦ Real.log (Real.exp 1 + t)) hlog_ge
    (fun x₀ x t ht hlarge hdt ↦ by
      have ht_id : t ^ (-Q / 2) = t * t ^ (-α) := by
        rw [mul_rpow_eq_rpow_one_add ht]; congr 1; dsimp [α]; ring
      have htpow := rpow_neg_le_mul ht (by positivity : 0 < 1 + t + dist x₀ x ^ 2)
        (by norm_num : (0 : ℝ) < 4) hα_pos.le (by linarith)
      have hL_nn : 0 ≤ Real.log (Real.exp 1 + t) := by linarith [hlog_ge t ht]
      refine (setLIntegral_duhamel_lower_ball_le (by positivity)
        (fun s hs y _ ↦ kernel_le_on_lower_half hK hQ ht hs x y)
        (hst x₀ (t / 2) (half_pos ht).le (Real.sqrt t) (Real.sqrt_nonneg t))).trans ?_
      rw [Real.sq_sqrt ht.le, ht_id]
      exact ENNReal.ofReal_le_ofReal <| by
        have := mul_le_mul_of_nonneg_left htpow
          (by positivity : 0 ≤ C_K * (2 : ℝ) ^ (Q / 2) * C_st * t * Real.log (Real.exp 1 + t))
        linarith)
    (fun x₀ x t ht hlarge hdt ↦ by
      let d : ℝ := dist x₀ x; let L : ℝ := Real.log (Real.exp 1 + t); let u : ℝ := d ^ 2 / t
      have hL_ge : 1 ≤ L := hlog_ge t ht; have hL_nn : 0 ≤ L := by linarith
      have hd_pos : 0 < d := by nlinarith [dist_nonneg (x := x₀) (y := x)]
      have hu_pos : 0 < u := div_pos (sq_pos_of_pos hd_pos) ht
      have hut : t * u = d ^ 2 := mul_div_cancel₀ (d ^ 2) ht.ne'
      have ht_id : t ^ (-Q / 2) = t * t ^ (-α) := by
        rw [mul_rpow_eq_rpow_one_add ht]; congr 1; dsimp [α]; ring
      have hlog_le : Real.log (Real.exp 1 + (d / 2) ^ 2) ≤ L * (1 + u) := by
        have h1 : Real.log (Real.exp 1 + (d / 2) ^ 2) ≤ L + Real.log (1 + u) := by
          rw [← Real.log_mul (by linarith [Real.exp_pos 1]) (by linarith)]
          exact Real.log_le_log (by linarith [Real.exp_pos 1, sq_nonneg (d / 2)])
            (by nlinarith [Real.exp_pos 1, mul_pos (Real.exp_pos 1) hu_pos])
        have h2 : Real.log (1 + u) ≤ u := by
          simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
        nlinarith
      have htpow : t ^ (-Q / 2) ≤ (2 : ℝ) ^ α * t * (1 + t + d ^ 2) ^ (-α) * (1 + u) ^ α := by
        have h1 := rpow_neg_le_mul ht (by positivity : 0 < 1 + t + d ^ 2)
          (by positivity : 0 < 2 * (1 + u)) hα_pos.le (by nlinarith)
        rw [Real.mul_rpow zero_le_two (by linarith)] at h1
        rw [ht_id]; exact (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq (by ring)
      have hu_pow : (1 + u) ^ α * (1 + u) = (1 + u) ^ (2 + Q / 2) := by
        rw [mul_comm, mul_rpow_eq_rpow_one_add (by linarith)]; congr 1; dsimp [α]; ring
      have h2_comb : (2 : ℝ) ^ (Q / 2) * (2 : ℝ) ^ α = (2 : ℝ) ^ (Q / 2 + α) :=
        (Real.rpow_add two_pos _ _).symm
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (d / 2) ^ 2) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), sq_nonneg (d / 2)])
      refine (setLIntegral_duhamel_lower_ball_le (by positivity)
        (fun s hs y hy ↦ kernel_le_on_lower_half_ball hK hQ ht hs hy)
        (hst x₀ (t / 2) (half_pos ht).le (d / 2) (half_pos hd_pos).le)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hprod : t ^ (-Q / 2) * Real.log (Real.exp 1 + (d / 2) ^ 2) ≤
          (2 : ℝ) ^ α * t * (1 + t + d ^ 2) ^ (-α) * L * (1 + u) ^ (2 + Q / 2) :=
        (mul_le_mul htpow hlog_le hlog_nn (by positivity)).trans_eq (by rw [← hu_pow]; ring)
      have hstep : C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) * Real.exp (-(c_K / 4) * u) *
          (C_st * Real.log (Real.exp 1 + (d / 2) ^ 2)) ≤
          C_K * (2 : ℝ) ^ (Q / 2 + α) * C_st * t * (1 + t + d ^ 2) ^ (-α) * L *
            ((1 + u) ^ (2 + Q / 2) * Real.exp (-(c_K / 4) * u)) :=
        (by ring : C_K * (2 : ℝ) ^ (Q / 2) * t ^ (-Q / 2) * Real.exp (-(c_K / 4) * u) *
            (C_st * Real.log (Real.exp 1 + (d / 2) ^ 2)) =
          C_K * (2 : ℝ) ^ (Q / 2) * C_st * Real.exp (-(c_K / 4) * u) *
            (t ^ (-Q / 2) * Real.log (Real.exp 1 + (d / 2) ^ 2))).trans_le <|
        (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq <| by
          linear_combination C_K * C_st * Real.exp (-(c_K / 4) * u) * t *
            (1 + t + d ^ 2) ^ (-α) * L * (1 + u) ^ (2 + Q / 2) * h2_comb
      exact hstep.trans <| (mul_le_mul_of_nonneg_left (hCe_le u hu_pos.le)
        (by positivity)).trans_eq (by ring))

/-- Interval-integral form of the critical Duhamel weight convolution bound (`α = 1 + Q / 2`). -/
theorem exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_eq
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ x₀ x : X, ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t, (∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-(1 + Q / 2)) ∂μ) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-(1 + Q / 2)) * Real.log (Real.exp 1 + t) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_duhamel_gaussianKernel_weight_le_of_eq hμ hQ hK
  exact ⟨C, hC, fun x₀ x t ht ↦ by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]; exact hbound x₀ x t ht⟩

end DuhamelBounds

/-! ### 4. General Forcing A Priori Duhamel Estimates -/

section ForcingBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Q M₁ C_K c_K : ℝ} {C_vol : ℝ≥0} {μ : Measure X} {K : ℝ → X → X → ℝ}

/-- Pointwise spatial integrability of `y ↦ K (t - s) x y * F s y` (`0 ≤ s < t`) when `F s` is
measurable and bounded by `M * (1 + s + dist x₀ y ^ 2) ^ (-α)`. -/
theorem integrable_gaussianKernel_mul_forcing {α M : ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hα : 0 ≤ α)
    (x₀ x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {F : ℝ → X → ℝ}
    (hF_meas : Measurable (F s))
    (hF_bdd : ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M) :
    Integrable (fun y ↦ K (t - s) x y * F s y) μ :=
  ((integrable_duhamel_slice hK hα x₀ x hs hst).1.const_mul M).mono'
    ((hK.measurable (t - s) x).mul hF_meas).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_kernel_mul_forcing_le hK hs hst (hF_bdd y))

private lemma abs_integral_kernel_mul_forcing_slice_le {α M : ℝ}
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) (hα : 0 ≤ α)
    (x₀ x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {F : ℝ → X → ℝ}
    (hF_meas : Measurable (F s))
    (hF_bdd : ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M) :
    |∫ y, K (t - s) x y * F s y ∂μ| ≤
      M * ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ := by
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (integrable_gaussianKernel_mul_forcing hK hα x₀ x hs hst hF_meas hF_bdd).abs
      ((integrable_duhamel_slice hK hα x₀ x hs hst).1.const_mul M)
      fun y ↦ abs_kernel_mul_forcing_le hK hs hst (hF_bdd y))

/-- Interval integrability on `0..t` (`0 ≤ t ≤ T`) of the Duhamel forcing integral
`s ↦ ∫ y, K (t - s) x y * F s y ∂μ` for jointly measurable `F` with weighted bound `M` on
`Ico 0 T`. -/
theorem intervalIntegrable_duhamel_gaussianKernel_mul_forcing {α M : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hα : 0 ≤ α) (x₀ x : X) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {F : ℝ → X → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bdd : ∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M) :
    IntervalIntegrable (fun s ↦ ∫ y, K (t - s) x y * F s y ∂μ) volume 0 t := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hsm : StronglyMeasurable (fun s ↦ ∫ y, K (t - s) x y * F s y ∂μ) :=
    ((hK.measurable_sub t x).mul hF_meas).stronglyMeasurable.integral_prod_right'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  refine ((integrableOn_duhamel_gaussianKernel_weight hμ hK hα x₀ x ht).const_mul M).mono'
    hsm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_kernel_mul_forcing_slice_le hK hα x₀ x hs.1.le hs.2
        (hF_meas.comp (measurable_const.prodMk measurable_id))
        (hF_bdd s ⟨hs.1.le, hs.2.trans_le htT⟩))

/-- Pointwise comparison bound for the Duhamel forcing integral on `0..t` (`0 ≤ t ≤ T`):
`|∫ s in 0..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤`
`M * ∫ s in 0..t, ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ`. -/
theorem abs_intervalIntegral_duhamel_gaussianKernel_mul_forcing_le {α M : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hα : 0 ≤ α) (x₀ x : X) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {F : ℝ → X → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bdd : ∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M) :
    |∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤
      M * ∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ := by
  have hint_F := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegrable_duhamel_gaussianKernel_mul_forcing hμ hK hα x₀ x ht htT hF_meas hF_bdd)).abs
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  exact setIntegral_mono_on hint_F
    ((integrableOn_duhamel_gaussianKernel_weight hμ hK hα x₀ x ht).const_mul M)
    measurableSet_Ioo fun s hs ↦
      abs_integral_kernel_mul_forcing_slice_le hK hα x₀ x hs.1.le hs.2
        (hF_meas.comp (measurable_const.prodMk measurable_id))
        (hF_bdd s ⟨hs.1.le, hs.2.trans_le htT⟩)

private lemma duhamel_apriori_of_weight_bound {α β C M G : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K)
    (hα : 0 ≤ α) (hM : 0 ≤ M) {x₀ x : X} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {F : ℝ → X → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bdd : ∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ α * |F s y| ≤ M)
    (hW : ∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * (1 + s + dist x₀ y ^ 2) ^ (-α) ∂μ ≤
      C * G * (1 + t + dist x₀ x ^ 2) ^ (-β)) :
    (1 + t + dist x₀ x ^ 2) ^ β * |∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤
      C * M * G := by
  let W : ℝ := 1 + t + dist x₀ x ^ 2
  have hW_pos : 0 < W := by dsimp [W]; linarith [sq_nonneg (dist x₀ x)]
  have hcancel : W ^ β * W ^ (-β) = 1 := by
    rw [← Real.rpow_add hW_pos, add_neg_cancel, Real.rpow_zero]
  exact (mul_le_mul_of_nonneg_left ((abs_intervalIntegral_duhamel_gaussianKernel_mul_forcing_le
    hμ hK hα x₀ x ht htT hF_meas hF_bdd).trans (mul_le_mul_of_nonneg_left hW hM))
    (by positivity)).trans_eq (by linear_combination C * M * G * hcancel)

/-- Supercritical a priori Duhamel estimate (`0 < κ < Q`, forcing weight `κ / 2 + 1`):
the weighted Duhamel integral is bounded by `C * M` uniformly in `x₀, x : X`, `T`, and
`0 ≤ t ≤ T`. -/
theorem exists_duhamel_apriori_supercritical {κ : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hκ₀ : 0 < κ) (hκQ : κ < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ (x₀ : X) (T M : ℝ), 0 ≤ M →
      ∀ F : ℝ → X → ℝ, Measurable (Function.uncurry F) →
        (∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ (κ / 2 + 1) * |F s y| ≤ M) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : X,
          (1 + t + dist x₀ x ^ 2) ^ (κ / 2) *
            |∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_lt
    hμ (hκ₀.trans hκQ) (by linarith : 0 < κ / 2 + 1) (by linarith : κ / 2 + 1 < 1 + Q / 2) hK
  refine ⟨C, hC, fun x₀ T M hM F hF_meas hF_bdd t ht htT x ↦ ?_⟩
  let W : ℝ := 1 + t + dist x₀ x ^ 2
  have hW : 0 < W := by dsimp [W]; linarith [sq_nonneg (dist x₀ x)]
  simpa only [mul_one] using duhamel_apriori_of_weight_bound hμ hK (by linarith) hM ht htT
    hF_meas hF_bdd (G := 1) (β := κ / 2) <| (hbound x₀ x t ht).trans <| by
      rw [mul_assoc, mul_one]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (show t ≤ W by dsimp [W]; linarith [sq_nonneg (dist x₀ x)])
          (by positivity)).trans_eq <| by rw [mul_rpow_eq_rpow_one_add hW]; congr 1; ring) hC.le

/-- Subcritical a priori Duhamel estimate (`0 ≤ θ < 1`, forcing weight `Q / 2 + θ`):
the weighted Duhamel integral is bounded by `C * M * T ^ (1 - θ)` uniformly in `x₀, x : X`,
`T`, and `0 ≤ t ≤ T`. -/
theorem exists_duhamel_apriori_subcritical {θ : ℝ}
    (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ (x₀ : X) (T M : ℝ), 0 ≤ M →
      ∀ F : ℝ → X → ℝ, Measurable (Function.uncurry F) →
        (∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ (Q / 2 + θ) * |F s y| ≤ M) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : X,
          (1 + t + dist x₀ x ^ 2) ^ (Q / 2) *
            |∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤ C * M * T ^ (1 - θ) := by
  obtain ⟨C, hC, hbound⟩ := exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_lt
    hμ hQ (by linarith : 0 < Q / 2 + θ) (by linarith : Q / 2 + θ < 1 + Q / 2) hK
  refine ⟨C, hC, fun x₀ T M hM F hF_meas hF_bdd t ht htT x ↦ ?_⟩
  let W : ℝ := 1 + t + dist x₀ x ^ 2
  have hW : 0 < W := by dsimp [W]; linarith [sq_nonneg (dist x₀ x)]
  refine duhamel_apriori_of_weight_bound hμ hK (by linarith) hM ht htT hF_meas hF_bdd
    (G := T ^ (1 - θ)) (β := Q / 2) <| (hbound x₀ x t ht).trans <| by
      rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC.le
      rcases ht.eq_or_lt with rfl | ht_pos
      · rw [zero_mul]; exact mul_nonneg (Real.rpow_nonneg htT _) (by positivity)
      · have ht_split : t = t ^ (1 - θ) * t ^ θ := by
          rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
        have hW_comb : W ^ θ * W ^ (-(Q / 2 + θ)) = W ^ (-(Q / 2)) := by
          rw [← Real.rpow_add hW]; congr 1; ring
        have htW : t ≤ W := by dsimp [W]; linarith [sq_nonneg (dist x₀ x)]
        exact (by rw [← ht_split] : t * W ^ (-(Q / 2 + θ)) =
            t ^ (1 - θ) * t ^ θ * W ^ (-(Q / 2 + θ))).trans_le <|
          (mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow ht_pos.le htT (by linarith))
            (Real.rpow_le_rpow ht_pos.le htW hθ₀) (Real.rpow_nonneg ht_pos.le _)
            (Real.rpow_nonneg (ht_pos.le.trans htT) _)) (by positivity)).trans_eq
            (by rw [mul_assoc, hW_comb])

/-- Critical a priori Duhamel estimate (forcing weight `1 + Q / 2`):
the weighted Duhamel integral is bounded by `C * M * Real.log (Real.exp 1 + T)` uniformly in
`x₀, x : X`, `T`, and `0 ≤ t ≤ T`. -/
theorem exists_duhamel_apriori_critical (hμ : IsUpperAhlforsRegularWith Q C_vol μ) (hQ : 0 < Q)
    (hK : HasGaussianKernelUpperBound Q M₁ C_K c_K μ K) :
    ∃ C > 0, ∀ (x₀ : X) (T M : ℝ), 0 ≤ M →
      ∀ F : ℝ → X → ℝ, Measurable (Function.uncurry F) →
        (∀ s ∈ Ico 0 T, ∀ y : X, (1 + s + dist x₀ y ^ 2) ^ (1 + Q / 2) * |F s y| ≤ M) →
        ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x : X,
          (1 + t + dist x₀ x ^ 2) ^ (Q / 2) *
            |∫ s in (0 : ℝ)..t, ∫ y, K (t - s) x y * F s y ∂μ| ≤
            C * M * Real.log (Real.exp 1 + T) := by
  obtain ⟨C, hC, hbound⟩ := exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_eq hμ hQ hK
  refine ⟨C, hC, fun x₀ T M hM F hF_meas hF_bdd t ht htT x ↦ ?_⟩
  let W : ℝ := 1 + t + dist x₀ x ^ 2
  have hW : 0 < W := by dsimp [W]; linarith [sq_nonneg (dist x₀ x)]
  refine duhamel_apriori_of_weight_bound hμ hK (by linarith) hM ht htT hF_meas hF_bdd
    (G := Real.log (Real.exp 1 + T)) (β := Q / 2) <| (hbound x₀ x t ht).trans <| by
      have hdecay : t * W ^ (-(1 + Q / 2)) ≤ W ^ (-(Q / 2)) :=
        (mul_le_mul_of_nonneg_right (show t ≤ W by dsimp [W]; linarith [sq_nonneg (dist x₀ x)])
          (by positivity)).trans_eq <| by rw [mul_rpow_eq_rpow_one_add hW]; congr 1; ring
      have hlog : Real.log (Real.exp 1 + t) ≤ Real.log (Real.exp 1 + T) :=
        Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
      exact (by ring : C * t * W ^ (-(1 + Q / 2)) * Real.log (Real.exp 1 + t) =
          C * (t * W ^ (-(1 + Q / 2)) * Real.log (Real.exp 1 + t))).trans_le <|
        (mul_le_mul_of_nonneg_left (mul_le_mul hdecay hlog
          (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)]))
          (by positivity)) hC.le).trans_eq (by ring)

end ForcingBounds

/-! ### 5. Concrete Real Witnesses and Sharpness of the Critical Logarithm -/

section RealWitnesses

/-- Positive witness: the 1D Euclidean heat kernel on `(ℝ, volume)` (`Q = 1`) satisfies the
critical Duhamel weight bound (`α = 3 / 2`) with logarithmic factor `Real.log (Real.exp 1 + t)`. -/
theorem exists_intervalIntegral_duhamel_heatKernel_real_critical :
    ∃ C > 0, ∀ x₀ x : ℝ, ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t,
        (∫ y : ℝ,
          ((4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(x - y) ^ 2 / (4 * (t - s)))) *
          (1 + s + dist x₀ y ^ 2) ^ (-(3 / 2 : ℝ)) ∂volume) ≤
        C * t * (1 + t + dist x₀ x ^ 2) ^ (-(3 / 2 : ℝ)) * Real.log (Real.exp 1 + t) := by
  simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    exists_intervalIntegral_duhamel_gaussianKernel_weight_le_of_eq
      isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith zero_lt_one
      hasGaussianKernelUpperBound_heatKernel_real

private lemma lintegral_real_duhamel_critical_lower {t : ℝ} (ht : 4 ≤ t) :
    ENNReal.ofReal ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) *
      (3 : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * Real.log (Real.sqrt (t / 2))) ≤
      ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
        (((4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(0 - y) ^ 2 / (4 * (t - s)))) *
        (1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) ∂volume := by
  have ht_pos : 0 < t := by linarith
  let R : ℝ := Real.sqrt (t / 2)
  have hR_gt1 : 1 < R := by dsimp [R]; rw [Real.lt_sqrt zero_le_one]; linarith
  have hK_ge : ∀ s ∈ Ioo 0 (t / 2), ∀ y ∈ Ioo 1 R,
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) ≤
        (4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(0 - y) ^ 2 / (4 * (t - s))) :=
    fun s hs y hy ↦ by
      have hτ : 0 < t - s := by linarith [hs.2]
      have hy_sq : y ^ 2 ≤ t / 2 := by
        have := pow_le_pow_left₀ (by linarith [hy.1]) hy.2.le 2
        rwa [Real.sq_sqrt (by linarith)] at this
      have hpow : (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) ≤
          (4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) ht_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)) (by norm_num)
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(0 - y) ^ 2 / (4 * (t - s))) :=
        Real.exp_le_exp.mpr <| by
          rw [zero_sub, neg_sq, neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
          nlinarith [hs.2]
      exact (by ring :
        (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) =
          ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(1 / 2 : ℝ))).trans_le
        (mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity))
  have hmeas_w : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((1 + p.2 + dist (0 : ℝ) p.1 ^ 2) ^ (-(3 / 2 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp <| (((measurable_const.add measurable_snd).add
      (((continuous_const.dist continuous_id).measurable.comp
        measurable_fst).pow_const 2)).pow_const _)
  have hlog_int : ∫⁻ y in Ioo 1 R, ENNReal.ofReal (y⁻¹) = ENNReal.ofReal (Real.log R) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Icc 1 R) := fun y hy ↦
      (continuousAt_inv₀ (by linarith [hy.1])).continuousWithinAt
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 1 R)] fun y : ℝ ↦ y⁻¹ :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun y hy ↦
        inv_nonneg.mpr (by linarith [hy.1])
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hnn, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_gt1.le,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans hR_gt1), div_one]
  have hinner_y : ∀ y ∈ Ioo 1 R,
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (y⁻¹) ≤
        ∫⁻ s in Ioo 0 (t / 2),
          ENNReal.ofReal ((1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) := fun y hy ↦ by
    have hy_pos : 0 < y := zero_lt_one.trans hy.1
    have hy_sq_le : y ^ 2 ≤ t / 2 := by
      have := pow_le_pow_left₀ hy_pos.le hy.2.le 2; rwa [Real.sq_sqrt (by linarith)] at this
    have hpt : ∀ s ∈ Ioo 0 (y ^ 2),
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * y ^ (-(3 : ℝ))) ≤
          ENNReal.ofReal ((1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) := fun s hs ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show dist (0 : ℝ) y ^ 2 = y ^ 2 by rw [Real.dist_eq, zero_sub, abs_neg, sq_abs]]
      refine (Real.rpow_le_rpow_of_nonpos (by linarith [hs.1, sq_nonneg y])
        (by nlinarith [hy.1, hs.2] : 1 + s + y ^ 2 ≤ 3 * y ^ 2) (by norm_num)).trans_eq' ?_
      rw [Real.mul_rpow (by norm_num) (sq_nonneg y), ← Real.rpow_natCast y 2,
        ← Real.rpow_mul hy_pos.le]; congr 2; norm_num
    refine (by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [← Real.rpow_natCast y 2, mul_assoc, ← Real.rpow_add hy_pos,
        show -(3 : ℝ) + ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] :
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (y⁻¹) =
        ∫⁻ _ in Ioo 0 (y ^ 2),
          ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ)) * y ^ (-(3 : ℝ)))).trans_le
      ((setLIntegral_mono' measurableSet_Ioo hpt).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right hy_sq_le)))
  calc ENNReal.ofReal ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) *
        (3 : ℝ) ^ (-(3 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * Real.log R)
    _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) *
          t ^ (-(1 / 2 : ℝ))) *
        ∫⁻ y in Ioo 1 R, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (y⁻¹) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlog_int,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    _ ≤ ∫⁻ s in Ioo 0 (t / 2), ∫⁻ y in Ioo 1 R,
          ENNReal.ofReal ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) *
            t ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal ((1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) := by
      refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hinner_y) _).trans_eq ?_
      rw [lintegral_lintegral_swap hmeas_w.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
          (((4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(0 - y) ^ 2 / (4 * (t - s)))) *
          (1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) ∂volume :=
      ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦
        setLIntegral_mono' measurableSet_Ioo fun y hy ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK_ge s hs y hy)
            (Real.rpow_nonneg (by linarith [hs.1, sq_nonneg (dist (0 : ℝ) y)]) _))).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith)))).trans
        (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ setLIntegral_le_lintegral _ _)

/-- Sharpness witness: on `(ℝ, volume)` (`Q = 1`), the critical Duhamel weight bound
(`α = 3 / 2`) for the 1D Euclidean heat kernel fails without the `Real.log (Real.exp 1 + t)`
factor. -/
theorem not_exists_intervalIntegral_duhamel_heatKernel_real_critical_without_log :
    ¬ ∃ C > 0, ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t,
        (∫ y : ℝ,
          ((4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(0 - y) ^ 2 / (4 * (t - s)))) *
          (1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ)) ∂volume) ≤
        C * t * (1 + t + dist (0 : ℝ) 0 ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  let K₁ : ℝ → ℝ → ℝ → ℝ := fun τ x y ↦
    (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * τ))
  have hK₁ := hasGaussianKernelUpperBound_heatKernel_real
  have hμ₁ := isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith
  let c₀ : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(3 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let t : ℝ := max 4 (2 * Real.exp (2 * (C / c₀ + 1)))
  have ht4 : 4 ≤ t := le_max_left _ _; have ht_pos : 0 < t := by linarith
  have hlog_gt : C / c₀ < Real.log (Real.sqrt (t / 2)) := by
    have h1 : Real.exp (2 * (C / c₀ + 1)) ≤ t / 2 := by
      have : 2 * Real.exp (2 * (C / c₀ + 1)) ≤ t := le_max_right _ _; linarith
    have h2 := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    rw [Real.log_sqrt (by linarith)]; linarith
  have hlint_upp : ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
      (K₁ (t - s) 0 y * (1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ))) ∂volume ≤
      ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ))) := by
    have hupp : ∫ s in (0 : ℝ)..t,
        (∫ y : ℝ, K₁ (t - s) 0 y * (1 + s + dist (0 : ℝ) y ^ 2) ^ (-(3 / 2 : ℝ)) ∂volume) ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
      refine (hbound t ht_pos.le).trans ?_
      rw [dist_self, sq, mul_zero, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by norm_num)) ht_pos.le).trans_eq <|
          by rw [mul_rpow_eq_rpow_one_add ht_pos]; congr 1; norm_num) hC.le
    rw [← lintegral_ofReal_duhamel_eq hK₁ (by norm_num) (0 : ℝ) (0 : ℝ) t,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_duhamel_gaussianKernel_weight hμ₁ hK₁ (by norm_num) 0 0 ht_pos.le)
        (ae_nonneg_duhamel_weight hK₁ 0 0 t),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le]
    exact ENNReal.ofReal_le_ofReal hupp
  have hreal : c₀ * t ^ (-(1 / 2 : ℝ)) * Real.log (Real.sqrt (t / 2)) ≤ C * t ^ (-(1 / 2 : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((lintegral_real_duhamel_critical_lower ht4).trans hlint_upp)
  have hdiv : c₀ * Real.log (Real.sqrt (t / 2)) ≤ C :=
    le_of_mul_le_mul_right (by linarith : c₀ * Real.log (Real.sqrt (t / 2)) * t ^ (-(1 / 2 : ℝ)) ≤
      C * t ^ (-(1 / 2 : ℝ))) (Real.rpow_pos_of_pos ht_pos _)
  linarith [(div_lt_iff₀ hc₀_pos).mp hlog_gt]

end RealWitnesses

end MeasureTheory

end
