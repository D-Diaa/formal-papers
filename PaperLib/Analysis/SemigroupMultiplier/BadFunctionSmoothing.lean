/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatMaximal

import PaperLib.Analysis.SemigroupMultiplier.RealKernelEstimates
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Shifted Gaussian Maximal Domination and Heat-Smoothed `L²` Regularity

This file establishes the shifted Gaussian kernel domination and uniform `L²` smoothing bound for
sums of heat-smoothed Calderón–Zygmund bad functions `∑_{i ∈ s} P_{r_i²} b_i` on a space of
homogeneous type `(Y, dist, μ)` satisfying polynomial volume doubling `(D)` and upper Gaussian
heat kernel bounds `(UG)`.

## Main declarations

* Shifted Gaussian kernel domination across any point `z ∈ ball y (2 * r)`:
`PaperLib.MeasureTheory.HasUpperGaussianBound.lintegral_abs_mul_enorm_le_maximalFunction_of_dist_lt`
* `MeasureTheory.exists_eLpNorm_sum_semigroupOp_le`: uniform `L²` bound
  `eLpNorm (∑ i ∈ s, P_{r_i²} b_i) 2 μ ≤ C_sm · A · (μ Ω)^{1/2}` for finite pairwise disjoint
  families `E_i ⊆ ball x_i r_i` inside `Ω` with `∫⁻ y in E_i, ‖b_i y‖ₑ ∂μ ≤ A * μ (E_i)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate
open MeasureTheory Metric Set Filter Topology Real TauCeti PaperLib.Spectral PaperLib.MeasureTheory

section BadFunctionSmoothing

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- Shifted Gaussian kernel domination: under `(D)` and `(UG)`, for any `r > 0` and any `y, z : Y`
with `dist y z < 2 * r`,
`∫⁻ x, ENNReal.ofReal |P (r ^ 2) x y| * ‖h x‖ₑ ∂μ ≤ ENNReal.ofReal C_sh * maximalFunction μ h z`. -/
theorem HasUpperGaussianBound.lintegral_abs_mul_enorm_le_maximalFunction_of_dist_lt
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C_sh > 0, ∀ {r : ℝ}, 0 < r → ∀ {y z : Y}, dist y z < 2 * r → ∀ (h : Y → ℂ),
      ∫⁻ x, ENNReal.ofReal |P (r ^ 2) x y| * ‖h x‖ₑ ∂μ ≤
        ENNReal.ofReal C_sh * TauCeti.maximalFunction μ h z := by
  obtain ⟨C', hC', hswap⟩ := hUG.swap_ball hD
  have hc_pos : 0 < c := hUG.2.1
  set C_shift : ℝ := C' * Real.exp (2 / c)
  have hCshift_pos : 0 < C_shift := by positivity
  let Q : ℝ → Y → Y → ℝ := fun t u v ↦
    C_shift * (μ (ball v (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist u v) ^ 2 / (4 * c * t))
  have hUG_Q : HasUpperGaussianBound μ Q C_shift (4 * c) := by
    refine ⟨hCshift_pos, by positivity, fun t _ u v ↦ ?_⟩
    rw [abs_of_nonneg (by dsimp [Q]; positivity)]
  obtain ⟨C_m, hCm, hdom_Q⟩ := hUG_Q.lintegral_abs_mul_enorm_le_maximalFunction hD
  refine ⟨C_m, hCm, fun {r} hr {y z} hyz h ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpt : ∀ x : Y, |P (r ^ 2) x y| ≤ |Q (r ^ 2) z x| := fun x ↦ by
    have hP_le := hswap (r ^ 2) hr2 x y
    rw [Real.sqrt_sq hr.le] at hP_le
    have hQ_nn : 0 ≤ Q (r ^ 2) z x := by dsimp [Q]; positivity
    rw [abs_of_nonneg hQ_nn]
    dsimp only [Q]
    rw [Real.sqrt_sq hr.le]
    have htri : (dist z x) ^ 2 / 2 - (2 * r) ^ 2 ≤ (dist x y) ^ 2 := by
      have h1 : dist z x ≤ dist x y + dist y z := by
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ = dist x y + dist y z := by rw [dist_comm z y, dist_comm y x, add_comm]
      have h2 : dist z x ≤ dist x y + 2 * r := h1.trans (by linarith)
      have hsq : (dist z x) ^ 2 ≤ (dist x y + 2 * r) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h2 2
      have hsq2 : (dist x y + 2 * r) ^ 2 ≤ 2 * (dist x y) ^ 2 + 2 * (2 * r) ^ 2 := by
        nlinarith [sq_nonneg (dist x y - 2 * r)]
      linarith
    have hexp : Real.exp (-(dist x y) ^ 2 / (2 * c * r ^ 2)) ≤
        Real.exp (2 / c) * Real.exp (-(dist z x) ^ 2 / (4 * c * r ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hden : 0 < 2 * c * r ^ 2 := by positivity
      have hrew : 2 / c + -(dist z x) ^ 2 / (4 * c * r ^ 2) =
          -((dist z x) ^ 2 / 2 - (2 * r) ^ 2) / (2 * c * r ^ 2) := by
        field_simp [hc_pos.ne', hr.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (neg_le_neg htri) hden.le
    calc |P (r ^ 2) x y|
        ≤ C' * (μ (ball x r)).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (2 * c * r ^ 2)) := hP_le
      _ ≤ C' * (μ (ball x r)).toReal⁻¹ *
            (Real.exp (2 / c) * Real.exp (-(dist z x) ^ 2 / (4 * c * r ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_shift * (μ (ball x r)).toReal⁻¹ * Real.exp (-(dist z x) ^ 2 / (4 * c * r ^ 2)) := by
          dsimp [C_shift]; ring
  exact (lintegral_mono fun x ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpt x)) _).trans
    (hdom_Q (r ^ 2) hr2 h z)

end PaperLib.MeasureTheory

namespace MeasureTheory

/-- **Uniform `L²` bound for finite sums of heat-smoothed bad functions**: under `(D)`, `(UG)`,
and `IsSemigroupKernel`, for any finite collection of pairwise disjoint measurable sets
`E_i ⊆ ball x_i r_i` (`r_i > 0`) inside a set `Ω` and bad pieces `b_i : Lp ℂ 2 μ` supported a.e.
in `E_i` with `∫⁻ y in E_i, ‖b_i y‖ₑ ∂μ ≤ A * μ (E_i)`, the sum `∑_{i ∈ s} P_{r_i²} b_i`
satisfies `eLpNorm (∑ i ∈ s, P_{r_i²} b_i) 2 μ ≤ ENNReal.ofReal C_sm * A * (μ Ω) ^ (1 / 2)`. -/
theorem exists_eLpNorm_sum_semigroupOp_le [TopologicalSpace.SeparableSpace Y]
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) :
    ∃ C_sm > 0, ∀ {ι : Type*} (s : Finset ι) (x : ι → Y) (r : ι → ℝ) (Eset : ι → Set Y)
      (b : ι → Lp ℂ 2 μ) (Ω : Set Y) (A : ℝ≥0∞),
      (∀ i ∈ s, 0 < r i) →
      (∀ i ∈ s, MeasurableSet (Eset i)) →
      (∀ i ∈ s, Eset i ⊆ ball (x i) (r i)) →
      (∀ i ∈ s, Eset i ⊆ Ω) →
      Set.PairwiseDisjoint (s : Set ι) Eset →
      (∀ i ∈ s, ∀ᵐ y ∂μ, y ∉ Eset i → (b i : Y → ℂ) y = 0) →
      (∀ i ∈ s, ∫⁻ y in Eset i, ‖(b i : Y → ℂ) y‖ₑ ∂μ ≤ A * μ (Eset i)) →
      eLpNorm ((∑ i ∈ s, semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i) : Lp ℂ 2 μ) : Y → ℂ) 2 μ ≤
        ENNReal.ofReal C_sm * A * (μ Ω) ^ (1 / (2 : ℝ)) := by
  obtain ⟨C_sh, hCsh, hshift⟩ := hUG.lintegral_abs_mul_enorm_le_maximalFunction_of_dist_lt hD
  have hdbl := hD.isDoublingMeasureWith
  set D₀ : ℝ≥0 := (Real.toNNReal (C_d * (2 : ℝ) ^ d)) ^ 2
  have hD₀_pos : 0 < (D₀ : ℝ) := by
    have h1 : 0 < C_d * (2 : ℝ) ^ d := mul_pos hD.const_pos (Real.rpow_pos_of_pos two_pos d)
    change 0 < (max (C_d * (2 : ℝ) ^ d) 0) ^ 2
    rw [max_eq_left h1.le]; positivity
  set C_hl2 : ℝ := Real.sqrt (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1) * (D₀ : ℝ) ^ 3)
  have hChl2_pos : 0 < C_hl2 := by
    have : 0 < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos two_pos 2
    exact Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_sh * C_hl2, mul_pos hCsh hChl2_pos,
    fun {ι} s x r Eset b Ω A hr hEmeas hEball hEΩ hEdisj hbsupp hbavg ↦ ?_⟩
  by_cases hs : s = ∅
  · subst hs
    rw [Finset.sum_empty, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
    exact zero_le
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  by_cases htop : μ (ball (x i₀) (r i₀)) = ⊤
  · -- Degenerate infinite-ball case: `P_{r_i²} = 0`, so every `semigroupOp E (r_i²) (b i) = 0`.
    have hsum0 : (∑ i ∈ s, semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i) : Lp ℂ 2 μ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_top : μ (ball (x i) (r i)) = ⊤ :=
        (hD.measure_ball_eq_top_iff (x i₀) (x i) (hr i₀ hi₀) (hr i hi)).mp htop
      refine Lp.ext ?_
      filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG (sq_pos_of_pos (hr i hi)) (b i),
        Lp.coeFn_zero ℂ 2 μ] with u hu1 hu2
      rw [hu1, hu2, Pi.zero_apply]
      refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
      have hv_top : μ (ball v (r i)) = ⊤ :=
        (hD.measure_ball_eq_top_iff (x i) v (hr i hi) (hr i hi)).mp hi_top
      have hP0 : P ((r i) ^ 2) u v = 0 := by
        have h1 := hUG.2.2 ((r i) ^ 2) (sq_pos_of_pos (hr i hi)) u v
        rw [Real.sqrt_sq (hr i hi).le, hv_top, ENNReal.toReal_top, inv_zero, mul_zero,
          zero_mul] at h1
        exact abs_nonpos_iff.mp h1
      simp [hP0]
    rw [hsum0, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]; exact zero_le
  have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top (x i₀) (hr i₀ hi₀) htop
  -- Use `L²` duality against bounded functions `g` of finite-measure support.
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (q' := 2) h2ne fun g t hμt hgs hgtop ↦ ?_
  set S_op : Lp ℂ 2 μ := ∑ i ∈ s, semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i)
  have hpair_le : ‖∫ u, ⟪(S_op : Y → ℂ) u, g u⟫_ℂ ∂μ‖ₑ ≤
      ∑ i ∈ s, ∫⁻ v in Eset i, (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) *
        ‖(b i : Y → ℂ) v‖ₑ ∂μ := by
    have hpt_ae : ∀ᵐ u ∂μ, ‖⟪(S_op : Y → ℂ) u, g u⟫_ℂ‖ₑ ≤
        ∑ i ∈ s, (∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ ∂μ) * ‖g u‖ₑ := by
      have hfin_ae : ∀ᵐ u ∂μ, ∀ i ∈ s,
          (semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i) : Y → ℂ) u =
            ∫ v, (P ((r i) ^ 2) u v : ℂ) * (b i : Y → ℂ) v ∂μ :=
        (ae_ball_iff s.countable_toSet).mpr fun i hi ↦
          hK.semigroupOp_eq_integral_ae hD hUG (sq_pos_of_pos (hr i hi)) (b i)
      filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ semigroupOp E (((r i) ^ 2 : ℝ) : ℂ) (b i)),
        hfin_ae] with u hsum hker
      rw [hsum, Finset.sum_apply, RCLike.inner_apply, eNorm_mul, RCLike.eNorm_conj,
        mul_comm (‖_‖ₑ), ← Finset.sum_mul]
      gcongr
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [hker i hi]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun v ↦ by
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]))
    calc ‖∫ u, ⟪(S_op : Y → ℂ) u, g u⟫_ℂ ∂μ‖ₑ
        ≤ ∫⁻ u, ‖⟪(S_op : Y → ℂ) u, g u⟫_ℂ‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u, ∑ i ∈ s,
            (∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ ∂μ) * ‖g u‖ₑ ∂μ :=
          lintegral_mono_ae hpt_ae
      _ = ∑ i ∈ s, ∫⁻ u,
            (∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ ∂μ) * ‖g u‖ₑ ∂μ := by
          refine lintegral_finsetSum' s fun i hi ↦ ?_
          have hPmeas : Measurable (Function.uncurry fun u v ↦
              ENNReal.ofReal |P ((r i) ^ 2) u v|) :=
            (continuous_abs.measurable.comp
              (hK.measurable_uncurry (sq_pos_of_pos (hr i hi)))).ennreal_ofReal
          have hinner_meas : AEMeasurable (fun u ↦
              ∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ ∂μ) μ :=
            AEMeasurable.lintegral_prod_right'
              (hPmeas.aemeasurable.mul (Lp.aestronglyMeasurable (b i)).eNorm.comp_snd)
          exact hinner_meas.mul hgtop.aestronglyMeasurable.eNorm
      _ = ∑ i ∈ s, ∫⁻ v in Eset i,
            (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) * ‖(b i : Y → ℂ) v‖ₑ ∂μ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hPmeas : Measurable (Function.uncurry fun u v ↦
              ENNReal.ofReal |P ((r i) ^ 2) u v|) :=
            (continuous_abs.measurable.comp
              (hK.measurable_uncurry (sq_pos_of_pos (hr i hi)))).ennreal_ofReal
          have hprod : AEMeasurable (fun p : Y × Y ↦
              ENNReal.ofReal |P ((r i) ^ 2) p.1 p.2| * ‖(b i : Y → ℂ) p.2‖ₑ * ‖g p.1‖ₑ)
              (μ.prod μ) :=
            (hPmeas.aemeasurable.mul (Lp.aestronglyMeasurable (b i)).eNorm.comp_snd).mul
              hgtop.aestronglyMeasurable.eNorm.comp_fst
          have h1 : ∀ u, (∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ ∂μ) *
              ‖g u‖ₑ =
              ∫⁻ v, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ * ‖g u‖ₑ ∂μ := fun u ↦
            (lintegral_mul_const' _ _ eNorm_ne_top).symm
          simp_rw [h1]
          rw [lintegral_lintegral_swap hprod]
          have h2 : ∀ v, ∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖(b i : Y → ℂ) v‖ₑ *
              ‖g u‖ₑ ∂μ =
              (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) * ‖(b i : Y → ℂ) v‖ₑ :=
            fun v ↦ by
              rw [← lintegral_mul_const' _ _ eNorm_ne_top]
              exact lintegral_congr fun u ↦ by ring
          simp_rw [h2]
          rw [← lintegral_indicator (hEmeas i hi)]
          refine lintegral_congr_ae ((hbsupp i hi).mono fun v hv ↦ ?_)
          by_cases hmem : v ∈ Eset i
          · simp [hmem]
          · simp [hmem, hv hmem]
  -- Bound each `i`-th term by `ENNReal.ofReal C_sh * A * ∫⁻ z in Eset i, maximalFunction μ g z ∂μ`.
  have hterm : ∀ i ∈ s,
      ∫⁻ v in Eset i, (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) *
          ‖(b i : Y → ℂ) v‖ₑ ∂μ ≤
        ENNReal.ofReal C_sh * A * ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := fun i hi ↦ by
    rcases eq_or_ne (μ (Eset i)) 0 with hE0 | hE0
    · rw [Measure.restrict_eq_zero.mpr hE0, lintegral_zero_measure]; exact zero_le
    have hEtop : μ (Eset i) ≠ ⊤ := by
      have hi_top : μ (ball (x i) (r i)) ≠ ⊤ :=
        mt (hD.measure_ball_eq_top_iff (x i₀) (x i) (hr i₀ hi₀) (hr i hi)).mpr htop
      exact ne_top_of_le_ne_top hi_top (measure_mono (hEball i hi))
    -- For every `v ∈ Eset i` and `z ∈ Eset i`, `dist v z < 2 * r i`, so the inner integral is
    -- bounded by `ENNReal.ofReal C_sh * maximalFunction μ g z`.
    have hinf : ∀ v ∈ Eset i,
        ∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ ≤
          ENNReal.ofReal C_sh * (μ (Eset i))⁻¹ *
            ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := fun v hv ↦ by
      have hpt : ∀ z ∈ Eset i,
          ∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ ≤
            ENNReal.ofReal C_sh * TauCeti.maximalFunction μ g z := fun z hz ↦ by
        have hdvz : dist v z < 2 * r i := by
          have hv' : dist v (x i) < r i := hEball i hi hv
          have hz' : dist z (x i) < r i := hEball i hi hz
          calc dist v z ≤ dist v (x i) + dist (x i) z := dist_triangle v (x i) z
            _ = dist v (x i) + dist z (x i) := by rw [dist_comm (x i) z]
            _ < r i + r i := add_lt_add hv' hz'
            _ = 2 * r i := by ring
        exact hshift (hr i hi) hdvz g
      have hmul_le : μ (Eset i) * (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) ≤
          ENNReal.ofReal C_sh * ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := by
        calc μ (Eset i) * (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ)
            = ∫⁻ _ in Eset i, (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) ∂μ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ z in Eset i, ENNReal.ofReal C_sh * TauCeti.maximalFunction μ g z ∂μ :=
              setLIntegral_mono' (hEmeas i hi) hpt
          _ = ENNReal.ofReal C_sh * ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc ∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ
          = (μ (Eset i))⁻¹ * (μ (Eset i) *
              (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hE0 hEtop, one_mul]
        _ ≤ (μ (Eset i))⁻¹ * (ENNReal.ofReal C_sh *
              ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ) := mul_le_mul_right hmul_le _
        _ = ENNReal.ofReal C_sh * (μ (Eset i))⁻¹ *
              ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := by ring
    calc ∫⁻ v in Eset i, (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) *
            ‖(b i : Y → ℂ) v‖ₑ ∂μ
        ≤ ∫⁻ v in Eset i, (ENNReal.ofReal C_sh * (μ (Eset i))⁻¹ *
            ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ) * ‖(b i : Y → ℂ) v‖ₑ ∂μ :=
          setLIntegral_mono' (hEmeas i hi) fun v hv ↦ mul_le_mul_left (hinf v hv) _
      _ = ENNReal.ofReal C_sh * (μ (Eset i))⁻¹ *
            (∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ) *
            ∫⁻ v in Eset i, ‖(b i : Y → ℂ) v‖ₑ ∂μ := by
          have hM_meas : Measurable (TauCeti.maximalFunction μ g) :=
            hdbl.measurable_maximalFunction hgtop.aestronglyMeasurable.eNorm
          have h2le : eLpNorm (TauCeti.maximalFunction μ g) 2 μ ≤
              (ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) / ((2 : ℝ) - 1)) *
                (D₀ : ℝ≥0∞) ^ 3) ^ (1 / (2 : ℝ)) * eLpNorm g 2 μ := by
            have := hdbl.eLpNorm_maximalFunction_le hgtop.aestronglyMeasurable.eNorm
              (p := 2) (by norm_num) (by norm_num)
            simpa only [ENNReal.toReal_ofNat] using this
          have hg2_fin : eLpNorm g 2 μ < ⊤ :=
            (hgtop.mono_exponent_of_measure_support_ne_top hgs hμt le_top).eLpNorm_lt_top
          have hM2_fin : eLpNorm (TauCeti.maximalFunction μ g) 2 μ < ⊤ :=
            h2le.trans_lt (ENNReal.mul_lt_top
              (ENNReal.rpow_lt_top_of_nonneg (by positivity)
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                  (ENNReal.pow_ne_top ENNReal.coe_ne_top))) hg2_fin)
          have hM_int_fin : ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ < ⊤ := by
            have hcs : ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ ≤
                (∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
                  (μ (Eset i)) ^ (1 / (2 : ℝ)) := by
              have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Eset i))
                (p := 2) (q := 2) (g := fun _ ↦ (1 : ℝ≥0∞)) Real.HolderConjugate.two_two
                hM_meas.aemeasurable aemeasurable_const
              simpa [one_div, setLIntegral_const] using h
            have h1 : (∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ^ (2 : ℝ) ∂μ) ^
                (1 / (2 : ℝ)) ≤ eLpNorm (TauCeti.maximalFunction μ g) 2 μ := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                hM_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
              simp only [eNorm_eq_self]
              exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
            exact hcs.trans_lt (ENNReal.mul_lt_top (h1.trans_lt hM2_fin)
              (ENNReal.rpow_lt_top_of_nonneg (by positivity) hEtop))
          exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hE0)) hM_int_fin.ne)
      _ ≤ ENNReal.ofReal C_sh * (μ (Eset i))⁻¹ *
            (∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ) * (A * μ (Eset i)) :=
          mul_le_mul_right (hbavg i hi) _
      _ = ENNReal.ofReal C_sh * A * (∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ) *
            ((μ (Eset i))⁻¹ * μ (Eset i)) := by ring
      _ = ENNReal.ofReal C_sh * A * ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := by
          rw [ENNReal.inv_mul_cancel hE0 hEtop, mul_one]
  -- Sum over disjoint `Eset i ⊆ Ω`, apply Cauchy–Schwarz and `L²` maximal bound.
  have hM_meas : Measurable (TauCeti.maximalFunction μ g) :=
    hdbl.measurable_maximalFunction hgtop.aestronglyMeasurable.eNorm
  have hdisj_sum : ∑ i ∈ s, ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ ≤
      ∫⁻ z in Ω, TauCeti.maximalFunction μ g z ∂μ := by
    rw [← lintegral_biUnion_finset hEdisj (fun i hi ↦ hEmeas i hi)]
    exact lintegral_mono_set (iUnion₂_subset hEΩ)
  have hcs : ∫⁻ z in Ω, TauCeti.maximalFunction μ g z ∂μ ≤
      eLpNorm (TauCeti.maximalFunction μ g) 2 μ * (μ Ω) ^ (1 / (2 : ℝ)) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict Ω) (p := 2) (q := 2)
      (g := fun _ ↦ (1 : ℝ≥0∞)) Real.HolderConjugate.two_two hM_meas.aemeasurable
      aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] at h
    refine h.trans (mul_le_mul_left ?_ _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hM_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    simp only [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  have hM2 : eLpNorm (TauCeti.maximalFunction μ g) 2 μ ≤ ENNReal.ofReal C_hl2 * eLpNorm g 2 μ := by
    have h2 := hdbl.eLpNorm_maximalFunction_le hgtop.aestronglyMeasurable.eNorm
      (p := 2) (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at h2
    refine h2.trans_eq ?_
    congr 1
    rw [show (D₀ : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((D₀ : ℝ) ^ 3) by
          rw [ENNReal.ofReal_pow D₀.coe_nonneg, ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul (by
        have : 0 < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos two_pos 2; positivity),
      ENNReal.ofReal_rpow_of_pos (by
        have : 0 < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos two_pos 2; positivity)]
    dsimp only [C_hl2]
    rw [Real.sqrt_eq_rpow]
  calc ‖∫ u, ⟪(S_op : Y → ℂ) u, g u⟫_ℂ ∂μ‖ₑ
      ≤ ∑ i ∈ s, ∫⁻ v in Eset i, (∫⁻ u, ENNReal.ofReal |P ((r i) ^ 2) u v| * ‖g u‖ₑ ∂μ) *
          ‖(b i : Y → ℂ) v‖ₑ ∂μ := hpair_le
    _ ≤ ∑ i ∈ s, ENNReal.ofReal C_sh * A *
          ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal C_sh * A * ∑ i ∈ s, ∫⁻ z in Eset i, TauCeti.maximalFunction μ g z ∂μ := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal C_sh * A * ∫⁻ z in Ω, TauCeti.maximalFunction μ g z ∂μ :=
        mul_le_mul_right hdisj_sum _
    _ ≤ ENNReal.ofReal C_sh * A *
          (eLpNorm (TauCeti.maximalFunction μ g) 2 μ * (μ Ω) ^ (1 / (2 : ℝ))) :=
        mul_le_mul_right hcs _
    _ ≤ ENNReal.ofReal C_sh * A *
          (ENNReal.ofReal C_hl2 * eLpNorm g 2 μ * (μ Ω) ^ (1 / (2 : ℝ))) := by gcongr
    _ = ENNReal.ofReal (C_sh * C_hl2) * A * (μ Ω) ^ (1 / (2 : ℝ)) * eLpNorm g 2 μ := by
        rw [ENNReal.ofReal_mul hCsh.le]; ring

end MeasureTheory

end BadFunctionSmoothing
