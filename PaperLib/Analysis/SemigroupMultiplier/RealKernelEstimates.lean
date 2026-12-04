/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Real Heat Kernel `L²` Estimates and Polynomial-Tail Doubling Integrals

Real-time integral-kernel infrastructure for self-adjoint semigroups satisfying polynomial volume
doubling `(D)` and upper Gaussian bounds `(UG)`:

* `MeasureTheory.lp_norm_sq_eq_integral`: `‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ` for `f : Lp ℂ 2 μ`.
* `MeasureTheory.realKernelLp`: canonical `Lp ℂ 2 μ` representative of `x ↦ (P t x y : ℂ)`.
* `PaperLib.MeasureTheory.IsSemigroupKernel.semigroupOp_eq_integral_ae`: extension of
  `IsSemigroupKernel` from `L¹(μ) ∩ L²(μ)` to every `v : Lp ℂ 2 μ` without requiring
  `SigmaFinite μ`.
* `PaperLib.MeasureTheory.HasUpperGaussianBound.setLIntegral_sq_kernel_compl_ball_le`,
  `PaperLib.MeasureTheory.HasUpperGaussianBound.setIntegral_sq_kernel_compl_ball_le`,
  `PaperLib.MeasureTheory.HasUpperGaussianBound.integral_sq_kernel_le`,
  `PaperLib.MeasureTheory.HasUpperGaussianBound.norm_sq_realKernelLp_le`: Sikora–Ouhabaz off-ball
  `L²` bound for real heat kernels (`Lemma s21`, preserving the exact exponential constant `c`).
* `MeasureTheory.IsPolyDoublingMeasure.setLIntegral_compl_ball_poly_decay_le`,
  `MeasureTheory.IsPolyDoublingMeasure.setIntegral_compl_ball_poly_decay_le`: polynomial-tail
  doubling integral outside a ball (`Lemma s44`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real
open Filter Metric Set TauCeti PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-- Helper: every `γ ≥ 1` lies in a unique dyadic interval `[2^k, 2^(k+1))`. -/
theorem exists_two_pow_le_lt_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ γ ∧ γ < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, γ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt γ one_lt_two
  set m : ℕ := Nat.find hex
  have hm : γ < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm
    linarith
  refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
  exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))

/-- Squared `L²` norm equals the Bochner integral of the pointwise squared norm. -/
theorem lp_norm_sq_eq_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : Y → ℂ) x‖ ^ 2 ∂μ := by
  have h1 : (⟪f, f⟫_ℂ : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : (⟪f, f⟫_ℂ : ℂ) = ∫ x, ((‖(f : Y → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp [inner_self_eq_norm_sq_to_K])
  have h3 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(f : Y → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← h1, h2, integral_complex_ofReal]
  exact Complex.ofReal_injective h3

/-! ### 1. Real Heat Kernel in `Lp ℂ 2 μ` and Extension to All of `L²(μ)` -/

section RealKernelLp

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- The `Lp ℂ 2 μ` element represented by the slice `x ↦ (P t x y : ℂ)` for `t > 0`. -/
def realKernelLp {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) : Lp ℂ 2 μ :=
  (hUG.memLp_two_kernel hD ht y hm).toLp (fun x ↦ (P t x y : ℂ))

theorem realKernelLp_coe_ae {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) :
    (realKernelLp hD hUG ht y hm : Y → ℂ) =ᵐ[μ] fun x ↦ (P t x y : ℂ) :=
  (hUG.memLp_two_kernel hD ht y hm).coeFn_toLp

theorem inner_realKernelLp {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) (v : Lp ℂ 2 μ) :
    ⟪realKernelLp hD hUG ht y hm, v⟫_ℂ = ∫ x, (P t x y : ℂ) * (v : Y → ℂ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [realKernelLp_coe_ae hD hUG ht y hm] with x hx
  rw [hx, RCLike.inner_apply', starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Approximation of any `v : Lp ℂ 2 μ` by elements of `L¹(μ) ∩ L²(μ)` via Markov level-set
truncation `A_n = {y | 1 / (n + 1) ≤ ‖v y‖}`, requiring no `SigmaFinite μ` hypothesis. -/
private lemma exists_seq_integrable_tendsto_lp (v : Lp ℂ 2 μ) :
    ∃ u : ℕ → Lp ℂ 2 μ,
      (∀ n, Integrable (u n : Y → ℂ) μ) ∧ Tendsto u atTop (𝓝 v) := by
  let v₀ : Y → ℂ := (Lp.aestronglyMeasurable v).mk v
  have hv₀_sm : StronglyMeasurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  have hv₀_ae : (v : Y → ℂ) =ᵐ[μ] v₀ := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hv₀_mem : MemLp v₀ 2 μ := (Lp.memLp v).ae_eq hv₀_ae
  have hv₀_sq : Integrable (fun y ↦ ‖v₀ y‖ ^ 2) μ := hv₀_mem.norm.integrable_sq
  let A : ℕ → Set Y := fun n ↦ {y : Y | 1 / ((n : ℝ) + 1) ≤ ‖v₀ y‖}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_le measurable_const hv₀_sm.measurable.norm
  let uFn : ℕ → Y → ℂ := fun n ↦ (A n).indicator v₀
  have huFn_mem : ∀ n, MemLp (uFn n) 2 μ := fun n ↦
    hv₀_mem.indicator (hA_meas n).nullMeasurableSet
  have huFn_int : ∀ n, Integrable (uFn n) μ := fun n ↦ by
    refine (hv₀_sq.const_mul ((n : ℝ) + 1)).mono'
      (hv₀_sm.indicator (hA_meas n)).aestronglyMeasurable ?_
    refine .of_forall fun y ↦ ?_
    dsimp [uFn]
    by_cases hy : y ∈ A n
    · rw [indicator_of_mem hy]
      have hge : 1 / ((n : ℝ) + 1) ≤ ‖v₀ y‖ := hy
      have hmul : 1 ≤ ((n : ℝ) + 1) * ‖v₀ y‖ := by
        rwa [one_div, inv_le_iff_one_le_mul₀' (by positivity)] at hge
      nlinarith [norm_nonneg (v₀ y)]
    · rw [indicator_of_notMem hy, norm_zero]
      positivity
  let u : ℕ → Lp ℂ 2 μ := fun n ↦ (huFn_mem n).toLp (uFn n)
  refine ⟨u, fun n ↦ (huFn_int n).congr (huFn_mem n).coeFn_toLp.symm, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsq_tend : Tendsto (fun n ↦ ∫ y, ‖uFn n y - v₀ y‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun y ↦ ‖v₀ y‖ ^ 2)
        (F := fun n y ↦ ‖uFn n y - v₀ y‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
        (fun n ↦ (((hv₀_sm.indicator (hA_meas n)).sub hv₀_sm).norm.pow 2).aestronglyMeasurable)
        hv₀_sq
        (fun n ↦ .of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hy : y ∈ A n
          · simp [uFn, hy]
          · simp [uFn, hy])
        (.of_forall fun y ↦ by
          by_cases hy0 : v₀ y = 0
          · have : ∀ n, ‖uFn n y - v₀ y‖ ^ 2 = 0 := fun n ↦ by
              by_cases hy : y ∈ A n <;> simp [uFn, hy, hy0]
            simp [this]
          · have hpos : 0 < ‖v₀ y‖ := norm_pos_iff.mpr hy0
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖v₀ y‖)
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
            have hmem : y ∈ A n := by
              change 1 / ((n : ℝ) + 1) ≤ ‖v₀ y‖
              have hlt : 1 / ‖v₀ y‖ < (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              rw [div_le_iff₀ (by positivity)]
              have := (div_lt_iff₀ hpos).mp hlt
              linarith
            simp [uFn, hmem])
  have hnorm_sq : ∀ n, ‖u n - v‖ ^ 2 = ∫ y, ‖uFn n y - v₀ y‖ ^ 2 ∂μ := fun n ↦ by
    have hdiff_ae : ∀ᵐ y ∂μ, (u n - v : Lp ℂ 2 μ) y = uFn n y - v₀ y := by
      filter_upwards [Lp.coeFn_sub (u n) v, (huFn_mem n).coeFn_toLp, hv₀_ae] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h3]
      exact congrArg (· - v₀ y) h2
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hdiff_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [Metric.tendsto_atTop] at hsq_tend
  obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    ← hnorm_sq n] at h1
  nlinarith [norm_nonneg (u n - v)]

end RealKernelLp

end MeasureTheory

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SemigroupKernelExtension

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Extension of `IsSemigroupKernel` from `L¹(μ) ∩ L²(μ)` to every `v : Lp ℂ 2 μ`, under `(D)` and
`(UG)` (without any `SigmaFinite μ` hypothesis). -/
theorem IsSemigroupKernel.semigroupOp_eq_integral_ae {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) (v : Lp ℂ 2 μ) :
    (semigroupOp E (t : ℂ) v : Y → ℂ) =ᵐ[μ] fun x ↦ ∫ y, (P t x y : ℂ) * (v : Y → ℂ) y ∂μ := by
  obtain ⟨u, hu_int, hu_tend⟩ := exists_seq_integrable_tendsto_lp v
  have hT_tend : Tendsto (fun n ↦ semigroupOp E (t : ℂ) (u n)) atTop
      (𝓝 (semigroupOp E (t : ℂ) v)) :=
    (semigroupOp E (t : ℂ)).continuous.tendsto v |>.comp hu_tend
  have hmeas_tend : TendstoInMeasure μ (fun n x ↦ (semigroupOp E (t : ℂ) (u n) : Y → ℂ) x) atTop
      (fun x ↦ (semigroupOp E (t : ℂ) v : Y → ℂ) x) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have hdist : Tendsto (fun n ↦ ‖semigroupOp E (t : ℂ) (u n) - semigroupOp E (t : ℂ) v‖)
        atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hT_tend
    have heq : (fun n ↦ eLpNorm ((fun x ↦ (semigroupOp E (t : ℂ) (u n) : Y → ℂ) x) -
        fun x ↦ (semigroupOp E (t : ℂ) v : Y → ℂ) x) 2 μ) =
        fun n ↦ ENNReal.ofReal ‖semigroupOp E (t : ℂ) (u n) - semigroupOp E (t : ℂ) v‖ := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    rw [heq]
    simpa using ENNReal.tendsto_ofReal hdist
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hker_eq : ∀ n, (semigroupOp E (t : ℂ) (u n) : Y → ℂ) =ᵐ[μ]
      fun x ↦ ∫ y, (P t x y : ℂ) * (u n : Y → ℂ) y ∂μ := fun n ↦
    hK.ae_eq_integral ht (hu_int n)
  have hker_all : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (semigroupOp E (t : ℂ) (u (ns k)) : Y → ℂ) x =
        ∫ y, (P t x y : ℂ) * (u (ns k) : Y → ℂ) y ∂μ :=
    ae_all_iff.mpr fun k ↦ hker_eq (ns k)
  filter_upwards [hns_ae, hker_all] with x hx_tend hx_eq
  have hpt_tend : Tendsto (fun k ↦ ∫ y, (P t x y : ℂ) * (u (ns k) : Y → ℂ) y ∂μ) atTop
      (𝓝 (∫ y, (P t x y : ℂ) * (v : Y → ℂ) y ∂μ)) := by
    let kx := realKernelLp hD hUG ht x (hK.measurable_left ht x)
    have hsymm : ∀ w : Lp ℂ 2 μ,
        ∫ y, (P t x y : ℂ) * (w : Y → ℂ) y ∂μ = ⟪kx, w⟫_ℂ := fun w ↦ by
      rw [inner_realKernelLp hD hUG ht x (hK.measurable_left ht x) w]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK.symm ht x y])
    simp_rw [hsymm]
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (hu_tend.comp hns_mono.tendsto_atTop)
  have hx_tend' : Tendsto (fun k ↦ ∫ y, (P t x y : ℂ) * (u (ns k) : Y → ℂ) y ∂μ) atTop
      (𝓝 ((semigroupOp E (t : ℂ) v : Y → ℂ) x)) := by
    simpa only [hx_eq] using hx_tend
  exact tendsto_nhds_unique hx_tend' hpt_tend

end SemigroupKernelExtension

/-! ### 2. Real Heat Kernel `L²` Off-Ball Estimate (`Lemma s21`) -/

section LemmaS21

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Exterior-ball `L²` Gaussian decay (`lintegral` form): under `(D)` and `(UG)` with constant `c`,
`∫⁻_{B(y, r)ᶜ} |P_t(x, y)|^2 dμ(x) ≤ C₁ μ(B(y, √t))⁻¹ exp(-r² / (c t))`. -/
theorem HasUpperGaussianBound.setLIntegral_sq_kernel_compl_ball_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C₁ > 0, ∀ t : ℝ, 0 < t → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
      ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal (|P t x y| ^ 2) ∂μ ≤
        ENNReal.ofReal (C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-r ^ 2 / (c * t))) := by
  have hc := hUG.2.1
  obtain ⟨C', hC', htail⟩ := setLIntegral_compl_ball_exp_le hD (c := c / 2) (half_pos hc)
  refine ⟨C ^ 2 * C', by have := hUG.1; positivity, fun t ht y r hr ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.mp (hD.measure_univ_eq_zero_of_ball_eq_zero y hrt h0)]
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) ⊤ with htop | htop
  · have hP0 : ∀ x, P t x y = 0 := fun x ↦ by
      have h1 := hUG.2.2 t ht x y
      rw [htop, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at h1
      exact abs_nonpos_iff.mp h1
    simp [hP0]
  set v : ℝ := (μ (ball y (Real.sqrt t))).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos h0 htop
  have hpt : ∀ x, ENNReal.ofReal (|P t x y| ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * (v⁻¹) ^ 2) *
        ENNReal.ofReal (Real.exp (-(dist y x) ^ 2 / (c / 2 * (Real.sqrt t) ^ 2))) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hUG.2.2 t ht x y) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt ht.le, dist_comm y x]
    congr 2; field_simp [hc.ne', ht.ne']; ring
  calc ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal (|P t x y| ^ 2) ∂μ
    _ ≤ ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal (C ^ 2 * (v⁻¹) ^ 2) *
          ENNReal.ofReal (Real.exp (-(dist y x) ^ 2 / (c / 2 * (Real.sqrt t) ^ 2))) ∂μ :=
      setLIntegral_mono' measurableSet_ball.compl fun x _ ↦ hpt x
    _ = ENNReal.ofReal (C ^ 2 * (v⁻¹) ^ 2) *
          ∫⁻ x in (ball y r)ᶜ,
            ENNReal.ofReal (Real.exp (-(dist y x) ^ 2 / (c / 2 * (Real.sqrt t) ^ 2))) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C ^ 2 * (v⁻¹) ^ 2) *
          (ENNReal.ofReal (C' * Real.exp (-r ^ 2 / (2 * (c / 2) * (Real.sqrt t) ^ 2))) *
            μ (ball y (Real.sqrt t))) :=
      mul_le_mul_right (htail y hrt hr) _
    _ = ENNReal.ofReal (C ^ 2 * C' * v⁻¹ * Real.exp (-r ^ 2 / (c * t))) := by
      have hexp : 2 * (c / 2) * (Real.sqrt t) ^ 2 = c * t := by
        rw [Real.sq_sqrt ht.le]; ring
      rw [hexp, ← ENNReal.ofReal_toReal htop, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [v]; field_simp [hv_pos.ne']

/-- Exterior-ball `L²` Gaussian decay (Bochner integral form): under `(D)` and `(UG)`,
`∫ x in (ball y r)ᶜ, |P t x y| ^ 2 ∂μ ≤ C₁ μ(B(y, √t))⁻¹ exp(-r² / (c t))`. -/
theorem HasUpperGaussianBound.setIntegral_sq_kernel_compl_ball_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C₁ > 0, ∀ t : ℝ, 0 < t → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
      Measurable (fun x ↦ P t x y) →
      ∫ x in (ball y r)ᶜ, |P t x y| ^ 2 ∂μ ≤
        C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-r ^ 2 / (c * t)) := by
  obtain ⟨C₁, hC₁, hlint⟩ := hUG.setLIntegral_sq_kernel_compl_ball_le hD
  refine ⟨C₁, hC₁, fun t ht y r hr hm ↦ ?_⟩
  have hint : Integrable (fun x ↦ |P t x y| ^ 2) μ := by
    have h2 := (hUG.memLp_two_kernel hD ht y hm).norm.integrable_sq
    refine h2.congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [Complex.norm_real, Real.norm_eq_abs]
  have hnn : 0 ≤ C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-r ^ 2 / (c * t)) := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hnn,
    ofReal_integral_eq_lintegral_ofReal hint.integrableOn (.of_forall fun _ ↦ sq_nonneg _)]
  exact hlint t ht y hr

/-- Full `L²` norm bound for a heat kernel under `(D)` and `(UG)`:
`∫ x, |P t x y| ^ 2 ∂μ ≤ C₁ μ(B(y, √t))⁻¹`. -/
theorem HasUpperGaussianBound.integral_sq_kernel_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C₁ > 0, ∀ t : ℝ, 0 < t → ∀ y : Y, Measurable (fun x ↦ P t x y) →
      ∫ x, |P t x y| ^ 2 ∂μ ≤ C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
  obtain ⟨C₁, hC₁, hset⟩ := hUG.setIntegral_sq_kernel_compl_ball_le hD
  refine ⟨C₁, hC₁, fun t ht y hm ↦ ?_⟩
  have hball0 : (ball y (0 : ℝ))ᶜ = univ := by ext x; simp
  simpa [hball0] using hset t ht y (r := 0) le_rfl hm

/-- `Lp ℂ 2 μ` norm-squared bound for `realKernelLp`:
`‖realKernelLp hD hUG ht y hm‖ ^ 2 ≤ C₁ μ(B(y, √t))⁻¹`. -/
theorem HasUpperGaussianBound.norm_sq_realKernelLp_le
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C₁ > 0, ∀ (t : ℝ) (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)),
      ‖realKernelLp hD hUG ht y hm‖ ^ 2 ≤ C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
  obtain ⟨C₁, hC₁, hint⟩ := hUG.integral_sq_kernel_le hD
  refine ⟨C₁, hC₁, fun t ht y hm ↦ ?_⟩
  rw [lp_norm_sq_eq_integral]
  have hcongr : ∫ x, ‖(realKernelLp hD hUG ht y hm : Y → ℂ) x‖ ^ 2 ∂μ = ∫ x, |P t x y| ^ 2 ∂μ :=
    integral_congr_ae <| (realKernelLp_coe_ae hD hUG ht y hm).mono fun x hx ↦ by
      dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs]
  rw [hcongr]
  exact hint t ht y hm

end LemmaS21

end PaperLib.MeasureTheory

/-! ### 3. Polynomial-Tail Doubling Integral (`Lemma s44`) -/

namespace MeasureTheory

section LemmaS44

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Polynomial-tail doubling integral (`lintegral` form): under polynomial volume doubling `(D)`
and `δ > 0`,
`∫⁻_{B(y, r)ᶜ} (1 + √R d(x, y))^(-d - 2δ) dμ(x) ≤ C₁ (1 + r √R)^(-2δ) μ(B(y, 1/√R))`. -/
theorem IsPolyDoublingMeasure.setLIntegral_compl_ball_poly_decay_le
    {d C_d δ : ℝ} (hD : IsPolyDoublingMeasure μ d C_d) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ (y : Y) {R r : ℝ}, 0 < R → 0 ≤ r →
      ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ)) ∂μ ≤
        ENNReal.ofReal (C₁ * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
          μ (ball y (1 / Real.sqrt R)) := by
  set q : ℝ := (2 : ℝ) ^ (-2 * δ)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg two_pos.le _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_nn hq_lt
  set S : ℝ := ∑' k : ℕ, q ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ pow_nonneg hq_nn _
  set C₁ : ℝ := C_d * (1 + (2 : ℝ) ^ d * S)
  have hC₁_pos : 0 < C₁ := by
    have := hD.const_pos
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d
    have : 0 < 1 + (2 : ℝ) ^ d * S := by nlinarith
    positivity
  refine ⟨C₁, hC₁_pos, fun y R r hR hr ↦ ?_⟩
  set sR : ℝ := Real.sqrt R
  have hsR : 0 < sR := Real.sqrt_pos.mpr hR
  set ρ : ℝ := 1 / sR
  have hρ : 0 < ρ := by positivity
  set s : ℝ := r + ρ
  have hs : 0 < s := by linarith
  set w : ℝ := 1 + r * sR
  have hw_ge : 1 ≤ w := by dsimp [w]; nlinarith
  have hw_pos : 0 < w := by linarith
  have hs_eq : s = w * ρ := by
    dsimp [s, w, ρ]; field_simp [hsR.ne']; ring
  let f : Y → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + sR * dist x y) ^ (-d - 2 * δ))
  let B₀ : Set Y := ball y s \ ball y r
  let A : ℕ → Set Y := fun k ↦ ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s)
  have hcover : (ball y r)ᶜ ⊆ B₀ ∪ ⋃ k : ℕ, A k := fun x hx ↦ by
    by_cases hxs : dist x y < s
    · exact Or.inl ⟨hxs, hx⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt_of_one_le ((one_le_div hs).mpr (not_lt.mp hxs))
      exact Or.inr <| mem_iUnion.mpr
        ⟨k, (div_lt_iff₀ hs).mp hk2, by rw [mem_ball, not_lt]; exact (le_div_iff₀ hs).mp hk1⟩
  have hexp_neg : -d - 2 * δ < 0 := by linarith [hD.dim_pos]
  have hB₀ : ∫⁻ x in B₀, f x ∂μ ≤
      ENNReal.ofReal (C_d * w ^ (-2 * δ)) * μ (ball y ρ) := by
    have hpt : ∀ x ∈ B₀, f x ≤ ENNReal.ofReal (w ^ (-d - 2 * δ)) := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : r ≤ dist x y := not_lt.mp (by simpa [mem_ball] using hx.2)
      exact Real.rpow_le_rpow_of_nonpos hw_pos (by dsimp [w]; nlinarith) hexp_neg.le
    have hvol : μ B₀ ≤ ENNReal.ofReal (C_d * w ^ d) * μ (ball y ρ) := by
      refine (measure_mono sdiff_subset).trans ?_
      rw [hs_eq]
      exact hD.measure_ball_mul_le y hρ hw_ge
    calc ∫⁻ x in B₀, f x ∂μ
      _ ≤ ENNReal.ofReal (w ^ (-d - 2 * δ)) * μ B₀ := by
        simpa using setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ENNReal.ofReal (w ^ (-d - 2 * δ)) * (ENNReal.ofReal (C_d * w ^ d) * μ (ball y ρ)) :=
        mul_le_mul_right hvol _
      _ = ENNReal.ofReal (C_d * w ^ (-2 * δ)) * μ (ball y ρ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw_pos.le _)]
        congr 2
        rw [show w ^ (-d - 2 * δ) * (C_d * w ^ d) = C_d * (w ^ (-d - 2 * δ) * w ^ d) by ring,
          ← Real.rpow_add hw_pos, show -d - 2 * δ + d = -2 * δ by ring]
  have hAk : ∀ k : ℕ, ∫⁻ x in A k, f x ∂μ ≤
      ENNReal.ofReal (C_d * (2 : ℝ) ^ d * w ^ (-2 * δ) * q ^ k) * μ (ball y ρ) := fun k ↦ by
    have hpt : ∀ x ∈ A k, f x ≤ ENNReal.ofReal (((2 : ℝ) ^ k * w) ^ (-d - 2 * δ)) := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hge : (2 : ℝ) ^ k * s ≤ dist x y := not_lt.mp (by simpa [mem_ball] using hx.2)
      have hsw : sR * s = w := by rw [hs_eq]; dsimp [ρ]; field_simp [hsR.ne']
      have hbase : (2 : ℝ) ^ k * w ≤ 1 + sR * dist x y := by
        have : sR * ((2 : ℝ) ^ k * s) ≤ sR * dist x y := mul_le_mul_of_nonneg_left hge hsR.le
        rw [show sR * ((2 : ℝ) ^ k * s) = (2 : ℝ) ^ k * (sR * s) by ring, hsw] at this
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp_neg.le
    have hvol : μ (A k) ≤ ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1) * w) ^ d) * μ (ball y ρ) := by
      refine (measure_mono sdiff_subset).trans ?_
      rw [hs_eq, ← mul_assoc]
      have hγ : 1 ≤ (2 : ℝ) ^ (k + 1) * w := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
        nlinarith
      exact hD.measure_ball_mul_le y hρ hγ
    calc ∫⁻ x in A k, f x ∂μ
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * w) ^ (-d - 2 * δ)) * μ (A k) := by
        simpa using setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * w) ^ (-d - 2 * δ)) *
            (ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1) * w) ^ d) * μ (ball y ρ)) :=
        mul_le_mul_right hvol _
      _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ d * w ^ (-2 * δ) * q ^ k) * μ (ball y ρ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 2
        rw [Real.mul_rpow (by positivity) hw_pos.le, Real.mul_rpow (by positivity) hw_pos.le]
        have h2k : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
          rw [pow_succ', Real.mul_rpow two_pos.le (by positivity)]
        have h2c : ((2 : ℝ) ^ k) ^ (-d - 2 * δ) * ((2 : ℝ) ^ k) ^ d = q ^ k := by
          rw [← Real.rpow_add (by positivity), show -d - 2 * δ + d = -2 * δ by ring,
            ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ),
            Real.rpow_mul two_pos.le, Real.rpow_natCast]
        have hwc : w ^ (-d - 2 * δ) * w ^ d = w ^ (-2 * δ) := by
          rw [← Real.rpow_add hw_pos, show -d - 2 * δ + d = -2 * δ by ring]
        calc ((2 : ℝ) ^ k) ^ (-d - 2 * δ) * w ^ (-d - 2 * δ) *
              (C_d * (((2 : ℝ) ^ (k + 1)) ^ d * w ^ d))
          _ = C_d * (2 : ℝ) ^ d * (w ^ (-d - 2 * δ) * w ^ d) *
                (((2 : ℝ) ^ k) ^ (-d - 2 * δ) * ((2 : ℝ) ^ k) ^ d) := by rw [h2k]; ring
          _ = C_d * (2 : ℝ) ^ d * w ^ (-2 * δ) * q ^ k := by rw [h2c, hwc]
  calc ∫⁻ x in (ball y r)ᶜ, f x ∂μ
    _ ≤ ∫⁻ x in B₀ ∪ ⋃ k : ℕ, A k, f x ∂μ := lintegral_mono_set hcover
    _ ≤ ∫⁻ x in B₀, f x ∂μ + ∑' k : ℕ, ∫⁻ x in A k, f x ∂μ :=
      (lintegral_union_le f _ _).trans (add_le_add_right (lintegral_iUnion_le A f) _)
    _ ≤ ENNReal.ofReal (C_d * w ^ (-2 * δ)) * μ (ball y ρ) +
        ∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ d * w ^ (-2 * δ) * q ^ k) * μ (ball y ρ) :=
      add_le_add hB₀ (tsum_le_tsum hAk)
    _ = ENNReal.ofReal (C₁ * w ^ (-2 * δ)) * μ (ball y ρ) := by
      rw [ENNReal.tsum_mul_right, ← add_mul]
      congr 1
      have hterm_nn : ∀ k : ℕ, 0 ≤ C_d * (2 : ℝ) ^ d * w ^ (-2 * δ) * q ^ k := fun _ ↦ by
        have := hD.const_pos.le; positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (hgeom.mul_left _), tsum_mul_left,
        ← ENNReal.ofReal_add (by have := hD.const_pos.le; positivity)
          (by have := hD.const_pos.le; positivity)]
      congr 1; dsimp [C₁, S]; ring

/-- Polynomial-tail doubling integral (Bochner integral form): when `μ (ball y (1 / √R)) ≠ ⊤`,
`∫_{B(y, r)ᶜ} (1 + √R d(x, y))^(-d - 2δ) dμ ≤ C₁ (μ (B(y, 1/√R))).toReal (1 + r √R)^(-2δ)`. -/
theorem IsPolyDoublingMeasure.setIntegral_compl_ball_poly_decay_le
    {d C_d δ : ℝ} (hD : IsPolyDoublingMeasure μ d C_d) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ (y : Y) {R r : ℝ}, 0 < R → 0 ≤ r →
      μ (ball y (1 / Real.sqrt R)) ≠ ⊤ →
      ∫ x in (ball y r)ᶜ, (1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ) ∂μ ≤
        C₁ * (μ (ball y (1 / Real.sqrt R))).toReal * (1 + r * Real.sqrt R) ^ (-2 * δ) := by
  obtain ⟨C₁, hC₁, hlint⟩ := hD.setLIntegral_compl_ball_poly_decay_le hδ
  refine ⟨C₁, hC₁, fun y R r hR hr hfin ↦ ?_⟩
  have hmeas : Measurable fun x : Y ↦ (1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))).rpow_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + Real.sqrt R * dist x y).ne').measurable
  have hpos_rhs : 0 ≤ C₁ * (1 + r * Real.sqrt R) ^ (-2 * δ) := by positivity
  have hbound := hlint y hR hr
  have hint : IntegrableOn (fun x : Y ↦ (1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ))
      (ball y r)ᶜ μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x in (ball y r)ᶜ, ‖(1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ)‖ₑ ∂μ =
        ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-d - 2 * δ)) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [heq]
    exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ C₁ * (μ (ball y (1 / Real.sqrt R))).toReal * (1 + r * Real.sqrt R) ^ (-2 * δ)),
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  refine hbound.trans_eq ?_
  calc ENNReal.ofReal (C₁ * (1 + r * Real.sqrt R) ^ (-2 * δ)) * μ (ball y (1 / Real.sqrt R))
    _ = ENNReal.ofReal (C₁ * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
          ENNReal.ofReal (μ (ball y (1 / Real.sqrt R))).toReal := by
      rw [ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal (C₁ * (μ (ball y (1 / Real.sqrt R))).toReal *
          (1 + r * Real.sqrt R) ^ (-2 * δ)) := by
      rw [← ENNReal.ofReal_mul hpos_rhs]; congr 1; ring

end LemmaS44

end MeasureTheory
