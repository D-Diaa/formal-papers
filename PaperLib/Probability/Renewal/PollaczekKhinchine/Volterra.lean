module

public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.IntegratedTail.Basic

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.StrongLaw

/-!
# Defective Volterra Renewal Equation and Step-Space Survival Analysis

This module establishes the step-space defective Volterra renewal equation, contraction uniqueness,
iterated-Volterra Neumann series representation, negative-drift strong law, and zero-reserve
survival formula for `ProbabilityTheory.ruinStepSurv` and `ProbabilityTheory.ruinStepWalk`:

1. **Defective Volterra renewal equation**: integrating the one-step survival identity of
   `ProbabilityTheory.ruinStepSurv` via Fubini kernels yields
   `ruinStepSurv lam μU c u = ruinStepSurv lam μU c 0 + claimLoadRatio lam μU c *
     ∫ s in Set.Ioc 0 u, ruinStepSurv lam μU c (u - s) * integratedTailDensity μU s` for `0 ≤ u`.
2. **Contraction uniqueness and iterated-Volterra series**: any two measurable bounded solutions of
   a defective Volterra equation with factor `0 ≤ ρ < 1` and sub-probability kernel `k` agree on
   `[0, ∞)`, identifying `ruinStepSurv lam μU c u` with
   `ruinStepSurv lam μU c 0 * ∑' n : ℕ, claimLoadRatio lam μU c ^ n * iteratedVolterraCum μU n u`.
3. **Negative-drift strong law and zero-reserve survival**: under `claimLoadRatio lam μU c < 1`,
   `ruinStepWalk c z` diverges almost surely to `atBot`, forcing `ruinStepSurv lam μU c u → 1` as
   `u → ∞` and hence `ruinStepSurv lam μU c 0 = 1 - claimLoadRatio lam μU c`.

## Main declarations

* `ProbabilityTheory.ruinStepSurv_eq_volterra`: defective Volterra renewal equation for
  `ProbabilityTheory.ruinStepSurv`.
* `ProbabilityTheory.volterra_contraction_unique`: contraction uniqueness for bounded measurable
  solutions of defective Volterra renewal equations on `[0, ∞)`.
* `ProbabilityTheory.ruinStepSurv_eq_mul_tsum_iteratedVolterraCum`: iterated-Volterra series
  representation of `ProbabilityTheory.ruinStepSurv` under net profit.
* `ProbabilityTheory.ae_tendsto_ruinStepWalk_atBot`: almost-sure divergence of
  `ProbabilityTheory.ruinStepWalk` to `atBot` under net profit.
* `ProbabilityTheory.ruinStepSurv_zero_eq_one_sub_load`: zero-reserve step-space survival formula
  `ruinStepSurv lam μU c 0 = 1 - claimLoadRatio lam μU c`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

open PaperLib.MeasureTheory.Measure

/-! ### Defective Volterra equation, contraction uniqueness, and zero-reserve survival -/

section Volterra

private lemma summable_pow_mul_of_bounds {ρ : ℝ} {a : ℕ → ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) :
    Summable fun n : ℕ ↦ ρ ^ n * a n :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hρ₀ n) (ha0 n))
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ n) (ha1 n))
    (summable_geometric_of_lt_one hρ₀ hρ₁)

private lemma measurable_ite_nonneg {f : ℝ → ℝ} (hf0 : ∀ v ≥ 0, 0 ≤ f v)
    (hmono : MonotoneOn f (Set.Ici 0)) :
    Measurable fun v : ℝ ↦ if 0 ≤ v then f v else 0 :=
  Monotone.measurable fun _ _ h12 ↦ by
    split_ifs with h1 h2 h2
    · exact hmono h1 h2 h12
    · exact (h2 (h1.trans h12)).elim
    · exact hf0 _ h2
    · exact le_rfl

private lemma ruinStepSurv_conv_props {lam c : ℝ} {μU : Measure ℝ} [IsProbabilityMeasure μU]
    (hlam : 0 < lam) :
    (∀ v, Integrable (fun y ↦ ruinStepSurv lam μU c (v - y)) μU) ∧
    (∀ v, 0 ≤ (∫ y, ruinStepSurv lam μU c (v - y) ∂μU) ∧
      (∫ y, ruinStepSurv lam μU c (v - y) ∂μU) ≤ 1) ∧
    Monotone (fun v ↦ ∫ y, ruinStepSurv lam μU c (v - y) ∂μU) := by
  have hφ_mono := monotone_ruinStepSurv lam μU hlam c
  have hφ_b := ruinStepSurv_bounds hlam μU c
  have hg_int : ∀ v, Integrable (fun y ↦ ruinStepSurv lam μU c (v - y)) μU := fun v ↦
    (integrable_const (1 : ℝ)).mono'
      ((hφ_mono.measurable.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_b _).1]; exact (hφ_b _).2)
  exact ⟨hg_int, fun v ↦ ⟨integral_nonneg fun _ ↦ (hφ_b _).1,
      (integral_mono (hg_int v) (integrable_const 1) fun _ ↦ (hφ_b _).2).trans (by simp)⟩,
    fun _ _ h12 ↦ integral_mono (hg_int _) (hg_int _) fun _ ↦ hφ_mono (by linarith)⟩

private lemma ruinStepSurv_sub_zero_eq {lam c u : ℝ} {μU : Measure ℝ} [IsProbabilityMeasure μU]
    (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u) :
    ruinStepSurv lam μU c u - ruinStepSurv lam μU c 0 =
      (lam / c) * ((∫ v in Set.Ioc 0 u, ruinStepSurv lam μU c v) -
        ∫ v in Set.Ioc 0 u, ∫ y, ruinStepSurv lam μU c (v - y) ∂μU) := by
  set φ := ruinStepSurv lam μU c
  set α := lam / c
  have hαpos : 0 < α := div_pos hlam hc
  obtain ⟨_, hg_b, hg_mono⟩ := ruinStepSurv_conv_props (c := c) (μU := μU) hlam
  let g : ℝ → ℝ := fun v ↦ ∫ y, φ (v - y) ∂μU
  let _ : Fact (volume (Set.Ioc (0 : ℝ) u) < ⊤) := ⟨measure_Ioc_lt_top⟩
  let ν_u : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) u)
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K₁ : ℝ → ℝ → ℝ := fun v w ↦
    if v ∈ Set.Ioc 0 u ∧ v < w then α * Real.exp (α * v) * (Real.exp (-α * w) * g w) else 0
  have hK₁_meas : Measurable (Function.uncurry K₁) :=
    Measurable.ite ((measurableSet_Ioc.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
      ((((measurable_fst.const_mul α).exp.const_mul α).mul
        (((measurable_snd.const_mul (-α)).exp).mul (hg_mono.measurable.comp measurable_snd))))
      measurable_const
  have hK₁_int : Integrable (Function.uncurry K₁) (ν_u.prod ν_pos) :=
    (Integrable.mul_prod (integrable_const (α * Real.exp (α * u)))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαpos) 0)).mono' hK₁_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, K₁]; split_ifs with hvw
        · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (hg_b p.2).1))]
          exact mul_le_mul (by gcongr; exact hvw.1.2)
            (mul_le_of_le_one_right (by positivity) (hg_b p.2).2)
            (mul_nonneg (by positivity) (hg_b p.2).1) (by positivity)
        · rw [norm_zero]; positivity)
  have h_swap1 := integral_integral_swap hK₁_int
  have h_lhs1 : (∫ v, ∫ w, K₁ v w ∂ν_pos ∂ν_u) = ∫ v in Set.Ioc 0 u, φ v :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi v).indicator fun w ↦
            α * Real.exp (α * v) * (Real.exp (-α * w) * g w))
            (fun w _ ↦ by simp [K₁, hv.1, hv.2, indicator]),
        setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hv.1.le), integral_const_mul]
      exact (ruinStepSurv_one_step hlam hc hv.1.le).symm
  have h_eg_int : IntegrableOn (fun w ↦ Real.exp (-α * w) * g w) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαpos) 0).mono'
      (((by fun_prop : Measurable fun w ↦ Real.exp (-α * w)).mul
        hg_mono.measurable).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_b w).1)]
        exact mul_le_of_le_one_right (by positivity) (hg_b w).2)
  have h_exp : ∀ {b : ℝ}, 0 ≤ b →
      (∫ v in Set.Ioc (0 : ℝ) b, α * Real.exp (α * v)) = Real.exp (α * b) - 1 := fun hb ↦ by
    rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
      TauCeti.integral_exp_mul hαpos.ne', mul_zero, Real.exp_zero, mul_div_cancel₀ _ hαpos.ne']
  have h_rhs1 : α * (∫ w, ∫ v, K₁ v w ∂ν_u ∂ν_pos) =
      α * (∫ w in Set.Ioc 0 u, g w) + φ u - φ 0 := by
    have h_split := Set.Ioc_union_Ioi_eq_Ioi hu
    have h_w_int : IntegrableOn (fun w ↦ ∫ v, K₁ v w ∂ν_u) (Set.Ioi 0) :=
      hK₁_int.integral_prod_right
    rw [show (∫ w, ∫ v, K₁ v w ∂ν_u ∂ν_pos) =
          ∫ w in Set.Ioc 0 u ∪ Set.Ioi u, ∫ v, K₁ v w ∂ν_u by rw [h_split],
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (h_w_int.mono_set Set.Ioc_subset_Ioi_self) (h_w_int.mono_set (Set.Ioi_subset_Ioi hu))]
    have h_part1 : (∫ w in Set.Ioc 0 u, ∫ v, K₁ v w ∂ν_u) =
        (∫ w in Set.Ioc 0 u, g w) - ∫ w in Set.Ioc 0 u, Real.exp (-α * w) * g w := by
      rw [← integral_sub (hg_mono.intervalIntegrable (a := 0) (b := u)).1
        (h_eg_int.mono_set Set.Ioc_subset_Ioi_self)]
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioc (g := (Set.Ioo 0 w).indicator fun v ↦
            (α * Real.exp (α * v)) * (Real.exp (-α * w) * g w))
            (fun v hv ↦ by simp [K₁, hv.1, hv.2, indicator]),
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hw.2)),
        ← integral_Ioc_eq_integral_Ioo, integral_mul_const, h_exp hw.1.le]
      linear_combination g w * (by rw [← Real.exp_add]; simp :
        Real.exp (α * w) * Real.exp (-α * w) = 1)
    have h_part2 : (∫ w in Set.Ioi u, ∫ v, K₁ v w ∂ν_u) =
        (Real.exp (α * u) - 1) * ∫ w in Set.Ioi u, Real.exp (-α * w) * g w := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun v ↦
              (α * Real.exp (α * v)) * (Real.exp (-α * w) * g w))
              (fun v hv ↦ ite_eq_left ⟨hv, hv.2.trans_lt hw⟩),
          integral_mul_const, h_exp hu]
    have h_tot_eg := (setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h_eg_int.mono_set Set.Ioc_subset_Ioi_self)
      (h_eg_int.mono_set (Set.Ioi_subset_Ioi hu))).symm.trans (by rw [h_split])
    have hφ0 : φ 0 = α * ∫ w in Set.Ioi 0, Real.exp (-α * w) * g w := by
      simpa only [mul_zero, Real.exp_zero, mul_one] using
        ruinStepSurv_one_step (μU := μU) hlam hc le_rfl
    rw [h_part1, h_part2]; nlinarith [h_tot_eg, ruinStepSurv_one_step (μU := μU) hlam hc hu, hφ0]
  rw [h_lhs1] at h_swap1; linarith [h_rhs1, congrArg (α * ·) h_swap1]

/-- **Step-space defective Volterra renewal equation**: for a probability measure `μU` on `ℝ`
supported on `[0, ∞)` (`μU (Set.Iio 0) = 0`) with finite first moment
`Integrable (fun x : ℝ ↦ |x|) μU` and positive mean `0 < ∫ x, x ∂μU`, and parameters `0 < lam`,
`0 < c`, the step-space survival function `ruinStepSurv lam μU c` satisfies
`ruinStepSurv lam μU c u = ruinStepSurv lam μU c 0 + claimLoadRatio lam μU c *
  ∫ s in Set.Ioc 0 u, ruinStepSurv lam μU c (u - s) * integratedTailDensity μU s`
for every `0 ≤ u`. -/
theorem ruinStepSurv_eq_volterra {lam c u : ℝ} {μU : Measure ℝ} [IsProbabilityMeasure μU]
    (h_supp : μU (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μU)
    (h_pos : 0 < ∫ x, x ∂μU) (hlam : 0 < lam) (hc : 0 < c) (hu : 0 ≤ u) :
    ruinStepSurv lam μU c u = ruinStepSurv lam μU c 0 +
      claimLoadRatio lam μU c *
        ∫ s in Set.Ioc 0 u, ruinStepSurv lam μU c (u - s) * integratedTailDensity μU s := by
  set φ := ruinStepSurv lam μU c
  set α := lam / c
  have hφ_mono : Monotone φ := monotone_ruinStepSurv lam μU hlam c
  have hφ_b : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1 := ruinStepSurv_bounds hlam μU c
  obtain ⟨hg_int, _, hg_mono⟩ := ruinStepSurv_conv_props (c := c) (μU := μU) hlam
  let g : ℝ → ℝ := fun v ↦ ∫ y, φ (v - y) ∂μU
  let _ : Fact (volume (Set.Ioc (0 : ℝ) u) < ⊤) := ⟨measure_Ioc_lt_top⟩
  let ν_u : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) u)
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have h_step1 : φ u - φ 0 = α * ((∫ v in Set.Ioc 0 u, φ v) - ∫ v in Set.Ioc 0 u, g v) :=
    ruinStepSurv_sub_zero_eq hlam hc hu
  let K₂ : ℝ → ℝ → ℝ := fun v y ↦ φ v - φ (v - y)
  have hK₂_int : Integrable (Function.uncurry K₂) (ν_u.prod μU) :=
    (integrable_const (2 : ℝ)).mono'
      (((hφ_mono.measurable.comp measurable_fst).sub
        (hφ_mono.measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, K₂]; rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hφ_b p.1).1, (hφ_b (p.1 - p.2)).2],
          by linarith [(hφ_b p.1).2, (hφ_b (p.1 - p.2)).1]⟩)
  have h_swap2 := integral_integral_swap hK₂_int
  have h_lhs2 : (∫ v, ∫ y, K₂ v y ∂μU ∂ν_u) =
      (∫ v in Set.Ioc 0 u, φ v) - ∫ v in Set.Ioc 0 u, g v := by
    simp_rw [show ∀ v, ∫ y, K₂ v y ∂μU = φ v - g v from fun v ↦ by
      dsimp only [K₂]; rw [integral_sub (integrable_const _) (hg_int v), integral_const,
        probReal_univ, one_smul]]
    exact integral_sub (hφ_mono.intervalIntegrable (a := 0) (b := u)).1
      (hg_mono.intervalIntegrable (a := 0) (b := u)).1
  let K₃ : ℝ → ℝ → ℝ := fun s y ↦ (Set.Ioi s).indicator (fun _ ↦ φ (u - s)) y
  have hK₃_m : Measurable (Function.uncurry K₃) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hφ_mono.measurable.comp (measurable_const.sub measurable_fst)) measurable_const
  have hK₃_int : Integrable (Function.uncurry K₃) (ν_pos.prod μU) := by
    rw [integrable_prod_iff hK₃_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s ↦ (integrable_const (φ (u - s))).indicator measurableSet_Ioi,
      (integrableOn_Ioi_measureReal_Ioi h_int 0).mono'
        hK₃_m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)⟩
    dsimp only [Function.uncurry]
    rw [show (fun y ↦ ‖K₃ s y‖) = (Set.Ioi s).indicator (fun _ ↦ φ (u - s)) by
        ext y; by_cases h : y ∈ Set.Ioi s <;> simp [K₃, h, Real.norm_of_nonneg (hφ_b _).1],
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hφ_b _).1)]
    exact mul_le_of_le_one_right measureReal_nonneg (hφ_b _).2
  have h_y_eq : (fun y ↦ ∫ v, K₂ v y ∂ν_u) =ᵐ[μU] fun y ↦ ∫ s, K₃ s y ∂ν_pos := by
    filter_upwards [(by simpa [ae_iff, Set.Iio_def] using h_supp : ∀ᵐ y ∂μU, 0 ≤ y)] with y hy
    have hφ_sub_mono : Monotone fun v ↦ φ (v - y) := fun _ _ hab ↦ hφ_mono (by linarith)
    rw [show (∫ v, K₂ v y ∂ν_u) = ∫ v in (0 : ℝ)..u, (φ v - φ (v - y)) from
        (intervalIntegral.integral_of_le hu).symm,
      intervalIntegral.integral_sub hφ_mono.intervalIntegrable hφ_sub_mono.intervalIntegrable,
      show (∫ s, K₃ s y ∂ν_pos) = ∫ s in Set.Ioi 0, K₃ s y from rfl,
      setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 y).indicator fun s ↦ φ (u - s))
        (fun s hs ↦ by simp [K₃, indicator, Set.mem_Ioi.mp hs]),
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_comp_sub_left φ u, intervalIntegral.integral_comp_sub_right φ y,
      sub_zero, zero_sub]
    have hz : (∫ w in (-y)..(0 : ℝ), φ w) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ))
        fun w hw ↦ ruinStepSurv_of_neg lam μU c hw.2).trans (integral_zero _ _)
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := -y) (b := 0) (c := u - y) hφ_mono.intervalIntegrable hφ_mono.intervalIntegrable,
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := 0) (b := u - y) (c := u) hφ_mono.intervalIntegrable hφ_mono.intervalIntegrable]
  have h_swap3 := (integral_congr_ae h_y_eq).trans (integral_integral_swap hK₃_int).symm
  have h_rhs3 : (∫ s, ∫ y, K₃ s y ∂μU ∂ν_pos) =
      ∫ s in Set.Ioc 0 u, φ (u - s) * μU.real (Set.Ioi s) := by
    have h_fn_int : IntegrableOn (fun s ↦ φ (u - s) * μU.real (Set.Ioi s)) (Set.Ioi 0) :=
      (integrableOn_Ioi_measureReal_Ioi h_int 0).mono'
        (((hφ_mono.measurable.comp (measurable_const.sub measurable_id)).mul
          ((Antitone.measurable fun _ _ h ↦ measure_mono
            (Set.Ioi_subset_Ioi h)).ennreal_toReal)).aestronglyMeasurable)
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hφ_b _).1 measureReal_nonneg)]
          exact mul_le_of_le_one_left measureReal_nonneg (hφ_b _).2)
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ φ (u - s) * μU.real (Set.Ioi s))
        fun s _ ↦ by
          dsimp only [K₃]
          rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm],
      ← Set.Ioc_union_Ioi_eq_Ioi hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (h_fn_int.mono_set Set.Ioc_subset_Ioi_self)
        (h_fn_int.mono_set (Set.Ioi_subset_Ioi hu)),
      (setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun s (hs : u < s) ↦ by
        dsimp only [φ]; rw [ruinStepSurv_of_neg lam μU c (by linarith), zero_mul]).trans
        (integral_zero _ _), add_zero]
  rw [h_lhs2, h_swap3, h_rhs3] at h_swap2; rw [h_swap2] at h_step1
  have h_scale : α * (∫ s in Set.Ioc 0 u, φ (u - s) * μU.real (Set.Ioi s)) =
      claimLoadRatio lam μU c * ∫ s in Set.Ioc 0 u, φ (u - s) * integratedTailDensity μU s := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [claimLoadRatio_apply, integratedTailDensity_of_pos hs.1 (measure_lt_top μU _) h_pos]
      dsimp only [α]; field_simp [hc.ne', h_pos.ne']
  linarith [h_step1, h_scale]

/-- **Contraction uniqueness for defective Volterra renewal equations**: given `0 ≤ ρ < 1` and a
measurable nonnegative Lebesgue-integrable kernel `k : ℝ → ℝ` with `∫ x, k x ≤ 1`, any two
measurable functions `f₁, f₂ : ℝ → ℝ` bounded on `[0, ∞)` by `B` that both satisfy
`f u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f (u - s) * k s` for all `0 ≤ u` agree everywhere on
`[0, ∞)`. -/
theorem volterra_contraction_unique {c₀ ρ B : ℝ} {k f₁ f₂ : ℝ → ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hk_m : Measurable k)
    (hk_nn : ∀ x, 0 ≤ k x) (hk_int : Integrable k volume) (hk_le : ∫ x, k x ≤ 1)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_b : ∀ u ≥ 0, |f₁ u| ≤ B) (hf₂_b : ∀ u ≥ 0, |f₂ u| ≤ B)
    (hf₁_eq : ∀ u ≥ 0, f₁ u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f₁ (u - s) * k s)
    (hf₂_eq : ∀ u ≥ 0, f₂ u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f₂ (u - s) * k s) :
    ∀ u ≥ 0, f₁ u = f₂ u := by
  let d : ℝ → ℝ := fun u ↦ |f₁ u - f₂ u|
  have hd_bdd : BddAbove (d '' Set.Ici 0) := ⟨2 * B, fun _ ⟨u, hu, h⟩ ↦
    h ▸ (abs_sub _ _).trans (by linarith [hf₁_b u hu, hf₂_b u hu])⟩
  set M := sSup (d '' Set.Ici 0)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_csSup hd_bdd ⟨0, le_rfl, rfl⟩)
  have h_prod_int : ∀ g : ℝ → ℝ, Measurable g → (∀ u ≥ 0, |g u| ≤ B) → ∀ u ≥ 0,
      IntegrableOn (fun s ↦ g (u - s) * k s) (Set.Ioc 0 u) := fun g hg_m hg_b u _ ↦
    (hk_int.integrableOn.const_mul B).mono'
      (((hg_m.comp (measurable_const.sub measurable_id)).mul hk_m).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hk_nn s)]
          exact mul_le_mul_of_nonneg_right (hg_b _ (sub_nonneg.mpr hs.2)) (hk_nn s))
  have hM_le : M ≤ ρ * M := by
    refine csSup_le (Set.nonempty_Ici.image d) ?_
    rintro _ ⟨u, hu : 0 ≤ u, rfl⟩
    have hi1 := h_prod_int f₁ hf₁_m hf₁_b u hu
    have hi2 := h_prod_int f₂ hf₂_m hf₂_b u hu
    have h_sub : f₁ u - f₂ u = ρ * ∫ s in Set.Ioc 0 u, (f₁ (u - s) - f₂ (u - s)) * k s := by
      have h_int_sub := integral_sub hi1 hi2; simp_rw [← sub_mul] at h_int_sub
      linarith [hf₁_eq u hu, hf₂_eq u hu, congrArg (ρ * ·) h_int_sub]
    calc |f₁ u - f₂ u|
        = ρ * |∫ s in Set.Ioc 0 u, (f₁ (u - s) - f₂ (u - s)) * k s| := by
          rw [h_sub, abs_mul, abs_of_nonneg hρ₀]
      _ ≤ ρ * ∫ s in Set.Ioc 0 u, |(f₁ (u - s) - f₂ (u - s)) * k s| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hρ₀
      _ ≤ ρ * ∫ s in Set.Ioc 0 u, M * k s :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on
            (by simpa only [IntegrableOn, Pi.sub_apply, Real.norm_eq_abs, sub_mul] using
              (hi1.sub hi2).norm)
            (hk_int.integrableOn.const_mul M) measurableSet_Ioc fun s hs ↦ by
              rw [abs_mul, abs_of_nonneg (hk_nn s)]
              exact mul_le_mul_of_nonneg_right
                (le_csSup hd_bdd ⟨u - s, sub_nonneg.mpr hs.2, rfl⟩) (hk_nn s)) hρ₀
      _ = ρ * M * ∫ s in Set.Ioc 0 u, k s := by rw [integral_const_mul, mul_assoc]
      _ ≤ ρ * M * 1 := mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hk_int (ae_of_all _ hk_nn)).trans hk_le) (mul_nonneg hρ₀ hM_nn)
      _ = ρ * M := mul_one _
  exact fun u hu ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
    ((by nlinarith : M = 0) ▸ le_csSup hd_bdd ⟨u, hu, rfl⟩))

/-- **Iterated-Volterra series representation for step-space survival**: under the net-profit
condition `claimLoadRatio lam μU c < 1` with `μU (Set.Iio 0) = 0`,
`Integrable (fun x : ℝ ↦ |x|) μU`, `0 < ∫ x, x ∂μU`, `0 < lam`, and `0 < c`, for every `0 ≤ u`,
`ruinStepSurv lam μU c u = ruinStepSurv lam μU c 0 *
  ∑' n : ℕ, claimLoadRatio lam μU c ^ n * iteratedVolterraCum μU n u`. -/
theorem ruinStepSurv_eq_mul_tsum_iteratedVolterraCum {lam c : ℝ} {μU : Measure ℝ}
    [IsProbabilityMeasure μU] (h_supp : μU (Set.Iio 0) = 0)
    (h_int : Integrable (fun x : ℝ ↦ |x|) μU) (h_pos : 0 < ∫ x, x ∂μU)
    (hlam : 0 < lam) (hc : 0 < c) (h_net : claimLoadRatio lam μU c < 1) {u : ℝ} (hu : 0 ≤ u) :
    ruinStepSurv lam μU c u = ruinStepSurv lam μU c 0 *
      ∑' n : ℕ, claimLoadRatio lam μU c ^ n * iteratedVolterraCum μU n u := by
  set ρ := claimLoadRatio lam μU c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have hk_nn := integratedTailDensity_nonneg μU
  have hk_int := integrable_integratedTailDensity h_int
  have hk_one := integral_integratedTailDensity h_supp h_int h_pos
  have h_sum : ∀ v ≥ 0, Summable fun n : ℕ ↦ ρ ^ n * iteratedVolterraCum μU n v := fun v hv ↦
    summable_pow_mul_of_bounds hρ₀ h_net
      (fun n ↦ μU.iteratedVolterraCum_nonneg h_supp h_int h_pos n hv)
      (fun n ↦ μU.iteratedVolterraCum_le_one h_supp h_int h_pos n hv)
  let H_clamped : ℝ → ℝ := fun v ↦
    if 0 ≤ v then ∑' n : ℕ, ρ ^ n * iteratedVolterraCum μU n v else 0
  have h_tsum_nn : ∀ v ≥ 0, 0 ≤ ∑' n : ℕ, ρ ^ n * iteratedVolterraCum μU n v := fun v hv ↦
    tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hρ₀ n)
      (μU.iteratedVolterraCum_nonneg h_supp h_int h_pos n hv)
  have hH_le : ∀ v ≥ 0, H_clamped v ≤ (1 - ρ)⁻¹ := fun v hv ↦ by
    dsimp only [H_clamped]; rw [ite_eq_left hv, ← tsum_geometric_of_lt_one hρ₀ h_net]
    exact (h_sum v hv).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ n)
        (μU.iteratedVolterraCum_le_one h_supp h_int h_pos n hv))
      (summable_geometric_of_lt_one hρ₀ h_net)
  have hH_m : Measurable H_clamped := measurable_ite_nonneg h_tsum_nn fun _ h1 _ h2 h12 ↦
    (h_sum _ h1).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (μU.monotoneOn_iteratedVolterraCum h_supp h_int h_pos n h1 h2 h12) (pow_nonneg hρ₀ n))
      (h_sum _ h2)
  have hH_vol : ∀ v ≥ 0, H_clamped v =
      1 + ρ * ∫ s in Set.Ioc 0 v, H_clamped (v - s) * integratedTailDensity μU s := fun v hv ↦ by
    dsimp only [H_clamped]
    rw [ite_eq_left hv, (h_sum v hv).tsum_eq_zero_add, pow_zero,
      iteratedVolterraCum_zero_of_nonneg μU hv, mul_one]
    congr 1
    let F : ℕ → ℝ → ℝ := fun n s ↦
      ρ ^ n * ((if 0 ≤ v - s then iteratedVolterraCum μU n (v - s) else 0) *
        integratedTailDensity μU s)
    let ν_v := volume.restrict (Set.Ioc 0 v)
    have hF_bound : ∀ n, ∀ s ∈ Set.Ioc 0 v, ‖F n s‖ ≤ ρ ^ n * integratedTailDensity μU s :=
      fun n s hs ↦ by
        have hsv : 0 ≤ v - s := sub_nonneg.mpr hs.2
        dsimp only [F]
        rw [ite_eq_left hsv, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ₀ n)
          (mul_nonneg (μU.iteratedVolterraCum_nonneg h_supp h_int h_pos n hsv) (hk_nn s)))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hk_nn s)
          (μU.iteratedVolterraCum_le_one h_supp h_int h_pos n hsv)) (pow_nonneg hρ₀ n)
    have hF_int : ∀ n : ℕ, Integrable (F n) ν_v := fun n ↦
      (hk_int.integrableOn.const_mul (ρ ^ n)).mono'
        ((((measurable_ite_nonneg (fun _ h ↦ μU.iteratedVolterraCum_nonneg h_supp h_int h_pos n h)
          (μU.monotoneOn_iteratedVolterraCum h_supp h_int h_pos n)).comp
            (measurable_const.sub measurable_id)).mul
          (measurable_integratedTailDensity μU)).const_mul _).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hF_bound n s hs)
    have hF_norm_sum : Summable fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂ν_v :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        calc (∫ s, ‖F n s‖ ∂ν_v)
            ≤ ∫ s in Set.Ioc 0 v, ρ ^ n * integratedTailDensity μU s :=
              setIntegral_mono_on (hF_int n).norm (hk_int.integrableOn.const_mul _)
                measurableSet_Ioc (hF_bound n)
          _ = ρ ^ n * ∫ s in Set.Ioc 0 v, integratedTailDensity μU s := integral_const_mul _ _
          _ ≤ ρ ^ n * 1 := mul_le_mul_of_nonneg_left
              ((setIntegral_le_integral hk_int (ae_of_all _ hk_nn)).trans hk_one.le)
              (pow_nonneg hρ₀ n)
          _ = ρ ^ n := mul_one _) (summable_geometric_of_lt_one hρ₀ h_net)
    rw [show (∑' n : ℕ, ρ ^ (n + 1) * iteratedVolterraCum μU (n + 1) v) =
        ρ * ∑' n : ℕ, ∫ s, F n s ∂ν_v by
          rw [← tsum_mul_left]
          exact tsum_congr fun n ↦ by
            rw [pow_succ', mul_assoc, iteratedVolterraCum_succ, ← integral_const_mul]
            exact congrArg (ρ * ·) <| setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              dsimp only [F]; rw [ite_eq_left (sub_nonneg.mpr hs.2)],
      ← (integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm]
    exact congrArg (ρ * ·) <| setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hsv : 0 ≤ v - s := sub_nonneg.mpr hs.2
      rw [ite_eq_left hsv, ← tsum_mul_right]
      exact tsum_congr fun n ↦ by dsimp only [F]; rw [ite_eq_left hsv]; ring
  set c₀ := ruinStepSurv lam μU c 0
  have hc₀_b := ruinStepSurv_bounds hlam μU c 0
  simpa [H_clamped, hu] using volterra_contraction_unique hρ₀ h_net (B := max 1 ((1 - ρ)⁻¹))
    (measurable_integratedTailDensity μU) hk_nn hk_int hk_one.le
    (monotone_ruinStepSurv lam μU hlam c).measurable (hH_m.const_mul c₀)
    (fun v _ ↦ (abs_of_nonneg (ruinStepSurv_bounds hlam μU c v).1).trans_le
      ((ruinStepSurv_bounds hlam μU c v).2.trans (le_max_left _ _)))
    (fun v hv ↦ by
      have hH0 : 0 ≤ H_clamped v := by simpa [H_clamped, hv] using h_tsum_nn v hv
      rw [abs_mul, abs_of_nonneg hc₀_b.1, abs_of_nonneg hH0]
      exact (mul_le_of_le_one_left hH0 hc₀_b.2).trans ((hH_le v hv).trans (le_max_right _ _)))
    (fun v hv ↦ ruinStepSurv_eq_volterra h_supp h_int h_pos hlam hc hv)
    (fun v hv ↦ by
      rw [show (∫ s in Set.Ioc 0 v, c₀ * H_clamped (v - s) * integratedTailDensity μU s) =
          c₀ * ∫ s in Set.Ioc 0 v, H_clamped (v - s) * integratedTailDensity μU s by
            simp_rw [mul_assoc]; exact integral_const_mul _ _,
        show c₀ * H_clamped v = c₀ * (1 + ρ * ∫ s in Set.Ioc 0 v,
          H_clamped (v - s) * integratedTailDensity μU s) from congrArg (c₀ * ·) (hH_vol v hv)]
      dsimp only [c₀]; ring)
    u hu

/-- **Negative-drift strong law for `ruinStepWalk`**: for a probability measure `μU` on `ℝ` with
`Integrable (fun x : ℝ ↦ |x|) μU` and parameters `0 < lam`, `0 < c` satisfying the net-profit
condition `claimLoadRatio lam μU c < 1`, the step-space net-loss random walk `ruinStepWalk c z`
diverges to `-∞` (`atBot`) almost surely under `ruinStepMeasure lam μU`. -/
theorem ae_tendsto_ruinStepWalk_atBot {lam c : ℝ} {μU : Measure ℝ}
    [IsProbabilityMeasure μU] (h_int : Integrable (fun x : ℝ ↦ |x|) μU)
    (hlam : 0 < lam) (hc : 0 < c) (h_net : claimLoadRatio lam μU c < 1) :
    ∀ᵐ z ∂ruinStepMeasure lam μU, Tendsto (ruinStepWalk c z) atTop atBot := by
  rw [ruinStepMeasure_def]
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let P₀ := (expMeasure lam).prod μU
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.2) P₀ :=
    measurePreserving_snd.hasLaw.integrable_fun_comp <|
      (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa [Real.norm_eq_abs] using h_int)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ c * p.1) P₀ :=
    (measurePreserving_fst.hasLaw.integrable_fun_comp <| by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1).const_mul c
  have h_mean_neg : ∫ p : ℝ × ℝ, (p.2 - c * p.1) ∂P₀ < 0 := by
    rw [integral_sub h1 h2, integral_const_mul, measurePreserving_snd.hasLaw.integral_eq,
      measurePreserving_fst.hasLaw.integral_eq, TauCeti.Probability.integral_id_expMeasure hlam]
    rw [claimLoadRatio_apply, div_lt_one hc] at h_net
    have hc_eq : lam * (c * lam⁻¹) = c := by field_simp [hlam.ne']
    nlinarith
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi P₀
    (show Integrable (fun p : ℝ × ℝ ↦ p.2 - c * p.1) P₀ from h1.sub h2)] with z hz
  refine (hz.neg_mul_atTop h_mean_neg tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ruinStepWalk_apply, smul_eq_mul, mul_comm _ (n : ℝ), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- **Zero-reserve step-space survival identity**: under `μU (Set.Iio 0) = 0`,
`Integrable (fun x : ℝ ↦ |x|) μU`, `0 < ∫ x, x ∂μU`, `0 < lam`, `0 < c`, and the net-profit
condition `claimLoadRatio lam μU c < 1`, the zero-reserve survival probability satisfies
`ruinStepSurv lam μU c 0 = 1 - claimLoadRatio lam μU c`. -/
theorem ruinStepSurv_zero_eq_one_sub_load {lam c : ℝ} {μU : Measure ℝ}
    [IsProbabilityMeasure μU] (h_supp : μU (Set.Iio 0) = 0)
    (h_int : Integrable (fun x : ℝ ↦ |x|) μU) (h_pos : 0 < ∫ x, x ∂μU)
    (hlam : 0 < lam) (hc : 0 < c) (h_net : claimLoadRatio lam μU c < 1) :
    ruinStepSurv lam μU c 0 = 1 - claimLoadRatio lam μU c := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let Q := ruinStepMeasure lam μU
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_ruinStepMeasure hlam μU
  let _ : IsProbabilityMeasure (integratedTailMeasure μU) :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  set ρ := claimLoadRatio lam μU c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h_lhs_lim : Tendsto (fun m : ℕ ↦ ruinStepSurv lam μU c (m : ℝ)) atTop (𝓝 1) := by
    have h_ae_mem : (⋃ m : ℕ, ruinStepSurvSet c (m : ℝ)) ∈ ae Q := by
      filter_upwards [ae_tendsto_ruinStepWalk_atBot h_int hlam hc h_net] with z hz
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atBot.mp hz 0
      let B_fin := ((Finset.range (N₀ + 1)).image (ruinStepWalk c z)).max' (by simp)
      refine Set.mem_iUnion.mpr ⟨⌈max B_fin 0⌉₊, mem_ruinStepSurvSet_iff.mpr fun n ↦ ?_⟩
      rcases le_or_gt n N₀ with hn | hn
      · exact (Finset.le_max' _ _ (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans
          ((le_max_left _ 0).trans (Nat.le_ceil _))
      · exact (hN₀ n hn.le).trans (Nat.cast_nonneg _)
    rw [show (1 : ℝ) = Q.real (⋃ m : ℕ, ruinStepSurvSet c (m : ℝ)) by
        rw [measureReal_congr (ae_eq_univ.mpr (mem_ae_iff.mp h_ae_mem)), probReal_univ]]
    exact ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iUnion_atTop (μ := Q) fun _ _ hab _ hz ↦ mem_ruinStepSurvSet_iff.mpr
        fun n ↦ (mem_ruinStepSurvSet_iff.mp hz n).trans (Nat.cast_le.mpr hab))).congr
      fun m ↦ by simp [Q, measureReal_def]
  have h_rhs_lim : Tendsto (fun m : ℕ ↦ ruinStepSurv lam μU c 0 *
      ∑' n : ℕ, ρ ^ n * iteratedVolterraCum μU n (m : ℝ)) atTop
      (𝓝 (ruinStepSurv lam μU c 0 * (1 - ρ)⁻¹)) := Tendsto.const_mul _ <| by
    simp_rw [fun m n ↦ μU.iteratedVolterraCum_eq_convolutionPower_real_Iic h_supp h_int h_pos n
      (Nat.cast_nonneg m)]
    rw [← tsum_geometric_of_lt_one hρ₀ h_net]
    refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hρ₀ h_net)
      (fun n ↦ ?_) (Eventually.of_forall fun _ n ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ₀ n) measureReal_nonneg)]
        exact mul_le_of_le_one_right (pow_nonneg hρ₀ n) measureReal_le_one)
    have he := tendsto_measure_iUnion_atTop (μ := (integratedTailMeasure μU).convolutionPower n)
      (fun _ _ hab ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab))
    rw [show (⋃ m : ℕ, Set.Iic (m : ℝ)) = Set.univ by
      ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact ⟨⌈max x 0⌉₊, (le_max_left x 0).trans (Nat.le_ceil _)⟩, measure_univ] at he
    simpa [measureReal_def, Function.comp_def] using
      ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp he).const_mul (ρ ^ n)
  have h_lim_eq := congrArg (· * (1 - ρ)) (tendsto_nhds_unique h_lhs_lim
    ((funext fun m : ℕ ↦ ruinStepSurv_eq_mul_tsum_iteratedVolterraCum
      h_supp h_int h_pos hlam hc h_net (Nat.cast_nonneg m)) ▸ h_rhs_lim))
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h_net.ne'), mul_one] at h_lim_eq
  exact h_lim_eq.symm

end Volterra

end ProbabilityTheory

end
