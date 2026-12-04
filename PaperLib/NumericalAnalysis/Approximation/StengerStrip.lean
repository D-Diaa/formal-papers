module

public import PaperLib.NumericalAnalysis.Approximation.StengerStripSpace

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Stenger Infinite Trapezoidal Quadrature Bound on $\mathbf{B}(\mathscr{D}_d)$

This module establishes Stenger's sharp infinite trapezoidal quadrature error bound on
`Approximation.FuncSpaceBDd` (`Approximation.StengerStripSpace`), together with translation and
scaling invariances, real-valued specializations, and concrete positive and negative witnesses.

## Main declarations

* `Approximation.FuncSpaceBDd.comp_add_ofReal`, `Approximation.stripHardyNorm_comp_add_ofReal`:
  invariance under real translations $z \mapsto f(z + c)$.
* `Approximation.FuncSpaceBDd.comp_mul_ofReal`, `Approximation.stripHardyNorm_comp_mul_ofReal`:
  scaling law under $z \mapsto f(h z)$ for $h > 0$.
* `Approximation.FuncSpaceBDd.summable_sample`: lattice summability of $k \mapsto f(k h)$ for
  every $h > 0$.
* `Approximation.tsum_sub_integral_le_of_funcSpaceBDd`,
  `Approximation.abs_tsum_sub_integral_le_of_funcSpaceBDd`: Stenger's sharp exponential
  trapezoidal quadrature bound with prefactor `1 * stripHardyNorm f d`.
* `Approximation.funcSpaceBDd_inv_cosh`, `Approximation.not_funcSpaceBDd_const_one`,
  `Approximation.exists_and_exists_not_funcSpaceBDd`: positive and negative witnesses.

## Source correspondence

* F. Stenger (1981), *Numerical methods based on Whittaker cardinal, or sinc functions*,
  SIAM Review 23(2), Theorem 3.4, and F. Stenger (1993), *Numerical Methods Based on Sinc and
  Analytic Functions*, Theorem 3.2.1.
-/

public section

open Complex MeasureTheory Filter Set TopologicalSpace
open scoped FourierTransform Topology Interval

namespace Approximation

/-! ### 1. Translation and Scaling Invariances -/

section Invariance

/-- Invariance of `Approximation.FuncSpaceBDd` under real translations `z ↦ f (z + c)`. -/
theorem FuncSpaceBDd.comp_add_ofReal {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (c : ℝ) :
    FuncSpaceBDd d (fun z : ℂ ↦ f (z + (c : ℂ))) := by
  have him : ∀ z : ℂ, z ∈ Quadrature.openStrip d → z + (c : ℂ) ∈ Quadrature.openStrip d := by
    intro z hz; rw [Quadrature.mem_openStrip_iff] at hz ⊢; simpa using hz
  rw [funcSpaceBDd_iff]
  refine ⟨hf.pos, hf.differentiableOn.comp (differentiable_id.add_const _).differentiableOn him,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have harg : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) + (c : ℂ) = ((x + c : ℝ) : ℂ) + (y : ℂ) * I :=
      fun y ↦ by push_cast; ring
    simp_rw [harg]
    exact hf.integrableOn_vert (x + c)
  · have harg : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I) + (c : ℂ) =
        ((x + c : ℝ) : ℂ) + (y : ℂ) * I := fun x y ↦ by push_cast; ring
    simp_rw [harg]
    exact hf.tendsto_vert_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · have harg : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I) + (c : ℂ) =
        ((x + c : ℝ) : ℂ) + (y : ℂ) * I := fun x y ↦ by push_cast; ring
    simp_rw [harg]
    exact hf.tendsto_vert_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · filter_upwards [hf.eventually_integrable_horiz] with y hy
    have heq : (fun x : ℝ ↦ ‖f (((x : ℂ) + (y : ℂ) * I) + (c : ℂ))‖ +
        ‖f (((x : ℂ) - (y : ℂ) * I) + (c : ℂ))‖) =
        fun x : ℝ ↦ ‖f (((x + c : ℝ) : ℂ) + (y : ℂ) * I)‖ +
          ‖f (((x + c : ℝ) : ℂ) - (y : ℂ) * I)‖ := by
      ext x; congr 3 <;> [push_cast; push_cast] <;> ring
    rw [heq]
    exact hy.comp_add_right c
  · refine ⟨stripHardyNorm f d, hf.tendsto_stripHardyNorm.congr fun y ↦ ?_⟩
    rw [← integral_add_right_eq_self
      (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖) c]
    congr 1 with x
    congr 3 <;> [push_cast; push_cast] <;> ring

/-- Real translation invariance of `Approximation.stripHardyNorm`. -/
theorem stripHardyNorm_comp_add_ofReal {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (c : ℝ) :
    stripHardyNorm (fun z : ℂ ↦ f (z + (c : ℂ))) d = stripHardyNorm f d := by
  have hc := hf.comp_add_ofReal c
  refine tendsto_nhds_unique hc.tendsto_stripHardyNorm (hf.tendsto_stripHardyNorm.congr fun y ↦ ?_)
  rw [← integral_add_right_eq_self
    (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖) c]
  congr 1 with x
  congr 3 <;> [push_cast; push_cast] <;> ring

/-- Scaling invariance of `Approximation.FuncSpaceBDd` under `z ↦ f (h * z)` for `h > 0`. -/
theorem FuncSpaceBDd.comp_mul_ofReal {d h : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (hh : 0 < h) :
    FuncSpaceBDd (d / h) (fun z : ℂ ↦ f ((h : ℂ) * z)) := by
  have him : ∀ z : ℂ, z ∈ Quadrature.openStrip (d / h) →
      (h : ℂ) * z ∈ Quadrature.openStrip d := by
    intro z hz
    rw [Quadrature.mem_openStrip_iff] at hz ⊢
    simpa [mul_im, ofReal_re, ofReal_im, abs_mul, abs_of_pos hh, lt_div_iff₀' hh] using hz
  have hver_eq : ∀ x : ℝ, (∫ y in Set.Ioo (-(d / h)) (d / h),
      ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖) =
      h⁻¹ * ∫ v in Set.Ioo (-d) d, ‖f (((h * x : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
    intro x
    let φ : ℝ → ℝ := fun v ↦ ‖f (((h * x : ℝ) : ℂ) + (v : ℂ) * I)‖
    have hind : (fun y : ℝ ↦ (Set.Ioo (-(d / h)) (d / h)).indicator (fun y ↦ φ (h * y)) y) =
        fun y : ℝ ↦ (Set.Ioo (-d) d).indicator φ (h * y) := by
      ext y
      by_cases hy : y ∈ Set.Ioo (-(d / h)) (d / h)
      · have hhy : h * y ∈ Set.Ioo (-d) d :=
          ⟨by nlinarith [(lt_div_iff₀ hh).mp (neg_lt.mp hy.1)],
           by nlinarith [(lt_div_iff₀ hh).mp hy.2]⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hhy]
      · have hhy : h * y ∉ Set.Ioo (-d) d := fun hm ↦ hy
          ⟨by rw [← neg_div, div_lt_iff₀' hh]; linarith [hm.1], (lt_div_iff₀' hh).mpr hm.2⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hhy]
    have harg : (fun y : ℝ ↦ ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖) = fun y : ℝ ↦ φ (h * y) := by
      ext y; dsimp [φ]; congr 2; push_cast; ring
    rw [harg, ← integral_indicator measurableSet_Ioo, hind,
      Measure.integral_comp_mul_left (fun u ↦ (Set.Ioo (-d) d).indicator φ u) h,
      abs_of_pos (inv_pos.mpr hh), smul_eq_mul, integral_indicator measurableSet_Ioo]
  have hscale_tendsto : Tendsto (fun y : ℝ ↦ h * y) (𝓝[<] (d / h)) (𝓝[<] d) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [mul_div_cancel₀ d hh.ne'] using
        ((continuous_const_mul h).continuousAt (x := d / h)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (lt_div_iff₀' hh).mp hy
  rw [funcSpaceBDd_iff]
  refine ⟨div_pos hf.pos hh,
    hf.differentiableOn.comp (differentiable_id.const_mul _).differentiableOn him,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let φ : ℝ → ℝ := fun v ↦ ‖f (((h * x : ℝ) : ℂ) + (v : ℂ) * I)‖
    have hind_int : Integrable (fun y : ℝ ↦ (Set.Ioo (-d) d).indicator φ (h * y)) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hf.integrableOn_vert (h * x))).comp_mul_left' hh.ne'
    have hind : (fun y : ℝ ↦ (Set.Ioo (-(d / h)) (d / h)).indicator (fun y ↦ φ (h * y)) y) =
        fun y : ℝ ↦ (Set.Ioo (-d) d).indicator φ (h * y) := by
      ext y
      by_cases hy : y ∈ Set.Ioo (-(d / h)) (d / h)
      · have hhy : h * y ∈ Set.Ioo (-d) d :=
          ⟨by nlinarith [(lt_div_iff₀ hh).mp (neg_lt.mp hy.1)],
           by nlinarith [(lt_div_iff₀ hh).mp hy.2]⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hhy]
      · have hhy : h * y ∉ Set.Ioo (-d) d := fun hm ↦ hy
          ⟨by rw [← neg_div, div_lt_iff₀' hh]; linarith [hm.1], (lt_div_iff₀' hh).mpr hm.2⟩
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hhy]
    have harg : (fun y : ℝ ↦ ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖) = fun y : ℝ ↦ φ (h * y) := by
      ext y; dsimp [φ]; congr 2; push_cast; ring
    rw [harg]
    change IntegrableOn (fun y ↦ φ (h * y)) (Set.Ioo (-(d / h)) (d / h))
    rw [← integrable_indicator_iff measurableSet_Ioo]
    exact hind_int.congr (ae_of_all _ fun y ↦ (congrFun hind y).symm)
  · simp_rw [hver_eq]
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hf.tendsto_vert_atTop.comp (tendsto_id.const_mul_atTop hh)).const_mul h⁻¹
  · simp_rw [hver_eq]
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hf.tendsto_vert_atBot.comp (tendsto_id.const_mul_atBot hh)).const_mul h⁻¹
  · filter_upwards [hscale_tendsto.eventually hf.eventually_integrable_horiz] with y hy
    have heq : (fun x : ℝ ↦ ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ +
        ‖f ((h : ℂ) * ((x : ℂ) - (y : ℂ) * I))‖) =
        fun x : ℝ ↦ ‖f (((h * x : ℝ) : ℂ) + ((h * y : ℝ) : ℂ) * I)‖ +
          ‖f (((h * x : ℝ) : ℂ) - ((h * y : ℝ) : ℂ) * I)‖ := by
      ext x; congr 3 <;> [push_cast; push_cast] <;> ring
    rw [heq]
    exact hy.comp_mul_left' hh.ne'
  · refine ⟨stripHardyNorm f d / h, ?_⟩
    have hlim := (hf.tendsto_stripHardyNorm.comp hscale_tendsto).const_mul h⁻¹
    rw [inv_mul_eq_div] at hlim
    refine hlim.congr fun y ↦ ?_
    have heq : (fun x : ℝ ↦ ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ +
        ‖f ((h : ℂ) * ((x : ℂ) - (y : ℂ) * I))‖) =
        fun x : ℝ ↦ ‖f (((h * x : ℝ) : ℂ) + ((h * y : ℝ) : ℂ) * I)‖ +
          ‖f (((h * x : ℝ) : ℂ) - ((h * y : ℝ) : ℂ) * I)‖ := by
      ext x; congr 3 <;> [push_cast; push_cast] <;> ring
    dsimp only [Function.comp_def]
    rw [heq, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ‖f ((u : ℂ) + ((h * y : ℝ) : ℂ) * I)‖ +
        ‖f ((u : ℂ) - ((h * y : ℝ) : ℂ) * I)‖) h,
      abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

/-- Scaling law for `Approximation.stripHardyNorm` under `z ↦ f (h * z)` for `h > 0`. -/
theorem stripHardyNorm_comp_mul_ofReal {d h : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (hh : 0 < h) :
    stripHardyNorm (fun z : ℂ ↦ f ((h : ℂ) * z)) (d / h) = stripHardyNorm f d / h := by
  have hsc := hf.comp_mul_ofReal hh
  have hscale_tendsto : Tendsto (fun y : ℝ ↦ h * y) (𝓝[<] (d / h)) (𝓝[<] d) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [mul_div_cancel₀ d hh.ne'] using
        ((continuous_const_mul h).continuousAt (x := d / h)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (lt_div_iff₀' hh).mp hy
  have hlim := (hf.tendsto_stripHardyNorm.comp hscale_tendsto).const_mul h⁻¹
  rw [inv_mul_eq_div] at hlim
  refine tendsto_nhds_unique hsc.tendsto_stripHardyNorm (hlim.congr fun y ↦ ?_)
  have heq : (fun x : ℝ ↦ ‖f ((h : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ +
      ‖f ((h : ℂ) * ((x : ℂ) - (y : ℂ) * I))‖) =
      fun x : ℝ ↦ ‖f (((h * x : ℝ) : ℂ) + ((h * y : ℝ) : ℂ) * I)‖ +
        ‖f (((h * x : ℝ) : ℂ) - ((h * y : ℝ) : ℂ) * I)‖ := by
    ext x; congr 3 <;> [push_cast; push_cast] <;> ring
  dsimp only [Function.comp_def]
  rw [heq, Measure.integral_comp_mul_left
    (fun u : ℝ ↦ ‖f ((u : ℂ) + ((h * y : ℝ) : ℂ) * I)‖ +
      ‖f ((u : ℂ) - ((h * y : ℝ) : ℂ) * I)‖) h,
    abs_of_pos (inv_pos.mpr hh), smul_eq_mul]

end Invariance

/-! ### 2. Local Uniform Summability, Fourier Contour Shift, and Sharp Stenger Bound -/

section StengerQuadrature

private lemma intervalIntegral_intervalIntegral_of_continuousOn' {F : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in c..d, F x y) volume a b := by
  have hInt : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft : IntegrableOn (fun x : ℝ ↦ ∫ y in Set.Icc c d, F x y) (Set.Icc a b) :=
    hInt.integral_prod_left
  have hleft_eq : IntegrableOn (fun x : ℝ ↦ ∫ y in c..d, F x y) (Set.Icc a b) := by
    refine hleft.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hleft_eq.mono_set Ioc_subset_Icc_self)

private lemma intervalIntegral_add_nat_eq_sum {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℝ) (m : ℕ) :
    ∫ u in a..(a + m), φ u =
      ∑ k ∈ Finset.range m, ∫ u in (a + k)..(a + k + 1), φ u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha1 : a + ((m + 1 : ℕ) : ℝ) = a + m + 1 := by push_cast; ring
    have h1 : IntervalIntegrable φ volume a (a + m) := hφ.intervalIntegrable _ _
    have h2 : IntervalIntegrable φ volume (a + m) (a + m + 1) := hφ.intervalIntegrable _ _
    rw [Finset.sum_range_succ, ← ih, ha1]
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma sum_unit_intervalIntegrals_le {φ : ℝ → ℝ} (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (s : Finset ℤ) :
    ∑ m ∈ s, ∫ u in (m : ℝ)..((m : ℝ) + 1), φ u ≤ ∫ u : ℝ, φ u := by
  have heq : ∑ m ∈ s, ∫ u in (m : ℝ)..((m : ℝ) + 1), φ u =
      ∫ u in (⋃ m ∈ s, Set.Ioc (m : ℝ) ((m : ℝ) + 1)), φ u := by
    rw [integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith)]
    · intro m _; exact measurableSet_Ioc
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro u hu
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [hu.1.2, hu.2.1]
      · have hle : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [hu.1.1, hu.2.2]
    · intro m _; exact hφ_int.integrableOn
  rw [heq]
  exact setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)

private lemma intervalIntegral_swap_continuousOn {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ u in a..b, ∫ v in c..d, F u v) = ∫ v in c..d, ∫ u in a..b, F u v := by
  have hInt : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hInt_prod : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hInt
  have hL : (∫ p in Set.Icc a b ×ˢ Set.Icc c d, F p.1 p.2) = ∫ u in a..b, ∫ v in c..d, F u v := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hInt_prod, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  have hR : (∫ p in Set.Icc a b ×ˢ Set.Icc c d, F p.1 p.2) = ∫ v in c..d, ∫ u in a..b, F u v := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Set.Icc a b) (Set.Icc c d)
      (fun p : ℝ × ℝ ↦ F p.1 p.2)]
    change ∫ (z : ℝ × ℝ) in Set.Icc c d ×ˢ Set.Icc a b,
        ((fun p : ℝ × ℝ ↦ F p.1 p.2) ∘ Prod.swap) z ∂(volume.prod volume) = _
    rw [setIntegral_prod _ hInt_prod.swap, intervalIntegral.integral_of_le hcd,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    rfl
  exact hL.symm.trans hR

private lemma local_summable_of_funcSpaceBDd {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    (K : Compacts ℝ) :
    Summable fun n : ℤ ↦
      ‖((⟨fun t : ℝ ↦ f (t : ℂ), hf.differentiableOn.continuousOn.comp_continuous (by fun_prop)
          fun t ↦ by simpa [Quadrature.mem_openStrip_iff] using hf.pos⟩ : C(ℝ, ℂ)).comp
        (ContinuousMap.addRight n)).restrict K‖ := by
  let g : C(ℝ, ℂ) := ⟨fun t : ℝ ↦ f (t : ℂ),
    hf.differentiableOn.continuousOn.comp_continuous (by fun_prop)
      fun t ↦ by simpa [Quadrature.mem_openStrip_iff] using hf.pos⟩
  obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hKR' : ∀ t ∈ (K : Set ℝ), |t| ≤ R' := fun t ht ↦ by
    have := hKR ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left R 0)
  let r₀ : ℝ := d / 3
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [hf.pos]
  have hr₀_lt : 2 * r₀ < d := by dsimp [r₀]; linarith [hf.pos]
  let N : ℕ := Nat.ceil (R' + r₀)
  have hN_ge : R' + r₀ ≤ (N : ℝ) := Nat.le_ceil _
  let M : ℝ := stripHardyNorm f d
  have hM0 : 0 ≤ M := stripHardyNorm_nonneg hf
  have hbound_n : ∀ n : ℤ,
      ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ *
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N),
            ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    intro n
    rw [ContinuousMap.norm_le _ (by
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
      refine intervalIntegral.integral_nonneg (by linarith) fun v _ ↦ ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ norm_nonneg _)]
    rintro ⟨t, ht⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight, g, ContinuousMap.coe_mk]
    have hrect := norm_mul_sq_le_integral_rect_of_openStrip hf.differentiableOn hr₀_pos
      (t + n) 0 (by simpa using by linarith [hr₀_lt])
    simp only [zero_sub, zero_add, ofReal_zero, zero_mul, add_zero] at hrect
    have ht_abs : |t| ≤ R' := hKR' t ht
    have hsub_u : (n : ℝ) - N ≤ (t + n) - r₀ ∧ (t + n) + r₀ ≤ (n : ℝ) + N := by
      have := abs_le.mp ht_abs; constructor <;> linarith
    have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc ((t + n) - r₀) ((t + n) + r₀) ×ˢ Set.Icc (-r₀) r₀) := by
      refine ContinuousOn.norm (hf.differentiableOn.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      rw [Quadrature.mem_openStrip_iff]
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt (by linarith)
    have hcont_big : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc ((n : ℝ) - N) ((n : ℝ) + N) ×ˢ Set.Icc (-r₀) r₀) := by
      refine ContinuousOn.norm (hf.differentiableOn.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      rw [Quadrature.mem_openStrip_iff]
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt (by linarith)
    have hswap1 := intervalIntegral_swap_continuousOn
      (F := fun u v ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
      (by linarith : (t + n) - r₀ ≤ (t + n) + r₀) (by linarith : -r₀ ≤ r₀) hcont_sub
    have hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((t + n) - r₀) ((t + n) + r₀)) :=
      hcont_sub.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hcont_v : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) :=
      hcont_big.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hmono_v : ∫ v in (-r₀)..r₀, ∫ u in ((t + n) - r₀)..((t + n) + r₀),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegral_intervalIntegral_of_continuousOn'
          (F := fun v u ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) (by linarith) (by linarith) hcont_u)
        (intervalIntegral_intervalIntegral_of_continuousOn'
          (F := fun v u ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) (by linarith) (by linarith) hcont_v)
        fun v hv ↦ ?_
      have hcont_uv : ContinuousOn (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
          (Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) :=
        hcont_big.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hv⟩
      exact intervalIntegral.integral_mono_interval hsub_u.1 (by linarith) hsub_u.2
        (ae_of_all _ fun u ↦ norm_nonneg _) (hcont_uv.intervalIntegrable_of_Icc (by linarith))
    have hpi_pos : 0 < Real.pi * r₀ ^ 2 := by positivity
    rw [hswap1] at hrect
    exact (le_inv_mul_iff₀ hpi_pos).mpr (hrect.trans hmono_v)
  have hsum_le : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ * (2 * r₀ * ((2 * N : ℕ) * M)) := by
    intro s
    have h1 : ∑ n ∈ s, ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ * ∑ n ∈ s,
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N),
            ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hbound_n n
    have hint_v : ∀ n : ℤ, IntervalIntegrable
        (fun v : ℝ ↦ ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖)
        volume (-r₀) r₀ := by
      intro n
      have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
          (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) := by
        refine ContinuousOn.norm (hf.differentiableOn.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
        rw [Quadrature.mem_openStrip_iff]
        simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.1).trans_lt (by linarith)
      exact intervalIntegral_intervalIntegral_of_continuousOn'
        (F := fun v u ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) (by linarith) (by linarith) hcont_box
    have h2 : ∑ n ∈ s,
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M := by
      have hint_sum : IntervalIntegrable
          (fun v : ℝ ↦ ∑ n ∈ s, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N),
            ‖f ((u : ℂ) + (v : ℂ) * I)‖)
          volume (-r₀) r₀ := by
        have heq : (∑ n ∈ s, fun v : ℝ ↦
              ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖) =
            fun v : ℝ ↦ ∑ n ∈ s,
              ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
          ext v; simp
        exact heq ▸ IntervalIntegrable.sum s fun n _ ↦ hint_v n
      rw [← intervalIntegral.integral_finsetSum fun n _ ↦ hint_v n]
      refine intervalIntegral.integral_mono_on (by linarith)
        hint_sum intervalIntegrable_const fun v hv ↦ ?_
      have hv_abs : |v| < d := (abs_le.mpr hv).trans_lt (by linarith)
      have hφ_cont : Continuous (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
        Continuous.norm (hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
          rw [Quadrature.mem_openStrip_iff]
          simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hv_abs)
      have hφ_int : Integrable (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
        (hf.integrable_horiz hv_abs).norm
      have hsplit_n : ∀ n : ℤ,
          ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
            ∑ k ∈ Finset.range (2 * N),
              ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
                ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
        intro n
        have ha : (n : ℝ) + N = ((n : ℝ) - N) + ((2 * N : ℕ) : ℝ) := by push_cast; ring
        rw [ha, intervalIntegral_add_nat_eq_sum hφ_cont ((n : ℝ) - N) (2 * N)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring_nf
      simp_rw [hsplit_n]
      rw [Finset.sum_comm]
      have hM_bound : ∑ k ∈ Finset.range (2 * N),
          ∑ n ∈ s, ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
            ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
          ∑ k ∈ Finset.range (2 * N), M := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let shift : ℤ ↪ ℤ :=
          ⟨fun n ↦ n - (N : ℤ) + (k : ℤ), fun a b hab ↦ by dsimp at hab; omega⟩
        have himg : ∑ n ∈ s,
              ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
                ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
            ∑ m ∈ s.map shift, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
          rw [Finset.sum_map]; rfl
        rw [himg]
        exact (sum_unit_intervalIntegrals_le (fun _ ↦ norm_nonneg _) hφ_int _).trans
          (hf.integral_norm_horiz_le hv_abs)
      simpa [Finset.sum_const, nsmul_eq_mul] using hM_bound
    have hconst_int : ∫ v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M = 2 * r₀ * ((2 * N : ℕ) * M) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hconst_int)
      (inv_nonneg.mpr (by positivity)))
  exact summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum_le

private lemma fourier_shift_re_eq (m : ℤ) (t y : ℝ) :
    (-(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)).re =
      2 * Real.pi * (m : ℝ) * y := by
  have : -(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I) =
      ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) +
        ((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * I := by
    push_cast; linear_combination -(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) * I_sq
  rw [this]; simp

private lemma fourier_eq_shifted_of_funcSpaceBDd {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {m : ℤ} {y : ℝ} (hy : |y| < d) :
    𝓕 (fun t : ℝ ↦ f (t : ℂ)) m =
      ∫ t : ℝ, Complex.exp (-(2 * Real.pi * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)) *
        f ((t : ℂ) + (y : ℂ) * I) := by
  let H : ℂ → ℂ := fun z ↦ Complex.exp (-(2 * Real.pi * (m : ℂ) * z * I)) * f z
  have hH_diff : DifferentiableOn ℂ H (Quadrature.openStrip d) :=
    ((Complex.differentiable_exp.comp (by fun_prop)).differentiableOn).mul hf.differentiableOn
  have hH_int0 : Integrable (fun t : ℝ ↦ H (t : ℂ)) := by
    refine (hf.integrable_real.norm).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact (hH_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simpa [Quadrature.mem_openStrip_iff] using hf.pos).aestronglyMeasurable
    · dsimp [H]
      rw [norm_mul, Complex.norm_exp, show (-(2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * I)).re = 0 by
        simp [mul_assoc], Real.exp_zero, one_mul]
  have hH_inty : Integrable (fun t : ℝ ↦ H ((t : ℂ) + (y : ℂ) * I)) := by
    refine ((hf.integrable_horiz hy).norm.const_mul (Real.exp (2 * Real.pi * (m : ℝ) * y))).mono'
      ?_ (ae_of_all _ fun t ↦ ?_)
    · exact (hH_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        rw [Quadrature.mem_openStrip_iff]
        simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hy).aestronglyMeasurable
    · dsimp [H]
      rw [norm_mul, Complex.norm_exp, fourier_shift_re_eq m t y]
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)) = 0 := by
    intro T _
    have hmem : Set.uIcc (-T : ℂ).re ((T : ℂ) + (y : ℂ) * I).re ×ℂ
        Set.uIcc (-T : ℂ).im ((T : ℂ) + (y : ℂ) * I).im ⊆ Quadrature.openStrip d := by
      intro z hz
      have hzim : z.im ∈ Set.uIcc (0 : ℝ) y := by simpa using hz.2
      rw [Quadrature.mem_openStrip_iff]
      exact (by simpa using Set.abs_sub_left_of_mem_uIcc hzim : |z.im| ≤ |y|).trans_lt hy
    simpa [Complex.re_add_im] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      H (-T : ℂ) ((T : ℂ) + (y : ℂ) * I) (hH_diff.mono hmem)
  have hvert_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..y, H ((sgn * T : ℂ) + (v : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    let C_exp : ℝ := Real.exp (2 * Real.pi * |(m : ℝ)| * |y|)
    have hC_pos : 0 < C_exp := Real.exp_pos _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hf.tendsto_uniform_horiz hy
      (ε / (|y| * C_exp + 1)) (by positivity)
    refine ⟨max R 0, fun T hT ↦ ?_⟩
    have hT_abs : R ≤ |sgn * T| := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg (le_trans (le_max_right R 0) hT)]
      exact le_trans (le_max_left R 0) hT
    have hbound : ∀ v ∈ Set.uIcc (0 : ℝ) y,
        ‖H ((sgn * T : ℂ) + (v : ℂ) * I)‖ ≤ C_exp * (ε / (|y| * C_exp + 1)) := by
      intro v hv
      have hv_abs : |v| ≤ |y| := by simpa using Set.abs_sub_left_of_mem_uIcc hv
      have hexp_le : Real.exp (2 * Real.pi * (m : ℝ) * v) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        calc 2 * Real.pi * (m : ℝ) * v ≤ |2 * Real.pi * (m : ℝ) * v| := le_abs_self _
          _ = 2 * Real.pi * |(m : ℝ)| * |v| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
          _ ≤ 2 * Real.pi * |(m : ℝ)| * |y| := by gcongr
      dsimp [H]
      rw [norm_mul, Complex.norm_exp, ← ofReal_mul, fourier_shift_re_eq m (sgn * T) v]
      refine mul_le_mul hexp_le ?_ (norm_nonneg _) hC_pos.le
      simpa [ofReal_mul] using hR (sgn * T) hT_abs v (abs_le.mp hv_abs)
    rw [dist_zero_right]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
      fun v hv ↦ hbound v (Set.uIoc_subset_uIcc hv)
    calc ‖∫ v in (0 : ℝ)..y, H ((sgn * T : ℂ) + (v : ℂ) * I)‖
        ≤ C_exp * (ε / (|y| * C_exp + 1)) * |y - 0| := hnorm_le
      _ = (|y| * C_exp) / (|y| * C_exp + 1) * ε := by rw [sub_zero]; ring
      _ < 1 * ε := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ = ε := one_mul ε
  have hlim_lhs : Tendsto
      (fun T : ℝ ↦ (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 ((∫ t : ℝ, H (t : ℂ)) - ∫ t : ℝ, H ((t : ℂ) + (y : ℂ) * I))) := by
    have h1 := intervalIntegral_tendsto_integral hH_int0 tendsto_neg_atTop_atBot tendsto_id
    have h2 := intervalIntegral_tendsto_integral hH_inty tendsto_neg_atTop_atBot tendsto_id
    have h3 : Tendsto (fun T : ℝ ↦ I • ∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I))
        atTop (𝓝 0) := by
      simpa only [smul_zero, ofReal_one, one_mul] using
        (tendsto_const_nhds (x := I)).smul (hvert_tendsto 1 (by simp))
    have h4 : Tendsto (fun T : ℝ ↦ I • ∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I))
        atTop (𝓝 0) := by
      simpa only [smul_zero, ofReal_neg, ofReal_one, neg_mul, one_mul] using
        (tendsto_const_nhds (x := I)).smul (hvert_tendsto (-1) (by simp))
    simpa using ((h1.sub h2).add h3).sub h4
  have hlim_zero : Tendsto
      (fun T : ℝ ↦ (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (hrect T (by linarith)).symm⟩)
  have heq_zero := tendsto_nhds_unique hlim_lhs hlim_zero
  rw [Real.fourier_eq', ← sub_eq_zero.mp heq_zero]
  congr 1 with t
  dsimp [H]
  simp only [starRingEnd_apply, star_trivial]
  congr 2; push_cast; ring

private lemma tsum_int_split_pair {c : ℤ → ℂ} (hc : Summable c) :
    (∑' m : ℤ, (if m = 0 then (0 : ℂ) else c m)) =
      ∑' n : ℕ, (c ((n + 1 : ℕ) : ℤ) + c (-((n + 1 : ℕ) : ℤ))) := by
  let e : (Unit ⊕ (ℕ ⊕ ℕ)) ≃ ℤ :=
    { toFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))
        (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)))
      invFun := fun m : ℤ ↦ if m = 0 then Sum.inl () else
        if 0 < m then Sum.inr (Sum.inl (m.natAbs - 1)) else Sum.inr (Sum.inr (m.natAbs - 1))
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | (n | n)
        · simp
        · dsimp only [Sum.elim]
          split_ifs with h0 hpos
          · exfalso; omega
          · congr 2
          · exfalso; omega
        · dsimp only [Sum.elim]
          split_ifs with h0 hpos
          · exfalso; omega
          · exfalso; omega
          · congr 2
      right_inv := fun m ↦ by
        dsimp only
        split_ifs with h0 hpos
        · subst h0; rfl
        · dsimp only [Sum.elim]; omega
        · dsimp only [Sum.elim]; omega }
  let g : ℤ → ℂ := fun m ↦ if m = 0 then (0 : ℂ) else c m
  have hg_sum : Summable g := by
    have heq : g = fun m ↦ c m - if m = 0 then c 0 else 0 := by
      ext m; split_ifs with hm <;> simp [g, hm]
    rw [heq]
    exact hc.sub (hasSum_ite_eq (0 : ℤ) (c 0)).summable
  have hg_comp : Summable (g ∘ e) := (Equiv.summable_iff e).mpr hg_sum
  have hg_inl : Summable ((g ∘ e) ∘ Sum.inl) := hg_comp.comp_injective Sum.inl_injective
  have hg_inr : Summable ((g ∘ e) ∘ Sum.inr) := hg_comp.comp_injective Sum.inr_injective
  have hg_pos : Summable (((g ∘ e) ∘ Sum.inr) ∘ Sum.inl) :=
    hg_inr.comp_injective Sum.inl_injective
  have hg_neg : Summable (((g ∘ e) ∘ Sum.inr) ∘ Sum.inr) :=
    hg_inr.comp_injective Sum.inr_injective
  have hs0 : (∑' i : Unit, (g ∘ e) (Sum.inl i)) = 0 := by
    rw [tsum_eq_single () (fun b hb ↦ (hb (Subsingleton.elim b ())).elim)]
    simp [g, e]
  rw [← e.tsum_eq g, show (∑' c, g (e c)) = ∑' c, (g ∘ e) c from rfl,
    hg_inl.tsum_sum hg_inr, hs0, zero_add,
    show (∑' i : ℕ ⊕ ℕ, (g ∘ e) (Sum.inr i)) =
      ∑' x : ℕ ⊕ ℕ, ((g ∘ e) ∘ Sum.inr) x from rfl,
    hg_pos.tsum_sum hg_neg,
    show (∑' i : ℕ, ((g ∘ e) ∘ Sum.inr) (Sum.inl i)) +
        (∑' i : ℕ, ((g ∘ e) ∘ Sum.inr) (Sum.inr i)) =
      (∑' b : ℕ, (((g ∘ e) ∘ Sum.inr) ∘ Sum.inl) b) +
        (∑' b : ℕ, (((g ∘ e) ∘ Sum.inr) ∘ Sum.inr) b) from rfl,
    ← hg_pos.tsum_add hg_neg]
  refine tsum_congr fun n ↦ ?_
  dsimp [g, e]
  split_ifs <;> first | exfalso; omega | rfl

private lemma tsum_sub_integral_le_of_funcSpaceBDd_unit {d : ℝ} {f : ℂ → ℂ}
    (hf : FuncSpaceBDd d f) :
    ‖(∫ t : ℝ, f (t : ℂ)) - ∑' k : ℤ, f (k : ℂ)‖ ≤
      stripHardyNorm f d * Real.exp (-(2 * Real.pi * d)) / (1 - Real.exp (-(2 * Real.pi * d))) := by
  let c : ℤ → ℂ := fun m ↦ 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m
  let q : ℝ := Real.exp (-(2 * Real.pi * d))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity [hf.pos]))
  have hc_pair : ∀ n : ℕ, ‖c ((n + 1 : ℕ) : ℤ)‖ + ‖c (-((n + 1 : ℕ) : ℤ))‖ ≤
      stripHardyNorm f d * q ^ (n + 1) := by
    intro n
    have hb_bound : ∀ᶠ (b : ℝ) in 𝓝[<] d,
        ‖c ((n + 1 : ℕ) : ℤ)‖ + ‖c (-((n + 1 : ℕ) : ℤ))‖ ≤
          (∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ + ‖f ((t : ℂ) - (b : ℂ) * I)‖) *
            Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * b)) := by
      filter_upwards [Ioo_mem_nhdsLT hf.pos, hf.eventually_integrable_horiz] with b hb hb_int
      have hbn : |-b| < d := by simpa [abs_neg, abs_of_pos hb.1] using hb.2
      have hbp : |b| < d := by simpa [abs_of_pos hb.1] using hb.2
      have h1 : ‖c ((n + 1 : ℕ) : ℤ)‖ ≤
          Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * b)) *
            ∫ t : ℝ, ‖f ((t : ℂ) - (b : ℂ) * I)‖ := by
        dsimp [c]
        rw [fourier_eq_shifted_of_funcSpaceBDd hf hbn]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine le_of_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
        dsimp only
        rw [norm_mul, Complex.norm_exp, fourier_shift_re_eq _ t (-b)]
        congr 2
        · push_cast; ring
        · congr 1; push_cast; ring
      have h2 : ‖c (-((n + 1 : ℕ) : ℤ))‖ ≤
          Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * b)) *
            ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ := by
        dsimp [c]
        rw [fourier_eq_shifted_of_funcSpaceBDd hf hbp]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine le_of_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
        dsimp only
        rw [norm_mul, Complex.norm_exp, fourier_shift_re_eq _ t b]
        congr 2
        push_cast; ring
      have htop_int : Integrable (fun t : ℝ ↦ ‖f ((t : ℂ) + (b : ℂ) * I)‖) :=
        (hf.integrable_horiz hbp).norm
      have hbot_int : Integrable (fun t : ℝ ↦ ‖f ((t : ℂ) - (b : ℂ) * I)‖) := by
        simpa [sub_eq_add_neg] using (hf.integrable_horiz hbn).norm
      rw [integral_add htop_int hbot_int]
      linarith [h1, h2]
    have hlim : Tendsto (fun b : ℝ ↦
        (∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ + ‖f ((t : ℂ) - (b : ℂ) * I)‖) *
          Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * b)))
        (𝓝[<] d) (𝓝 (stripHardyNorm f d * q ^ (n + 1))) := by
      have hqpow : q ^ (n + 1) = Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * d)) := by
        dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hqpow]
      refine hf.tendsto_stripHardyNorm.mul ?_
      exact (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).neg)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto hlim hb_bound
  have hc_bound_int : ∀ m : ℤ, m ≠ 0 → ‖c m‖ ≤ stripHardyNorm f d * q ^ Int.natAbs m := by
    intro m hm
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm_eq : m = -(((m.natAbs - 1) + 1 : ℕ) : ℤ) := by omega
      have hle := hc_pair (m.natAbs - 1)
      have hnat : (m.natAbs - 1) + 1 = m.natAbs := by omega
      rw [← hm_eq, hnat] at hle
      linarith [norm_nonneg (c ((m.natAbs : ℕ) : ℤ))]
    · exact absurd rfl hm
    · have hm_eq : m = (((m.natAbs - 1) + 1 : ℕ) : ℤ) := by omega
      have hle := hc_pair (m.natAbs - 1)
      have hnat : (m.natAbs - 1) + 1 = m.natAbs := by omega
      rw [← hm_eq, hnat] at hle
      linarith [norm_nonneg (c (-m))]
  have hgeom_sum : Summable (fun n : ℕ ↦ stripHardyNorm f d * q ^ (n + 1)) := by
    have : (fun n : ℕ ↦ stripHardyNorm f d * q ^ (n + 1)) =
        fun n : ℕ ↦ (stripHardyNorm f d * q) * q ^ n := by ext n; rw [pow_succ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
  have hq_int_sum :
      Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else stripHardyNorm f d * q ^ m.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hs : Summable (fun k : ℕ ↦ stripHardyNorm f d * q ^ k) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
    refine ⟨hs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity [stripHardyNorm_nonneg hf])
      fun k ↦ by split_ifs <;> [positivity [stripHardyNorm_nonneg hf]; simp],
      hs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity [stripHardyNorm_nonneg hf])
        fun k ↦ by split_ifs <;> [positivity [stripHardyNorm_nonneg hf]; simp]⟩
  have hc0_sum : Summable fun m : ℤ ↦ if m = 0 then (0 : ℂ) else c m :=
    Summable.of_norm_bounded hq_int_sum fun m ↦ by
      split_ifs with hm <;> [simp; exact hc_bound_int m hm]
  have hc_sum : Summable c := by
    have heq : c = fun m ↦ (if m = 0 then (0 : ℂ) else c m) + if m = 0 then c 0 else 0 := by
      ext m; split_ifs with hm <;> simp [hm]
    rw [heq]
    exact hc0_sum.add (hasSum_ite_eq (0 : ℤ) (c 0)).summable
  have hPoisson := Real.tsum_eq_tsum_fourier (local_summable_of_funcSpaceBDd hf) hc_sum 0
  have hPoisson0 : (∑' k : ℤ, f (k : ℂ)) = ∑' m : ℤ, c m := by simpa [zero_add] using hPoisson
  have hc0_val : c 0 = ∫ t : ℝ, f (t : ℂ) := by dsimp [c]; rw [Real.fourier_eq']; simp
  have hdiff_eq : (∫ t : ℝ, f (t : ℂ)) - ∑' k : ℤ, f (k : ℂ) =
      -(∑' m : ℤ, if m = 0 then (0 : ℂ) else c m) := by
    rw [hPoisson0, ← hc0_val]
    have hsplit : (∑' m : ℤ, c m) =
        (∑' m : ℤ, if m = 0 then (0 : ℂ) else c m) + ∑' m : ℤ, if m = 0 then c 0 else 0 := by
      rw [← hc0_sum.tsum_add (hasSum_ite_eq (0 : ℤ) (c 0)).summable]
      congr 1 with m; split_ifs with hm <;> simp [hm]
    rw [hsplit, tsum_ite_eq]; ring
  have hpair_sum : Summable fun n : ℕ ↦ ‖c ((n + 1 : ℕ) : ℤ) + c (-((n + 1 : ℕ) : ℤ))‖ :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ (norm_add_le _ _).trans (hc_pair n)
  calc ‖(∫ t : ℝ, f (t : ℂ)) - ∑' k : ℤ, f (k : ℂ)‖
      = ‖∑' m : ℤ, if m = 0 then (0 : ℂ) else c m‖ := by rw [hdiff_eq, norm_neg]
    _ = ‖∑' n : ℕ, (c ((n + 1 : ℕ) : ℤ) + c (-((n + 1 : ℕ) : ℤ)))‖ := by
        rw [tsum_int_split_pair hc_sum]
    _ ≤ ∑' n : ℕ, ‖c ((n + 1 : ℕ) : ℤ) + c (-((n + 1 : ℕ) : ℤ))‖ :=
        norm_tsum_le_tsum_norm hpair_sum
    _ ≤ ∑' n : ℕ, stripHardyNorm f d * q ^ (n + 1) :=
        hpair_sum.tsum_le_tsum (fun n ↦ (norm_add_le _ _).trans (hc_pair n)) hgeom_sum
    _ = stripHardyNorm f d * q / (1 - q) := by
        have heq : (fun n : ℕ ↦ stripHardyNorm f d * q ^ (n + 1)) =
            fun n : ℕ ↦ (stripHardyNorm f d * q) * q ^ n := by ext n; rw [pow_succ]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
        ring

/-- For every `f ∈ B(D_d)` and mesh step `h > 0`, the infinite lattice series `∑' k : ℤ, f (k * h)`
is summable. -/
theorem FuncSpaceBDd.summable_sample {d h : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (hh : 0 < h) :
    Summable fun k : ℤ ↦ f (((k : ℝ) * h : ℝ) : ℂ) := by
  have hsc := hf.comp_mul_ofReal hh
  let K : Compacts ℝ := ⟨{0}, isCompact_singleton⟩
  have hloc := local_summable_of_funcSpaceBDd hsc K
  refine Summable.of_norm_bounded hloc fun k ↦ ?_
  have h0 : (0 : ℝ) ∈ (K : Set ℝ) := rfl
  have hle := ContinuousMap.norm_coe_le_norm
    (((⟨fun t : ℝ ↦ f ((h : ℂ) * (t : ℂ)), hsc.differentiableOn.continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa [Quadrature.mem_openStrip_iff] using hsc.pos⟩ : C(ℝ, ℂ)).comp
      (ContinuousMap.addRight k)).restrict K) ⟨0, h0⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_addRight, ContinuousMap.coe_mk, zero_add] at hle
  have harg : (h : ℂ) * ((k : ℝ) : ℂ) = (((k : ℝ) * h : ℝ) : ℂ) := by push_cast; ring
  simpa only [harg] using hle

/-- **Stenger's Infinite Trapezoidal Quadrature Error Bound (Theorem 3.4)**:
For `f ∈ Approximation.FuncSpaceBDd d` and every step size `h > 0`,
`‖(∫ t : ℝ, f t) - h * ∑' k : ℤ, f (k * h)‖` is at most
`stripHardyNorm f d * exp(-2πd/h) / (1 - exp(-2πd/h))`. -/
theorem tsum_sub_integral_le_of_funcSpaceBDd {d h : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    (hh : 0 < h) :
    ‖(∫ t : ℝ, f (t : ℂ)) - (h : ℂ) * ∑' k : ℤ, f (((k : ℝ) * h : ℝ) : ℂ)‖ ≤
      stripHardyNorm f d * Real.exp (-(2 * Real.pi * d / h)) /
        (1 - Real.exp (-(2 * Real.pi * d / h))) := by
  let g : ℂ → ℂ := fun z ↦ f ((h : ℂ) * z)
  have hg := hf.comp_mul_ofReal hh
  have hunit := tsum_sub_integral_le_of_funcSpaceBDd_unit hg
  have hnorm_sc : stripHardyNorm g (d / h) = stripHardyNorm f d / h :=
    stripHardyNorm_comp_mul_ofReal hf hh
  have hint_eq : (∫ t : ℝ, g (t : ℂ)) = h⁻¹ • ∫ t : ℝ, f (t : ℂ) := by
    have heq : (fun t : ℝ ↦ g (t : ℂ)) = fun t : ℝ ↦ f ((h * t : ℝ) : ℂ) := by
      ext t; dsimp [g]; push_cast; ring
    rw [heq, Measure.integral_comp_mul_left (fun t : ℝ ↦ f (t : ℂ)) h,
      abs_of_pos (inv_pos.mpr hh)]
  have hsum_eq : (∑' k : ℤ, g (k : ℂ)) = ∑' k : ℤ, f (((k : ℝ) * h : ℝ) : ℂ) := by
    refine tsum_congr fun k ↦ ?_
    dsimp [g]; congr 1; push_cast; ring
  have hmul_eq : (∫ t : ℝ, f (t : ℂ)) - (h : ℂ) * ∑' k : ℤ, f (((k : ℝ) * h : ℝ) : ℂ) =
      (h : ℂ) * ((∫ t : ℝ, g (t : ℂ)) - ∑' k : ℤ, g (k : ℂ)) := by
    rw [hint_eq, hsum_eq, Complex.real_smul, Complex.ofReal_inv, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul]
  rw [hmul_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hbound := mul_le_mul_of_nonneg_left hunit hh.le
  rw [hnorm_sc] at hbound
  refine hbound.trans_eq ?_
  have hh0 : h ≠ 0 := hh.ne'
  have heq_exp : 2 * Real.pi * (d / h) = 2 * Real.pi * d / h := by ring
  rw [heq_exp]
  field_simp

/-- Real-valued specialization of `Approximation.tsum_sub_integral_le_of_funcSpaceBDd`:
if `g : ℝ → ℝ` agrees on `ℝ` with `f ∈ B(D_d)`, then `k ↦ g (k * h)` is summable and
`|(∫ t : ℝ, g t) - h * ∑' k : ℤ, g (k * h)|` is at most
`stripHardyNorm f d * exp(-2πd/h) / (1 - exp(-2πd/h))`. -/
theorem abs_tsum_sub_integral_le_of_funcSpaceBDd {g : ℝ → ℝ} {f : ℂ → ℂ} {d h : ℝ}
    (hf : FuncSpaceBDd d f) (hh : 0 < h) (hfg : ∀ t : ℝ, f (t : ℂ) = (g t : ℂ)) :
    Summable (fun k : ℤ ↦ g ((k : ℝ) * h)) ∧
      |(∫ t : ℝ, g t) - h * ∑' k : ℤ, g ((k : ℝ) * h)| ≤
        stripHardyNorm f d * Real.exp (-(2 * Real.pi * d / h)) /
          (1 - Real.exp (-(2 * Real.pi * d / h))) := by
  have hsum_c : Summable fun k : ℤ ↦ ((g ((k : ℝ) * h) : ℝ) : ℂ) := by
    simpa only [hfg] using hf.summable_sample hh
  refine ⟨Complex.summable_ofReal.mp hsum_c, ?_⟩
  have hbound := tsum_sub_integral_le_of_funcSpaceBDd hf hh
  have htsum_eq : (∑' k : ℤ, f (((k : ℝ) * h : ℝ) : ℂ)) =
      ((∑' k : ℤ, g ((k : ℝ) * h) : ℝ) : ℂ) := by
    simp_rw [hfg, Complex.ofReal_tsum]
  have hint_eq : (∫ t : ℝ, f (t : ℂ)) = ((∫ t : ℝ, g t : ℝ) : ℂ) := by
    simp_rw [hfg]; exact integral_complex_ofReal
  rw [htsum_eq, hint_eq] at hbound
  simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using hbound

end StengerQuadrature

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witness

private lemma cosh_add_ofReal_mul_I_re (x y : ℝ) :
    (Complex.cosh ((x : ℂ) + (y : ℂ) * I)).re = Real.cosh x * Real.cos y := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [add_re, mul_re, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul, add_zero]

private lemma inv_cosh_norm_le {x y : ℝ} (hy : |y| ≤ Real.pi / 4) :
    ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤
      (2 * (Real.cos (Real.pi / 4))⁻¹) * Real.exp (-|x|) := by
  have hcos_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos y := by
    rw [← Real.cos_abs y]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg y, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hy
  have hcosh_ge : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs x, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]
  have hre_ge : Real.cos (Real.pi / 4) * (Real.exp |x| / 2) ≤
      (Complex.cosh ((x : ℂ) + (y : ℂ) * I)).re := by
    rw [cosh_add_ofReal_mul_I_re, mul_comm (Real.cosh x) (Real.cos y)]
    exact mul_le_mul hcos_ge hcosh_ge (by positivity) (hcos_pos.le.trans hcos_ge)
  have hnorm_ge : Real.cos (Real.pi / 4) * (Real.exp |x| / 2) ≤
      ‖Complex.cosh ((x : ℂ) + (y : ℂ) * I)‖ :=
    hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  rw [norm_inv]
  refine (inv_anti₀ (by positivity) hnorm_ge).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

private lemma integrable_exp_neg_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith : (-1 : ℝ) < 0) 0).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx]; ring_nf) measurableSet_Ioi
  have hd : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic one_pos 0).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ici]
  exact hd.union hi

/-- Positive witness: `z ↦ (Complex.cosh z)⁻¹` belongs to
`Approximation.FuncSpaceBDd (Real.pi / 4)`. -/
theorem funcSpaceBDd_inv_cosh : FuncSpaceBDd (Real.pi / 4) (fun z : ℂ ↦ (Complex.cosh z)⁻¹) := by
  have hd : (0 : ℝ) < Real.pi / 4 := by positivity
  let C : ℝ := 2 * (Real.cos (Real.pi / 4))⁻¹
  have hC : 0 ≤ C := by
    have : 0 < Real.cos (Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    positivity
  have hcosh_ne_cl : ∀ x y : ℝ, |y| ≤ Real.pi / 4 →
      Complex.cosh ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun x y hy h0 ↦ by
    have hre := cosh_add_ofReal_mul_I_re x y
    rw [h0, zero_re] at hre
    have h1 : 0 < Real.cos y := by
      rcases abs_le.mp hy with ⟨hy1, hy2⟩
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith [Real.cosh_pos x]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.cosh z)⁻¹)
      (Quadrature.openStrip (Real.pi / 4)) := fun z hz ↦ by
    have hne : Complex.cosh z ≠ 0 := by
      rw [Quadrature.mem_openStrip_iff] at hz
      simpa [Complex.re_add_im] using hcosh_ne_cl z.re z.im hz.le
    exact ((Complex.differentiableAt_cosh (x := z)).inv hne).differentiableWithinAt
  have hver_int : ∀ x : ℝ, IntegrableOn
      (fun y : ℝ ↦ ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖)
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := fun x ↦
    ((ContinuousOn.norm ((Complex.continuous_cosh.comp (by fun_prop)).continuousOn.inv₀
      fun y hy ↦ hcosh_ne_cl x y (abs_le.mpr hy))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hver_le : ∀ x : ℝ, ∫ y in Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
      ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ (Real.pi / 2) * (C * Real.exp (-|x|)) :=
    fun x ↦ by
      have hconst : (∫ _y in Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), C * Real.exp (-|x|)) =
          (Real.pi / 2) * (C * Real.exp (-|x|)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (hver_int x) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun y hy ↦ inv_cosh_norm_le (abs_lt.mpr hy).le
  have hlim_exp : Tendsto (fun x : ℝ ↦ (Real.pi / 2) * (C * Real.exp (-|x|))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop)
    simpa only [mul_zero] using (h1.const_mul C).const_mul (Real.pi / 2)
  have hlim_exp_bot :
      Tendsto (fun x : ℝ ↦ (Real.pi / 2) * (C * Real.exp (-|x|))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-|x|)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_abs_atBot_atTop)
    simpa only [mul_zero] using (h1.const_mul C).const_mul (Real.pi / 2)
  have hhoriz_int : ∀ y ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      Integrable (fun x : ℝ ↦ ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ +
        ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖) := by
    intro y hy
    have hy_abs : |y| ≤ Real.pi / 4 := abs_le.mpr hy
    have hy_neg : |-y| ≤ Real.pi / 4 := by rwa [abs_neg]
    have hcont : Continuous (fun x : ℝ ↦ ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ +
        ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖) :=
      (Continuous.norm ((Complex.continuous_cosh.comp (by fun_prop)).inv₀
        fun x ↦ hcosh_ne_cl x y hy_abs)).add
        (Continuous.norm ((Complex.continuous_cosh.comp (by fun_prop)).inv₀
          fun x ↦ by simpa [sub_eq_add_neg] using hcosh_ne_cl x (-y) hy_neg))
    refine (integrable_exp_neg_abs.const_mul (2 * C)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ C * Real.exp (-|x|) :=
      inv_cosh_norm_le (x := x) hy_abs
    have h2 : ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖ ≤ C * Real.exp (-|x|) := by
      rw [show (x : ℂ) - (y : ℂ) * I = (x : ℂ) + ((-y : ℝ) : ℂ) * I by push_cast; ring]
      exact inv_cosh_norm_le (x := x) hy_neg
    linarith
  have hlim_bd : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ +
      ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖) (𝓝[<] (Real.pi / 4))
      (𝓝 (∫ x : ℝ, ‖(Complex.cosh ((x : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * I))⁻¹‖ +
        ‖(Complex.cosh ((x : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * I))⁻¹‖)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ (2 * C) * Real.exp (-|x|)) ?_ ?_ (integrable_exp_neg_abs.const_mul (2 * C)) ?_
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      exact (hhoriz_int y ⟨by linarith [hy.1], hy.2.le⟩).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT hd] with y hy
      refine ae_of_all _ fun x ↦ ?_
      have hy_abs : |y| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      have hy_neg : |-y| ≤ Real.pi / 4 := by rwa [abs_neg]
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ C * Real.exp (-|x|) :=
        inv_cosh_norm_le (x := x) hy_abs
      have h2 : ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖ ≤ C * Real.exp (-|x|) := by
        rw [show (x : ℂ) - (y : ℂ) * I = (x : ℂ) + ((-y : ℝ) : ℂ) * I by push_cast; ring]
        exact inv_cosh_norm_le (x := x) hy_neg
      linarith
    · refine ae_of_all _ fun x ↦ ?_
      have hca1 : ContinuousAt (fun y : ℝ ↦ ‖(Complex.cosh ((x : ℂ) + (y : ℂ) * I))⁻¹‖)
          (Real.pi / 4) :=
        ((Complex.continuous_cosh.continuousAt.comp
          (by fun_prop : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (Real.pi / 4))).inv₀
          (hcosh_ne_cl x (Real.pi / 4) (by rw [abs_of_pos hd]))).norm
      have hca2 : ContinuousAt (fun y : ℝ ↦ ‖(Complex.cosh ((x : ℂ) - (y : ℂ) * I))⁻¹‖)
          (Real.pi / 4) :=
        ((Complex.continuous_cosh.continuousAt.comp
          (by fun_prop : ContinuousAt (fun y : ℝ ↦ (x : ℂ) - (y : ℂ) * I) (Real.pi / 4))).inv₀
          (by
            simpa [sub_eq_add_neg] using
              hcosh_ne_cl x (-(Real.pi / 4)) (by rw [abs_neg, abs_of_pos hd]))).norm
      exact (hca1.add hca2).tendsto.mono_left nhdsWithin_le_nhds
  rw [funcSpaceBDd_iff]
  refine ⟨hd, hdiff, hver_int,
    squeeze_zero (fun x ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
      hver_le hlim_exp,
    squeeze_zero (fun x ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
      hver_le hlim_exp_bot,
    ?_, ⟨_, hlim_bd⟩⟩
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  exact hhoriz_int y ⟨by linarith [hy.1], hy.2.le⟩

/-- Negative witness: constant functions do not belong to `Approximation.FuncSpaceBDd d`. -/
theorem not_funcSpaceBDd_const_one {d : ℝ} (hd : 0 < d) :
    ¬ FuncSpaceBDd d (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro hf
  have hconst : (fun _ : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖(1 : ℂ)‖) = fun _ : ℝ ↦ 2 * d := by
    ext x
    rw [norm_one, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hlim := hf.tendsto_vert_atTop
  rw [hconst] at hlim
  have heq : 2 * d = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- Joint non-vacuity and non-triviality witness for `Approximation.FuncSpaceBDd`. -/
theorem exists_and_exists_not_funcSpaceBDd :
    (∃ (d : ℝ) (f : ℂ → ℂ), FuncSpaceBDd d f) ∧
      ∃ (d : ℝ) (g : ℂ → ℂ), 0 < d ∧ ¬ FuncSpaceBDd d g :=
  ⟨⟨Real.pi / 4, fun z ↦ (Complex.cosh z)⁻¹, funcSpaceBDd_inv_cosh⟩,
    ⟨1, fun _ ↦ 1, one_pos, not_funcSpaceBDd_const_one one_pos⟩⟩

end Witness

end Approximation
