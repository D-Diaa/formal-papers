module

public import PaperLib.NumericalAnalysis.Approximation.DeSinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strip Hardy Space $H^1(\mathscr{D}_d)$, Cardinal Sinc Series, and Witnesses

This module defines the strip Hardy space $H^1(\mathscr{D}_d)$ (`Approximation.IsStripHardyOne`)
on $\mathscr{D}_d = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < d\}$, proves uniform horizontal strip
decay (`Approximation.IsStripHardyOne.tendsto_horiz`) via Cauchy's area mean-value inequality and
dominated convergence, defines the cardinal Sinc basis `Approximation.sincSeries`, truncated and
infinite Sinc approximants (`Approximation.sincApprox`, `Approximation.sincApproxC`,
`Approximation.sincInfC`), Stenger's optimal step size `Approximation.stengerOptimalStep`, and
establishes `[Nontrivial]` membership and strip-width sharpness witnesses.

## Main declarations

* `Approximation.IsStripHardyOne`, `Approximation.isStripHardyOne_def`,
  `Approximation.isStripHardyOne_iff`, `Approximation.IsStripHardyOne.differentiableOn`,
  `Approximation.IsStripHardyOne.continuousOn_strip`,
  `Approximation.IsStripHardyOne.integrable_horiz`,
  `Approximation.IsStripHardyOne.exists_horiz_l1_bound`,
  `Approximation.IsStripHardyOne.tendsto_horiz`.
* `Approximation.sincSeries`, `Approximation.sincSeries_def`,
  `Approximation.sincSeries_eq_sinc`, `Approximation.sincSeries_of_ne`,
  `Approximation.sincSeries_self`, `Approximation.sincSeries_intCast_mul`,
  `Approximation.abs_sincSeries_le_one`, `Approximation.continuous_sincSeries`.
* `Approximation.sincApprox`, `Approximation.sincApprox_def`, `Approximation.sincApproxC`,
  `Approximation.sincApproxC_def`, `Approximation.sincInfC`, `Approximation.sincInfC_def`,
  `Approximation.sincInfC_eq_deSincInf`, `Approximation.sincApprox_grid`,
  `Approximation.sincInfC_intCast_mul`, `Approximation.summable_sincInfC_of_expDecay`.
* `Approximation.stengerOptimalStep`, `Approximation.stengerOptimalStep_def`,
  `Approximation.stengerOptimalStep_pos`, `Approximation.stengerOptimalStep_sq`.
* `Approximation.isStripHardyOne_gaussian`, `Approximation.isStripHardyOne_inv_sq_add_one`,
  `Approximation.not_isStripHardyOne_const_one`, `Approximation.not_isStripHardyOne_inv_sub_I`,
  `Approximation.not_isStripHardyOne_inv_sq_add_one_gt`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Approximation

/-! ### 1. Strip Hardy Space $H^1(\mathscr{D}_d)$ and Area Mean-Value Strip Decay -/

/-- Strip Hardy space $H^1(\mathscr{D}_d)$: `f : ℂ → ℂ` is holomorphic on the horizontal strip
$\mathscr{D}_d = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < d\}$, integrable along every horizontal
line $\mathrm{Im}\, z = y$ ($y \in (-d, d)$), and admits a uniform $L^1(\mathbb{R})$ bound
across all horizontal lines in $\mathscr{D}_d$. -/
def IsStripHardyOne (f : ℂ → ℂ) (d : ℝ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | |z.im| < d} ∧
    (∀ y ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))) ∧
    ∃ M : ℝ, ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M

/-- Defining predicate formula for `Approximation.IsStripHardyOne`. -/
theorem isStripHardyOne_def (f : ℂ → ℂ) (d : ℝ) :
    IsStripHardyOne f d =
      (DifferentiableOn ℂ f {z : ℂ | |z.im| < d} ∧
        (∀ y ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))) ∧
        ∃ M : ℝ, ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M) := rfl

/-- Characterization of `Approximation.IsStripHardyOne`. -/
@[simp, grind =]
theorem isStripHardyOne_iff {f : ℂ → ℂ} {d : ℝ} :
    IsStripHardyOne f d ↔
      DifferentiableOn ℂ f {z : ℂ | |z.im| < d} ∧
        (∀ y ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))) ∧
        ∃ M : ℝ, ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M := Iff.rfl

/-- Holomorphy on `{z : ℂ | |z.im| < d}` from `IsStripHardyOne`. -/
theorem IsStripHardyOne.differentiableOn {f : ℂ → ℂ} {d : ℝ} (hf : IsStripHardyOne f d) :
    DifferentiableOn ℂ f {z : ℂ | |z.im| < d} :=
  (isStripHardyOne_iff.mp hf).1

/-- Continuity on `{z : ℂ | |z.im| < d}` from `IsStripHardyOne`. -/
theorem IsStripHardyOne.continuousOn_strip {f : ℂ → ℂ} {d : ℝ} (hf : IsStripHardyOne f d) :
    ContinuousOn f {z : ℂ | |z.im| < d} :=
  hf.differentiableOn.continuousOn

/-- Horizontal line integrability from `IsStripHardyOne`. -/
theorem IsStripHardyOne.integrable_horiz {f : ℂ → ℂ} {d : ℝ} (hf : IsStripHardyOne f d)
    {y : ℝ} (hy : y ∈ Set.Ioo (-d) d) :
    Integrable (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) :=
  (isStripHardyOne_iff.mp hf).2.1 y hy

/-- Existence of a nonnegative uniform horizontal $L^1(\mathbb{R})$ bound on `(-d, d)` when
`0 < d`. -/
theorem IsStripHardyOne.exists_horiz_l1_bound {f : ℂ → ℂ} {d : ℝ} (hd : 0 < d)
    (hf : IsStripHardyOne f d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isStripHardyOne_iff.mp hf).2.2
  have hM0 : 0 ≤ M :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (hM 0 ⟨neg_lt_zero.mpr hd, hd⟩)
  exact ⟨M, hM0, hM⟩

private lemma intervalIntegrable_intervalIntegral_of_continuousOn {F : ℝ → ℝ → ℝ}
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

private lemma norm_le_inv_pi_mul_sq_integral_rect_real {f : ℂ → ℂ} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < d) (x₀ : ℝ) :
    Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2}
  have hB_open : IsOpen B :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hB_sub_box : B ⊆ Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀ := by
    intro p hp
    have h1 : p.1 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.2, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    have h2 : p.2 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.1, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    rw [← sq_abs p.1, ← sq_abs r₀, abs_of_pos hr₀_pos] at h1
    rw [← sq_abs p.2, ← sq_abs r₀, abs_of_pos hr₀_pos] at h2
    exact ⟨abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h1).le,
      abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h2).le⟩
  let φ : ℝ × ℝ → ℝ := B.indicator fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖
  have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) := by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt hr₀_lt
  have hInt_box : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) :=
    hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hφ_int : Integrable φ :=
    (integrable_indicator_iff hB_open.measurableSet).mpr (hInt_box.mono_set hB_sub_box)
  have hpolar := integral_comp_polarCoord_symm φ
  have hφ_le_box : ∀ p : ℝ × ℝ, φ p ≤
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀).indicator
        (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) p := by
    intro p
    by_cases hp : p ∈ B
    · dsimp [φ]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hB_sub_box hp)]
    · dsimp [φ]
      rw [Set.indicator_of_notMem hp]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have hInt_upper : ∫ p : ℝ × ℝ, φ p ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have hle1 : ∫ p : ℝ × ℝ, φ p ≤
        ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ := by
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      exact integral_mono hφ_int
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hInt_box)
        hφ_le_box
    have hprod : ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ =
        ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      have hInt_box_prod :
          IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
            (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) (volume.prod volume) := by
        simpa only [← Measure.volume_eq_prod] using hInt_box
      rw [Measure.volume_eq_prod,
        ← setIntegral_prod_swap (Set.Icc (-r₀) r₀) (Set.Icc (-r₀) r₀)
          (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)]
      change ∫ (z : ℝ × ℝ) in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ((fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) ∘ Prod.swap) z
          ∂(volume.prod volume) = _
      rw [setIntegral_prod _ hInt_box_prod.swap,
        intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_add_right_eq_self
          (fun u : ℝ ↦ (Set.Icc (x₀ - r₀) (x₀ + r₀)).indicator
            (fun y : ℝ ↦ ‖f ((y : ℂ) + (v : ℂ) * I)‖) u) x₀]
      congr 1 with u
      by_cases hu : u ∈ Set.Icc (-r₀) r₀
      · have hu' : u + x₀ ∈ Set.Icc (x₀ - r₀) (x₀ + r₀) :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        dsimp only [Function.comp_apply, Prod.swap]
        rw [add_comm x₀ u]
      · have hu' : u + x₀ ∉ Set.Icc (x₀ - r₀) (x₀ + r₀) := by
          intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    exact hle1.trans_eq hprod
  let g_cyl : ℝ × ℝ → ℝ :=
    fun p : ℝ × ℝ ↦ p.1 * ‖f ((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖
  have hcont_cyl : ContinuousOn g_cyl (Set.Icc 0 r₀ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine (continuous_fst.continuousOn).mul (ContinuousOn.norm ?_)
    refine hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    have hre : ((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)).im = p.1 * Real.sin p.2 := by
      simp [mul_im, Complex.exp_ofReal_mul_I_im]
    change |((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)).im| < d
    rw [hre, abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right hp.1.1 (Real.abs_sin_le_one p.2)).trans_lt
      (hp.1.2.trans_lt hr₀_lt)
  have hInt_cyl : IntegrableOn g_cyl (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (hcont_cyl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpolar_eq : ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) =
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have h_eqOn : Set.EqOn (fun p ↦ p.1 • φ (polarCoord.symm p))
        ((Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator g_cyl) polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      have hsq_polar : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm p ∈ B ↔ p.1 < r₀ := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < r₀ ^ 2 ↔ p.1 < r₀
        rw [hsq_polar]
        exact sq_lt_sq₀ hp1.le hr₀_pos.le
      by_cases hpr : p.1 < r₀
      · have hp_mem : p ∈ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hpr⟩, hp2⟩
        dsimp only
        rw [Set.indicator_of_mem hp_mem, smul_eq_mul]
        dsimp [φ, g_cyl]
        rw [Set.indicator_of_mem (hmem_iff.mpr hpr)]
        congr 3
        simp only [polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
        push_cast
        ring
      · have hp_not : p ∉ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpr h.1.2
        dsimp only
        rw [Set.indicator_of_notMem hp_not, smul_eq_mul]
        dsimp [φ]
        rw [Set.indicator_of_notMem (mt hmem_iff.mp hpr), mul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_eqOn]
    have hsub_target : Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hInt_cyl_prod : IntegrableOn g_cyl
        (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hInt_cyl
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_comm, Set.inter_eq_left.mpr hsub_target, Measure.volume_eq_prod,
      setIntegral_prod _ hInt_cyl_prod,
      intervalIntegral.integral_of_le hr₀_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have hlower : Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ ≤
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have hcirc : ∀ r ∈ Set.Ioc 0 r₀,
        2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤ ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
      intro r hr
      have hdiff_ball : DiffContOnCl ℂ f (Metric.ball (x₀ : ℂ) |r|) := by
        rw [abs_of_pos hr.1]
        refine ⟨hf_diff.mono fun z hz ↦ ?_, hf_diff.continuousOn.mono fun z hz ↦ ?_⟩
        · rw [Metric.mem_ball, Complex.dist_eq] at hz
          have him : |z.im| ≤ ‖z - (x₀ : ℂ)‖ := by
            simpa [sub_im, ofReal_im] using Complex.abs_im_le_norm (z - (x₀ : ℂ))
          exact (him.trans (hz.le.trans hr.2)).trans_lt hr₀_lt
        · rw [closure_ball (x₀ : ℂ) hr.1.ne', Metric.mem_closedBall, Complex.dist_eq] at hz
          have him : |z.im| ≤ ‖z - (x₀ : ℂ)‖ := by
            simpa [sub_im, ofReal_im] using Complex.abs_im_le_norm (z - (x₀ : ℂ))
          exact ((him.trans hz).trans hr.2).trans_lt hr₀_lt
      have havg : Real.circleAverage f (x₀ : ℂ) r = f (x₀ : ℂ) := hdiff_ball.circleAverage
      have hnorm_avg : ‖f (x₀ : ℂ)‖ ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
        rw [← havg, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        simpa [circleMap] using intervalIntegral.norm_integral_le_integral_norm
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hper : Function.Periodic
          (fun θ : ℝ ↦ ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) (2 * Real.pi) := by
        intro θ
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
            Complex.exp ((θ : ℂ) * I) := by
          rw [ofReal_add, add_mul, Complex.exp_add]
          simp [ofReal_mul, ofReal_ofNat]
        simp only [hexp]
      have hshift_per : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ =
          ∫ θ in (-Real.pi)..Real.pi,
            ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
        simpa [neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] using
          (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
      rw [hshift_per] at hnorm_avg
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : 2 * Real.pi * ‖f (x₀ : ℂ)‖ ≤
          ∫ θ in (-Real.pi)..Real.pi, ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
        (le_inv_mul_iff₀ h2pi_pos).mp hnorm_avg
      calc 2 * Real.pi * r * ‖f (x₀ : ℂ)‖
          = r * (2 * Real.pi * ‖f (x₀ : ℂ)‖) := by ring
        _ ≤ r * ∫ θ in (-Real.pi)..Real.pi,
              ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
            mul_le_mul_of_nonneg_left h1 hr.1.le
        _ = ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
            rw [← intervalIntegral.integral_const_mul]
    have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ 2 * Real.pi * r * ‖f (x₀ : ℂ)‖) volume 0 r₀ :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 r₀
    have hint_rhs : IntervalIntegrable
        (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ)) volume 0 r₀ :=
      intervalIntegrable_intervalIntegral_of_continuousOn hr₀_pos.le (by linarith [Real.pi_pos])
        hcont_cyl
    have hmono_int : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤
        ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) :=
      intervalIntegral.integral_mono_on hr₀_pos.le hint_lhs hint_rhs fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · simp [g_cyl]
        · exact hcirc r ⟨hr0, hr.2⟩
    have hcalc : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ =
        Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ := by
      have heq : (fun r : ℝ ↦ 2 * Real.pi * r * ‖f (x₀ : ℂ)‖) =
          fun r : ℝ ↦ (2 * Real.pi * ‖f (x₀ : ℂ)‖) * r := by ext r; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      ring
    exact hcalc.symm.trans_le hmono_int
  calc Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖
      ≤ ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := hlower
    _ = ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) := hpolar_eq.symm
    _ = ∫ p : ℝ × ℝ, φ p := hpolar
    _ ≤ ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := hInt_upper

private lemma intervalIntegral_swap_box {φ : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hφ : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ v in c..d, ∫ u in a..b, φ u v) = ∫ u in a..b, ∫ v in c..d, φ u v := by
  have hInt : IntegrableOn (fun p : ℝ × ℝ ↦ φ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using
      hφ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : (∫ v in c..d, ∫ u in a..b, φ u v) =
      ∫ p in Set.Icc c d ×ˢ Set.Icc a b, φ p.2 p.1 ∂(volume.prod volume) := by
    rw [setIntegral_prod (fun p : ℝ × ℝ ↦ φ p.2 p.1) hInt.swap,
      intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hswap : (∫ p in Set.Icc c d ×ˢ Set.Icc a b, φ p.2 p.1 ∂(volume.prod volume)) =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, φ p.1 p.2 ∂(volume.prod volume) :=
    setIntegral_prod_swap (Set.Icc a b) (Set.Icc c d) (fun p : ℝ × ℝ ↦ φ p.1 p.2)
  have h2 : (∫ u in a..b, ∫ v in c..d, φ u v) =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, φ p.1 p.2 ∂(volume.prod volume) := by
    rw [setIntegral_prod (fun p : ℝ × ℝ ↦ φ p.1 p.2) hInt,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact h1.trans (hswap.trans h2.symm)

private lemma norm_le_inv_pi_mul_sq_integral_substrip {f : ℂ → ℂ} {d b₀ x₀ y₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hb₀_pos : 0 < b₀) (hb₀_lt : b₀ < d) (hy₀ : y₀ ∈ Set.Icc (-b₀) b₀) :
    let r₀ := (d - b₀) / 2
    let B := (d + b₀) / 2
    Real.pi * r₀ ^ 2 * ‖f ((x₀ : ℂ) + (y₀ : ℂ) * I)‖ ≤
      ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (-B)..B, ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  intro r₀ B
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hy₀_abs : |y₀| ≤ b₀ := abs_le.mpr hy₀
  have hd_sub : 0 < d - |y₀| := by linarith
  have hr₀_lt : r₀ < d - |y₀| := by dsimp [r₀]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hB_le : B < d := by dsimp [B]; linarith
  let f_shift : ℂ → ℂ := fun z ↦ f (z + (y₀ : ℂ) * I)
  have hfs_diff : DifferentiableOn ℂ f_shift {z : ℂ | |z.im| < d - |y₀|} := by
    refine hf_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn
      fun z hz ↦ ?_
    have him : |(z + (y₀ : ℂ) * I).im| = |z.im + y₀| := by
      simp [add_im, ofReal_im, mul_im, I_im, I_re]
    change |(z + (y₀ : ℂ) * I).im| < d
    rw [him]
    exact (abs_add_le z.im y₀).trans_lt (by linarith [show |z.im| < d - |y₀| from hz])
  have hrect := norm_le_inv_pi_mul_sq_integral_rect_real hfs_diff hr₀_pos hr₀_lt x₀
  have hrect_eq : (∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀),
        ‖f_shift ((u : ℂ) + (v : ℂ) * I)‖) =
      ∫ v in (y₀ - r₀)..(y₀ + r₀), ∫ u in (x₀ - r₀)..(x₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have hcongr : (fun v : ℝ ↦ ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f_shift ((u : ℂ) + (v : ℂ) * I)‖) =
        fun v : ℝ ↦ ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + ((v + y₀ : ℝ) : ℂ) * I)‖ := by
      ext v
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [f_shift]
      congr 2
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_comp_add_right
      (fun v : ℝ ↦ ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖) y₀]
    congr 1 <;> ring
  have hmono_v : ∫ v in (y₀ - r₀)..(y₀ + r₀), ∫ u in (x₀ - r₀)..(x₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
      ∫ v in (-B)..B, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have h1 : -B ≤ y₀ - r₀ := by dsimp [B, r₀]; linarith [hy₀.1]
    have h2 : y₀ - r₀ ≤ y₀ + r₀ := by linarith
    have h3 : y₀ + r₀ ≤ B := by dsimp [B, r₀]; linarith [hy₀.2]
    have hcont_uv : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-B) B ×ˢ Set.Icc (x₀ - r₀) (x₀ + r₀)) := by
      refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      have him : |((p.2 : ℂ) + (p.1 : ℂ) * I).im| = |p.1| := by simp
      change |((p.2 : ℂ) + (p.1 : ℂ) * I).im| < d
      rw [him]
      exact (abs_le.mpr hp.1).trans_lt hB_le
    refine intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ fun v ↦ ?_)
      (intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith) hcont_uv)
    exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ norm_nonneg _
  have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (x₀ - r₀) (x₀ + r₀) ×ˢ Set.Icc (-B) B) := by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    have him : |((p.1 : ℂ) + (p.2 : ℂ) * I).im| = |p.2| := by simp
    change |((p.1 : ℂ) + (p.2 : ℂ) * I).im| < d
    rw [him]
    exact (abs_le.mpr hp.2).trans_lt hB_le
  have hx₀_le : x₀ - r₀ ≤ x₀ + r₀ := by linarith
  have hB_le_neg : -B ≤ B := by linarith
  have hswap := @intervalIntegral_swap_box (fun u v : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
    (x₀ - r₀) (x₀ + r₀) (-B) B hx₀_le hB_le_neg hcont_box
  have hfs0 : f_shift (x₀ : ℂ) = f ((x₀ : ℂ) + (y₀ : ℂ) * I) := rfl
  rw [hfs0, hrect_eq] at hrect
  exact hrect.trans (hmono_v.trans_eq hswap)

/-- **Uniform horizontal strip decay (`IsStripHardyOne.tendsto_horiz`)**: if `f` belongs to the
strip Hardy space $H^1(\mathscr{D}_d)$ (`0 < d`), then `‖f (t + b * I)‖ → 0` as `|t| → ∞`,
uniformly across every closed substrip `b ∈ [-b₀, b₀]` (`0 < b₀ < d`). -/
theorem IsStripHardyOne.tendsto_horiz {f : ℂ → ℂ} {d : ℝ} (hd : 0 < d)
    (hf : IsStripHardyOne f d) :
    ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
  intro b₀ hb₀ ε hε
  obtain ⟨M, _, hM⟩ := hf.exists_horiz_l1_bound hd
  let r₀ := (d - b₀) / 2
  let B := (d + b₀) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [hb₀.2]
  have hB_pos : 0 < B := by dsimp [B]; linarith [hb₀.1]
  have hB_lt : B < d := by dsimp [B]; linarith [hb₀.2]
  let G : ℝ → ℝ := fun u ↦ ∫ v in (-B)..B, ‖f ((u : ℂ) + (v : ℂ) * I)‖
  have hG_nn : ∀ u : ℝ, 0 ≤ G u := fun u ↦
    intervalIntegral.integral_nonneg (by linarith) fun v _ ↦ norm_nonneg _
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro u₀
    have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc (u₀ - 1) (u₀ + 1) ×ˢ Set.Icc (-B) B) := by
      refine ContinuousOn.norm (hf.continuousOn_strip.comp (by fun_prop) fun p hp ↦ ?_)
      have him : |((p.1 : ℂ) + (p.2 : ℂ) * I).im| = |p.2| := by simp
      change |((p.1 : ℂ) + (p.2 : ℂ) * I).im| < d
      rw [him]
      exact (abs_le.mpr hp.2).trans_lt hB_lt
    have hF_unif : ∀ᶠ u : ℝ in 𝓝 u₀,
        AEStronglyMeasurable (fun v : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
          (volume.restrict (Set.uIoc (-B) B)) := by
      filter_upwards [Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1)]
        with u (hu : u ∈ Set.Icc (u₀ - 1) (u₀ + 1))
      have hcont_u : ContinuousOn (fun v : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) (Set.Icc (-B) B) :=
        hcont_box.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hu, hv⟩
      exact (hcont_u.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [Set.uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self)
          le_rfl)
    have hF_bound : ∀ᶠ u : ℝ in 𝓝 u₀, ∀ᵐ v : ℝ, v ∈ Set.uIoc (-B) B →
        ‖‖f ((u : ℂ) + (v : ℂ) * I)‖‖ ≤
          sSup ((fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) ''
            (Set.Icc (u₀ - 1) (u₀ + 1) ×ˢ Set.Icc (-B) B)) := by
      filter_upwards [Icc_mem_nhds (by linarith : u₀ - 1 < u₀) (by linarith : u₀ < u₀ + 1)]
        with u (hu : u ∈ Set.Icc (u₀ - 1) (u₀ + 1))
      refine ae_of_all _ fun v hv ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hv
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont_box)
        ⟨(u, v), ⟨hu, ⟨hv.1.le, hv.2⟩⟩, rfl⟩
    have hF_lim : ∀ᵐ v : ℝ, v ∈ Set.uIoc (-B) B →
        ContinuousAt (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) u₀ := by
      refine ae_of_all _ fun v hv ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hv
      have hline_cont : Continuous (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
        (hf.continuousOn_strip.comp_continuous (by fun_prop) fun u ↦ by
          change |((u : ℂ) + (v : ℂ) * I).im| < d
          rw [show |((u : ℂ) + (v : ℂ) * I).im| = |v| by simp]
          exact (abs_le.mpr ⟨hv.1.le, hv.2⟩).trans_lt hB_lt).norm
      exact hline_cont.continuousAt
    exact intervalIntegral.continuousAt_of_dominated_interval hF_unif hF_bound
      intervalIntegrable_const hF_lim
  have hG_int_bound : ∀ a b : ℝ, a ≤ b → ∫ u in a..b, G u ≤ 2 * B * M := by
    intro a b hab
    have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc a b ×ˢ Set.Icc (-B) B) := by
      refine ContinuousOn.norm (hf.continuousOn_strip.comp (by fun_prop) fun p hp ↦ ?_)
      have him : |((p.1 : ℂ) + (p.2 : ℂ) * I).im| = |p.2| := by simp
      change |((p.1 : ℂ) + (p.2 : ℂ) * I).im| < d
      rw [him]
      exact (abs_le.mpr hp.2).trans_lt hB_lt
    have hswap : ∫ u in a..b, G u =
        ∫ v in (-B)..B, ∫ u in a..b, ‖f ((u : ℂ) + (v : ℂ) * I)‖ :=
      (intervalIntegral_swap_box hab (by linarith) hcont_box).symm
    have hcont_uv : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-B) B ×ˢ Set.Icc a b) := by
      refine ContinuousOn.norm (hf.continuousOn_strip.comp (by fun_prop) fun p hp ↦ ?_)
      have him : |((p.2 : ℂ) + (p.1 : ℂ) * I).im| = |p.1| := by simp
      change |((p.2 : ℂ) + (p.1 : ℂ) * I).im| < d
      rw [him]
      exact (abs_le.mpr hp.1).trans_lt hB_lt
    have hle_M : ∫ v in (-B)..B, ∫ u in a..b, ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-B)..B, M := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) hab hcont_uv)
        intervalIntegrable_const fun v hv ↦ ?_
      have hv_Ioo : v ∈ Set.Ioo (-d) d := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hint_line : Integrable (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
        (hf.integrable_horiz hv_Ioo).norm
      have hset : ∫ u in a..b, ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
          ∫ u : ℝ, ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral hint_line (ae_of_all _ fun _ ↦ norm_nonneg _)
      exact hset.trans (hM v hv_Ioo)
    have hconst_B : ∫ v in (-B)..B, M = 2 * B * M := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact (hswap.trans_le hle_M).trans_eq hconst_B
  have hG_int : Integrable G := by
    refine integrable_of_intervalIntegral_norm_bounded (2 * B * M)
      (fun i : ℕ ↦ hG_cont.integrableOn_Ioc)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
      (Filter.Eventually.of_forall fun i : ℕ ↦ ?_)
    have heq : (∫ x in (-(i : ℝ))..(i : ℝ), ‖G x‖) = ∫ x in (-(i : ℝ))..(i : ℝ), G x :=
      intervalIntegral.integral_congr fun u _ ↦ Real.norm_of_nonneg (hG_nn u)
    exact heq.symm ▸ hG_int_bound (-(i : ℝ)) (i : ℝ) (by linarith)
  let δ : ℝ := Real.pi * r₀ ^ 2 * ε
  have hδ_pos : 0 < δ := by positivity
  let S_tail : ℕ → Set ℝ := fun n ↦ abs ⁻¹' Set.Ici (n : ℝ)
  have hS_meas : ∀ n : ℕ, MeasurableSet (S_tail n) := fun n ↦
    continuous_abs.measurable measurableSet_Ici
  let tailFun : ℕ → ℝ → ℝ := fun n u ↦ (S_tail n).indicator G u
  have htail_meas : ∀ n : ℕ, AEStronglyMeasurable (tailFun n) volume := fun n ↦
    hG_cont.aestronglyMeasurable.indicator (hS_meas n)
  have htail_bound : ∀ n : ℕ, ∀ᵐ u ∂volume, ‖tailFun n u‖ ≤ G u := fun n ↦
    ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_apply_nonneg fun _ ↦ hG_nn u)]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ hG_nn u)
  have htail_lim : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ ↦ tailFun n u) atTop (𝓝 0) :=
    ae_of_all _ fun u ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |u|
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have hmem : u ∉ S_tail n := by
          simp only [S_tail, Set.mem_preimage, Set.mem_Ici, not_le]
          exact hN.trans_le (Nat.cast_le.mpr hn)
        simp [tailFun, hmem]⟩)
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, tailFun n u) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence G htail_meas hG_int htail_bound htail_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_int) δ hδ_pos
  refine ⟨(N : ℝ) + r₀, fun t ht b hb ↦ ?_⟩
  have hIcc_sub : Set.Icc (t - r₀) (t + r₀) ⊆ S_tail N := by
    intro u hu
    simp only [S_tail, Set.mem_preimage, Set.mem_Ici]
    have htri : |t| - |t - u| ≤ |u| := sub_le_iff_le_add.mpr (by
      simpa [sub_add_cancel] using abs_add_le u (t - u))
    have htu : |t - u| ≤ r₀ := abs_sub_le_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have hrect := norm_le_inv_pi_mul_sq_integral_substrip hf.differentiableOn hb₀.1 hb₀.2 hb
    (x₀ := t)
  change Real.pi * r₀ ^ 2 * ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤
      ∫ u in (t - r₀)..(t + r₀), G u at hrect
  have hset1 : ∫ u in (t - r₀)..(t + r₀), G u ≤ ∫ u in S_tail N, G u := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hG_int.integrableOn (ae_of_all _ hG_nn) hIcc_sub.eventuallySubset
  have hset2 : (∫ u in S_tail N, G u) = ∫ u : ℝ, tailFun N u :=
    (integral_indicator (hS_meas N)).symm
  have hN_le : ∫ u : ℝ, tailFun N u ≤ δ := by
    have hdist := hN N le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun u ↦
      Set.indicator_apply_nonneg fun _ ↦ hG_nn u)] at hdist
    exact hdist.le
  have hcombined : Real.pi * r₀ ^ 2 * ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ Real.pi * r₀ ^ 2 * ε :=
    hrect.trans (hset1.trans (hset2 ▸ hN_le))
  exact le_of_mul_le_mul_left hcombined (by positivity)

/-! ### 2. Cardinal Sinc Series, Truncated Series, and Optimal Step Size -/

/-- Cardinal Sinc basis function
$S(j, h)(x) = \frac{\sin[(\pi / h)(x - j h)]}{(\pi / h)(x - j h)}$. -/
noncomputable def sincSeries (j : ℤ) (h x : ℝ) : ℝ := normSinc ((x - j * h) / h)

/-- Defining formula for `Approximation.sincSeries`. -/
theorem sincSeries_def (j : ℤ) (h x : ℝ) :
    sincSeries j h x = normSinc ((x - j * h) / h) := rfl

/-- Expression of `Approximation.sincSeries` directly via `Real.sinc`. -/
theorem sincSeries_eq_sinc (j : ℤ) (h x : ℝ) :
    sincSeries j h x = Real.sinc ((Real.pi / h) * (x - j * h)) := by
  rw [sincSeries_def, normSinc_def, div_mul_eq_mul_div, mul_div_assoc]

/-- Evaluation of `Approximation.sincSeries` away from the node `j * h`. -/
theorem sincSeries_of_ne {j : ℤ} {h x : ℝ} (hh : h ≠ 0) (hx : x ≠ j * h) :
    sincSeries j h x =
      Real.sin ((Real.pi / h) * (x - j * h)) / ((Real.pi / h) * (x - j * h)) := by
  rw [sincSeries_eq_sinc, Real.sinc_of_ne_zero (mul_ne_zero (div_ne_zero Real.pi_ne_zero hh)
    (sub_ne_zero.mpr hx))]

/-- Value of `Approximation.sincSeries` at its own center node `j * h`. -/
@[simp, grind =]
theorem sincSeries_self (j : ℤ) (h : ℝ) :
    sincSeries j h (j * h) = 1 := by
  simp [sincSeries_def]

/-- Cardinal interpolation property on uniform grid points `k * h`. -/
theorem sincSeries_intCast_mul (j k : ℤ) {h : ℝ} (hh : h ≠ 0) :
    sincSeries j h (k * h) = if k = j then 1 else 0 := by
  have harg : (((k : ℝ) * h - (j : ℝ) * h) / h) = ((k - j : ℤ) : ℝ) := by
    push_cast
    field_simp [hh]
  rw [sincSeries_def, harg, normSinc_intCast]
  by_cases hkj : k = j
  · simp [hkj]
  · have hsub : k - j ≠ 0 := sub_ne_zero.mpr hkj
    simp [hkj, hsub]

/-- Uniform bound `|sincSeries j h x| ≤ 1` for all `j : ℤ` and `h, x : ℝ`. -/
theorem abs_sincSeries_le_one (j : ℤ) (h x : ℝ) : |sincSeries j h x| ≤ 1 :=
  abs_normSinc_le_one ((x - j * h) / h)

/-- Continuity of `Approximation.sincSeries j h`. -/
@[fun_prop]
theorem continuous_sincSeries (j : ℤ) (h : ℝ) : Continuous (sincSeries j h) :=
  continuous_normSinc.comp ((continuous_id.sub continuous_const).div_const h)

/-- Truncated Sinc approximation $\sum_{j=-N}^N f(j h) S(j, h)(x)$ for `f : ℝ → ℝ`. -/
noncomputable def sincApprox (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (j * h) * sincSeries j h x

/-- Defining formula for `Approximation.sincApprox`. -/
theorem sincApprox_def (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    sincApprox f h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (j * h) * sincSeries j h x := rfl

/-- Complex-valued truncated Sinc approximation $\sum_{j=-N}^N f(j h) S(j, h)(x)$. -/
noncomputable def sincApproxC (f : ℂ → ℂ) (h : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ)

/-- Defining formula for `Approximation.sincApproxC`. -/
theorem sincApproxC_def (f : ℂ → ℂ) (h : ℝ) (N : ℕ) (x : ℝ) :
    sincApproxC f h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ) := rfl

/-- Complex-valued infinite Sinc interpolation series
$\sum_{j \in \mathbb{Z}} f(j h) S(j, h)(x)$. -/
noncomputable def sincInfC (f : ℂ → ℂ) (h x : ℝ) : ℂ :=
  ∑' j : ℤ, f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ)

/-- Defining formula for `Approximation.sincInfC`. -/
theorem sincInfC_def (f : ℂ → ℂ) (h x : ℝ) :
    sincInfC f h x = ∑' j : ℤ, f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ) := rfl

/-- Agreement between `Approximation.sincInfC` and `Approximation.deSincInf`. -/
theorem sincInfC_eq_deSincInf (f : ℂ → ℂ) (h x : ℝ) : sincInfC f h x = deSincInf f h x := rfl

/-- Exact cardinal interpolation of `Approximation.sincApprox` on grid nodes `k * h` with
`-(N : ℤ) ≤ k ≤ N`. -/
theorem sincApprox_grid (f : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    sincApprox f h N (k * h) = f (k * h) := by
  rw [sincApprox_def]
  have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      f (j * h) * sincSeries j h (k * h) = if j = k then f (j * h) else 0 := by
    intro j _
    rw [sincSeries_intCast_mul j k hh]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk]

/-- Cardinal interpolation identity for `sincInfC` when `h ≠ 0`. -/
theorem sincInfC_intCast_mul {f : ℂ → ℂ} {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    sincInfC f h (k * h) = f ((k * h : ℝ) : ℂ) := by
  rw [sincInfC_eq_deSincInf]
  exact deSincInf_mul_intCast f hh k

private lemma summable_exp_neg_mul_nat_step {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun j ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- Summability of the infinite Sinc series `sincInfC f h x` for any function decaying
exponentially on `ℝ`. -/
theorem summable_sincInfC_of_expDecay {f : ℂ → ℂ} {α β h : ℝ}
    (_hα : 0 ≤ α) (hβ : 0 < β) (hh : 0 < h)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) (x : ℝ) :
    Summable (fun j : ℤ ↦ f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ)) := by
  refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat_step (mul_pos hβ hh)).mul_left α)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_of_le_one_right (norm_nonneg (f (((n : ℝ) * h : ℝ) : ℂ)))
      (abs_sincSeries_le_one n h x)
    have h2 : ‖f (((n : ℝ) * h : ℝ) : ℂ)‖ ≤ α * Real.exp (-(β * h) * (n : ℝ)) := by
      refine (hfexp ((n : ℝ) * h)).trans_eq ?_
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)]
      congr 2
      ring
    have h1' : ‖f (((n : ℝ) * h : ℝ) : ℂ)‖ * |sincSeries n h x| ≤
        ‖f (((n : ℝ) * h : ℝ) : ℂ)‖ := by simpa using h1
    exact h1'.trans h2
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat_step (mul_pos hβ hh)).mul_left (α * Real.exp (-(β * h))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set u : ℝ := ((n : ℝ) + 1) * h
    have hcast : (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -u := by dsimp [u]; push_cast; ring
    have h1 : ‖f (((-((n : ℤ) + 1) : ℤ) * h : ℝ) : ℂ)‖ *
          |sincSeries (-((n : ℤ) + 1)) h x| ≤ ‖f ((-u : ℝ) : ℂ)‖ := by
      rw [hcast]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_sincSeries_le_one _ h x)
    have hu_nn : 0 ≤ u := mul_nonneg (by positivity) hh.le
    have h2 : ‖f ((-u : ℝ) : ℂ)‖ ≤
        α * Real.exp (-(β * h)) * Real.exp (-(β * h) * (n : ℝ)) := by
      refine (hfexp (-u)).trans_eq ?_
      rw [abs_neg, abs_of_nonneg hu_nn, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [u]
      ring
    exact h1.trans h2

/-- Optimal Sinc step size $h = \sqrt{\pi d / (\beta N)}$ from Stenger's convergence theorem. -/
noncomputable def stengerOptimalStep (d β : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (Real.pi * d / (β * N))

/-- Defining formula for `Approximation.stengerOptimalStep`. -/
theorem stengerOptimalStep_def (d β : ℝ) (N : ℕ) :
    stengerOptimalStep d β N = Real.sqrt (Real.pi * d / (β * N)) := rfl

/-- Positivity of `Approximation.stengerOptimalStep` when `d, β > 0` and `0 < N`. -/
theorem stengerOptimalStep_pos {d β : ℝ} {N : ℕ} (hd : 0 < d) (hβ : 0 < β) (hN : 0 < N) :
    0 < stengerOptimalStep d β N := by
  rw [stengerOptimalStep_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared identity for `Approximation.stengerOptimalStep`. -/
theorem stengerOptimalStep_sq {d β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β) (N : ℕ) :
    stengerOptimalStep d β N ^ 2 = Real.pi * d / (β * N) :=
  Real.sq_sqrt (by positivity)

/-! ### 3. Concrete `[Nontrivial]` Membership and Sharpness Witnesses -/

/-- Positive `[Nontrivial]` witness: the Gaussian $z \mapsto \mathrm{e}^{-z^2}$ belongs to
`Approximation.IsStripHardyOne` on every strip $\mathscr{D}_d$ (`d > 0`). -/
theorem isStripHardyOne_gaussian {d : ℝ} (hd : 0 < d) :
    IsStripHardyOne (fun z : ℂ ↦ Complex.exp (-z ^ 2)) d := by
  refine ⟨(Complex.differentiable_exp.comp (differentiable_id.pow 2).neg).differentiableOn,
    ?_, Real.exp (d ^ 2) * Real.sqrt Real.pi, ?_⟩
  · intro y _
    have hnorm : ∀ t : ℝ, ‖Complex.exp (-((t : ℂ) + (y : ℂ) * I) ^ 2)‖ =
        Real.exp (y ^ 2) * Real.exp (-t ^ 2) := fun t ↦ by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(((t : ℂ) + (y : ℂ) * I) ^ 2)).re = y ^ 2 - t ^ 2 := by
        simp [add_sq, mul_pow, I_sq, ← Complex.ofReal_pow]
        ring
      linarith
    have hint_g : Integrable (fun t : ℝ ↦ Real.exp (y ^ 2) * Real.exp (-t ^ 2)) := by
      simpa only [neg_one_mul] using
        (integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (y ^ 2))
    refine hint_g.mono' ?_ (ae_of_all _ fun t ↦ (hnorm t).le)
    exact ((Complex.continuous_exp.comp (continuous_id.pow 2).neg).comp
      (by fun_prop)).aestronglyMeasurable
  · intro y hy
    have hy2 : y ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs y, ← sq_abs d, abs_of_pos hd]
      exact pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le 2
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-((t : ℂ) + (y : ℂ) * I) ^ 2)‖) =
        fun t : ℝ ↦ Real.exp (y ^ 2) * Real.exp (-t ^ 2) := funext fun t ↦ by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(((t : ℂ) + (y : ℂ) * I) ^ 2)).re = y ^ 2 - t ^ 2 := by
        simp [add_sq, mul_pow, I_sq, ← Complex.ofReal_pow]
        ring
      linarith
    have hint_eval : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian 1
    rw [hnorm, integral_const_mul, hint_eval]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy2) (Real.sqrt_nonneg _)

/-- Positive `[Nontrivial]` non-entire witness: $z \mapsto (z^2 + 1)^{-1}$ belongs to
`Approximation.IsStripHardyOne` on $\mathscr{D}_{1/2}$. -/
theorem isStripHardyOne_inv_sq_add_one :
    IsStripHardyOne (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) (1 / 2) := by
  have hden_lb : ∀ t y : ℝ, |y| < 1 / 2 →
      4⁻¹ * (1 + t ^ 2) ≤ ‖((t : ℂ) + (y : ℂ) * I) ^ 2 + 1‖ := by
    intro t y hy
    have hre_im1 : ‖((t : ℂ) + (y : ℂ) * I) - I‖ ^ 2 = t ^ 2 + (y - 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
      ring
    have hre_im2 : ‖((t : ℂ) + (y : ℂ) * I) + I‖ ^ 2 = t ^ 2 + (y + 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
      ring
    have h141 : t ^ 2 + 4⁻¹ ≤ ‖((t : ℂ) + (y : ℂ) * I) - I‖ ^ 2 := by
      rw [hre_im1]
      nlinarith [abs_lt.mp hy]
    have h142 : t ^ 2 + 4⁻¹ ≤ ‖((t : ℂ) + (y : ℂ) * I) + I‖ ^ 2 := by
      rw [hre_im2]
      nlinarith [abs_lt.mp hy]
    have hfac : ((t : ℂ) + (y : ℂ) * I) ^ 2 + 1 =
        (((t : ℂ) + (y : ℂ) * I) - I) * (((t : ℂ) + (y : ℂ) * I) + I) := by
      calc ((t : ℂ) + (y : ℂ) * I) ^ 2 + 1
          = ((t : ℂ) + (y : ℂ) * I) ^ 2 - I ^ 2 := by rw [I_sq, sub_neg_eq_add]
        _ = (((t : ℂ) + (y : ℂ) * I) - I) * (((t : ℂ) + (y : ℂ) * I) + I) := by ring
    rw [hfac, norm_mul]
    have hprod_sq : (4⁻¹ * (1 + t ^ 2)) ^ 2 ≤
        (‖((t : ℂ) + (y : ℂ) * I) - I‖ * ‖((t : ℂ) + (y : ℂ) * I) + I‖) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (t ^ 2 - 2⁻¹)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hprod_sq
  have hne_strip : ∀ z : ℂ, |z.im| < 1 / 2 → z ^ 2 + 1 ≠ 0 := by
    intro z hz h0
    have hlb := hden_lb z.re z.im hz
    rw [Complex.re_add_im z, h0, norm_zero] at hlb
    nlinarith [sq_nonneg z.re]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) {z : ℂ | |z.im| < 1 / 2} :=
    DifferentiableOn.inv
      ((differentiable_id.pow 2).add (differentiable_const 1)).differentiableOn hne_strip
  refine ⟨hdiff, ?_, 4 * Real.pi, ?_⟩
  · intro y hy
    have hdom : Integrable (fun t : ℝ ↦ 4 * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 4
    have hcont : Continuous (fun t : ℝ ↦ (((t : ℂ) + (y : ℂ) * I) ^ 2 + 1)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t ↦ hne_strip _ (by simpa using abs_lt.mpr hy)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_inv]
    have hlb := hden_lb t y (abs_lt.mpr hy)
    have heq : (4 : ℝ) * (1 + t ^ 2)⁻¹ = (4⁻¹ * (1 + t ^ 2))⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    rw [heq]
    exact inv_anti₀ (by positivity) hlb
  · intro y hy
    have hdom : Integrable (fun t : ℝ ↦ 4 * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 4
    have hcont : Continuous (fun t : ℝ ↦ ‖(((t : ℂ) + (y : ℂ) * I) ^ 2 + 1)⁻¹‖) :=
      Continuous.norm (Continuous.inv₀ (by fun_prop) fun t ↦
        hne_strip _ (by simpa using abs_lt.mpr hy))
    have hpt : ∀ t : ℝ, ‖(((t : ℂ) + (y : ℂ) * I) ^ 2 + 1)⁻¹‖ ≤ 4 * (1 + t ^ 2)⁻¹ := by
      intro t
      rw [norm_inv]
      have hlb := hden_lb t y (abs_lt.mpr hy)
      have heq : (4 : ℝ) * (1 + t ^ 2)⁻¹ = (4⁻¹ * (1 + t ^ 2))⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
      rw [heq]
      exact inv_anti₀ (by positivity) hlb
    have hint_f : Integrable (fun t : ℝ ↦ ‖(((t : ℂ) + (y : ℂ) * I) ^ 2 + 1)⁻¹‖) :=
      hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦
        (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hpt t))
    have hmono := integral_mono hint_f hdom hpt
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at hmono
    exact hmono

/-- Negative `[Nontrivial]` witness: the constant function `1` fails `Approximation.IsStripHardyOne`
for every `d > 0` because `t ↦ (1 : ℂ)` is not integrable over `ℝ`. -/
theorem not_isStripHardyOne_const_one {d : ℝ} (hd : 0 < d) :
    ¬ IsStripHardyOne (fun _ : ℂ ↦ (1 : ℂ)) d := by
  intro hf
  have hint := hf.integrable_horiz (y := 0) ⟨neg_lt_zero.mpr hd, hd⟩
  rw [integrable_const_iff] at hint
  rcases hint with h | h
  · exact one_ne_zero h
  · have hlt := h.measure_univ_lt_top
    simp at hlt

/-- Negative `[Nontrivial]` witness: $z \mapsto (z - (d / 2) \mathrm{i})^{-1}$ fails
`Approximation.IsStripHardyOne` for every `d > 0` because of its pole inside $\mathscr{D}_d$. -/
theorem not_isStripHardyOne_inv_sub_I {d : ℝ} (hd : 0 < d) :
    ¬ IsStripHardyOne (fun z : ℂ ↦ (z - ((d / 2 : ℝ) : ℂ) * I)⁻¹) d := by
  intro hf
  set z₀ : ℂ := ((d / 2 : ℝ) : ℂ) * I
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - z₀)⁻¹) z₀ :=
    hf.continuousOn_strip.continuousAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by simp [z₀, abs_of_pos (half_pos hd), hd]))
  have h0 : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto z₀ |>.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [z₀])
  have hprod : Tendsto (fun z : ℂ ↦ (z - z₀) * (z - z₀)⁻¹) (𝓝[≠] z₀) (𝓝 0) := by
    simpa using h0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have h1 : Tendsto (fun z : ℂ ↦ (z - z₀) * (z - z₀)⁻¹) (𝓝[≠] z₀) (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hz ↦
      (mul_inv_cancel₀ (sub_ne_zero.mpr hz)).symm)
  exact zero_ne_one (tendsto_nhds_unique hprod h1)

/-- Strip-width sharpness witness: $z \mapsto (z^2 + 1)^{-1}$ fails
`Approximation.IsStripHardyOne` whenever `1 < d` because its pole at $\mathrm{i}$ lies in
$\mathscr{D}_d$. -/
theorem not_isStripHardyOne_inv_sq_add_one_gt {d : ℝ} (hd : 1 < d) :
    ¬ IsStripHardyOne (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) d := by
  intro hf
  have hcont : ContinuousAt (fun z : ℂ ↦ (z ^ 2 + 1)⁻¹) I :=
    hf.continuousOn_strip.continuousAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by simpa using hd))
  have h0 : Tendsto (fun z : ℂ ↦ z ^ 2 + 1) (𝓝[≠] I) (𝓝 0) :=
    (((continuous_id.pow 2).add continuous_const).tendsto I |>.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  have hprod : Tendsto (fun z : ℂ ↦ (z ^ 2 + 1) * (z ^ 2 + 1)⁻¹) (𝓝[≠] I) (𝓝 0) := by
    simpa using h0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hne : ∀ᶠ z in 𝓝[≠] I, z ^ 2 + 1 ≠ 0 := by
    have hopen : IsOpen {z : ℂ | z ≠ -I} := isClosed_singleton.isOpen_compl
    have hsub : {z : ℂ | z ≠ -I} \ {I} ∈ 𝓝[≠] I :=
      sdiff_mem_nhdsWithin_compl (hopen.mem_nhds (by
        intro h
        have := congrArg Complex.im h
        norm_num at this)) {I}
    filter_upwards [hsub] with z hz
    have hfac : z ^ 2 + 1 = (z - I) * (z - (-I)) := by
      calc z ^ 2 + 1 = z ^ 2 - I ^ 2 := by rw [I_sq, sub_neg_eq_add]
        _ = (z - I) * (z - (-I)) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hz.2) (sub_ne_zero.mpr hz.1)
  have h1 : Tendsto (fun z : ℂ ↦ (z ^ 2 + 1) * (z ^ 2 + 1)⁻¹) (𝓝[≠] I) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ hz ↦ (mul_inv_cancel₀ hz).symm)
  exact zero_ne_one (tendsto_nhds_unique hprod h1)

end Approximation

end
