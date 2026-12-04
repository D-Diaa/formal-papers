/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerEigenfunction

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.MarkovProcess.ConvergenceDetermining
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wronskian Green Resolvent and Uniqueness of Natural-Scale Feller Diffusions

Building on `PaperLib.Probability.Diffusion.FellerEigenfunction`, this module constructs the
bounded Wronskian Green resolvent `fellerGreenResolvent` on compactly supported continuous
functions, establishes its generator equation $D_v D_{\mathrm{id}}(R_\lambda g) = \lambda R_\lambda
g - g$, identifies the Laplace transform of one-time expectations with $R_\lambda g$, and proves
path-law uniqueness `eq_of_isFellerDiffusion_naturalScale` via Lerch's Laplace uniqueness theorem
and Markov finite-dimensional cylinder induction under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.fellerGreenResolvent`: Wronskian Green resolvent $R_\lambda g$ for
  continuous $g$ supported in $[-K, K]$.

## Main results

* `PaperLib.ProbabilityTheory.hasFellerGen_fellerGreenResolvent`: continuity, global boundedness,
  and generator equation $D_v D_{\mathrm{id}}(R_\lambda g) = \lambda R_\lambda g - g$.
* `PaperLib.ProbabilityTheory.laplace_expectation_eq_fellerGreenResolvent`:
  Laplace transform identification $\int_{(0, \infty)} e^{-\lambda t} E_x[g(\omega(t))]\,dt =
  (R_\lambda g)(x)$.
* `PaperLib.ProbabilityTheory.eq_of_isFellerDiffusion_naturalScale`: uniqueness of natural-scale
  Feller diffusion path-law families.

## References

* [W. Feller, *The parabolic differential equations and the associated semi-groups of
  transformations*][feller1952] (1952), Ann. of Math. (2) **55**, 468–519, doi:10.2307/1969644.
* [P. Mandl, *Analytical Treatment of One-Dimensional Markov Processes*][mandl1968] (1968),
  Grundlehren der mathematischen Wissenschaften **151**, Springer, Ch. II,
  ISBN 978-3-642-65023-2.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Theorem 33.12, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, Green resolvent, Wronskian, Laplace transform, uniqueness
-/

public section

open Filter MeasureTheory Set TopologicalSpace BoundedContinuousFunction
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stieltjes and right-derivative fundamental theorem helpers -/

section AnalyticHelpers

private lemma id_measure_eq_volume : (StieltjesFunction.id).measure = (volume : Measure ℝ) :=
  Real.volume_eq_stieltjes_id.symm

private lemma isFiniteMeasure_stieltjes_Ioc (w : StieltjesFunction ℝ) (a b : ℝ) :
    IsFiniteMeasure (w.measure.restrict (Ioc a b)) := ⟨by simp [StieltjesFunction.measure_Ioc]⟩

private lemma stieltjes_measure_Ioc_ne_top (w : StieltjesFunction ℝ) (a b : ℝ) :
    w.measure (Ioc a b) ≠ ⊤ := by simp [StieltjesFunction.measure_Ioc]

private lemma integral_const_stieltjes_Ioc (w : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) : ∫ _ in Ioc a b, c ∂w.measure = (w b - w a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (w.mono hab))]

private lemma integrableOn_Ioc_of_continuous (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  (hg.continuousOn.integrableOn_Icc (μ := w.measure)).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_of_meas_bdd (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hmeas : Measurable g) (a b M : ℝ) (hM : ∀ x ∈ Ioc a b, |g x| ≤ M) :
    IntegrableOn g (Ioc a b) w.measure := by
  have := isFiniteMeasure_stieltjes_Ioc w a b
  refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

private lemma integrableOn_Ioc_of_monotone (w : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Monotone g) (a b : ℝ) : IntegrableOn g (Ioc a b) w.measure :=
  integrableOn_Ioc_of_meas_bdd w hg.measurable a b (max |g a| |g b|) fun _ hx ↦
    abs_le.mpr ⟨by linarith [hg hx.1.le, neg_abs_le (g a), le_max_left |g a| |g b|],
      by linarith [hg hx.2, le_abs_self (g b), le_max_right |g a| |g b|]⟩

private lemma stieltjes_integral_Ioc_add (w : StieltjesFunction ℝ) {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hg1 : IntegrableOn g (Ioc a b) w.measure)
    (hg2 : IntegrableOn g (Ioc b c) w.measure) :
    (∫ x in Ioc a b, g x ∂w.measure) + ∫ x in Ioc b c, g x ∂w.measure =
      ∫ x in Ioc a c, g x ∂w.measure := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg1 hg2,
    Ioc_union_Ioc_eq_Ioc hab hbc]

private noncomputable def signedStieltjes (w : StieltjesFunction ℝ) (g : ℝ → ℝ)
    (x₀ y : ℝ) : ℝ :=
  if x₀ ≤ y then ∫ z in Ioc x₀ y, g z ∂w.measure else -(∫ z in Ioc y x₀, g z ∂w.measure)

private lemma signedStieltjes_sub (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) {a b : ℝ} (hab : a ≤ b) :
    signedStieltjes w g x₀ b - signedStieltjes w g x₀ a =
      ∫ z in Ioc a b, g z ∂w.measure := by
  dsimp only [signedStieltjes]; split_ifs with hb ha ha
  · linarith [stieltjes_integral_Ioc_add w ha hab (hg x₀ a) (hg a b)]
  · push Not at ha; linarith [stieltjes_integral_Ioc_add w ha.le hb (hg a x₀) (hg x₀ b)]
  · exfalso; exact hb (ha.trans hab)
  · push Not at ha hb; linarith [stieltjes_integral_Ioc_add w hab hb.le (hg a b) (hg b x₀)]

private lemma signedStieltjes_mono (w : StieltjesFunction ℝ) {g : ℝ → ℝ} (x₀ : ℝ)
    (hg : ∀ c d, IntegrableOn g (Ioc c d) w.measure) (hgnn : ∀ z, 0 ≤ g z) :
    Monotone (signedStieltjes w g x₀) := fun a b hab ↦ by
  have hnn := setIntegral_nonneg (μ := w.measure) (s := Ioc a b) measurableSet_Ioc fun z _ ↦ hgnn z
  linarith [signedStieltjes_sub w x₀ hg hab]

private lemma rightContinuous_signedStieltjes (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (x₀ x : ℝ) :
    ContinuousWithinAt (signedStieltjes v g x₀) (Ici x) x := by
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc x (x + 1)))
  have hM : ∀ y ∈ Icc x (x + 1), |g y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM_raw y hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨le_rfl, by linarith⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (v.right_continuous x) (ε / (M + 1)) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy hd ↦ ?_⟩
  have hy1 : y ≤ x + 1 := by
    have hlt : |y - x| < 1 := by simpa [Real.dist_eq] using hd.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hlt).2]
  have hdw : |v y - v x| < ε / (M + 1) := by
    simpa [Real.dist_eq] using hδ hy (hd.trans_le (min_le_left _ _))
  rw [Real.dist_eq, signedStieltjes_sub v x₀
    (fun c d ↦ integrableOn_Ioc_of_continuous v hg_cont c d) hy]
  have hle : |∫ z in Ioc x y, g z ∂v.measure| ≤ M * (v y - v x) :=
    abs_integral_le_integral_abs.trans <|
      (setIntegral_mono_on (integrableOn_Ioc_of_continuous v hg_cont x y).abs
        (integrableOn_const (stieltjes_measure_Ioc_ne_top v x y)) measurableSet_Ioc
        fun z hz ↦ hM z ⟨hz.1.le, hz.2.trans hy1⟩).trans_eq
        (by rw [integral_const_stieltjes_Ioc v hy]; ring)
  rw [abs_of_nonneg (sub_nonneg.mpr (v.mono hy))] at hdw
  have hmul : (M + 1) * (v y - v x) < ε :=
    (mul_lt_mul_of_pos_left hdw (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  nlinarith [v.mono hy]

private lemma measurable_signedStieltjes_of_continuous (v : StieltjesFunction ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (a : ℝ) : Measurable (signedStieltjes v g a) := by
  have hp := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (g z) 0)
    (hg.max continuous_const) c d
  have hn := fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ max (-g z) 0)
    (hg.neg.max continuous_const) c d
  have hsplit : ∀ c d, (∫ z in Ioc c d, g z ∂v.measure) =
      (∫ z in Ioc c d, max (g z) 0 ∂v.measure) - ∫ z in Ioc c d, max (-g z) 0 ∂v.measure :=
    fun c d ↦ (setIntegral_congr_fun measurableSet_Ioc fun z _ ↦
      (max_zero_sub_eq_self (g z)).symm).trans (integral_sub (hp c d) (hn c d))
  have hEq : signedStieltjes v g a = fun y ↦
      signedStieltjes v (fun z ↦ max (g z) 0) a y -
        signedStieltjes v (fun z ↦ max (-g z) 0) a y := funext fun y ↦ by
    dsimp only [signedStieltjes]; split_ifs <;> [rw [hsplit]; (rw [hsplit]; ring)]
  rw [hEq]
  exact (signedStieltjes_mono v a hp fun _ ↦ le_max_right _ _).measurable.sub
    (signedStieltjes_mono v a hn fun _ ↦ le_max_right _ _).measurable


/-- Lebesgue–Stieltjes integration by parts on `(a, b]` when `F` has Lebesgue density `D` (hence no
atoms) and `G` has Stieltjes density `h` against `v.measure` with continuous `h`. -/
private lemma integral_leb_stieltjes_ibp (v : StieltjesFunction ℝ) {F D G h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF_cont : Continuous F) (hD_meas : Measurable D)
    {MD : ℝ} (hD_bdd : ∀ y ∈ Ioc a b, |D y| ≤ MD)
    (hFD : ∀ p q, p ≤ q → F q - F p = ∫ y in Ioc p q, D y)
    (hh_cont : Continuous h)
    (hGh : ∀ p q, p ≤ q → G q - G p = ∫ z in Ioc p q, h z ∂v.measure) :
    ∫ y in Ioc a b, D y * G y =
      F b * G b - F a * G a - ∫ z in Ioc a b, F z * h z ∂v.measure := by
  have := isFiniteMeasure_stieltjes_Ioc v a b
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  obtain ⟨Mh_raw, hMh_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh_cont.continuousOn (s := Icc a b))
  let Mh := max Mh_raw 0
  have hMh : ∀ z ∈ Ioc a b, |h z| ≤ Mh := fun z hz ↦
    (by simpa [Real.norm_eq_abs] using hMh_raw z ⟨hz.1.le, hz.2⟩ : |h z| ≤ Mh_raw).trans
      (le_max_left _ _)
  let MD' := max MD 0
  have hMD' : ∀ y ∈ Ioc a b, |D y| ≤ MD' := fun y hy ↦ (hD_bdd y hy).trans (le_max_left _ _)
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then D p.1 * h p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hD_meas.comp measurable_fst).mul (hh_cont.measurable.comp measurable_snd))
      (measurable_const (a := (0 : ℝ)))
  have hK_int : Integrable K ((volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b))) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (MD' * Mh) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b)),
        p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc a b)).prod (v.measure.restrict (Ioc a b)),
        p.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae1, hae2] with p hp1 hp2
    change |if p.2 ≤ p.1 then D p.1 * h p.2 else 0| ≤ MD' * Mh
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hMD' p.1 hp1) (hMh p.2 hp2) (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hswap := integral_integral_swap (f := fun y z ↦ K (y, z)) hK_int
  have hleft_pt : ∀ y ∈ Ioc a b,
      D y * G y = D y * G a + ∫ z in Ioc a b, K (y, z) ∂v.measure := fun y hy ↦ by
    have hGy : G y = G a + ∫ z in Ioc a y, h z ∂v.measure := by linarith [hGh a y hy.1.le]
    have hIoc_eq : ∫ z in Ioc a b, K (y, z) ∂v.measure = D y * ∫ z in Ioc a y, h z ∂v.measure := by
      have h1 : (fun z ↦ K (y, z)) = (Iic y).indicator (fun z ↦ D y * h z) := by
        ext z; dsimp [K]; by_cases hzy : z ≤ y <;> simp [hzy]
      have hinter : Ioc a b ∩ Iic y = Ioc a y := by
        ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hy.2⟩, h2⟩⟩
      rw [h1, setIntegral_indicator measurableSet_Iic, hinter, integral_const_mul]
    rw [hGy, hIoc_eq]; ring
  have hD_int : IntegrableOn D (Ioc a b) volume := by
    simpa only [id_measure_eq_volume] using
      integrableOn_Ioc_of_meas_bdd StieltjesFunction.id hD_meas a b MD hD_bdd
  have hDG_int : IntegrableOn (fun y ↦ D y * G a) (Ioc a b) volume := hD_int.mul_const (G a)
  have hK_y_int : IntegrableOn (fun y ↦ ∫ z in Ioc a b, K (y, z) ∂v.measure) (Ioc a b) volume :=
    hK_int.integral_prod_left
  have hlhs : ∫ y in Ioc a b, D y * G y =
      (F b - F a) * G a + ∫ y in Ioc a b, (∫ z in Ioc a b, K (y, z) ∂v.measure) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hleft_pt, integral_add hDG_int hK_y_int,
      integral_mul_const, hFD a b hab]
  have hright_pt : ∀ z ∈ Ioc a b,
      (∫ y in Ioc a b, K (y, z)) = (F b - F z) * h z := fun z hz ↦ by
    have h1 : (fun y ↦ K (y, z)) = (Ici z).indicator (fun y ↦ D y * h z) := by
      ext y; dsimp [K]; by_cases hzy : z ≤ y <;> simp [hzy]
    have hinter : Ioc a b ∩ Ici z = Icc z b := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hz.1.trans_le h1, h2⟩, h1⟩⟩
    rw [h1, setIntegral_indicator measurableSet_Ici, hinter, integral_mul_const,
      MeasureTheory.integral_Icc_eq_integral_Ioc, hFD z b hz.2]
  have hrhs : ∫ z in Ioc a b, (∫ y in Ioc a b, K (y, z)) ∂v.measure =
      F b * (G b - G a) - ∫ z in Ioc a b, F z * h z ∂v.measure := by
    rw [setIntegral_congr_fun measurableSet_Ioc hright_pt]
    have hsub_fn : (fun z ↦ (F b - F z) * h z) = fun z ↦ F b * h z - F z * h z :=
      funext fun _ ↦ sub_mul _ _ _
    rw [hsub_fn, integral_sub
      (integrableOn_Ioc_of_continuous v (g := fun z ↦ F b * h z)
        (continuous_const.mul hh_cont) a b)
      (integrableOn_Ioc_of_continuous v (g := fun z ↦ F z * h z) (hF_cont.mul hh_cont) a b),
      integral_const_mul, hGh a b hab]
  linarith [hlhs, hswap, hrhs]

end AnalyticHelpers

/-! ### 2. Bounded Wronskian Green resolvent -/

section GreenResolvent

/-- Wronskian Green resolvent $(R_\lambda g)(x)$ on natural scale for a continuous function $g$
supported in $[-K, K]$ ($K \ge 0$). -/
@[expose] noncomputable def fellerGreenResolvent (v : StieltjesFunction ℝ) (lam K : ℝ) (g : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2)⁻¹ *
    (fellerPsiDown v lam x *
        (if -K - 1 ≤ x then ∫ z in Ioc (-K - 1) x, fellerPsiUp v lam z * g z ∂v.measure else 0) +
      fellerPsiUp v lam x *
        (if x ≤ K + 1 then ∫ z in Ioc x (K + 1), fellerPsiDown v lam z * g z ∂v.measure else 0))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fellerGreenResolvent`. -/
lemma fellerGreenResolvent_def (v : StieltjesFunction ℝ) (lam K : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fellerGreenResolvent v lam K g x =
      (∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2)⁻¹ *
        (fellerPsiDown v lam x *
            (if -K - 1 ≤ x then
              ∫ z in Ioc (-K - 1) x, fellerPsiUp v lam z * g z ∂v.measure else 0) +
          fellerPsiUp v lam x *
            (if x ≤ K + 1 then
              ∫ z in Ioc x (K + 1), fellerPsiDown v lam z * g z ∂v.measure else 0)) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.fellerGreenResolvent`. -/
@[simp, grind =]
lemma fellerGreenResolvent_apply (v : StieltjesFunction ℝ) (lam K : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fellerGreenResolvent v lam K g x =
      (∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2)⁻¹ *
        (fellerPsiDown v lam x *
            (if -K - 1 ≤ x then
              ∫ z in Ioc (-K - 1) x, fellerPsiUp v lam z * g z ∂v.measure else 0) +
          fellerPsiUp v lam x *
            (if x ≤ K + 1 then
              ∫ z in Ioc x (K + 1), fellerPsiDown v lam z * g z ∂v.measure else 0)) := rfl


/-- **Continuity, global boundedness, and resolvent equation for `fellerGreenResolvent`**: for
`v` strictly increasing, `lam > 0`, `K ≥ 0`, and continuous `g` supported in `[-K, K]`,
`fellerGreenResolvent v lam K g` is continuous, globally bounded, and satisfies
`HasFellerGen StieltjesFunction.id v (R_λ g) (λ R_λ g - g)`. -/
theorem hasFellerGen_fellerGreenResolvent {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ z, K < |z| → g z = 0) :
    Continuous (fellerGreenResolvent v lam K g) ∧
      (∃ M, ∀ x, |fellerGreenResolvent v lam K g x| ≤ M) ∧
      HasFellerGen StieltjesFunction.id v (fellerGreenResolvent v lam K g)
        (fun x ↦ lam * fellerGreenResolvent v lam K g x - g x) := by
  let ϕ := fellerEigenPhi v lam
  obtain ⟨_, hW_pos⟩ := integrable_inv_sq_fellerEigenPhi hv hlam
  let W : ℝ := ∫ y, (fellerEigenPhi v lam y)⁻¹ ^ 2
  let ψd := fellerPsiDown v lam
  let ψu := fellerPsiUp v lam
  obtain ⟨hψd_cont, hψd_pos, hψd_anti, _⟩ := hasFellerGen_fellerPsiDown_and_antitone hv hlam
  obtain ⟨hψu_cont, hψu_pos, hψu_mono, _⟩ := hasFellerGen_fellerPsiUp_and_monotone hv hlam
  obtain ⟨Dd, Du, hDd_mono, hDu_mono, hDd_rc, hDu_rc, hDd_v_eq, hDu_v_eq, hDd_u_eq, hDu_u_eq,
    hwronsk⟩ := exists_wronskian_derivs_fellerPsi hv hlam
  let L : ℝ := -K - 1
  let U : ℝ := K + 1
  let Jm : ℝ → ℝ := signedStieltjes v (fun z ↦ ψu z * g z) L
  let Jp : ℝ → ℝ := fun x ↦ -signedStieltjes v (fun z ↦ ψd z * g z) U x
  have hJm_eq (x : ℝ) :
      Jm x = if L ≤ x then ∫ z in Ioc L x, ψu z * g z ∂v.measure else 0 := by
    dsimp [Jm, signedStieltjes]
    split_ifs with hLx
    · rfl
    · push Not at hLx
      have h0 : ∀ z ∈ Ioc x L, ψu z * g z = 0 := fun z hz ↦ by
        have hzK : K < |z| := by
          rw [abs_of_neg (by dsimp [L] at hz; linarith [hz.2, hK])]
          dsimp [L] at hz; linarith [hz.2]
        rw [hg_supp z hzK, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero, neg_zero]
  have hJp_eq (x : ℝ) :
      Jp x = if x ≤ U then ∫ z in Ioc x U, ψd z * g z ∂v.measure else 0 := by
    dsimp [Jp, signedStieltjes]
    split_ifs with hUx hxU hxU
    · have hEq : x = U := le_antisymm hxU hUx
      subst hEq; simp
    · push Not at hxU
      have h0 : ∀ z ∈ Ioc U x, ψd z * g z = 0 := fun z hz ↦ by
        have hzK : K < |z| := by
          rw [abs_of_pos (by dsimp [U] at hz; linarith [hz.1, hK])]
          dsimp [U] at hz; linarith [hz.1]
        rw [hg_supp z hzK, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero, neg_zero]
    · ring
    · exfalso; exact hxU (le_of_not_ge hUx)
  let R := fellerGreenResolvent v lam K g
  have hR_eq (x : ℝ) : R x = W⁻¹ * (ψd x * Jm x + ψu x * Jp x) := by
    dsimp only [R, fellerGreenResolvent, L, U, W, ϕ, ψd, ψu]
    rw [← hJm_eq x, ← hJp_eq x]
  have hJm_sub (a b : ℝ) (hab : a ≤ b) :
      Jm b - Jm a = ∫ z in Ioc a b, ψu z * g z ∂v.measure :=
    signedStieltjes_sub v L
      (fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ ψu z * g z)
        (hψu_cont.mul hg_cont) c d) hab
  have hJp_sub (a b : ℝ) (hab : a ≤ b) :
      Jp b - Jp a = ∫ z in Ioc a b, -(ψd z * g z) ∂v.measure := by
    dsimp [Jp]
    rw [integral_neg]
    linarith [signedStieltjes_sub v U
      (fun c d ↦ integrableOn_Ioc_of_continuous v (g := fun z ↦ ψd z * g z)
        (hψd_cont.mul hg_cont) c d) hab]
  let DR : ℝ → ℝ := fun x ↦ W⁻¹ * (Dd x * Jm x + Du x * Jp x)
  have hDR_rc (x : ℝ) : ContinuousWithinAt DR (Ici x) x :=
    continuousWithinAt_const.mul
      (((hDd_rc x).mul (rightContinuous_signedStieltjes v (hψu_cont.mul hg_cont) L x)).add
        ((hDu_rc x).mul (rightContinuous_signedStieltjes v (hψd_cont.mul hg_cont) U x).neg))
  have hDR_meas : Measurable DR :=
    measurable_const.mul
      ((hDd_mono.measurable.mul
          (measurable_signedStieltjes_of_continuous v (hψu_cont.mul hg_cont) L)).add
        (hDu_mono.measurable.mul
          (measurable_signedStieltjes_of_continuous v (hψd_cont.mul hg_cont) U).neg))
  have hDR_int_leb (a b : ℝ) : IntegrableOn DR (Ioc a b) volume := by
    have hJm_bdd : ∃ M1, ∀ y ∈ Ioc a b, |Jm y| ≤ M1 := by
      let M1 := |Jm a| + ∫ z in Ioc a b, |ψu z * g z| ∂v.measure
      refine ⟨M1, fun y hy ↦ ?_⟩
      have hsub := hJm_sub a y hy.1.le
      have hle : |∫ z in Ioc a y, ψu z * g z ∂v.measure| ≤
          ∫ z in Ioc a b, |ψu z * g z| ∂v.measure :=
        abs_integral_le_integral_abs.trans
          (setIntegral_mono_set (integrableOn_Ioc_of_continuous v (hψu_cont.mul hg_cont) a b).abs
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
      have : Jm y = Jm a + ∫ z in Ioc a y, ψu z * g z ∂v.measure := by linarith
      rw [this]; linarith [abs_add_le (Jm a) (∫ z in Ioc a y, ψu z * g z ∂v.measure)]
    have hJp_bdd : ∃ M2, ∀ y ∈ Ioc a b, |Jp y| ≤ M2 := by
      let M2 := |Jp a| + ∫ z in Ioc a b, |-(ψd z * g z)| ∂v.measure
      refine ⟨M2, fun y hy ↦ ?_⟩
      have hsub := hJp_sub a y hy.1.le
      have hle : |∫ z in Ioc a y, -(ψd z * g z) ∂v.measure| ≤
          ∫ z in Ioc a b, |-(ψd z * g z)| ∂v.measure :=
        abs_integral_le_integral_abs.trans
          (setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v (hψd_cont.mul hg_cont).neg a b).abs
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
      have : Jp y = Jp a + ∫ z in Ioc a y, -(ψd z * g z) ∂v.measure := by linarith
      rw [this]; linarith [abs_add_le (Jp a) (∫ z in Ioc a y, -(ψd z * g z) ∂v.measure)]
    obtain ⟨M1, hM1⟩ := hJm_bdd
    obtain ⟨M2, hM2⟩ := hJp_bdd
    let MDd := max |Dd a| |Dd b|
    let MDu := max |Du a| |Du b|
    simpa only [id_measure_eq_volume] using
      integrableOn_Ioc_of_meas_bdd StieltjesFunction.id hDR_meas a b
        (W⁻¹ * (MDd * max M1 0 + MDu * max M2 0)) fun y hy ↦ by
          have h1 : |Dd y| ≤ MDd := abs_le.mpr
            ⟨by linarith [hDd_mono hy.1.le, neg_abs_le (Dd a), le_max_left |Dd a| |Dd b|],
             by linarith [hDd_mono hy.2, le_abs_self (Dd b), le_max_right |Dd a| |Dd b|]⟩
          have h2 : |Du y| ≤ MDu := abs_le.mpr
            ⟨by linarith [hDu_mono hy.1.le, neg_abs_le (Du a), le_max_left |Du a| |Du b|],
             by linarith [hDu_mono hy.2, le_abs_self (Du b), le_max_right |Du a| |Du b|]⟩
          dsimp [DR]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hW_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hW_pos.le)
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul h1 ((hM1 y hy).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul h2 ((hM2 y hy).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hR_sub (a b : ℝ) (hab : a ≤ b) : R b - R a = ∫ y in Ioc a b, DR y := by
    have hibp1 := integral_leb_stieltjes_ibp v (F := ψd) (D := Dd) (G := Jm)
      (h := fun z ↦ ψu z * g z) hab hψd_cont hDd_mono.measurable
      (MD := max |Dd a| |Dd b|)
      (fun y hy ↦ abs_le.mpr
        ⟨by linarith [hDd_mono hy.1.le, neg_abs_le (Dd a), le_max_left |Dd a| |Dd b|],
         by linarith [hDd_mono hy.2, le_abs_self (Dd b), le_max_right |Dd a| |Dd b|]⟩)
      hDd_u_eq
      (hψu_cont.mul hg_cont) hJm_sub
    have hibp2 := integral_leb_stieltjes_ibp v (F := ψu) (D := Du) (G := Jp)
      (h := fun z ↦ -(ψd z * g z)) hab hψu_cont hDu_mono.measurable
      (MD := max |Du a| |Du b|)
      (fun y hy ↦ abs_le.mpr
        ⟨by linarith [hDu_mono hy.1.le, neg_abs_le (Du a), le_max_left |Du a| |Du b|],
         by linarith [hDu_mono hy.2, le_abs_self (Du b), le_max_right |Du a| |Du b|]⟩)
      hDu_u_eq
      (hψd_cont.mul hg_cont).neg hJp_sub
    have hcancel : ∫ z in Ioc a b, ψu z * -(ψd z * g z) ∂v.measure =
        -(∫ z in Ioc a b, ψd z * (ψu z * g z) ∂v.measure) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
    rw [hcancel] at hibp2
    have h1int : IntegrableOn (fun y ↦ Dd y * Jm y) (Ioc a b) volume := by
      let M1 := |Jm a| + ∫ z in Ioc a b, |ψu z * g z| ∂v.measure
      simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_meas_bdd StieltjesFunction.id
        (g := fun y ↦ Dd y * Jm y)
        (hDd_mono.measurable.mul
          (measurable_signedStieltjes_of_continuous v (hψu_cont.mul hg_cont) L))
        a b (max |Dd a| |Dd b| * max M1 0) fun y hy ↦ by
          have h1 : |Dd y| ≤ max |Dd a| |Dd b| := abs_le.mpr
            ⟨by linarith [hDd_mono hy.1.le, neg_abs_le (Dd a), le_max_left (|Dd a|) (|Dd b|)],
             by linarith [hDd_mono hy.2, le_abs_self (Dd b), le_max_right (|Dd a|) (|Dd b|)]⟩
          rw [abs_mul]
          refine mul_le_mul h1 ?_ (abs_nonneg _) (by positivity)
          have hle : |∫ z in Ioc a y, ψu z * g z ∂v.measure| ≤
              ∫ z in Ioc a b, |ψu z * g z| ∂v.measure :=
            abs_integral_le_integral_abs.trans (setIntegral_mono_set
              (integrableOn_Ioc_of_continuous v (hψu_cont.mul hg_cont) a b).abs
              (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
          have : Jm y = Jm a + ∫ z in Ioc a y, ψu z * g z ∂v.measure := by
            linarith [hJm_sub a y hy.1.le]
          have hJy : |Jm y| ≤ M1 := by
            rw [this]
            linarith [abs_add_le (Jm a) (∫ z in Ioc a y, ψu z * g z ∂v.measure)]
          exact hJy.trans (le_max_left _ _)
    have h2int : IntegrableOn (fun y ↦ Du y * Jp y) (Ioc a b) volume := by
      let M2 := |Jp a| + ∫ z in Ioc a b, |-(ψd z * g z)| ∂v.measure
      simpa only [id_measure_eq_volume] using integrableOn_Ioc_of_meas_bdd StieltjesFunction.id
        (g := fun y ↦ Du y * Jp y)
        (hDu_mono.measurable.mul
          (measurable_signedStieltjes_of_continuous v (hψd_cont.mul hg_cont) U).neg)
        a b (max |Du a| |Du b| * max M2 0) fun y hy ↦ by
          have h2 : |Du y| ≤ max |Du a| |Du b| := abs_le.mpr
            ⟨by linarith [hDu_mono hy.1.le, neg_abs_le (Du a), le_max_left (|Du a|) (|Du b|)],
             by linarith [hDu_mono hy.2, le_abs_self (Du b), le_max_right (|Du a|) (|Du b|)]⟩
          rw [abs_mul]
          refine mul_le_mul h2 ?_ (abs_nonneg _) (by positivity)
          have hle : |∫ z in Ioc a y, -(ψd z * g z) ∂v.measure| ≤
              ∫ z in Ioc a b, |-(ψd z * g z)| ∂v.measure :=
            abs_integral_le_integral_abs.trans (setIntegral_mono_set
              (integrableOn_Ioc_of_continuous v (hψd_cont.mul hg_cont).neg a b).abs
              (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
          have : Jp y = Jp a + ∫ z in Ioc a y, -(ψd z * g z) ∂v.measure := by
            linarith [hJp_sub a y hy.1.le]
          have hJy : |Jp y| ≤ M2 := by
            rw [this]
            linarith [abs_add_le (Jp a) (∫ z in Ioc a y, -(ψd z * g z) ∂v.measure)]
          exact hJy.trans (le_max_left _ _)
    dsimp [DR]
    rw [integral_const_mul, integral_add h1int h2int, hR_eq b, hR_eq a]
    have hsum : (∫ y in Ioc a b, Dd y * Jm y) + ∫ y in Ioc a b, Du y * Jp y =
        (ψd b * Jm b + ψu b * Jp b) - (ψd a * Jm a + ψu a * Jp a) := by linarith
    rw [hsum]; ring
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.mul hψd_cont).continuousOn (s := Icc (x - 1) (x + 1)))
    have hDR_loc : ∃ C, ∀ y ∈ Ioc (x - 1) (x + 1), |DR y| ≤ C := by
      let C1 := |Jm (x - 1)| + ∫ z in Ioc (x - 1) (x + 1), |ψu z * g z| ∂v.measure
      let C2 := |Jp (x - 1)| + ∫ z in Ioc (x - 1) (x + 1), |-(ψd z * g z)| ∂v.measure
      let MDd := max |Dd (x - 1)| |Dd (x + 1)|
      let MDu := max |Du (x - 1)| |Du (x + 1)|
      refine ⟨W⁻¹ * (MDd * max C1 0 + MDu * max C2 0) + 1, fun y hy ↦ ?_⟩
      have h1 : |Dd y| ≤ MDd := abs_le.mpr
        ⟨by linarith [hDd_mono hy.1.le, neg_abs_le (Dd (x - 1)),
          le_max_left |Dd (x - 1)| |Dd (x + 1)|],
         by linarith [hDd_mono hy.2, le_abs_self (Dd (x + 1)),
          le_max_right |Dd (x - 1)| |Dd (x + 1)|]⟩
      have h2 : |Du y| ≤ MDu := abs_le.mpr
        ⟨by linarith [hDu_mono hy.1.le, neg_abs_le (Du (x - 1)),
          le_max_left |Du (x - 1)| |Du (x + 1)|],
         by linarith [hDu_mono hy.2, le_abs_self (Du (x + 1)),
          le_max_right |Du (x - 1)| |Du (x + 1)|]⟩
      have hJ1 : |Jm y| ≤ max C1 0 := by
        have hle : |∫ z in Ioc (x - 1) y, ψu z * g z ∂v.measure| ≤
            ∫ z in Ioc (x - 1) (x + 1), |ψu z * g z| ∂v.measure :=
          abs_integral_le_integral_abs.trans (setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v (g := fun z ↦ ψu z * g z)
              (hψu_cont.mul hg_cont) (x - 1) (x + 1)).abs
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
        have : Jm y = Jm (x - 1) + ∫ z in Ioc (x - 1) y, ψu z * g z ∂v.measure := by
          linarith [hJm_sub (x - 1) y hy.1.le]
        have hJy : |Jm y| ≤ C1 := by
          rw [this]
          linarith [abs_add_le (Jm (x - 1)) (∫ z in Ioc (x - 1) y, ψu z * g z ∂v.measure)]
        exact hJy.trans (le_max_left _ _)
      have hJ2 : |Jp y| ≤ max C2 0 := by
        have hle : |∫ z in Ioc (x - 1) y, -(ψd z * g z) ∂v.measure| ≤
            ∫ z in Ioc (x - 1) (x + 1), |-(ψd z * g z)| ∂v.measure :=
          abs_integral_le_integral_abs.trans (setIntegral_mono_set
            (integrableOn_Ioc_of_continuous v (g := fun z ↦ -(ψd z * g z))
              (hψd_cont.mul hg_cont).neg (x - 1) (x + 1)).abs
            (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioc_subset_Ioc_right hy.2)))
        have : Jp y = Jp (x - 1) + ∫ z in Ioc (x - 1) y, -(ψd z * g z) ∂v.measure := by
          linarith [hJp_sub (x - 1) y hy.1.le]
        have hJy : |Jp y| ≤ C2 := by
          rw [this]
          linarith [abs_add_le (Jp (x - 1)) (∫ z in Ioc (x - 1) y, -(ψd z * g z) ∂v.measure)]
        exact hJy.trans (le_max_left _ _)
      dsimp [DR]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hW_pos)]
      have hprod : W⁻¹ * |Dd y * Jm y + Du y * Jp y| ≤
          W⁻¹ * (MDd * max C1 0 + MDu * max C2 0) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul h1 hJ1 (abs_nonneg _) (by positivity))
          (by rw [abs_mul]; exact mul_le_mul h2 hJ2 (abs_nonneg _) (by positivity))))
          (inv_nonneg.mpr hW_pos.le)
      linarith
    obtain ⟨C, hC⟩ := hDR_loc
    let C' := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / (C' + 1)), lt_min (by norm_num) (by positivity), fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy1 : |y - x| < 1 / 2 := hy.trans_le (min_le_left _ _)
    have hyε : |y - x| < ε / (C' + 1) := hy.trans_le (min_le_right _ _)
    rcases le_total x y with hxy | hyx
    · rw [hR_sub x y hxy]
      have hle : |∫ t in Ioc x y, DR t| ≤ C' * (y - x) :=
        abs_integral_le_integral_abs.trans <|
          (setIntegral_mono_on (g := fun _ ↦ C') (hDR_int_leb x y).abs
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦
              (hC t ⟨by linarith [ht.1], by linarith [ht.2, (abs_lt.mp hy1).2]⟩).trans
                (le_max_left _ _)).trans_eq
            (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul, mul_comm])
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hyε
      have hmul : (C' + 1) * (y - x) < ε :=
        (mul_lt_mul_of_pos_left hyε (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      nlinarith
    · rw [show R y - R x = -(R x - R y) by ring, abs_neg, hR_sub y x hyx]
      have hle : |∫ t in Ioc y x, DR t| ≤ C' * (x - y) :=
        abs_integral_le_integral_abs.trans <|
          (setIntegral_mono_on (g := fun _ ↦ C') (hDR_int_leb y x).abs
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht ↦
              (hC t ⟨by linarith [ht.1, (abs_lt.mp hy1).1], by linarith [ht.2]⟩).trans
                (le_max_left _ _)).trans_eq
            (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hyx, smul_eq_mul, mul_comm])
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hyε
      have hmul : (C' + 1) * (x - y) < ε :=
        (mul_lt_mul_of_pos_left hyε (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      nlinarith
  have hDR_sub (a b : ℝ) (hab : a ≤ b) :
      DR b - DR a = ∫ z in Ioc a b, (lam * R z - g z) ∂v.measure := by
    have := isFiniteMeasure_stieltjes_Ioc v a b
    let Kker : ℝ × ℝ → ℝ := fun p ↦
      lam * (ψd p.1 * ψu p.2 - ψu p.1 * ψd p.2) * g p.2
    have hK_cont : Continuous Kker :=
      (continuous_const.mul
        (((hψd_cont.comp continuous_fst).mul (hψu_cont.comp continuous_snd)).sub
          ((hψu_cont.comp continuous_fst).mul (hψd_cont.comp continuous_snd)))).mul
        (hg_cont.comp continuous_snd)
    obtain ⟨MK_raw, hMK_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hK_cont.continuousOn (s := (Icc a b) ×ˢ (Icc a b)))
    let MK' := max MK_raw 0
    have hK_bdd : ∀ p ∈ (Ioc a b) ×ˢ (Ioc a b), |Kker p| ≤ MK' := fun p hp ↦ by
      have hp_mem : p ∈ (Icc a b) ×ˢ (Icc a b) := ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
      exact (by simpa [Real.norm_eq_abs] using hMK_raw p hp_mem : |Kker p| ≤ MK_raw).trans
        (le_max_left _ _)
    let K1 : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then Kker p else 0
    let K2 : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then Kker p else 0
    have hK_split (p : ℝ × ℝ) : Kker p = K1 p + K2 p := by
      dsimp [K1, K2]
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp only [not_le.mpr hlt, hlt.le, ↓reduceIte, zero_add]
      · simp only [heq.symm.le, heq.le, ↓reduceIte]
        dsimp [Kker]; rw [heq]; ring
      · simp only [hgt.le, not_le.mpr hgt, ↓reduceIte, add_zero]
    let μv := v.measure.restrict (Ioc a b)
    have hK1_meas : Measurable K1 :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        hK_cont.measurable (measurable_const (a := (0 : ℝ)))
    have hK2_meas : Measurable K2 :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        hK_cont.measurable (measurable_const (a := (0 : ℝ)))
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μv.prod μv), p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μv.prod μv), p.2 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    have hK1_int : Integrable K1 (μv.prod μv) :=
      Integrable.of_bound hK1_meas.aestronglyMeasurable MK' <| by
        filter_upwards [hae1, hae2] with p hp1 hp2
        change |if p.2 ≤ p.1 then Kker p else 0| ≤ MK'
        split_ifs
        · exact hK_bdd p ⟨hp1, hp2⟩
        · rw [abs_zero]; exact le_max_right _ _
    have hK2_int : Integrable K2 (μv.prod μv) :=
      Integrable.of_bound hK2_meas.aestronglyMeasurable MK' <| by
        filter_upwards [hae1, hae2] with p hp1 hp2
        change |if p.1 ≤ p.2 then Kker p else 0| ≤ MK'
        split_ifs
        · exact hK_bdd p ⟨hp1, hp2⟩
        · rw [abs_zero]; exact le_max_right _ _
    have hK_int : Integrable Kker (μv.prod μv) :=
      (hK1_int.add hK2_int).congr (.of_forall fun p ↦ (hK_split p).symm)
    have h_ug_int (c d : ℝ) : IntegrableOn (fun w0 ↦ ψu w0 * g w0) (Ioc c d) v.measure :=
      integrableOn_Ioc_of_continuous v (hψu_cont.mul hg_cont) c d
    have h_dg_int (c d : ℝ) : IntegrableOn (fun w0 ↦ -(ψd w0 * g w0)) (Ioc c d) v.measure :=
      integrableOn_Ioc_of_continuous v (hψd_cont.mul hg_cont).neg c d
    have h_ld_int (c d : ℝ) : IntegrableOn (fun z ↦ lam * ψd z) (Ioc c d) v.measure :=
      integrableOn_Ioc_of_continuous v (continuous_const.mul hψd_cont) c d
    have h_lu_int (c d : ℝ) : IntegrableOn (fun z ↦ lam * ψu z) (Ioc c d) v.measure :=
      integrableOn_Ioc_of_continuous v (continuous_const.mul hψu_cont) c d
    have hdouble_eq :
        (Dd b - Dd a) * (Jm b - Jm a) + (Du b - Du a) * (Jp b - Jp a) =
          ∫ p, Kker p ∂(μv.prod μv) := by
      rw [integral_prod Kker hK_int]
      have hinner (z : ℝ) :
          ∫ w0, Kker (z, w0) ∂μv =
            (lam * ψd z) * (Jm b - Jm a) + (lam * ψu z) * (Jp b - Jp a) := by
        have hfn : (fun w0 ↦ Kker (z, w0)) =
            fun w0 ↦ (lam * ψd z) * (ψu w0 * g w0) + (lam * ψu z) * -(ψd w0 * g w0) :=
          funext fun w0 ↦ by dsimp [Kker]; ring
        rw [hfn, integral_add ((h_ug_int a b).const_mul _) ((h_dg_int a b).const_mul _),
          integral_const_mul, integral_const_mul, hJm_sub a b hab, hJp_sub a b hab]
      simp_rw [hinner]
      rw [integral_add ((h_ld_int a b).mul_const _) ((h_lu_int a b).mul_const _),
        integral_mul_const, integral_mul_const, (hDd_v_eq a b hab), (hDu_v_eq a b hab)]
    have hK1_eval :
        ∫ p, K1 p ∂(μv.prod μv) =
          ∫ z in Ioc a b,
            (lam * ψd z * (Jm z - Jm a) + lam * ψu z * (Jp z - Jp a)) ∂v.measure := by
      rw [integral_prod K1 hK1_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      have h1 : (fun w0 ↦ K1 (z, w0)) = (Iic z).indicator (fun w0 ↦ Kker (z, w0)) := by
        ext w0; dsimp [K1]; by_cases hwz : w0 ≤ z <;> simp [hwz]
      have hinter : Ioc a b ∩ Iic z = Ioc a z := by
        ext w0; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hz.2⟩, h2⟩⟩
      change ∫ w0 in Ioc a b, K1 (z, w0) ∂v.measure = _
      rw [h1, setIntegral_indicator measurableSet_Iic, hinter]
      have hfn : (fun w0 ↦ Kker (z, w0)) =
          fun w0 ↦ (lam * ψd z) * (ψu w0 * g w0) + (lam * ψu z) * -(ψd w0 * g w0) :=
        funext fun w0 ↦ by dsimp [Kker]; ring
      rw [hfn, integral_add ((h_ug_int a z).const_mul _) ((h_dg_int a z).const_mul _),
        integral_const_mul, integral_const_mul, hJm_sub a z hz.1.le, hJp_sub a z hz.1.le]
    have hK2_eval :
        ∫ p, K2 p ∂(μv.prod μv) =
          ∫ w0 in Ioc a b,
            (((Dd w0 - Dd a) * ψu w0 - (Du w0 - Du a) * ψd w0) * g w0) ∂v.measure := by
      rw [integral_prod_symm K2 hK2_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun w0 hw0 ↦ ?_
      have h1 : (fun z ↦ K2 (z, w0)) = (Iic w0).indicator (fun z ↦ Kker (z, w0)) := by
        ext z; dsimp [K2]; by_cases hzw : z ≤ w0 <;> simp [hzw]
      have hinter : Ioc a b ∩ Iic w0 = Ioc a w0 := by
        ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hw0.2⟩, h2⟩⟩
      change ∫ z in Ioc a b, K2 (z, w0) ∂v.measure = _
      rw [h1, setIntegral_indicator measurableSet_Iic, hinter]
      have hfn : (fun z ↦ Kker (z, w0)) =
          fun z ↦ (lam * ψd z) * (ψu w0 * g w0) - (lam * ψu z) * ((ψd * g) w0) :=
        funext fun z ↦ by dsimp [Kker]; ring
      rw [hfn, integral_sub ((h_ld_int a w0).mul_const _) ((h_lu_int a w0).mul_const _),
        integral_mul_const, integral_mul_const]
      dsimp only [Pi.mul_apply]
      rw [← hDd_v_eq a w0 hw0.1.le, ← hDu_v_eq a w0 hw0.1.le]; ring
    have hsingle1 :
        (Dd b - Dd a) * Jm a + (Du b - Du a) * Jp a =
          ∫ z in Ioc a b, (lam * ψd z * Jm a + lam * ψu z * Jp a) ∂v.measure := by
      rw [integral_add ((h_ld_int a b).mul_const _) ((h_lu_int a b).mul_const _),
        integral_mul_const, integral_mul_const]
      rw [← hDd_v_eq a b hab, ← hDu_v_eq a b hab]
    have hsingle2 :
        Dd a * (Jm b - Jm a) + Du a * (Jp b - Jp a) =
          ∫ w0 in Ioc a b, ((Dd a * ψu w0 - Du a * ψd w0) * g w0) ∂v.measure := by
      have hfn : (fun w0 ↦ (Dd a * ψu w0 - Du a * ψd w0) * g w0) =
          fun w0 ↦ Dd a * (ψu w0 * g w0) + Du a * -(ψd w0 * g w0) :=
        funext fun _ ↦ by ring
      rw [hfn, integral_add ((h_ug_int a b).const_mul _) ((h_dg_int a b).const_mul _),
        integral_const_mul, integral_const_mul, hJm_sub a b hab, hJp_sub a b hab]
    have hprod_sum : ∫ p, Kker p ∂(μv.prod μv) =
        (∫ p, K1 p ∂(μv.prod μv)) + ∫ p, K2 p ∂(μv.prod μv) := by
      rw [← integral_add hK1_int hK2_int]
      exact integral_congr_ae (.of_forall hK_split)
    have hWR_int : IntegrableOn (fun z ↦ W * (lam * R z)) (Ioc a b) v.measure :=
      integrableOn_Ioc_of_continuous v (continuous_const.mul (continuous_const.mul hR_cont)) a b
    have hWg_int : IntegrableOn (fun z ↦ -(W * g z)) (Ioc a b) v.measure :=
      integrableOn_Ioc_of_continuous v (continuous_const.mul hg_cont).neg a b
    have hsum1 :
        (∫ z in Ioc a b, (lam * ψd z * Jm a + lam * ψu z * Jp a) ∂v.measure) +
          ∫ z in Ioc a b,
            (lam * ψd z * (Jm z - Jm a) + lam * ψu z * (Jp z - Jp a)) ∂v.measure =
          ∫ z in Ioc a b, (W * (lam * R z)) ∂v.measure := by
      have hi1 : IntegrableOn (fun z ↦ lam * ψd z * Jm a + lam * ψu z * Jp a) (Ioc a b) v.measure :=
        ((h_ld_int a b).mul_const _).add ((h_lu_int a b).mul_const _)
      have hi_diff : IntegrableOn
          (fun z ↦ W * (lam * R z) - (lam * ψd z * Jm a + lam * ψu z * Jp a))
          (Ioc a b) v.measure := hWR_int.sub hi1
      have hdiff_eq : (fun z ↦ lam * ψd z * (Jm z - Jm a) + lam * ψu z * (Jp z - Jp a)) =
          fun z ↦ W * (lam * R z) - (lam * ψd z * Jm a + lam * ψu z * Jp a) :=
        funext fun z ↦ by
          rw [hR_eq z]
          have hW_ne : W ≠ 0 := hW_pos.ne'
          field_simp [hW_ne]; ring
      rw [hdiff_eq, ← integral_add hi1 hi_diff]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
    have hsum2 :
        (∫ w0 in Ioc a b, ((Dd a * ψu w0 - Du a * ψd w0) * g w0) ∂v.measure) +
          ∫ w0 in Ioc a b,
            (((Dd w0 - Dd a) * ψu w0 - (Du w0 - Du a) * ψd w0) * g w0) ∂v.measure =
          ∫ w0 in Ioc a b, (-(W * g w0)) ∂v.measure := by
      have hi1 : IntegrableOn (fun w0 ↦ (Dd a * ψu w0 - Du a * ψd w0) * g w0)
          (Ioc a b) v.measure :=
        integrableOn_Ioc_of_continuous v
          (((continuous_const.mul hψu_cont).sub (continuous_const.mul hψd_cont)).mul hg_cont) a b
      have hi_diff2 : IntegrableOn
          (fun w0 ↦ -(W * g w0) - (Dd a * ψu w0 - Du a * ψd w0) * g w0)
          (Ioc a b) v.measure := hWg_int.sub hi1
      have hdiff_eq : (fun w0 ↦ ((Dd w0 - Dd a) * ψu w0 - (Du w0 - Du a) * ψd w0) * g w0) =
          fun w0 ↦ -(W * g w0) - (Dd a * ψu w0 - Du a * ψd w0) * g w0 :=
        funext fun w0 ↦ by dsimp only [ψd, ψu, W]; rw [← hwronsk w0]; ring
      rw [hdiff_eq, ← integral_add hi1 hi_diff2]
      exact setIntegral_congr_fun measurableSet_Ioc fun w0 _ ↦ by ring
    have htotal : W * (DR b - DR a) =
        (∫ z in Ioc a b, (W * (lam * R z)) ∂v.measure) +
          ∫ z in Ioc a b, (-(W * g z)) ∂v.measure := by
      have halg : W * (DR b - DR a) =
          ((Dd b - Dd a) * Jm a + (Du b - Du a) * Jp a) +
          (Dd a * (Jm b - Jm a) + Du a * (Jp b - Jp a)) +
          ((Dd b - Dd a) * (Jm b - Jm a) + (Du b - Du a) * (Jp b - Jp a)) := by
        dsimp [DR]
        have hW_ne : W ≠ 0 := hW_pos.ne'
        field_simp [hW_ne]; ring
      linarith [halg, hsingle1, hsingle2, hdouble_eq, hprod_sum, hK1_eval, hK2_eval, hsum1, hsum2]
    have hrhs_int :
        (∫ z in Ioc a b, (W * (lam * R z)) ∂v.measure) +
          ∫ z in Ioc a b, (-(W * g z)) ∂v.measure =
          W * ∫ z in Ioc a b, (lam * R z - g z) ∂v.measure := by
      rw [← integral_add hWR_int hWg_int, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
    rw [hrhs_int] at htotal
    exact mul_left_cancel₀ hW_pos.ne' htotal
  have hR_bdd : ∃ M, ∀ x, |R x| ≤ M := by
    obtain ⟨Mmid, hMmid⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hR_cont.continuousOn (s := Icc L U))
    let ML := W⁻¹ * (ψu L * |Jp L|)
    let MU := W⁻¹ * (ψd U * |Jm U|)
    refine ⟨max (max Mmid 0) (max ML MU), fun x ↦ ?_⟩
    rcases lt_or_ge x L with hxL | hxL
    · have hJm0 : Jm x = 0 := by rw [hJm_eq x]; simp only [not_le.mpr hxL, ↓reduceIte]
      have hJpL : Jp x = Jp L := by
        have h0 : ∫ z in Ioc x L, -(ψd z * g z) ∂v.measure = 0 := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_, integral_zero]
          have hzK : K < |z| := by
            rw [abs_of_neg (by dsimp [L] at hz; linarith [hz.2, hK])]
            dsimp [L] at hz; linarith [hz.2]
          simp [hg_supp z hzK]
        linarith [hJp_sub x L hxL.le]
      have hle : |R x| ≤ ML := by
        rw [hR_eq x, hJm0, hJpL, mul_zero, zero_add, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hW_pos), abs_of_pos (hψu_pos x)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hψu_mono hxL.le) (abs_nonneg _))
          (inv_nonneg.mpr hW_pos.le)
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rcases le_or_gt x U with hxU | hxU
      · exact (by simpa [Real.norm_eq_abs] using hMmid x ⟨hxL, hxU⟩ : |R x| ≤ Mmid).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · have hJp0 : Jp x = 0 := by rw [hJp_eq x]; simp only [not_le.mpr hxU, ↓reduceIte]
        have hJmU : Jm x = Jm U := by
          have h0 : ∫ z in Ioc U x, ψu z * g z ∂v.measure = 0 := by
            rw [setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_, integral_zero]
            have hzK : K < |z| := by
              rw [abs_of_pos (by dsimp [U] at hz; linarith [hz.1, hK])]
              dsimp [U] at hz; linarith [hz.1]
            simp [hg_supp z hzK]
          linarith [hJm_sub U x hxU.le]
        have hle : |R x| ≤ MU := by
          rw [hR_eq x, hJp0, hJmU, mul_zero, add_zero, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hW_pos), abs_of_pos (hψd_pos x)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hψd_anti hxU.le) (abs_nonneg _))
            (inv_nonneg.mpr hW_pos.le)
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hR_cont, hR_bdd, ?_⟩
  rw [hasFellerGen_iff]
  refine ⟨DR, hDR_rc, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · exact ⟨integrableOn_Ioc_of_continuous v ((continuous_const.mul hR_cont).sub hg_cont) a b,
      hDR_sub a b hab⟩
  · simpa only [id_measure_eq_volume] using ⟨hDR_int_leb a b, hR_sub a b hab⟩

end GreenResolvent

/-! ### 4. Laplace transform identification and path-law uniqueness on natural scale -/

section NaturalScaleUniqueness

private lemma continuous_and_bdd_expectation {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ} (hq_cont : Continuous q) {Mq : ℝ} (hq_bdd : ∀ y, |q y| ≤ Mq) :
    Continuous (fun t : ℝ ↦ ∫ ω, q (ω t.toNNReal) ∂μ) ∧
      ∀ t : ℝ, |∫ ω, q (ω t.toNNReal) ∂μ| ≤ Mq := by
  refine ⟨continuous_of_dominated
    (fun t ↦ (hq_cont.comp ((continuous_eval_const t.toNNReal))).measurable.aestronglyMeasurable)
    (fun t ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hq_bdd _))
    (integrable_const Mq)
    (.of_forall fun ω ↦ hq_cont.comp (ω.continuous.comp continuous_real_toNNReal)),
    fun t ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := Mq)
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hq_bdd _))).trans_eq (by simp)

/-- **Laplace transform identification of one-time expectations with `fellerGreenResolvent`**:
for every natural-scale Feller diffusion `P`, `lam > 0`, `K ≥ 0`, and continuous `g` supported in
`[-K, K]`, `∫_{t > 0} e^{-λ t} E_x[g(ω(t))] dt = fellerGreenResolvent v lam K g x`. -/
theorem laplace_expectation_eq_fellerGreenResolvent {v : StieltjesFunction ℝ}
    (hv : StrictMono v) {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hP : IsFellerDiffusion StieltjesFunction.id v P)
    {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ z, K < |z| → g z = 0) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * (∫ ω, g (ω t.toNNReal) ∂P x) =
      fellerGreenResolvent v lam K g x := by
  have := hP.isProbabilityMeasure x
  let f := fellerGreenResolvent v lam K g
  let h : ℝ → ℝ := fun y ↦ lam * f y - g y
  obtain ⟨hf_cont, ⟨Mf, hMf⟩, hfg⟩ := hasFellerGen_fellerGreenResolvent hv hlam hK hg_cont hg_supp
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc (-K) K))
  let Mg := max Mg_raw 0
  have hMg (y : ℝ) : |g y| ≤ Mg := by
    by_cases hy : K < |y|
    · rw [hg_supp y hy, abs_zero]; exact le_max_right _ _
    · push Not at hy
      exact (by simpa [Real.norm_eq_abs] using hMg_raw y (abs_le.mp hy) : |g y| ≤ Mg_raw).trans
        (le_max_left _ _)
  have hh_cont : Continuous h := (continuous_const.mul hf_cont).sub hg_cont
  let Mh := lam * Mf + Mg
  have hMh (y : ℝ) : |h y| ≤ Mh := by
    dsimp [h, Mh]
    refine (abs_sub _ _).trans (add_le_add ?_ (hMg y))
    rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hMf y) hlam.le
  let uf : ℝ → ℝ := fun t ↦ ∫ ω, f (ω t.toNNReal) ∂P x
  let ug : ℝ → ℝ := fun t ↦ ∫ ω, g (ω t.toNNReal) ∂P x
  obtain ⟨huf_cont, huf_bdd⟩ := continuous_and_bdd_expectation (μ := P x) hf_cont hMf
  obtain ⟨hug_cont, hug_bdd⟩ := continuous_and_bdd_expectation (μ := P x) hg_cont hMg
  have huf0 : uf 0 = f x := by
    dsimp [uf]
    rw [Real.toNNReal_zero]
    have hae : (fun ω : C(ℝ≥0, ℝ) ↦ f (ω 0)) =ᵐ[P x] fun _ ↦ f x :=
      (hP.ae_eval_zero_eq x).mono fun ω hω ↦ congrArg f hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hdynkin (t : ℝ) (ht : 0 ≤ t) :
      uf t - f x = ∫ s in (0 : ℝ)..t, (lam * uf s - ug s) := by
    have hopt := hP.integral_stopped_eq continuous_id x hfg hh_cont ⟨Mf, hMf⟩ ⟨Mh, hMh⟩
      (isStoppingTime_const (pathFiltration ℝ) t.toNNReal) (fun _ ↦ le_rfl)
    rw [Real.coe_toNNReal t ht] at hopt
    have hf_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ f (ω t.toNNReal)) (P x) :=
      Integrable.of_bound
        (hf_cont.comp (continuous_eval_const t.toNNReal)).measurable.aestronglyMeasurable Mf
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMf _))
    have hh_path_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, h (ω s.toNNReal)) :=
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ ht)
        (hh_cont.measurable.comp
          (continuous_eval.measurable.comp
            (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
    have hh_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..t, h (ω s.toNNReal)) (P x) :=
      Integrable.of_bound hh_path_meas.aestronglyMeasurable (Mh * t) (.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := Mh)
            (f := fun s ↦ h (ω s.toNNReal)) fun _ _ ↦ by simpa [Real.norm_eq_abs] using hMh _)
    rw [integral_sub hf_int hh_int] at hopt
    have hswap : ∫ ω, (∫ s in (0 : ℝ)..t, h (ω s.toNNReal)) ∂P x =
        ∫ s in (0 : ℝ)..t, (lam * uf s - ug s) := by
      simp_rw [intervalIntegral.integral_of_le ht]
      have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
      have hcont_prod : Continuous (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
          h (ω s.toNNReal)) :=
        hh_cont.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      have hint_prod : Integrable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
          h (ω s.toNNReal)) ((P x).prod (volume.restrict (Ioc 0 t))) :=
        Integrable.of_bound hcont_prod.aestronglyMeasurable Mh
          (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hMh _))
      rw [integral_integral_swap hint_prod]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [h, uf, ug]
      have hint_f : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ lam * f (ω s.toNNReal)) (P x) :=
        (Integrable.of_bound
          (hf_cont.comp (continuous_eval_const s.toNNReal)).measurable.aestronglyMeasurable Mf
          (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hMf _))).const_mul lam
      have hint_g : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ g (ω s.toNNReal)) (P x) :=
        Integrable.of_bound
          (hg_cont.comp (continuous_eval_const s.toNNReal)).measurable.aestronglyMeasurable Mg
          (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hMg _))
      rw [integral_sub hint_f hint_g, integral_const_mul]
    linarith [hopt, hswap]
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-(lam * t)) * uf t
  have hΦ_cont : Continuous Φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul huf_cont
  have hΦ_deriv : ∀ t > 0, HasDerivAt Φ (-(Real.exp (-(lam * t)) * ug t)) t := fun t ht ↦ by
    have huf_eq : uf =ᶠ[𝓝 t] fun r ↦ f x + ∫ s in (0 : ℝ)..r, (lam * uf s - ug s) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      linarith [hdynkin r hr.le]
    have huf_d : HasDerivAt uf (lam * uf t - ug t) t := by
      have hdiff_cont : Continuous (fun s ↦ lam * uf s - ug s) :=
        (continuous_const.mul huf_cont).sub hug_cont
      have hd := (intervalIntegral.integral_hasStrictDerivAt_right
        (hdiff_cont.intervalIntegrable 0 t)
        (hdiff_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hdiff_cont.continuousAt).hasDerivAt.const_add (f x)
      exact hd.congr_of_eventuallyEq huf_eq
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (-(lam * r)))
        (-lam * Real.exp (-(lam * t))) t := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ -(lam * r)) (-(lam * 1)) t :=
        ((hasDerivAt_id t).const_mul lam).neg
      exact (by ring : Real.exp (-(lam * t)) * -(lam * 1) = -lam * Real.exp (-(lam * t))) ▸ hd1.exp
    convert hexp_d.mul huf_d using 1; ring
  have htrunc (n : ℕ) :
      ∫ t in Ioc (0 : ℝ) n, Real.exp (-(lam * t)) * ug t =
        f x - Real.exp (-(lam * n)) * uf n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn hΦ_cont.continuousOn
      (fun t ht ↦ (hΦ_deriv t ht.1).hasDerivWithinAt)
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hug_cont).neg).intervalIntegrable 0 n)
    rw [intervalIntegral.integral_of_le hn, integral_neg] at hftc
    dsimp [Φ] at hftc
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul, huf0] at hftc
    linarith
  have hexp_int : IntegrableOn (fun t ↦ Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0
  have hdom_int : Integrable (Ioi (0 : ℝ) |>.indicator fun t ↦ Mg * Real.exp (-(lam * t)))
      volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact IntegrableOn.congr_fun (hexp_int.const_mul Mg) (fun t _ ↦ by rw [neg_mul])
      measurableSet_Ioi
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioc (0 : ℝ) n, Real.exp (-(lam * t)) * ug t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ug t)) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n t ↦ (Ioc (0 : ℝ) n).indicator (fun s ↦ Real.exp (-(lam * s)) * ug s) t)
      (f := (Ioi (0 : ℝ)).indicator fun s ↦ Real.exp (-(lam * s)) * ug s)
      ((Ioi (0 : ℝ)).indicator fun t ↦ Mg * Real.exp (-(lam * t)))
      (fun n ↦ (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hug_cont).measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
      hdom_int
      (fun n ↦ .of_forall fun t ↦ by
        by_cases ht : t ∈ Ioc (0 : ℝ) n
        · rw [indicator_of_mem ht, indicator_of_mem ht.1, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hug_bdd t) (Real.exp_pos _).le
        · rw [indicator_of_notMem ht, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) t)
      (.of_forall fun t ↦ by
        by_cases ht : 0 < t
        · have ht_mem : t ∈ Ioi (0 : ℝ) := ht
          rw [indicator_of_mem ht_mem]
          obtain ⟨N, hN⟩ := exists_nat_ge t
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have ht_n : t ∈ Ioc (0 : ℝ) n := ⟨ht, hN.trans ((Nat.cast_le (α := ℝ)).mpr hn)⟩
          rw [indicator_of_mem ht_n]
        · have ht_nmem : t ∉ Ioi (0 : ℝ) := ht
          rw [indicator_of_notMem ht_nmem]
          have h0 : ∀ n : ℕ, (Ioc (0 : ℝ) n).indicator
              (fun s ↦ Real.exp (-(lam * s)) * ug s) t = 0 := fun n ↦
            indicator_of_notMem (fun (hm : t ∈ Ioc (0 : ℝ) n) ↦ ht hm.1)
              (fun s ↦ Real.exp (-(lam * s)) * ug s)
          simp [h0])
    simpa only [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi] using h
  have hrhs_lim : Tendsto (fun n : ℕ ↦ f x - Real.exp (-(lam * n)) * uf n) atTop (𝓝 (f x)) := by
    have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
    have hexp0 : Tendsto (fun n : ℕ ↦ Mf * Real.exp (-(lam * n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ -(lam * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Mf
    have hprod0 : Tendsto (fun n : ℕ ↦ Real.exp (-(lam * n)) * uf n) atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (huf_bdd n) (Real.exp_pos _).le)
        hexp0
    simpa using tendsto_const_nhds.sub hprod0
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (htrunc n).symm)

private lemma continuous_prod_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i : ι, f i x) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∏ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert _ _ hni ih => simp only [Finset.prod_insert hni]; exact (hf _).mul ih

private lemma abs_prod_univ_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, |a i| ≤ b i) :
    |∏ i : ι, a i| ≤ ∏ i : ι, b i := by
  classical
  rw [Finset.abs_prod]
  suffices ∀ s : Finset ι, (∏ i ∈ s, |a i|) ≤ ∏ i ∈ s, b i from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert i s hni ih =>
    rw [Finset.prod_insert hni, Finset.prod_insert hni]
    exact mul_le_mul (hle i) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hb i)

/-- **Uniqueness of natural-scale Feller diffusion path laws**: if `v` is strictly increasing, any
two continuous-path law families `P₁, P₂` satisfying `IsFellerDiffusion StieltjesFunction.id v`
are equal. -/
theorem eq_of_isFellerDiffusion_naturalScale {v : StieltjesFunction ℝ} (hv : StrictMono v)
    {P₁ P₂ : ℝ → Measure C(ℝ≥0, ℝ)}
    (hP₁ : IsFellerDiffusion StieltjesFunction.id v P₁)
    (hP₂ : IsFellerDiffusion StieltjesFunction.id v P₂) : P₁ = P₂ := by
  have hone_cc : ∀ (K : ℝ), 0 ≤ K → ∀ (g : ℝ → ℝ), Continuous g →
      (∀ z, K < |z| → g z = 0) → ∀ (x : ℝ) (t : ℝ≥0),
        ∫ ω, g (ω t) ∂P₁ x = ∫ ω, g (ω t) ∂P₂ x := by
    intro K hK g hg_cont hg_supp x t
    have := hP₁.isProbabilityMeasure x
    have := hP₂.isProbabilityMeasure x
    rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | ht_pos
    · subst h0
      have hae1 : (fun ω : C(ℝ≥0, ℝ) ↦ g (ω 0)) =ᵐ[P₁ x] fun _ ↦ g x :=
        (hP₁.ae_eval_zero_eq x).mono fun _ h ↦ congrArg g h
      have hae2 : (fun ω : C(ℝ≥0, ℝ) ↦ g (ω 0)) =ᵐ[P₂ x] fun _ ↦ g x :=
        (hP₂.ae_eval_zero_eq x).mono fun _ h ↦ congrArg g h
      rw [integral_congr_ae hae1, integral_congr_ae hae2, integral_const, integral_const,
        probReal_univ, probReal_univ]
    · obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_cont.continuousOn (s := Icc (-K) K))
      let Mg := max Mg_raw 0
      have hMg (y : ℝ) : |g y| ≤ Mg := by
        by_cases hy : K < |y|
        · rw [hg_supp y hy, abs_zero]; exact le_max_right _ _
        · push Not at hy
          exact (by simpa [Real.norm_eq_abs] using hMg_raw y (abs_le.mp hy) : |g y| ≤ Mg_raw).trans
            (le_max_left _ _)
      let u₁ : ℝ → ℝ := fun r ↦ ∫ ω, g (ω r.toNNReal) ∂P₁ x
      let u₂ : ℝ → ℝ := fun r ↦ ∫ ω, g (ω r.toNNReal) ∂P₂ x
      obtain ⟨hu₁_cont, hu₁_bdd⟩ := continuous_and_bdd_expectation (μ := P₁ x) hg_cont hMg
      obtain ⟨hu₂_cont, hu₂_bdd⟩ := continuous_and_bdd_expectation (μ := P₂ x) hg_cont hMg
      have hexp1 : IntegrableOn (fun r ↦ Real.exp (-1 * r)) (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by norm_num) 0
      have hint1 : IntegrableOn (fun r ↦ Real.exp (-(1 * r)) * u₁ r) (Ioi 0) volume :=
        (hexp1.const_mul Mg).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            hu₁_cont).measurable.aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hu₁_bdd r) (Real.exp_pos _).le)
      have hint2 : IntegrableOn (fun r ↦ Real.exp (-(1 * r)) * u₂ r) (Ioi 0) volume :=
        (hexp1.const_mul Mg).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            hu₂_cont).measurable.aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hu₂_bdd r) (Real.exp_pos _).le)
      have heq_on := eq_of_laplace_eq_of_continuousOn hu₁_cont.continuousOn hu₂_cont.continuousOn
        hint1 hint2 fun s hs ↦ by
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
          exact (laplace_expectation_eq_fellerGreenResolvent hv hP₁ hs_pos hK hg_cont hg_supp
            x).trans
            (laplace_expectation_eq_fellerGreenResolvent hv hP₂ hs_pos hK hg_cont hg_supp x).symm
      have htR : (0 : ℝ) < (t : ℝ) := ht_pos
      simpa [u₁, u₂, Real.toNNReal_coe] using heq_on htR
  have hone_bcb : ∀ (g : ℝ →ᵇ ℝ) (x : ℝ) (t : ℝ≥0),
      ∫ ω, g (ω t) ∂P₁ x = ∫ ω, g (ω t) ∂P₂ x := by
    intro g x t
    have := hP₁.isProbabilityMeasure x
    have := hP₂.isProbabilityMeasure x
    let χ : ℕ → ℝ → ℝ := fun n z ↦ max 0 (min 1 ((n : ℝ) + 1 - |z|))
    have hχ_cont (n : ℕ) : Continuous (χ n) :=
      continuous_const.max (continuous_const.min ((continuous_const.sub continuous_abs)))
    have hχ_bdd (n : ℕ) (z : ℝ) : |χ n z| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 _)
    have hχ_supp (n : ℕ) : ∀ z, (n : ℝ) + 1 < |z| → χ n z * g z = 0 := fun z hz ↦ by
      have : χ n z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [this, zero_mul]
    have hχ_lim (z : ℝ) : Tendsto (fun n ↦ χ n z * g z) atTop (𝓝 (g z)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge |z|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hge : 1 ≤ (n : ℝ) + 1 - |z| := by linarith [(Nat.cast_le (α := ℝ)).mpr hn]
      have h1 : χ n z = 1 := by dsimp [χ]; rw [min_eq_left hge, max_eq_right zero_le_one]
      rw [h1, one_mul]
    have hlim (P : ℝ → Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure (P x)] :
        Tendsto (fun n ↦ ∫ ω, χ n (ω t) * g (ω t) ∂P x) atTop (𝓝 (∫ ω, g (ω t) ∂P x)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (((hχ_cont n).mul g.continuous).comp
          (continuous_eval_const t)).measurable.aestronglyMeasurable)
        (integrable_const ‖g‖)
        (fun n ↦ .of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hχ_bdd n _) ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        (.of_forall fun ω ↦ hχ_lim (ω t))
    have hstep (n : ℕ) :
        ∫ ω, χ n (ω t) * g (ω t) ∂P₁ x = ∫ ω, χ n (ω t) * g (ω t) ∂P₂ x :=
      hone_cc ((n : ℝ) + 1) (by positivity) (fun z ↦ χ n z * g z)
        ((hχ_cont n).mul g.continuous) (hχ_supp n) x t
    exact tendsto_nhds_unique (hlim P₁) ((hlim P₂).congr fun n ↦ (hstep n).symm)
  have hgrid : ∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t →
      ∀ (g : Fin m → (ℝ →ᵇ ℝ)) (x : ℝ),
        ∫ ω, (∏ i : Fin m, g i (ω (t i))) ∂P₁ x =
          ∫ ω, (∏ i : Fin m, g i (ω (t i))) ∂P₂ x := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ x
      have := hP₁.isProbabilityMeasure x
      have := hP₂.isProbabilityMeasure x
      simp
    | succ m ih =>
      intro t ht g x
      let s : ℝ≥0 := t 0
      let t' : Fin m → ℝ≥0 := fun j ↦ t j.succ - s
      have ht' : Monotone t' := fun j₁ j₂ hj ↦
        tsub_le_tsub_right (ht (Fin.succ_le_succ_iff.mpr hj)) s
      let g' : Fin m → (ℝ →ᵇ ℝ) := fun j ↦ g j.succ
      let G : C(ℝ≥0, ℝ) → ℝ := fun w ↦ g 0 (w s)
      let H : C(ℝ≥0, ℝ) → ℝ := fun w ↦ ∏ j : Fin m, g' j (w (t' j))
      have hG_cont : Continuous G := (g 0).continuous.comp (continuous_eval_const s)
      have hH_cont : Continuous H :=
        continuous_prod_univ fun j ↦ (g' j).continuous.comp (continuous_eval_const (t' j))
      let MH : ℝ := ∏ j : Fin m, ‖g' j‖
      have hMH_nn : 0 ≤ MH := Finset.prod_nonneg fun j _ ↦ norm_nonneg _
      have hH_bdd (w : C(ℝ≥0, ℝ)) : |H w| ≤ MH :=
        abs_prod_univ_le (fun _ ↦ norm_nonneg _) fun j ↦
          (Real.norm_eq_abs _).symm.trans_le ((g' j).norm_coe_le_norm _)
      have hprod_eq (ω : C(ℝ≥0, ℝ)) :
          (∏ i : Fin (m + 1), g i (ω (t i))) = G (pathStop s ω) * H (pathShift s ω) := by
        rw [Fin.prod_univ_succ]
        dsimp only [G, H, g', t']
        rw [pathStop_apply, min_self]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [pathShift_apply, tsub_add_cancel_of_le (ht (Fin.zero_le j.succ))]
      simp_rw [hprod_eq]
      rw [hP₁.isFellerPathLawFamily.markov_integral s x hG_cont.measurable hH_cont.measurable
          (fun w ↦ (Real.norm_eq_abs _).symm.trans_le ((g 0).norm_coe_le_norm _)) hH_bdd,
        hP₂.isFellerPathLawFamily.markov_integral s x hG_cont.measurable hH_cont.measurable
          (fun w ↦ (Real.norm_eq_abs _).symm.trans_le ((g 0).norm_coe_le_norm _)) hH_bdd]
      let φ : ℝ → ℝ := fun y ↦ ∫ ω', H ω' ∂P₁ y
      have hφ_eq (y : ℝ) : ∫ ω', H ω' ∂P₂ y = φ y := (ih t' ht' g' y).symm
      simp_rw [hφ_eq]
      have hφ_cont : Continuous φ := hP₁.isFellerPathLawFamily.continuous_integral hH_cont hH_bdd
      have hφ_bdd (y : ℝ) : |φ y| ≤ MH := by
        have := hP₁.isProbabilityMeasure y
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const
          (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hH_bdd w))).trans_eq (by simp)
      let Ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y ↦ g 0 y * φ y) ((g 0).continuous.mul hφ_cont) (‖g 0‖ * MH) fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((g 0).norm_coe_le_norm _))
            (hφ_bdd y) (abs_nonneg _) (norm_nonneg _)
      have hΨ_eval (ω : C(ℝ≥0, ℝ)) : G (pathStop s ω) * φ (ω s) = Ψ (ω s) := by
        dsimp only [G]; rw [pathStop_apply, min_self]; rfl
      change (∫ ω, G (pathStop s ω) * φ (ω s) ∂P₁ x) = ∫ ω, G (pathStop s ω) * φ (ω s) ∂P₂ x
      simp_rw [hΨ_eval]
      exact hone_bcb Ψ x s
  ext x : 1
  have := hP₁.isProbabilityMeasure x
  have := hP₂.isProbabilityMeasure x
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  let mkProd : (I → (ℝ →ᵇ ℝ)) → ((I → ℝ) →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ ↦ ∏ u : I, f u (ξ u))
      (continuous_prod_univ fun u ↦ (f u).continuous.comp (continuous_apply u))
      (∏ u : I, ‖f u‖)
      fun ξ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_prod_univ_le (fun _ ↦ norm_nonneg _) fun u ↦
          (Real.norm_eq_abs _).symm.trans_le ((f u).norm_coe_le_norm _)
  let ℱ : Set ((I → ℝ) →ᵇ ℝ) := Set.range mkProd
  have hℱ_mul : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ * F₂ ∈ ℱ := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
    refine ⟨fun u ↦ f₁ u * f₂ u, ?_⟩
    ext ξ
    simp [mkProd, Finset.prod_mul_distrib]
  have hℱ_sep : Set.SeparatesPoints ((fun F : (I → ℝ) →ᵇ ℝ ↦ (F : (I → ℝ) → ℝ)) '' ℱ) := by
    intro ξ₁ ξ₂ hne
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : I, ξ₁ u₀ ≠ ξ₂ u₀ := Function.ne_iff.mp hne
    let atan : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      Real.arctan Real.continuous_arctan Real.pi fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]⟩
    let f : I → (ℝ →ᵇ ℝ) := fun u ↦ if u = u₀ then atan else 1
    refine ⟨(mkProd f : (I → ℝ) → ℝ), ⟨mkProd f, ⟨f, rfl⟩, rfl⟩, ?_⟩
    have heval (ξ : I → ℝ) : mkProd f ξ = Real.arctan (ξ u₀) := by
      change ∏ u : I, f u (ξ u) = Real.arctan (ξ u₀)
      rw [Finset.prod_eq_single u₀]
      · simp [f, atan]
      · intro u _ hu; simp [f, hu]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    rw [heval ξ₁, heval ξ₂]
    exact fun h ↦ hu₀ (Real.arctan_injective h)
  have hsep_prob : ProbabilityMeasure.IsSeparating ℱ :=
    ProbabilityMeasure.isSeparating_of_separatesPoints hℱ_sep hℱ_mul
  have hev_meas : Measurable (ContinuousMap.evalFinset I : C(ℝ≥0, ℝ) → (I → ℝ)) :=
    ContinuousMap.measurable_evalFinset I
  have : IsProbabilityMeasure ((P₁ x).map (ContinuousMap.evalFinset I)) :=
    ⟨by rw [Measure.map_apply hev_meas .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((P₂ x).map (ContinuousMap.evalFinset I)) :=
    ⟨by rw [Measure.map_apply hev_meas .univ, preimage_univ, measure_univ]⟩
  let μ₁ : ProbabilityMeasure (I → ℝ) := ⟨(P₁ x).map (ContinuousMap.evalFinset I), inferInstance⟩
  let μ₂ : ProbabilityMeasure (I → ℝ) := ⟨(P₂ x).map (ContinuousMap.evalFinset I), inferInstance⟩
  suffices hμ : μ₁ = μ₂ from congrArg ProbabilityMeasure.toMeasure hμ
  refine (ProbabilityMeasure.isSeparating_iff.mp hsep_prob) fun F hF ↦ ?_
  obtain ⟨f, rfl⟩ := hF
  change ∫ ξ, mkProd f ξ ∂((P₁ x).map (ContinuousMap.evalFinset I)) =
    ∫ ξ, mkProd f ξ ∂((P₂ x).map (ContinuousMap.evalFinset I))
  rw [integral_map hev_meas.aemeasurable (mkProd f).continuous.measurable.aestronglyMeasurable,
    integral_map hev_meas.aemeasurable (mkProd f).continuous.measurable.aestronglyMeasurable]
  let m := I.card
  let e : Fin m ≃o I := I.orderIsoOfFin rfl
  let t_ord : Fin m → ℝ≥0 := fun j ↦ (e j).1
  have ht_ord : Monotone t_ord := fun j₁ j₂ hj ↦ e.monotone hj
  have hreindex (ω : C(ℝ≥0, ℝ)) :
      mkProd f (ContinuousMap.evalFinset I ω) = ∏ j : Fin m, f (e j) (ω (t_ord j)) := by
    rw [ContinuousMap.evalFinset_def]
    change (∏ u : I, f u (ω u.1)) = ∏ j : Fin m, f (e j) (ω (e j).1)
    exact (Equiv.prod_comp e.toEquiv fun u : I ↦ f u (ω u.1)).symm
  simp_rw [hreindex]
  exact hgrid m t_ord ht_ord (fun j ↦ f (e j)) x

end NaturalScaleUniqueness

end PaperLib.ProbabilityTheory
