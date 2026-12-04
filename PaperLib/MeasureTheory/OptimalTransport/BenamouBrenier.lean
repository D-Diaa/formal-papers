/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.VariationalGMT.WassersteinGradientFlows
public import PaperLib.Probability.LogSobolev.OttoVillani
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Analysis.Calculus.FDeriv.Integrable
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Benamou–Brenier Action Representation for Quadratic Wasserstein Distance

This module formalizes the Benamou–Brenier dynamical formulation of the quadratic Wasserstein
distance `W₂` on any finite-dimensional real normed Borel space `E`, together with its bridge to
the Otto–Villani logarithmic Sobolev inequality, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.IsBenamouBrenierCurve`: admissible narrowly continuous finite-measure
  curves and velocity fields solving the distributional continuity equation between `μ₀` and `μ₁`
  on `[a, b]`.

## Main results

* `PaperLib.MeasureTheory.wassersteinEDist_two_sq_le_benamouBrenierAction`,
  `PaperLib.MeasureTheory.wassersteinEDist_two_sq_le_benamouBrenierAction_zero_one`:
  Benamou–Brenier lower bound `W₂(μ₀, μ₁)² ≤ (b - a) ∫_a^b ∫_E ‖v_t(x)‖² dν_t(x) dt`.
* `PaperLib.MeasureTheory.exists_isBenamouBrenierCurve_benamouBrenierAction_eq`,
  `PaperLib.MeasureTheory.exists_isBenamouBrenierCurve_benamouBrenierAction_eq_wassersteinSpace`:
  attainment of `W₂(μ₀, μ₁)²` via displacement interpolation along an optimal `W₂`-coupling and
  conditional-expectation Eulerian velocity projection.
* `PaperLib.MeasureTheory.wassersteinEDist_two_sq_eq_iInf_benamouBrenierAction`,
  `PaperLib.MeasureTheory.wassersteinEDist_two_sq_eq_iInf_benamouBrenierAction_Icc`:
  exact Benamou–Brenier infimum representations on `[0, 1]` and on arbitrary `[a, b]` with `a < b`.
* `PaperLib.MeasureTheory.iInf_benamouBrenierAction_le_klDiv_of_logSobolevInequality`:
  Otto–Villani Benamou–Brenier action bound by `2 C D(μ₀ ‖ μ₁)` under `LSI(C)`.

## References

* J.-D. Benamou and Y. Brenier, *A computational fluid mechanics solution to the Monge–Kantorovich
  mass transfer problem*, Numer. Math. **84** (2000), 375–393, DOI:10.1007/s002110050002.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2005, DOI:10.1007/978-3-7643-8722-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, 2009, DOI:10.1007/978-3-540-71050-9.
* F. Otto and C. Villani, *Generalization of an inequality by Talagrand and links with the
  logarithmic Sobolev inequality*, J. Funct. Anal. **173** (2000), 361–400,
  DOI:10.1006/jfan.1999.3557.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.MeasureTheory

section BenamouBrenier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An admissible Benamou–Brenier curve connecting Borel measures `μ₀` and `μ₁` on `[a, b]`
consists of a narrowly continuous curve of finite Borel measures `ν : ℝ → FiniteMeasure E` with
endpoints `(ν a : Measure E) = μ₀` and `(ν b : Measure E) = μ₁`, paired with a velocity field
`v : ℝ → E → E` solving the distributional continuity equation `∂_t ν_t + div(v_t ν_t) = 0` on
`(a, b)`. -/
def IsBenamouBrenierCurve (μ₀ μ₁ : Measure E) (a b : ℝ) (ν : ℝ → FiniteMeasure E)
    (v : ℝ → E → E) : Prop :=
  ContinuousOn ν (Set.Icc a b) ∧
    (ν a : Measure E) = μ₀ ∧
    (ν b : Measure E) = μ₁ ∧
    TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b

/-- Definitional unfolding of `IsBenamouBrenierCurve`. -/
theorem isBenamouBrenierCurve_def (μ₀ μ₁ : Measure E) (a b : ℝ) (ν : ℝ → FiniteMeasure E)
    (v : ℝ → E → E) :
    IsBenamouBrenierCurve μ₀ μ₁ a b ν v ↔
      ContinuousOn ν (Set.Icc a b) ∧
        (ν a : Measure E) = μ₀ ∧
        (ν b : Measure E) = μ₁ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b :=
  Iff.rfl

/-- Characterization of `IsBenamouBrenierCurve` by narrow continuity, endpoint values, and the
distributional continuity equation. -/
theorem isBenamouBrenierCurve_iff {μ₀ μ₁ : Measure E} {a b : ℝ} {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} :
    IsBenamouBrenierCurve μ₀ μ₁ a b ν v ↔
      ContinuousOn ν (Set.Icc a b) ∧
        (ν a : Measure E) = μ₀ ∧
        (ν b : Measure E) = μ₁ ∧
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b :=
  Iff.rfl

/-- Narrow continuity projection of `IsBenamouBrenierCurve`. -/
theorem IsBenamouBrenierCurve.continuousOn {μ₀ μ₁ : Measure E} {a b : ℝ} {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} (h : IsBenamouBrenierCurve μ₀ μ₁ a b ν v) : ContinuousOn ν (Set.Icc a b) := h.1

/-- Initial endpoint projection of `IsBenamouBrenierCurve`. -/
theorem IsBenamouBrenierCurve.initial {μ₀ μ₁ : Measure E} {a b : ℝ} {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} (h : IsBenamouBrenierCurve μ₀ μ₁ a b ν v) : (ν a : Measure E) = μ₀ := h.2.1

/-- Terminal endpoint projection of `IsBenamouBrenierCurve`. -/
theorem IsBenamouBrenierCurve.terminal {μ₀ μ₁ : Measure E} {a b : ℝ} {ν : ℝ → FiniteMeasure E}
    {v : ℝ → E → E} (h : IsBenamouBrenierCurve μ₀ μ₁ a b ν v) : (ν b : Measure E) = μ₁ := h.2.2.1

/-- Continuity-equation projection of `IsBenamouBrenierCurve`. -/
theorem IsBenamouBrenierCurve.isContinuityEquation {μ₀ μ₁ : Measure E} {a b : ℝ}
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E} (h : IsBenamouBrenierCurve μ₀ μ₁ a b ν v) :
    TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b := h.2.2.2

/-- **Benamou–Brenier action lower bound** on `[a, b]`: for any `a ≤ b`, any Borel probability
measure `μ₀`, and any admissible Benamou–Brenier curve `(ν, v)` from `μ₀` to `μ₁` on `[a, b]`,
`W₂(μ₀, μ₁)² ≤ (b - a) ∫_a^b ∫_E ‖v_t(x)‖² dν_t(x) dt`. -/
theorem wassersteinEDist_two_sq_le_benamouBrenierAction
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀]
    {a b : ℝ} (hab : a ≤ b)
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (h : IsBenamouBrenierCurve μ₀ μ₁ a b ν v) :
    TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) * benamouBrenierAction 2 a b ν v := by
  have hprob : IsProbabilityMeasure (ν a : Measure E) := h.initial.symm ▸ inferInstance
  have hbb := h.isContinuityEquation.wassersteinEDist_rpow_le h.continuousOn hab (p := 2)
    one_le_two ENNReal.ofNat_ne_top
  rw [h.initial, h.terminal, ENNReal.toReal_ofNat] at hbb
  have hexp : ((b - a) ^ ((2 : ℝ) - 1)) = b - a := by norm_num
  rw [hexp] at hbb
  exact hbb

/-- **Benamou–Brenier action lower bound on `[0, 1]`**: for any Borel probability measure `μ₀` and
any admissible Benamou–Brenier curve `(ν, v)` from `μ₀` to `μ₁` on `[0, 1]`,
`W₂(μ₀, μ₁)² ≤ ∫_0^1 ∫_E ‖v_t(x)‖² dν_t(x) dt`. -/
theorem wassersteinEDist_two_sq_le_benamouBrenierAction_zero_one
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀]
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (h : IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v) :
    TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) ≤ benamouBrenierAction 2 0 1 ν v := by
  simpa using wassersteinEDist_two_sq_le_benamouBrenierAction zero_le_one h

/-! ### Private displacement-interpolation and time-rescaling helpers -/

private lemma lintegral_condExp_rpow_map_le
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [SFinite Q]
    {γ : ℝ → α → E} (hγm : Measurable (uncurry γ))
    {W : ℝ × α → E} {u : ℝ × E → E}
    (hu : StronglyMeasurable u)
    (hcu : ((volume.restrict (Ioo (0 : ℝ) 1)).prod Q)[W |
        MeasurableSpace.comap (fun q : ℝ × α ↦ (q.1, γ q.1 q.2)) inferInstance] =
      u ∘ fun q : ℝ × α ↦ (q.1, γ q.1 q.2))
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖u (t, y)‖ₑ ^ p ∂Q.map (γ t) ≤
      ∫⁻ q, ‖W q‖ₑ ^ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod Q) := by
  let ν_time := (volume.restrict (Ioo (0 : ℝ) 1)).prod Q
  let G : ℝ × α → ℝ × E := fun q ↦ (q.1, γ q.1 q.2)
  have hG_meas : Measurable G := measurable_fst.prodMk hγm
  have hγt_meas (t : ℝ) : Measurable (γ t) :=
    hγm.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hj := TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := ν_time)
    (m := MeasurableSpace.comap G inferInstance) W hp
  rw [hcu] at hj
  have hmap (t : ℝ) : ∫⁻ y, ‖u (t, y)‖ₑ ^ p ∂Q.map (γ t) =
      ∫⁻ x, ‖u (t, γ t x)‖ₑ ^ p ∂Q :=
    lintegral_map ((hu.measurable.comp measurable_prodMk_left).eNorm.pow_const _) (hγt_meas t)
  simp_rw [hmap]
  rwa [lintegral_prod _ ((hu.measurable.comp hG_meas).eNorm.pow_const _).aemeasurable] at hj

private lemma integrable_of_lintegral_enorm_sq_lt_top
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {W : β → E} (hWm : Measurable W) (hW2 : ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν < ⊤) :
    Integrable W ν := by
  refine ⟨hWm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ q, ‖W q‖ₑ ≤ ‖W q‖ₑ ^ (2 : ℝ) + 1 := fun q ↦ by
    by_cases h1 : ‖W q‖ₑ ≤ 1
    · exact h1.trans le_add_self
    · push Not at h1
      have hsq : ‖W q‖ₑ ≤ ‖W q‖ₑ ^ (2 : ℝ) := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_le h1.le (one_le_two : (1 : ℝ) ≤ 2)
      exact hsq.trans le_self_add
  calc
    ∫⁻ q, ‖W q‖ₑ ∂ν ≤ ∫⁻ q, (‖W q‖ₑ ^ (2 : ℝ) + 1) ∂ν := lintegral_mono hle
    _ = ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν + ν univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hW2, measure_lt_top _ _⟩

private lemma integral_fderiv_condExp_eq
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {G : β → ℝ × E} (hGm : Measurable G)
    {W : β → E} (hW : Integrable W ν)
    {u : ℝ × E → E}
    (hcu : ν[W | MeasurableSpace.comap G inferInstance] = u ∘ G)
    {φ : ℝ × E → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ q, fderiv ℝ φ (G q) (1, u (G q)) ∂ν = ∫ q, fderiv ℝ φ (G q) (1, W q) ∂ν := by
  have hm_le : MeasurableSpace.comap G inferInstance ≤ (inferInstance : MeasurableSpace β) :=
    hGm.comap_le
  have hcint : Integrable (fun q ↦ u (G q)) ν :=
    integrable_condExp.congr (.of_forall (congr_fun hcu))
  have hDφ := hφ1.continuous_fderiv one_ne_zero
  obtain ⟨Cφ, hCφ⟩ := hDφ.bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  let L : β → E →L[ℝ] ℝ :=
    fun q ↦ (fderiv ℝ φ (G q)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hLC (q : β) : ‖L q‖ ≤ Cφ :=
    ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun w ↦
      (fderiv ℝ φ (G q)).le_of_opNorm_le_of_le (hCφ _) (by simp [Prod.norm_def])
  have hL : StronglyMeasurable[MeasurableSpace.comap G inferInstance] L :=
    (hDφ.clm_comp continuous_const).stronglyMeasurable.comp_measurable (comap_measurable G)
  have hL_apply (q : β) (w : E) : L q w = fderiv ℝ φ (G q) (0, w) := by
    simp [L]
  have hsplit {Y : β → E} (hY : Integrable Y ν) :
      ∫ q, fderiv ℝ φ (G q) (1, Y q) ∂ν =
        ∫ q, fderiv ℝ φ (G q) (1, 0) ∂ν + ∫ q, L q (Y q) ∂ν := by
    have hA : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, 0)) ν :=
      TauCeti.integrable_fderiv_apply hφ1 hφc hGm.aestronglyMeasurable
        ((integrable_const 1).prodMk (integrable_zero _ E ν))
    have hLY : Integrable (fun q ↦ L q (Y q)) ν := by
      refine ((TauCeti.integrable_fderiv_apply hφ1 hφc hGm.aestronglyMeasurable
        ((integrable_const 1).prodMk hY)).sub hA).congr (.of_forall fun q ↦ ?_)
      simp only [Pi.sub_apply, hL_apply, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
    rw [← integral_add hA hLY]
    congr 1 with q; rw [hL_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit hcint, hsplit hW]; congr 1
  have hpull := condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hm_le hL hW Cφ (.of_forall hLC)
  simp only [ContinuousLinearMap.id_apply, hcu, Function.comp_apply] at hpull
  rw [← integral_condExp hm_le (f := fun q ↦ L q (W q))]
  exact (integral_congr_ae hpull).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma lintegral_enorm_sub_sq_lt_top_of_isCoupling
    {μ₀ μ₁ : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ₀ μ₁)
    (hμ₀ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ < ⊤)
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₁ < ⊤) :
    ∫⁻ z, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π < ⊤ := by
  have hpt : ∀ z : E × E,
      ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ≤ (4 : ℝ≥0∞) * (‖z.2‖ₑ ^ (2 : ℝ) + ‖z.1‖ₑ ^ (2 : ℝ)) := by
    intro z
    have htri : ‖z.2 - z.1‖ₑ ≤ ‖z.2‖ₑ + ‖z.1‖ₑ := eNorm_sub_le
    have hmax : ‖z.2‖ₑ + ‖z.1‖ₑ ≤ 2 * max ‖z.2‖ₑ ‖z.1‖ₑ := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ≤ (2 * max ‖z.2‖ₑ ‖z.1‖ₑ) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (htri.trans hmax) (by norm_num)
      _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * (max ‖z.2‖ₑ ‖z.1‖ₑ) ^ (2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = 4 * max (‖z.2‖ₑ ^ (2 : ℝ)) (‖z.1‖ₑ ^ (2 : ℝ)) := by
        have h24 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by
          rw [ENNReal.rpow_two]; norm_num
        rw [h24, Monotone.map_max (f := fun r : ℝ≥0∞ ↦ r ^ (2 : ℝ))
          (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (by norm_num))]
      _ ≤ 4 * (‖z.2‖ₑ ^ (2 : ℝ) + ‖z.1‖ₑ ^ (2 : ℝ)) := by
        gcongr
        exact max_le le_self_add le_add_self
  have hfst : ∫⁻ z, ‖z.1‖ₑ ^ (2 : ℝ) ∂π = ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ := by
    rw [← hπ.fst_eq]
    exact (lintegral_map (measurable_eNorm.pow_const _) measurable_fst).symm
  have hsnd : ∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) ∂π = ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂μ₁ := by
    rw [← hπ.snd_eq]
    exact (lintegral_map (measurable_eNorm.pow_const _) measurable_snd).symm
  calc
    ∫⁻ z, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π
      ≤ ∫⁻ z, (4 : ℝ≥0∞) * (‖z.2‖ₑ ^ (2 : ℝ) + ‖z.1‖ₑ ^ (2 : ℝ)) ∂π := lintegral_mono hpt
    _ = 4 * (∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) ∂π + ∫⁻ z, ‖z.1‖ₑ ^ (2 : ℝ) ∂π) := by
          rw [lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp),
              lintegral_add_left (measurable_snd.eNorm.pow_const _)]
    _ = 4 * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂μ₁ + ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀) := by rw [hfst, hsnd]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hμ₁, hμ₀⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_Ioo_fderiv_linear_interp_eq_zero
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (z : E × E) :
    ∫ t in Ioo (0 : ℝ) 1,
      fderiv ℝ φ (t, (1 - t) • z.1 + t • z.2) (1, z.2 - z.1) = 0 := by
  let γz : ℝ → ℝ × E := fun t ↦ (t, (1 - t) • z.1 + t • z.2)
  have hγz_deriv (t : ℝ) : HasDerivAt γz (1, z.2 - z.1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • z.1) ((-1 : ℝ) • z.1) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const z.1).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • z.2) ((1 : ℝ) • z.2) t :=
      (hasDerivAt_id t).smul_const z.2
    have hsum : HasDerivAt (fun s : ℝ ↦ (1 - s) • z.1 + s • z.2) (z.2 - z.1) t :=
      (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    exact (hasDerivAt_id t).prodMk hsum
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hcomp_deriv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ φ (γz s))
        (fderiv ℝ φ (γz t) (1, z.2 - z.1)) t :=
    (hφ1.differentiable one_ne_zero (γz t)).hasFDerivAt.comp_hasDerivAt t (hγz_deriv t)
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ φ (γz t) (1, z.2 - z.1) := by
    have hγz_cont : Continuous γz := by fun_prop
    exact ((hφ1.continuous_fderiv one_ne_zero).comp hγz_cont).clm_apply continuous_const
  have h0 : φ (γz 0) = 0 := by
    by_contra hne
    have hmem : γz 0 ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have hlt := (hφs hmem).1.1
    exact lt_irrefl (0 : ℝ) hlt
  have h1 : φ (γz 1) = 0 := by
    by_contra hne
    have hmem : γz 1 ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have hlt := (hφs hmem).1.2
    exact lt_irrefl (1 : ℝ) hlt
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
    (hcont.intervalIntegrable 0 1), h1, h0, sub_self]

/-- **Benamou–Brenier attainment**: for Borel probability measures `μ₀, μ₁` on a finite-dimensional
real normed space `E` with finite second moments, there exists an admissible Benamou–Brenier curve
`(ν, v)` from `μ₀` to `μ₁` on `[0, 1]` attaining
`benamouBrenierAction 2 0 1 ν v = W₂(μ₀, μ₁)²`. -/
theorem exists_isBenamouBrenierCurve_benamouBrenierAction_eq
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ < ⊤)
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₁ < ⊤) :
    ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
      IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v ∧
      benamouBrenierAction 2 0 1 ν v = TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top μ₀ μ₁ ⟨μ₀.prod μ₁, TauCeti.isCoupling_prod μ₀ μ₁⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hπ_sq : ∫⁻ z, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π =
      TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
    have hed : (fun z : E × E ↦ edist z.1 z.2) = fun z ↦ ‖z.2 - z.1‖ₑ := by
      funext z
      rw [edist_comm, eDist_eq_eNorm_sub]
    have hmeas_ed : AEStronglyMeasurable (fun z : E × E ↦ edist z.1 z.2) π :=
      (continuous_edist.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
    rw [← hπ_opt, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas_ed, hed]
    simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    simp
  let γ : ℝ → E × E → E := fun t z ↦ (1 - t) • z.1 + t • z.2
  have hγ_cont : Continuous (uncurry γ) := by
    change Continuous fun q : ℝ × (E × E) ↦ (1 - q.1) • q.2.1 + q.1 • q.2.2
    fun_prop
  have hγ_meas : Measurable (uncurry γ) := hγ_cont.measurable
  have hγt_meas (t : ℝ) : Measurable (γ t) :=
    hγ_meas.comp ((measurable_const (a := t)).prodMk measurable_id)
  let ν_prob : ℝ → ProbabilityMeasure E := fun t ↦
    ⟨π.map (γ t),
      ⟨by rw [Measure.map_apply (hγt_meas t) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  let ν : ℝ → FiniteMeasure E := fun t ↦ (ν_prob t).toFiniteMeasure
  have hν_cont_prob : ContinuousOn ν_prob (Set.Icc (0 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hmap_f (t : ℝ) :
        ∫ y, f y ∂(ν_prob t : Measure E) = ∫ z, f (γ t z) ∂π :=
      integral_map (hγt_meas t).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [hmap_f]
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun t ↦ (f.continuous.measurable.comp (hγt_meas t)).aestronglyMeasurable)
      (fun t ↦ .of_forall fun z ↦ f.norm_coe_le_norm _)
      (integrable_const ‖f‖) (.of_forall fun z ↦ f.continuous.comp (by fun_prop))
  have hν_cont : ContinuousOn ν (Set.Icc (0 : ℝ) 1) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn hν_cont_prob
  have hν0 : (ν 0 : Measure E) = μ₀ := by
    change π.map (γ 0) = μ₀
    have hfun : γ 0 = Prod.fst := funext fun z ↦ by simp [γ]
    rw [hfun]
    exact hπ.fst_eq
  have hν1 : (ν 1 : Measure E) = μ₁ := by
    change π.map (γ 1) = μ₁
    have hfun : γ 1 = Prod.snd := funext fun z ↦ by simp [γ]
    rw [hfun]
    exact hπ.snd_eq
  let ν_time : Measure (ℝ × (E × E)) := (volume.restrict (Ioo (0 : ℝ) 1)).prod π
  have hν_fin : IsFiniteMeasure ν_time := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    infer_instance
  let G : ℝ × (E × E) → ℝ × E := fun q ↦ (q.1, γ q.1 q.2)
  have hG_meas : Measurable G := measurable_fst.prodMk hγ_meas
  let W : ℝ × (E × E) → E := fun q ↦ q.2.2 - q.2.1
  have hW_meas : Measurable W := by fun_prop
  have hW_sq : ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν_time = ∫⁻ z, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π := by
    rw [lintegral_prod _ (hW_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
    change ∫⁻ _t in Ioo (0 : ℝ) 1, ∫⁻ z, ‖z.2 - z.1‖ₑ ^ (2 : ℝ) ∂π = _
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hW_int : Integrable W ν_time :=
    integrable_of_lintegral_enorm_sq_lt_top hW_meas
      (hW_sq.symm ▸ lintegral_enorm_sub_sq_lt_top_of_isCoupling hπ hμ₀ hμ₁)
  obtain ⟨u, hu, hcu⟩ := (stronglyMeasurable_condExp (μ := ν_time) (f := W)
    (m := MeasurableSpace.comap G inferInstance)).exists_eq_measurable_comp
  let v : ℝ → E → E := fun t x ↦ u (t, x)
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 := by
    refine ⟨TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hγ_meas,
      hu.measurable, ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
    · have huniv (t : ℝ) : (ν t : Measure E) univ = 1 := (ν_prob t).prop.measure_univ
      change ∫⁻ t in Ioo (0 : ℝ) 1, (ν t : Measure E) univ ∂volume < ⊤
      simp_rw [huniv]
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
      exact ENNReal.one_lt_top
    · have h1 := lintegral_condExp_rpow_map_le (Q := π) (γ := γ) (W := W)
        hγ_meas hu hcu (p := 1) le_rfl
      simp only [ENNReal.rpow_one] at h1
      exact h1.trans_lt (by simpa [hasFiniteIntegral_iff_eNorm] using hW_int.2)
    · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hF : Measurable fun q : ℝ × E ↦ fderiv ℝ φ q (1, u q) :=
        (TauCeti.measurable_fderiv_apply ℝ φ).comp
          (measurable_id.prodMk (measurable_const.prodMk hu.measurable))
      have hpush (t : ℝ) : ∫ y, fderiv ℝ φ (t, y) (1, u (t, y)) ∂π.map (γ t) =
          ∫ z, fderiv ℝ φ (t, γ t z) (1, u (t, γ t z)) ∂π :=
        integral_map (hγt_meas t).aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable
      change ∫ t in Ioo (0 : ℝ) 1, ∫ y, fderiv ℝ φ (t, y) (1, u (t, y)) ∂π.map (γ t) = 0
      simp_rw [hpush]
      have hcint : Integrable (fun q ↦ u (G q)) ν_time :=
        integrable_condExp.congr (.of_forall (congr_fun hcu))
      have hFu_int : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, u (G q))) ν_time :=
        TauCeti.integrable_fderiv_apply hφ1 hφc hG_meas.aestronglyMeasurable
          ((integrable_const 1).prodMk hcint)
      have hFW_int : Integrable (fun q ↦ fderiv ℝ φ (G q) (1, W q)) ν_time :=
        TauCeti.integrable_fderiv_apply hφ1 hφc hG_meas.aestronglyMeasurable
          ((integrable_const 1).prodMk hW_int)
      calc
        ∫ t in Ioo (0 : ℝ) 1, ∫ z, fderiv ℝ φ (t, γ t z) (1, u (t, γ t z)) ∂π
          = ∫ q, fderiv ℝ φ (G q) (1, u (G q)) ∂ν_time := (integral_prod _ hFu_int).symm
        _ = ∫ q, fderiv ℝ φ (G q) (1, W q) ∂ν_time :=
            integral_fderiv_condExp_eq hG_meas hW_int hcu hφ1 hφc
        _ = ∫ z, (∫ t in Ioo (0 : ℝ) 1, fderiv ℝ φ (t, γ t z) (1, z.2 - z.1)) ∂π :=
            integral_prod_symm _ hFW_int
        _ = 0 := by
            simp only [γ]
            simp_rw [integral_Ioo_fderiv_linear_interp_eq_zero hφ hφs]
            simp
  have hcurve : IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v := ⟨hν_cont, hν0, hν1, hce⟩
  have hupper : benamouBrenierAction 2 0 1 ν v ≤ TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
    calc
      benamouBrenierAction 2 0 1 ν v
        = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖u (t, y)‖ₑ ^ (2 : ℝ) ∂π.map (γ t) := rfl
      _ ≤ ∫⁻ q, ‖W q‖ₑ ^ (2 : ℝ) ∂ν_time :=
          lintegral_condExp_rpow_map_le (Q := π) (γ := γ) (W := W) hγ_meas hu hcu one_le_two
      _ = TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := hW_sq.trans hπ_sq
  have hlower := wassersteinEDist_two_sq_le_benamouBrenierAction_zero_one hcurve
  exact ⟨ν, v, hcurve, le_antisymm hupper hlower⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lintegral_enorm_sq_lt_top_of_memLp_two {μ : Measure E}
    (h : MemLp (id : E → E) 2 μ) : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  have hlt := h.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top h.aestronglyMeasurable] at hlt
  simp only [eLpNorm', id_eq, ENNReal.toReal_ofNat, one_div] at hlt
  have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow

/-- **Benamou–Brenier attainment on `TauCeti.WassersteinSpace 2 E`**: every pair of points
`μ₀, μ₁ : TauCeti.WassersteinSpace 2 E` is joined by an admissible Benamou–Brenier curve on
`[0, 1]` whose quadratic action equals `edist μ₀ μ₁ ^ (2 : ℝ)`. -/
theorem exists_isBenamouBrenierCurve_benamouBrenierAction_eq_wassersteinSpace
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 E) :
    ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
      IsBenamouBrenierCurve ((μ₀ : ProbabilityMeasure E) : Measure E)
        ((μ₁ : ProbabilityMeasure E) : Measure E) 0 1 ν v ∧
      benamouBrenierAction 2 0 1 ν v = edist μ₀ μ₁ ^ (2 : ℝ) := by
  obtain ⟨ν, v, hcurve, hact⟩ := exists_isBenamouBrenierCurve_benamouBrenierAction_eq
    (lintegral_enorm_sq_lt_top_of_memLp_two μ₀.hasFiniteMoment.memLp_id)
    (lintegral_enorm_sq_lt_top_of_memLp_two μ₁.hasFiniteMoment.memLp_id)
  refine ⟨ν, v, hcurve, ?_⟩
  rwa [TauCeti.WassersteinSpace.edist_def]

/-- **Benamou–Brenier infimum representation on `[0, 1]`**: for Borel probability measures `μ₀, μ₁`
with finite second moments on `E`, `W₂(μ₀, μ₁)²` equals the infimum of the quadratic kinetic
action over all admissible Benamou–Brenier curves joining `μ₀` to `μ₁` on `[0, 1]`. -/
theorem wassersteinEDist_two_sq_eq_iInf_benamouBrenierAction
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ < ⊤)
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₁ < ⊤) :
    TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) =
      ⨅ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E)
        (_ : IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v),
        benamouBrenierAction 2 0 1 ν v := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ν ↦ le_iInf fun v ↦ le_iInf fun h ↦ ?_
    exact wassersteinEDist_two_sq_le_benamouBrenierAction_zero_one h
  · obtain ⟨ν, v, hcurve, hact⟩ :=
      exists_isBenamouBrenierCurve_benamouBrenierAction_eq hμ₀ hμ₁
    exact ((iInf_le _ ν).trans ((iInf_le _ v).trans (iInf_le _ hcurve))).trans_eq hact

private lemma map_volume_restrict_Ioo_affine {a b : ℝ} (hab : a < b) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ a + (b - a) * t) =
      ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Ioo a b) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hL_ne : b - a ≠ 0 := hL.ne'
  let f : ℝ → ℝ := fun t ↦ a + (b - a) * t
  have hf_meas : Measurable f := by fun_prop
  have hpre (s : Set ℝ) : f ⁻¹' s ∩ Ioo (0 : ℝ) 1 = f ⁻¹' (s ∩ Ioo a b) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, f]
    constructor
    · rintro ⟨hs, h0, h1⟩
      refine ⟨hs, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨hs, ha, hb⟩
      refine ⟨hs, ?_, ?_⟩ <;> nlinarith
  have hmap_vol : volume.map f = ENNReal.ofReal (b - a)⁻¹ • volume := by
    have hcomp : f = (fun x ↦ a + x) ∘ (fun t ↦ (b - a) * t) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add a) (measurable_const_mul (b - a)),
      Real.map_volume_mul_left hL_ne, abs_of_pos (inv_pos.mpr hL),
      Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add a).aemeasurable
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.restrict_apply (hf_meas hs), hpre,
    ← Measure.map_apply hf_meas (hs.inter measurableSet_Ioo), hmap_vol,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hs]

private lemma setLIntegral_Ioo_affine {a b : ℝ} (hab : a < b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo a b, g s =
      ENNReal.ofReal (b - a) * ∫⁻ t in Ioo (0 : ℝ) 1, g (a + (b - a) * t) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ (b - a) hL.ne').trans (MeasurableEquiv.addLeft a)
  have he_coe : (e : ℝ → ℝ) = fun t ↦ a + (b - a) * t := rfl
  have hmap := lintegral_map_equiv g e (μ := volume.restrict (Ioo (0 : ℝ) 1))
  rw [he_coe, map_volume_restrict_Ioo_affine hab, lintegral_smul_measure, smul_eq_mul] at hmap
  rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne',
    ENNReal.ofReal_one, one_mul]

private lemma isBenamouBrenierCurve_affine_reparam
    {μ₀ μ₁ : Measure E} {a b : ℝ} (hab : a < b)
    {ν : ℝ → FiniteMeasure E} {v : ℝ → E → E}
    (h : IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v) :
    let L := b - a
    let τ : ℝ → ℝ := fun s ↦ (s - a) / L
    let ν' : ℝ → FiniteMeasure E := fun s ↦ ν (τ s)
    let v' : ℝ → E → E := fun s x ↦ L⁻¹ • v (τ s) x
    IsBenamouBrenierCurve μ₀ μ₁ a b ν' v' ∧
      ENNReal.ofReal L * benamouBrenierAction 2 a b ν' v' =
        benamouBrenierAction 2 0 1 ν v := by
  intro L τ ν' v'
  have hL : 0 < L := sub_pos.mpr hab
  have hL_ne : L ≠ 0 := hL.ne'
  have hτ_cont : Continuous τ := by fun_prop
  have hτ_meas : Measurable τ := hτ_cont.measurable
  have hτ_maps : MapsTo τ (Icc a b) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hL.le,
      (div_le_one hL).mpr (sub_le_sub_right hs.2 a)⟩
  have hτ_a : τ a = 0 := by simp [τ]
  have hτ_b : τ b = 1 := div_self hL_ne
  have hτ_inv (t : ℝ) : τ (a + L * t) = t := by
    simp only [τ, add_sub_cancel_left, mul_div_cancel_left₀ _ hL_ne]
  have hcont' : ContinuousOn ν' (Icc a b) :=
    h.continuousOn.comp hτ_cont.continuousOn hτ_maps
  have h0' : (ν' a : Measure E) = μ₀ := by simp [ν', hτ_a, h.initial]
  have h1' : (ν' b : Measure E) = μ₁ := by simp [ν', hτ_b, h.terminal]
  have hce := h.isContinuityEquation
  have hmeas_ν' : Measurable fun s ↦ (ν' s : Measure E) := hce.measurable.comp hτ_meas
  have hmeas_v' : Measurable (uncurry v') := by
    have hcomp : Measurable fun q : ℝ × E ↦ v (τ q.1) q.2 :=
      hce.measurable_velocity.comp ((hτ_meas.comp measurable_fst).prodMk measurable_snd)
    exact measurable_const.smul hcomp
  have hce' : TauCeti.IsContinuityEquation (fun s ↦ (ν' s : Measure E)) v' a b := by
    refine ⟨hmeas_ν', hmeas_v', ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
    · rw [setLIntegral_Ioo_affine hab]
      have hsimp (t : ℝ) : (ν' (a + (b - a) * t) : Measure E) univ = (ν t : Measure E) univ := by
        simp [ν', L, hτ_inv]
      simp_rw [hsimp]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hce.lintegral_measure_univ_lt_top
    · rw [setLIntegral_Ioo_affine hab]
      have hsimp (t : ℝ) :
          ∫⁻ x, ‖v' (a + (b - a) * t) x‖ₑ ∂(ν' (a + (b - a) * t) : Measure E) =
            ENNReal.ofReal L⁻¹ * ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E) := by
        change ∫⁻ x, ‖v' (a + L * t) x‖ₑ ∂(ν' (a + L * t) : Measure E) = _
        simp only [ν', v', hτ_inv, eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hL.le)]
        exact lintegral_const_mul' (ENNReal.ofReal L⁻¹) _ ENNReal.ofReal_ne_top
      simp_rw [hsimp]
      rw [lintegral_const_mul' (ENNReal.ofReal L⁻¹) _ ENNReal.ofReal_ne_top,
        ← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL_ne, ENNReal.ofReal_one,
        one_mul]
      exact hce.lintegral_lintegral_enorm_lt_top
    · let hΦ_homeo : Homeomorph (ℝ × E) (ℝ × E) :=
        { toFun := fun p ↦ (a + L * p.1, p.2)
          invFun := fun p ↦ (τ p.1, p.2)
          left_inv := fun ⟨t, x⟩ ↦ by simp [hτ_inv]
          right_inv := fun ⟨s, x⟩ ↦ by
            simp [τ, mul_div_cancel₀ _ hL_ne]
          continuous_toFun := by fun_prop
          continuous_invFun := (hτ_cont.comp continuous_fst).prodMk continuous_snd }
      let ψ : ℝ × E → ℝ := φ ∘ hΦ_homeo
      have hΦ_cd : ContDiff ℝ ∞ (hΦ_homeo : ℝ × E → ℝ × E) :=
        (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
      have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp hΦ_cd
      have hψ_supp : HasCompactSupport ψ :=
        hφc.comp_homeomorph hΦ_homeo
      have hψ_tsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := by
        intro p hp
        rw [tsupport_comp_eq_preimage φ hΦ_homeo] at hp
        rcases (hφs hp).1 with ⟨h1, h2⟩
        dsimp [hΦ_homeo, L] at h1 h2
        refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> nlinarith
      have hΦ_fderiv (t : ℝ) (x : E) :
          HasFDerivAt (hΦ_homeo : ℝ × E → ℝ × E)
            ((L • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) := by
        have h1 : HasFDerivAt (fun p : ℝ × E ↦ a + L * p.1)
            (L • ContinuousLinearMap.fst ℝ ℝ E) (t, x) :=
          ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_mul L).const_add a
        exact h1.prodMk (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
      have hψ_fderiv (t : ℝ) (x : E) (w : E) :
          fderiv ℝ ψ (t, x) (1, w) =
            L * fderiv ℝ φ (a + L * t, x) (1, L⁻¹ • w) := by
        have hφ_diff : DifferentiableAt ℝ φ (hΦ_homeo (t, x)) :=
          (hφ.of_le (by simp)).differentiable one_ne_zero _
        have hcomp := (hφ_diff.hasFDerivAt.comp (t, x) (hΦ_fderiv t x)).fderiv
        have hstep :
            ((L • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) (1, w) =
              (L, w) := by
          simp
        rw [hcomp, ContinuousLinearMap.comp_apply, hstep]
        have hvec : (L, w) = L • (1, L⁻¹ • w) := by
          ext
          · simp
          · simp [smul_smul, mul_inv_cancel₀ hL_ne]
        change fderiv ℝ φ (a + L * t, x) (L, w) = _
        rw [hvec, map_smul, smul_eq_mul]
      have hchange :
          ∫ s in Ioo a b, ∫ x, fderiv ℝ φ (s, x) (1, v' s x) ∂(ν' s : Measure E) =
            L * ∫ t in Ioo (0 : ℝ) 1,
              ∫ x, fderiv ℝ φ (a + L * t, x) (1, L⁻¹ • v t x) ∂(ν t : Measure E) := by
        let g : ℝ → ℝ := fun s ↦ ∫ x, fderiv ℝ φ (s, x) (1, v' s x) ∂(ν' s : Measure E)
        have h1 : ∫ s in Ioo a b, g s = ∫ s in a..b, g s := by
          rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
        have h2 : ∫ t in Ioo (0 : ℝ) 1, g (a + L * t) = ∫ t in (0 : ℝ)..1, g (a + L * t) := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        have hsub := intervalIntegral.integral_comp_mul_add g hL_ne a (a := (0 : ℝ)) (b := 1)
        simp only [mul_zero, zero_add, mul_one, L, sub_add_cancel] at hsub
        have h3 : ∫ t in (0 : ℝ)..1, g (a + (b - a) * t) =
            (b - a)⁻¹ * ∫ s in a..b, g s := by
          simpa [add_comm] using hsub
        have h4 : (b - a) * ∫ t in (0 : ℝ)..1, g (a + (b - a) * t) = ∫ s in a..b, g s := by
          rw [h3, ← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]
        rw [h1, ← h4, ← h2]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        simp [g, ν', v', hτ_inv, L]
      rw [hchange, ← integral_const_mul]
      have hlin (t : ℝ) :
          L * ∫ x, fderiv ℝ φ (a + L * t, x) (1, L⁻¹ • v t x) ∂(ν t : Measure E) =
            ∫ x, fderiv ℝ ψ (t, x) (1, v t x) ∂(ν t : Measure E) := by
        rw [← integral_const_mul]
        congr 1 with x
        exact (hψ_fderiv t x (v t x)).symm
      simp_rw [hlin]
      exact hce.integral_integral_fderiv_eq_zero hψ_cd hψ_supp hψ_tsupp
  refine ⟨⟨hcont', h0', h1', hce'⟩, ?_⟩
  change ENNReal.ofReal L * ∫⁻ s in Ioo a b, ∫⁻ x, ‖v' s x‖ₑ ^ (2 : ℝ) ∂(ν' s : Measure E) = _
  rw [setLIntegral_Ioo_affine hab]
  have hsimp (t : ℝ) :
      ∫⁻ x, ‖v' (a + (b - a) * t) x‖ₑ ^ (2 : ℝ) ∂(ν' (a + (b - a) * t) : Measure E) =
        ENNReal.ofReal L⁻¹ ^ (2 : ℝ) * ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) := by
    change ∫⁻ x, ‖v' (a + L * t) x‖ₑ ^ (2 : ℝ) ∂(ν' (a + L * t) : Measure E) = _
    simp only [ν', v', hτ_inv, eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hL.le),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact lintegral_const_mul' (ENNReal.ofReal L⁻¹ ^ (2 : ℝ)) _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  simp_rw [hsimp]
  rw [lintegral_const_mul' (ENNReal.ofReal L⁻¹ ^ (2 : ℝ)) _
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
  have hcancel : ENNReal.ofReal L * (ENNReal.ofReal L * ENNReal.ofReal L⁻¹ ^ (2 : ℝ)) = 1 := by
    rw [ENNReal.rpow_two, sq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hL.le,
      ← ENNReal.ofReal_mul (mul_nonneg hL.le hL.le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hL.le hL.le) (inv_nonneg.mpr hL.le))]
    have : L * L * L⁻¹ * L⁻¹ = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal L) (ENNReal.ofReal L),
    hcancel, one_mul]
  rfl

/-- **Benamou–Brenier infimum representation on `[a, b]`**: for Borel probability measures `μ₀, μ₁`
with finite second moments on `E` and any `a < b`, `W₂(μ₀, μ₁)²` equals the infimum of
`(b - a) * benamouBrenierAction 2 a b ν v` over all admissible Benamou–Brenier curves joining `μ₀`
to `μ₁` on `[a, b]`. -/
theorem wassersteinEDist_two_sq_eq_iInf_benamouBrenierAction_Icc
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ < ⊤)
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₁ < ⊤)
    {a b : ℝ} (hab : a < b) :
    TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) =
      ⨅ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E)
        (_ : IsBenamouBrenierCurve μ₀ μ₁ a b ν v),
        ENNReal.ofReal (b - a) * benamouBrenierAction 2 a b ν v := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ν ↦ le_iInf fun v ↦ le_iInf fun h ↦ ?_
    exact wassersteinEDist_two_sq_le_benamouBrenierAction hab.le h
  · obtain ⟨ν, v, hcurve, hact⟩ :=
      exists_isBenamouBrenierCurve_benamouBrenierAction_eq hμ₀ hμ₁
    obtain ⟨hcurve', hact'⟩ := isBenamouBrenierCurve_affine_reparam hab hcurve
    refine ((iInf_le _ (fun s ↦ ν ((s - a) / (b - a)))).trans
      ((iInf_le _ (fun s x ↦ (b - a)⁻¹ • v ((s - a) / (b - a)) x)).trans
        (iInf_le _ hcurve'))).trans_eq ?_
    exact hact'.trans hact

/-- **Otto–Villani Benamou–Brenier action bound**: if `μ₁` satisfies a logarithmic Sobolev
inequality `LSI(C)` (`C : ℝ≥0`), `μ₀, μ₁` are Borel probability measures with finite second moments,
and `InformationTheory.klDiv μ₀ μ₁ ≠ ⊤`, then the infimal Benamou–Brenier kinetic action joining
`μ₀` to `μ₁` on `[0, 1]` is bounded by `2 * C * InformationTheory.klDiv μ₀ μ₁`. -/
theorem iInf_benamouBrenierAction_le_klDiv_of_logSobolevInequality
    {μ₀ μ₁ : Measure E} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₀ < ⊤)
    (hμ₁ : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ₁ < ⊤)
    {C : ℝ≥0} (hLSI : μ₁.LogSobolevInequality C)
    (hkl : InformationTheory.klDiv μ₀ μ₁ ≠ ⊤) :
    (⨅ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E)
      (_ : IsBenamouBrenierCurve μ₀ μ₁ 0 1 ν v),
      benamouBrenierAction 2 0 1 ν v) ≤
      2 * (C : ℝ≥0∞) * InformationTheory.klDiv μ₀ μ₁ := by
  rw [← wassersteinEDist_two_sq_eq_iInf_benamouBrenierAction hμ₀ hμ₁, ENNReal.rpow_two]
  exact hLSI.wassersteinEDist_two_sq_le_klDiv inferInstance hkl

/-! ### Non-vacuity and sharpness witnesses -/

-- Explicit Dirac translation `t ↦ δ_{t • x}` with velocity `x` attains `‖x‖² = W₂(δ₀, δ_x)²`.
example (x : E) :
    ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
      IsBenamouBrenierCurve (Measure.dirac (0 : E)) (Measure.dirac x) 0 1 ν v ∧
      benamouBrenierAction 2 0 1 ν v = ‖x‖ₑ ^ (2 : ℝ) ∧
      benamouBrenierAction 2 0 1 ν v =
        TauCeti.wassersteinEDist 2 (Measure.dirac (0 : E)) (Measure.dirac x) ^ (2 : ℝ) := by
  let ν_prob : ℝ → ProbabilityMeasure E := fun t ↦ ⟨Measure.dirac (t • x), inferInstance⟩
  let ν : ℝ → FiniteMeasure E := fun t ↦ (ν_prob t).toFiniteMeasure
  let v : ℝ → E → E := fun _ _ ↦ x
  have hcoe (t : ℝ) : (ν t : Measure E) = Measure.dirac (t • x) := rfl
  have hcont_prob : Continuous ν_prob := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hmap (t : ℝ) : ∫ y, f y ∂(ν_prob t : Measure E) = f (t • x) := integral_dirac _ _
    simp_rw [hmap]
    exact f.continuous.comp (continuous_id.smul continuous_const)
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 := by
    refine ⟨Measure.measurable_dirac.comp (continuous_id.smul continuous_const).measurable,
      measurable_const, ?_, ?_, fun φ hφ _ hφs ↦ ?_⟩
    · simp_rw [hcoe]; simp
    · simp_rw [hcoe]; simp [v, eNorm_lt_top]
    · simp_rw [hcoe]
      simpa [v] using integral_Ioo_fderiv_linear_interp_eq_zero hφ hφs ((0 : E), x)
  have hact : benamouBrenierAction 2 0 1 ν v = ‖x‖ₑ ^ (2 : ℝ) := by
    change ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = _
    simp_rw [hcoe]
    simp [v]
  refine ⟨ν, v, ⟨ProbabilityMeasure.toFiniteMeasure_continuous.continuousOn.comp
    hcont_prob.continuousOn (mapsTo_univ _ _),
    by rw [hcoe]; simp, by rw [hcoe]; simp, hce⟩, hact, hact.trans ?_⟩
  rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num), edist_comm, eDist_eq_eNorm_sub, sub_zero]

-- Degenerate-interval sharpness (`a = b`): no curve joins distinct Diracs on `[0, 0]`.
example :
    ¬ ∃ (ν : ℝ → FiniteMeasure ℝ) (v : ℝ → ℝ → ℝ),
      IsBenamouBrenierCurve (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) 0 0 ν v := by
  rintro ⟨ν, v, h⟩
  have hpt := congr_arg (fun μ : Measure ℝ ↦ μ {0}) (h.initial.symm.trans h.terminal)
  simp at hpt

-- Wrong-endpoint sharpness: stationary `δ₀` fails `IsBenamouBrenierCurve δ₀ δ₁ 0 1`.
example :
    ¬ IsBenamouBrenierCurve (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) 0 1
      (fun _ ↦ ⟨Measure.dirac (0 : ℝ), inferInstance⟩) (fun _ _ ↦ 0) := by
  intro h
  have hpt := congr_arg (fun μ : Measure ℝ ↦ μ {0}) h.terminal
  simp at hpt

-- Joint-hypothesis non-vacuity for the Otto–Villani action bound on shifted Gaussians.
example :
    (⨅ (ν : ℝ → FiniteMeasure ℝ) (v : ℝ → ℝ → ℝ)
      (_ : IsBenamouBrenierCurve (gaussianReal 1 1) (gaussianReal 0 1) 0 1 ν v),
      benamouBrenierAction 2 0 1 ν v) ≤
      2 * ((1 : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv (gaussianReal 1 1) (gaussianReal 0 1) :=
  iInf_benamouBrenierAction_le_klDiv_of_logSobolevInequality
    (lintegral_enorm_sq_lt_top_of_memLp_two (memLp_id_gaussianReal 2))
    (lintegral_enorm_sq_lt_top_of_memLp_two (memLp_id_gaussianReal 2)) (C := 1)
    MeasureTheory.Measure.exists_hasTransportEntropy_and_not_hasQuadraticTransportEntropy.1.1
    (InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero)

end BenamouBrenier

end PaperLib.MeasureTheory
