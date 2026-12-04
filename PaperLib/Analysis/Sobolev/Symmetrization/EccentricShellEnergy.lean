/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Symmetrization.EccentricShellRigidity
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Eccentric-Shell Sobolev Energy Lower Bound

This module proves the eccentric-shell `W_0^{1,p}` energy lower bound for Sobolev functions with
nested spherical superlevel sets, via collar-averaged ray fundamental theorem of calculus on
approximating test functions, 1D Hölder's inequality, polar coordinates, and Fatou's lemma.
All results are proved under standard Lean axioms.

## Main results

* `PaperLib.SobolevSymmetrization.eccentric_shell_energy_lower_bound`: eccentric-shell `W_0^{1,p}`
  Dirichlet energy lower bound for Sobolev functions with nested spherical superlevel sets.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew.
  Math. **384** (1988), 153–179.
-/

public section

noncomputable section

namespace PaperLib.SobolevSymmetrization

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Eccentric-Shell Energy Lower Bound -/

section EccentricShellEnergy

private def rayAvgDrop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c₁ : E) (r₁ R δ : ℝ) (θ : E) : ℝ :=
  max 0 (δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, g (c₁ + s • θ)) -
    δ⁻¹ * (∫ s in Ioo R (R + δ), g (c₁ + s • θ)))

private lemma rayAvgDrop_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c₁ : E) (r₁ R δ : ℝ) (θ : E) :
    0 ≤ rayAvgDrop g c₁ r₁ R δ θ :=
  le_max_left _ _

private lemma rayAvgDrop_testFunction_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : TestFunction Ω ℝ (⊤ : ℕ∞))
    {c₁ θ : EuclideanSpace ℝ (Fin n)} {r₁ R δ : ℝ}
    (hδ : 0 < δ) (hrR : r₁ ≤ R) (hθ : ‖θ‖ = 1) :
    rayAvgDrop (φ : EuclideanSpace ℝ (Fin n) → ℝ) c₁ r₁ R δ θ ≤
      ∫ s in Ioo (r₁ - δ) (R + δ),
        ‖_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ + s • θ)‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let M : ℝ := ∫ s in Ioo (r₁ - δ) (R + δ), ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ)‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  rw [rayAvgDrop]
  refine max_le hM_nn ?_
  have hgrad_cont : Continuous fun s : ℝ ↦ _root_.gradient (φ : E → ℝ) (c₁ + s • θ) :=
    (TauCeti.continuous_gradient_testFunction φ).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hφ_cont : Continuous fun s : ℝ ↦ (φ : E → ℝ) (c₁ + s • θ) :=
    φ.contDiff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hnorm_int : IntegrableOn (fun s : ℝ ↦ ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ)‖)
      (Ioo (r₁ - δ) (R + δ)) volume :=
    hgrad_cont.norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ t ∈ Ioo (0 : ℝ) δ,
      (φ : E → ℝ) (c₁ + (r₁ - δ + t) • θ) - (φ : E → ℝ) (c₁ + (R + t) • θ) ≤ M := by
    intro t ht
    set a := r₁ - δ + t
    set b := R + t
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hderiv : ∀ s ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (φ : E → ℝ) (c₁ + s • θ))
          ⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ s := by
      intro s _
      have hdiff : DifferentiableAt ℝ (φ : E → ℝ) (c₁ + s • θ) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hline : HasDerivAt (fun s : ℝ ↦ c₁ + s • θ) θ s := by
        simpa using ((hasDerivAt_id s).smul_const θ).const_add c₁
      have hcomp : HasDerivAt (fun s : ℝ ↦ (φ : E → ℝ) (c₁ + s • θ))
          (fderiv ℝ (φ : E → ℝ) (c₁ + s • θ) θ) s :=
        hdiff.hasFDerivAt.comp_hasDerivAt s hline
      have hgrad_eq : fderiv ℝ (φ : E → ℝ) (c₁ + s • θ) θ =
          ⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ := by
        rw [hdiff.hasGradientAt.hasFDerivAt.fderiv]
        exact InnerProductSpace.toDual_apply_apply
      rwa [hgrad_eq] at hcomp
    have hint_inner : IntervalIntegrable
        (fun s : ℝ ↦ ⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ) volume a b :=
      (hgrad_cont.inner continuous_const).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inner
    have hsub_eq : (φ : E → ℝ) (c₁ + a • θ) - (φ : E → ℝ) (c₁ + b • θ) =
        -(∫ s in a..b, ⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ) := by
      linarith
    have hcs : ∀ s ∈ Icc a b,
        |⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ| ≤
          ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ)‖ := fun s _ ↦ by
      simpa [hθ] using abs_real_inner_le_norm (_root_.gradient (φ : E → ℝ) (c₁ + s • θ)) θ
    calc (φ : E → ℝ) (c₁ + a • θ) - (φ : E → ℝ) (c₁ + b • θ)
        ≤ |∫ s in a..b, ⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ| := by
            rw [hsub_eq]; exact neg_le_abs _
      _ ≤ ∫ s in a..b, |⟪_root_.gradient (φ : E → ℝ) (c₁ + s • θ), θ⟫_ℝ| :=
            intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ s in a..b, ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ)‖ :=
            intervalIntegral.integral_mono_on hab
              ((hgrad_cont.inner continuous_const).abs.intervalIntegrable a b)
              (hgrad_cont.norm.intervalIntegrable a b) hcs
      _ = ∫ s in Ioo a b, ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ)‖ := by
            rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      _ ≤ M := by
            refine setIntegral_mono_set hnorm_int (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            exact Eventually.of_forall fun s hs ↦ ⟨by linarith [hs.1, ht.1], by linarith [hs.2,
              ht.2]⟩
  have hint1 : IntegrableOn (fun t : ℝ ↦ (φ : E → ℝ) (c₁ + (r₁ - δ + t) • θ)) (Ioo 0 δ) volume :=
    (hφ_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ (φ : E → ℝ) (c₁ + (R + t) • θ)) (Ioo 0 δ) volume :=
    (hφ_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hintM : IntegrableOn (fun _ : ℝ ↦ M) (Ioo 0 δ) volume :=
    integrableOn_const (by simp)
  have hint_le : ∫ t in Ioo 0 δ,
      ((φ : E → ℝ) (c₁ + (r₁ - δ + t) • θ) - (φ : E → ℝ) (c₁ + (R + t) • θ)) ≤
      ∫ _ in Ioo 0 δ, M :=
    setIntegral_mono_on (hint1.sub hint2) hintM measurableSet_Ioo hpt
  have hshift1 : ∫ t in Ioo 0 δ, (φ : E → ℝ) (c₁ + (r₁ - δ + t) • θ) =
      ∫ s in Ioo (r₁ - δ) r₁, (φ : E → ℝ) (c₁ + s • θ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      intervalIntegral.integral_comp_add_left (fun s ↦ (φ : E → ℝ) (c₁ + s • θ)) (r₁ - δ),
      add_zero, sub_add_cancel, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hshift2 : ∫ t in Ioo 0 δ, (φ : E → ℝ) (c₁ + (R + t) • θ) =
      ∫ s in Ioo R (R + δ), (φ : E → ℝ) (c₁ + s • θ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      intervalIntegral.integral_comp_add_left (fun s ↦ (φ : E → ℝ) (c₁ + s • θ)) R,
      add_zero, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hconstM : ∫ _ in Ioo 0 δ, M = δ * M := by
    simp [Real.volume_real_Ioo_of_le hδ.le]
  rw [integral_sub hint1 hint2, hshift1, hshift2, hconstM] at hint_le
  have hinv_le : δ⁻¹ * ((∫ s in Ioo (r₁ - δ) r₁, (φ : E → ℝ) (c₁ + s • θ)) -
      ∫ s in Ioo R (R + δ), (φ : E → ℝ) (c₁ + s • θ)) ≤ M := by
    calc δ⁻¹ * ((∫ s in Ioo (r₁ - δ) r₁, (φ : E → ℝ) (c₁ + s • θ)) -
            ∫ s in Ioo R (R + δ), (φ : E → ℝ) (c₁ + s • θ))
        ≤ δ⁻¹ * (δ * M) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ.le)
      _ = M := inv_mul_cancel_left₀ hδ.ne' M
  linarith

private lemma lintegral_rpow_ge_of_le_integral_Ioo {q a b A : ℝ}
    (hq : 1 < q) (hab : a < b) (hA : 0 ≤ A) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo a b) volume) (hg_nn : ∀ s, 0 ≤ g s)
    (hAle : A ≤ ∫ s in Ioo a b, g s) :
    (ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) * ENNReal.ofReal (A ^ q) ≤
      ∫⁻ s in Ioo a b, ENNReal.ofReal (g s ^ q) := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  let q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp [q']
    field_simp [hq_pos.ne', hq1_pos.ne']
    ring
  let μI := volume.restrict (Ioo a b)
  let F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (g s)
  have hF_meas : AEMeasurable F μI :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_int.aestronglyMeasurable.aemeasurable
  have hA_le_lint : ENNReal.ofReal A ≤ ∫⁻ s in Ioo a b, F s := by
    calc ENNReal.ofReal A
        ≤ ENNReal.ofReal (∫ s in Ioo a b, g s) := ENNReal.ofReal_le_ofReal hAle
      _ = ∫⁻ s in Ioo a b, F s :=
            ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)
  have hholder : ∫⁻ s in Ioo a b, F s ≤
      (∫⁻ s in Ioo a b, F s ^ q) ^ (1 / q) * (ENNReal.ofReal (b - a)) ^ (1 / q') := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μI hconj hF_meas
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simpa [μI, Pi.mul_apply, mul_one, Real.volume_Ioo] using h
  have hpow := ENNReal.rpow_le_rpow (hA_le_lint.trans hholder) hq_pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  have hexp1 : (1 / q) * q = 1 := by field_simp [hq_pos.ne']
  have hexp2 : (1 / q') * q = q - 1 := by
    dsimp [q']; field_simp [hq_pos.ne', hq1_pos.ne']
  rw [hexp1, hexp2, ENNReal.rpow_one] at hpow
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hba_pos).ne'
  have hba_netop : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel : (ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) * (ENNReal.ofReal (b - a)) ^ (q - 1) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq1_pos.le, ENNReal.inv_mul_cancel hba_ne0 hba_netop,
      ENNReal.one_rpow]
  have hpow' : (ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) * (ENNReal.ofReal A) ^ q ≤
      ∫⁻ s in Ioo a b, F s ^ q := by
    calc (ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) * (ENNReal.ofReal A) ^ q
        ≤ (ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) *
            ((∫⁻ s in Ioo a b, F s ^ q) * (ENNReal.ofReal (b - a)) ^ (q - 1)) :=
              mul_le_mul_right hpow _
      _ = (∫⁻ s in Ioo a b, F s ^ q) *
            ((ENNReal.ofReal (b - a))⁻¹ ^ (q - 1) * (ENNReal.ofReal (b - a)) ^ (q - 1)) := by
              ring
      _ = ∫⁻ s in Ioo a b, F s ^ q := by rw [hcancel, mul_one]
  rw [ENNReal.ofReal_rpow_of_nonneg hA hq_pos.le] at hpow'
  refine hpow'.trans_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  dsimp [F]
  rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hq_pos.le]

private lemma eccentric_shell_energy_testFunction {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : TestFunction Ω ℝ (⊤ : ℕ∞))
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁)
    (hδ : 0 < δ) (hδr : δ < r₁) :
    ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
        (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ))⁻¹ ^ (p.toReal - 1) *
        ENNReal.ofReal
          ((rayAvgDrop (φ : EuclideanSpace ℝ (Fin n) → ℝ) c₁ r₁
            (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1) ^ p.toReal)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball c₂ (r₂ + δ) \ Metric.ball c₁ (r₁ - δ)),
        ENNReal.ofReal (‖_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p.toReal) := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  let Sδ : Set E := (Ω : Set E) ∩ (Metric.ball c₂ (r₂ + δ) \ Metric.ball c₁ (r₁ - δ))
  have hSδ_meas : MeasurableSet Sδ :=
    Ω.isOpen.measurableSet.inter
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
  let G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖_root_.gradient (φ : E → ℝ) x‖ ^ q)
  have hG_meas : Measurable G :=
    (ENNReal.continuous_ofReal.comp
      ((TauCeti.continuous_gradient_testFunction φ).norm.rpow_const
        fun _ ↦ Or.inr hq_pos.le)).measurable
  have hstep : ∀ θ : Metric.sphere (0 : E) 1,
      ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
        (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ))⁻¹ ^ (q - 1) *
        ENNReal.ofReal
          ((rayAvgDrop (φ : E → ℝ) c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1) ^ q) ≤
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) * Sδ.indicator G (c₁ + s • θ.1) := by
    intro θ
    set R := rayExitRadius (c₂ - c₁) r₂ θ.1
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hrR : r₁ ≤ R := rayExitRadius_ge hr₁ hr₁₂ hsep hθ
    have hab : r₁ - δ < R + δ := by linarith
    have hgrad_cont : Continuous fun s : ℝ ↦ _root_.gradient (φ : E → ℝ) (c₁ + s • θ.1) :=
      (TauCeti.continuous_gradient_testFunction φ).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hnorm_int : IntegrableOn (fun s : ℝ ↦ ‖_root_.gradient (φ : E → ℝ) (c₁ + s • θ.1)‖)
        (Ioo (r₁ - δ) (R + δ)) volume :=
      hgrad_cont.norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hdrop := rayAvgDrop_testFunction_le φ (c₁ := c₁) hδ hrR hθ
    have hhold := lintegral_rpow_ge_of_le_integral_Ioo hq hab
      (rayAvgDrop_nonneg _ c₁ r₁ R δ θ.1) hnorm_int (fun _ ↦ norm_nonneg _) hdrop
    have hlen : (R + δ) - (r₁ - δ) = R - r₁ + 2 * δ := by ring
    rw [hlen] at hhold
    calc ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
            (ENNReal.ofReal (R - r₁ + 2 * δ))⁻¹ ^ (q - 1) *
            ENNReal.ofReal ((rayAvgDrop (φ : E → ℝ) c₁ r₁ R δ θ.1) ^ q)
        = ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
            ((ENNReal.ofReal (R - r₁ + 2 * δ))⁻¹ ^ (q - 1) *
            ENNReal.ofReal ((rayAvgDrop (φ : E → ℝ) c₁ r₁ R δ θ.1) ^ q)) := by ring
      _ ≤ ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
            ∫⁻ s in Ioo (r₁ - δ) (R + δ), G (c₁ + s • θ.1) :=
              mul_le_mul_right hhold _
      _ = ∫⁻ s in Ioo (r₁ - δ) (R + δ),
            ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * G (c₁ + s • θ.1) :=
              (lintegral_const_mul _ (hG_meas.comp (measurable_const.add
                (measurable_id.smul_const θ.1)))).symm
      _ ≤ ∫⁻ s in Ioo (r₁ - δ) (R + δ),
            ENNReal.ofReal (s ^ (n - 1)) * Sδ.indicator G (c₁ + s • θ.1) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
              have hs_pos : 0 < s := by linarith [hs.1]
              have hpow_le : ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) ≤ ENNReal.ofReal (s ^ (n - 1)) :=
                ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) hs.1.le _)
              have hG_le : G (c₁ + s • θ.1) ≤ Sδ.indicator G (c₁ + s • θ.1) := by
                by_cases hΩ : c₁ + s • θ.1 ∈ (Ω : Set E)
                · have hmem_ball2 : c₁ + s • θ.1 ∈ Metric.ball c₂ (r₂ + δ) :=
                    mem_ball_add_of_lt_rayExitRadius_add hr₁ hr₁₂ hsep hθ hs_pos hδ hs.2
                  have hnot_ball1 : c₁ + s • θ.1 ∉ Metric.ball c₁ (r₁ - δ) := by
                    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hθ,
                      mul_one, Real.norm_of_nonneg hs_pos.le, not_lt]
                    exact hs.1.le
                  have hxSδ : c₁ + s • θ.1 ∈ Sδ := ⟨hΩ, hmem_ball2, hnot_ball1⟩
                  rw [Set.indicator_of_mem hxSδ]
                · have hzero : _root_.gradient (φ : E → ℝ) (c₁ + s • θ.1) = 0 := by
                    by_contra hne
                    exact hΩ (TauCeti.support_gradient_testFunction_subset φ hne)
                  simp [G, hzero, Real.zero_rpow hq_pos.ne']
              exact mul_le_mul' hpow_le hG_le
      _ ≤ ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (n - 1)) * Sδ.indicator G (c₁ + s • θ.1) :=
              lintegral_mono_set fun s hs ↦ show (0 : ℝ) < s by linarith [hs.1, hδr]
  calc ∫⁻ θ : Metric.sphere (0 : E) 1,
          ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
            (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ))⁻¹ ^ (q - 1) *
            ENNReal.ofReal
              ((rayAvgDrop (φ : E → ℝ) c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1) ^ q)
          ∂(volume : Measure E).toSphere
      ≤ ∫⁻ θ : Metric.sphere (0 : E) 1,
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) * Sδ.indicator G (c₁ + s • θ.1))
          ∂(volume : Measure E).toSphere := lintegral_mono hstep
    _ = ∫⁻ y : E, Sδ.indicator G (c₁ + y) ∂volume := by
          have hfin : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
          have hmeas_shift : Measurable fun y : E ↦ Sδ.indicator G (c₁ + y) :=
            (hG_meas.indicator hSδ_meas).comp (measurable_const_add c₁)
          rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_shift, hfin]
    _ = ∫⁻ x : E, Sδ.indicator G x ∂volume :=
          MeasureTheory.lintegral_add_left_eq_self (Sδ.indicator G) c₁
    _ = ∫⁻ x in Sδ, G x ∂volume := MeasureTheory.lintegral_indicator hSδ_meas G

private lemma continuous_rayExitRadius_sphere {n : ℕ}
    (Δc : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      rayExitRadius Δc r₂ θ.1 := by
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ rayExitRadius Δc r₂ θ.1) =
      fun θ ↦ ⟪Δc, θ.1⟫_ℝ + Real.sqrt (r₂ ^ 2 - ‖Δc‖ ^ 2 + ⟪Δc, θ.1⟫_ℝ ^ 2) := by
    funext θ; exact rayExitRadius_def Δc r₂ θ.1
  rw [hfun]
  have hin : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪Δc, θ.1⟫_ℝ :=
    continuous_const.inner continuous_subtype_val
  exact hin.add (Real.continuous_sqrt.comp (continuous_const.add (hin.pow 2)))

private lemma measurable_rayAvgDrop_of_stronglyMeasurable {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : StronglyMeasurable g)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ δ : ℝ) :
    Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      rayAvgDrop g c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let R : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦ rayExitRadius (c₂ - c₁) r₂ θ.1
  have hR_cont : Continuous R := continuous_rayExitRadius_sphere (c₂ - c₁) r₂
  have h1_meas : Measurable fun θ : Metric.sphere (0 : E) 1 ↦
      ∫ s in Ioo (r₁ - δ) r₁, g (c₁ + s • θ.1) := by
    have hcomp : StronglyMeasurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
        g (c₁ + p.2 • p.1.1) :=
      hg.comp_measurable
        (measurable_const.add
          (measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)))
    exact hcomp.integral_prod_right'.measurable
  have h2_eq : (fun θ : Metric.sphere (0 : E) 1 ↦
      ∫ s in Ioo (R θ) (R θ + δ), g (c₁ + s • θ.1)) =
      fun θ : Metric.sphere (0 : E) 1 ↦
        ∫ t in Ioo 0 δ, g (c₁ + (R θ + t) • θ.1) := by
    funext θ
    by_cases hδ : 0 ≤ δ
    · symm
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ,
        intervalIntegral.integral_comp_add_left (fun s ↦ g (c₁ + s • θ.1)) (R θ),
        add_zero, intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    · push Not at hδ
      have h1 : Ioo (R θ) (R θ + δ) = ∅ := Set.Ioo_eq_empty (by linarith)
      have h2 : Ioo (0 : ℝ) δ = ∅ := Set.Ioo_eq_empty (by linarith)
      simp [h1, h2]
  have h2_meas : Measurable fun θ : Metric.sphere (0 : E) 1 ↦
      ∫ s in Ioo (R θ) (R θ + δ), g (c₁ + s • θ.1) := by
    rw [h2_eq]
    have hcomp : StronglyMeasurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
        g (c₁ + (R p.1 + p.2) • p.1.1) :=
      hg.comp_measurable
        (measurable_const.add
          (((hR_cont.measurable.comp measurable_fst).add measurable_snd).smul
            (continuous_subtype_val.measurable.comp measurable_fst)))
    exact hcomp.integral_prod_right'.measurable
  exact measurable_const.max
    ((measurable_const.mul h1_meas).sub (measurable_const.mul h2_meas))

private lemma ae_ray_integrable_and_drop_ge {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω p)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ v₁ v₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁)
    (hδ : 0 < δ) (hδr : δ < r₁)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀_sm : StronglyMeasurable f₀)
    (hf₀_ae : f₀ =ᵐ[volume] (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (W1p.value (u : W1p volume Ω p)))
    (hu₁ : {x : EuclideanSpace ℝ (Fin n) |
      v₁ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₁ r₁)
    (hu₂ : {x : EuclideanSpace ℝ (Fin n) |
      v₂ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₂ r₂) :
    ∀ᵐ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      IntegrableOn (fun s : ℝ ↦ f₀ (c₁ + s • θ.1)) (Ioo (r₁ - δ) r₁) volume ∧
      IntegrableOn (fun s : ℝ ↦ f₀ (c₁ + s • θ.1))
        (Ioo (rayExitRadius (c₂ - c₁) r₂ θ.1) (rayExitRadius (c₂ - c₁) r₂ θ.1 + δ)) volume ∧
      v₁ - v₂ ≤ rayAvgDrop f₀ c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1 := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let μS := μ.toSphere
  let f : E → ℝ := (Ω : Set E).indicator (W1p.value (u : W1p volume Ω p))
  let B : Set E := Metric.ball c₂ (r₂ + δ)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : μ B < ⊤ := MeasureTheory.measure_ball_lt_top
  have hf₀_lint_B_lt : ∫⁻ x in B, ENNReal.ofReal |f₀ x| ∂μ < ⊤ := by
    have h1 : MemLp (W1p.value (u : W1p volume Ω p)) p (μ.restrict ((Ω : Set E) ∩ B)) :=
      (Lp.memLp _).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hfin_ΩB : IsFiniteMeasure (μ.restrict ((Ω : Set E) ∩ B)) :=
      ⟨by simpa using (measure_mono Set.inter_subset_right).trans_lt hB_fin⟩
    have h2 : IntegrableOn (W1p.value (u : W1p volume Ω p)) ((Ω : Set E) ∩ B) μ :=
      (memLp_one_iff_integrable).mp (h1.mono_exponent (Fact.out : 1 ≤ p))
    have h3 : ∫⁻ x in B, ENNReal.ofReal |f x| ∂μ < ⊤ := by
      have heq : ∫⁻ x in B, ENNReal.ofReal |f x| ∂μ =
          ∫⁻ x in (Ω : Set E) ∩ B, ‖W1p.value (u : W1p volume Ω p) x‖ₑ ∂μ := by
        rw [← lintegral_indicator hB_meas,
          ← lintegral_indicator (Ω.isOpen.measurableSet.inter hB_meas)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxB : x ∈ B
        · by_cases hxΩ : x ∈ (Ω : Set E)
          · simp [f, Set.indicator_of_mem hxB, Set.indicator_of_mem hxΩ,
              Set.indicator_of_mem (Set.mem_inter hxΩ hxB), Real.eNorm_eq_ofReal_abs]
          · simp [f, hxB, hxΩ]
        · simp [hxB]
      rw [heq]
      exact h2.2
    have hcongr : ∫⁻ x in B, ENNReal.ofReal |f₀ x| ∂μ = ∫⁻ x in B, ENNReal.ofReal |f x| ∂μ := by
      refine setLIntegral_congr_fun_ae hB_meas ?_
      filter_upwards [hf₀_ae] with x hx _
      rw [hx]
    rw [hcongr]
    exact h3
  have hpol_f₀ : ∫⁻ θ : Metric.sphere (0 : E) 1,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
        ENNReal.ofReal |B.indicator f₀ (c₁ + s • θ.1)|) ∂μS < ⊤ := by
    have hmeas : Measurable fun y : E ↦ ENNReal.ofReal |B.indicator f₀ (c₁ + y)| :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        ((hf₀_sm.indicator hB_meas).measurable.comp (measurable_const_add c₁)))
    have hfin : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
    rw [← hfin, ← TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
    have hshift : ∫⁻ y : E, ENNReal.ofReal |B.indicator f₀ (c₁ + y)| ∂μ =
        ∫⁻ x : E, ENNReal.ofReal |B.indicator f₀ x| ∂μ :=
      MeasureTheory.lintegral_add_left_eq_self (fun x ↦ ENNReal.ofReal |B.indicator f₀ x|) c₁
    rw [hshift]
    have hind : (fun x : E ↦ ENNReal.ofReal |B.indicator f₀ x|) =
        B.indicator (fun x ↦ ENNReal.ofReal |f₀ x|) := by
      funext x
      by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
    rw [hind, lintegral_indicator hB_meas]
    exact hf₀_lint_B_lt
  have hlt := ae_lt_top' (by
    have hmeas : Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (n - 1)) * ENNReal.ofReal |B.indicator f₀ (c₁ + p.2 • p.1.1)| :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const (n - 1))).mul
        (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
          ((hf₀_sm.indicator hB_meas).measurable.comp
            (measurable_const.add
              (measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst))))))
    exact hmeas.lintegral_prod_right'.aemeasurable) hpol_f₀.ne
  -- Shift hu₁ and hu₂ to c₁ and slice along rays
  have hshift_ae : ∀ {P : E → Prop}, (∀ᵐ x ∂μ, P x) →
      ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μS, ∀ᵐ s : ℝ, 0 < s → P (c₁ + s • θ.1) := by
    intro P hP
    have hP_shift : ∀ᵐ y ∂μ, P (c₁ + y) :=
      (measurePreserving_add_left μ c₁).quasiMeasurePreserving.ae hP
    exact Measure.ae_toSphere_ae_Ioi_of_ae μ hP_shift
  have hae_u1 : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μS, ∀ᵐ s : ℝ, 0 < s →
      (v₁ < f₀ (c₁ + s • θ.1) ↔ c₁ + s • θ.1 ∈ Metric.ball c₁ r₁) := by
    refine hshift_ae (P := fun x ↦ v₁ < f₀ x ↔ x ∈ Metric.ball c₁ r₁) ?_
    filter_upwards [hf₀_ae, hu₁] with x hxf hxu
    have hx_iff : v₁ < f x ↔ x ∈ Metric.ball c₁ r₁ := hxu
    rw [hxf]
    exact hx_iff
  have hae_u2 : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μS, ∀ᵐ s : ℝ, 0 < s →
      (v₂ < f₀ (c₁ + s • θ.1) ↔ c₁ + s • θ.1 ∈ Metric.ball c₂ r₂) := by
    refine hshift_ae (P := fun x ↦ v₂ < f₀ x ↔ x ∈ Metric.ball c₂ r₂) ?_
    filter_upwards [hf₀_ae, hu₂] with x hxf hxu
    have hx_iff : v₂ < f x ↔ x ∈ Metric.ball c₂ r₂ := hxu
    rw [hxf]
    exact hx_iff
  filter_upwards [hlt, hae_u1, hae_u2] with θ hθ_lt hθ_u1 hθ_u2
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hrR : r₁ ≤ rayExitRadius (c₂ - c₁) r₂ θ.1 := rayExitRadius_ge hr₁ hr₁₂ hsep hθ
  have hsub_int : ∀ {a b : ℝ}, r₁ - δ ≤ a → b ≤ rayExitRadius (c₂ - c₁) r₂ θ.1 + δ →
      IntegrableOn (fun s : ℝ ↦ f₀ (c₁ + s • θ.1)) (Ioo a b) volume := by
    intro a b ha hb
    refine ⟨(hf₀_sm.comp_measurable
      (measurable_const.add (measurable_id.smul_const θ.1))).aestronglyMeasurable, ?_⟩
    have hpos : 0 < (r₁ - δ) ^ (n - 1) := pow_pos (by linarith) _
    have hc_ne0 : ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hle : ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
        ∫⁻ s in Ioo a b, ‖f₀ (c₁ + s • θ.1)‖ₑ ≤
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
          ENNReal.ofReal |B.indicator f₀ (c₁ + s • θ.1)| := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ s in Ioo a b, ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * ‖f₀ (c₁ + s • θ.1)‖ₑ
          ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal (s ^ (n - 1)) *
              ENNReal.ofReal |B.indicator f₀ (c₁ + s • θ.1)| := by
                refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
                have hs_pos : 0 < s := by linarith [hs.1]
                have hmemB : c₁ + s • θ.1 ∈ B :=
                  mem_ball_add_of_lt_rayExitRadius_add hr₁ hr₁₂ hsep hθ hs_pos hδ
                    (lt_of_lt_of_le hs.2 hb)
                rw [Set.indicator_of_mem hmemB, Real.eNorm_eq_ofReal_abs]
                exact mul_le_mul_left
                  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (ha.trans hs.1.le) _)) _
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
              ENNReal.ofReal |B.indicator f₀ (c₁ + s • θ.1)| :=
                lintegral_mono_set fun s hs ↦ show (0 : ℝ) < s by linarith [hs.1, ha, hδr]
    have hmul_lt : ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) *
        ∫⁻ s in Ioo a b, ‖f₀ (c₁ + s • θ.1)‖ₑ < ⊤ := hle.trans_lt hθ_lt
    change ∫⁻ s in Ioo a b, ‖f₀ (c₁ + s • θ.1)‖ₑ < ⊤
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_ne0] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hint1 := hsub_int (a := r₁ - δ) (b := r₁) le_rfl (by linarith)
  have hint2 := hsub_int (a := rayExitRadius (c₂ - c₁) r₂ θ.1)
    (b := rayExitRadius (c₂ - c₁) r₂ θ.1 + δ) (by linarith) le_rfl
  refine ⟨hint1, hint2, ?_⟩
  set R := rayExitRadius (c₂ - c₁) r₂ θ.1
  have hlow1 : δ * v₁ ≤ ∫ s in Ioo (r₁ - δ) r₁, f₀ (c₁ + s • θ.1) := by
    have hconst : ∫ _ in Ioo (r₁ - δ) r₁, v₁ = δ * v₁ := by
      simp [Real.volume_real_Ioo_of_le (show r₁ - δ ≤ r₁ by linarith)]
    rw [← hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint1 ?_
    filter_upwards [ae_restrict_of_ae hθ_u1, ae_restrict_mem measurableSet_Ioo] with s hs_iff hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hmem : c₁ + s • θ.1 ∈ Metric.ball c₁ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hθ, mul_one,
        Real.norm_of_nonneg hs_pos.le]
      exact hs.2
    exact ((hs_iff hs_pos).mpr hmem).le
  have hhi2 : ∫ s in Ioo R (R + δ), f₀ (c₁ + s • θ.1) ≤ δ * v₂ := by
    have hconst : ∫ _ in Ioo R (R + δ), v₂ = δ * v₂ := by
      simp [Real.volume_real_Ioo_of_le (show R ≤ R + δ by linarith)]
    rw [← hconst]
    refine setIntegral_mono_ae_restrict hint2 (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_of_ae hθ_u2, ae_restrict_mem measurableSet_Ioo] with s hs_iff hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hnot : c₁ + s • θ.1 ∉ Metric.ball c₂ r₂ := by
      intro hmem
      exact notMem_closedBall_of_rayExitRadius_lt hr₁ hr₁₂ hsep hθ hs.1
        (Metric.ball_subset_closedBall hmem)
    exact le_of_not_gt fun hgt ↦ hnot ((hs_iff hs_pos).mp hgt)
  rw [rayAvgDrop]
  refine le_max_of_le_right ?_
  have h1 : v₁ ≤ δ⁻¹ * ∫ s in Ioo (r₁ - δ) r₁, f₀ (c₁ + s • θ.1) := by
    calc v₁ = δ⁻¹ * (δ * v₁) := (inv_mul_cancel_left₀ hδ.ne' v₁).symm
      _ ≤ δ⁻¹ * ∫ s in Ioo (r₁ - δ) r₁, f₀ (c₁ + s • θ.1) :=
            mul_le_mul_of_nonneg_left hlow1 (inv_nonneg.mpr hδ.le)
  have h2 : δ⁻¹ * ∫ s in Ioo R (R + δ), f₀ (c₁ + s • θ.1) ≤ v₂ := by
    calc δ⁻¹ * ∫ s in Ioo R (R + δ), f₀ (c₁ + s • θ.1)
        ≤ δ⁻¹ * (δ * v₂) := mul_le_mul_of_nonneg_left hhi2 (inv_nonneg.mpr hδ.le)
      _ = v₂ := inv_mul_cancel_left₀ hδ.ne' v₂
  linarith

private lemma tendsto_lintegral_gradient_testFunction {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω p)
    {Sδ : Set (EuclideanSpace ℝ (Fin n))} (hSδ_meas : MeasurableSet Sδ)
    (hSδ_sub : Sδ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {φ : ℕ → TestFunction Ω ℝ (⊤ : ℕ∞)}
    (hgrad_lim : Tendsto (fun k ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω p (φ k)))
      atTop (𝓝 (W1p.gradient (u : W1p volume Ω p))))
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns) :
    Tendsto (fun m ↦
        ∫⁻ x in Sδ, ENNReal.ofReal (‖_root_.gradient (φ (ns m) :
          EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p.toReal)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in Sδ, ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let gφ : ℕ → Lp E p (μ.restrict (Ω : Set E)) :=
    fun k ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω p (φ k))
  let gu : Lp E p (μ.restrict (Ω : Set E)) := W1p.gradient (u : W1p volume Ω p)
  have hgrad_int_Ω : IntegrableOn (fun x ↦ ‖gu x‖ ^ q) (Ω : Set E) μ :=
    (Lp.memLp gu).integrable_norm_rpow hp0 hp_top
  have hgrad_int_Sδ : IntegrableOn (fun x ↦ ‖gu x‖ ^ q) Sδ μ :=
    hgrad_int_Ω.mono_set hSδ_sub
  have hle_meas : μ.restrict Sδ ≤ μ.restrict (Ω : Set E) :=
    Measure.restrict_mono hSδ_sub le_rfl
  have htarget : ENNReal.ofReal (∫ x in Sδ, ‖gu x‖ ^ q) =
      (eLpNorm (gu : E → E) p (μ.restrict Sδ)) ^ q := by
    rw [ofReal_integral_eq_lintegral_ofReal hgrad_int_Sδ
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        ((Lp.aestronglyMeasurable gu).mono_measure hle_meas),
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    refine setLIntegral_congr_fun hSδ_meas fun x _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have hseq_eq : ∀ k, ∫⁻ x in Sδ, ENNReal.ofReal (‖_root_.gradient (φ k : E → ℝ) x‖ ^ q) =
      (eLpNorm (gφ k : E → E) p (μ.restrict Sδ)) ^ q := by
    intro k
    have hga : ∀ᵐ x ∂μ.restrict Sδ, gφ k x = _root_.gradient (φ k : E → ℝ) x := by
      have h := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) p (φ k)
      rw [← TauCeti.W1p.gradient_ofTestFunctionₗ] at h
      exact ae_mono hle_meas h
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        ((Lp.aestronglyMeasurable (gφ k)).mono_measure hle_meas),
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [hga] with x hx
    rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have hnorm_lim : Tendsto (fun k ↦ eLpNorm (gφ k : E → E) p (μ.restrict Sδ)) atTop
      (𝓝 (eLpNorm (gu : E → E) p (μ.restrict Sδ))) := by
    have hdiff : Tendsto (fun k ↦ ‖gφ k - gu‖ₑ) atTop (𝓝 0) := by
      have hnrm : Tendsto (fun k ↦ ‖gφ k - gu‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hgrad_lim
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hnrm
      simpa [Function.comp_def, ENNReal.ofReal_zero, ofReal_norm] using hcomp
    have htri1 : ∀ k, eLpNorm (gφ k : E → E) p (μ.restrict Sδ) ≤
        eLpNorm (gu : E → E) p (μ.restrict Sδ) + ‖gφ k - gu‖ₑ := by
      intro k
      have hae : (gφ k : E → E) =ᵐ[μ.restrict Sδ]
          (gu : E → E) + ((gφ k - gu : Lp E p (μ.restrict (Ω : Set E))) : E → E) := by
        filter_upwards [ae_mono hle_meas (Lp.coeFn_sub (gφ k) gu)] with x hx
        change (gφ k : E → E) x = (gu : E → E) x +
          ((gφ k - gu : Lp E p (μ.restrict (Ω : Set E))) : E → E) x
        rw [hx, Pi.sub_apply]
        abel
      calc eLpNorm (gφ k : E → E) p (μ.restrict Sδ)
          = eLpNorm ((gu : E → E) +
              ((gφ k - gu : Lp E p (μ.restrict (Ω : Set E))) : E → E)) p (μ.restrict Sδ) :=
              eLpNorm_congr_ae hae
        _ ≤ eLpNorm (gu : E → E) p (μ.restrict Sδ) +
              eLpNorm ((gφ k - gu : Lp E p (μ.restrict (Ω : Set E))) : E → E) p
                (μ.restrict Sδ) :=
              eLpNorm_add_le (Fact.out : 1 ≤ p)
        _ ≤ eLpNorm (gu : E → E) p (μ.restrict Sδ) +
              eLpNorm ((gφ k - gu : Lp E p (μ.restrict (Ω : Set E))) : E → E) p
                (μ.restrict (Ω : Set E)) :=
              add_le_add_right (eLpNorm_mono_measure _ hle_meas) _
        _ = eLpNorm (gu : E → E) p (μ.restrict Sδ) + ‖gφ k - gu‖ₑ := by rw [Lp.eNorm_def]
    have htri2 : ∀ k, eLpNorm (gu : E → E) p (μ.restrict Sδ) ≤
        eLpNorm (gφ k : E → E) p (μ.restrict Sδ) + ‖gφ k - gu‖ₑ := by
      intro k
      have hae : (gu : E → E) =ᵐ[μ.restrict Sδ]
          (gφ k : E → E) + ((gu - gφ k : Lp E p (μ.restrict (Ω : Set E))) : E → E) := by
        filter_upwards [ae_mono hle_meas (Lp.coeFn_sub gu (gφ k))] with x hx
        change (gu : E → E) x = (gφ k : E → E) x +
          ((gu - gφ k : Lp E p (μ.restrict (Ω : Set E))) : E → E) x
        rw [hx, Pi.sub_apply]
        abel
      calc eLpNorm (gu : E → E) p (μ.restrict Sδ)
          = eLpNorm ((gφ k : E → E) +
              ((gu - gφ k : Lp E p (μ.restrict (Ω : Set E))) : E → E)) p (μ.restrict Sδ) :=
              eLpNorm_congr_ae hae
        _ ≤ eLpNorm (gφ k : E → E) p (μ.restrict Sδ) +
              eLpNorm ((gu - gφ k : Lp E p (μ.restrict (Ω : Set E))) : E → E) p
                (μ.restrict Sδ) :=
              eLpNorm_add_le (Fact.out : 1 ≤ p)
        _ ≤ eLpNorm (gφ k : E → E) p (μ.restrict Sδ) + ‖gu - gφ k‖ₑ := by
              rw [Lp.eNorm_def]
              exact add_le_add_right (eLpNorm_mono_measure _ hle_meas) _
        _ = eLpNorm (gφ k : E → E) p (μ.restrict Sδ) + ‖gφ k - gu‖ₑ := by rw [eNorm_sub_rev]
    have hupper : Tendsto (fun k ↦ eLpNorm (gu : E → E) p (μ.restrict Sδ) + ‖gφ k - gu‖ₑ) atTop
        (𝓝 (eLpNorm (gu : E → E) p (μ.restrict Sδ))) := by
      simpa using tendsto_const_nhds.add hdiff
    have hlower : Tendsto (fun k ↦ eLpNorm (gu : E → E) p (μ.restrict Sδ) - ‖gφ k - gu‖ₑ) atTop
        (𝓝 (eLpNorm (gu : E → E) p (μ.restrict Sδ))) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds hdiff (Or.inr ENNReal.zero_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun k ↦ tsub_le_iff_right.mpr (htri2 k)) htri1
  change Tendsto (fun m ↦
    ∫⁻ x in Sδ, ENNReal.ofReal (‖_root_.gradient (φ (ns m) : E → ℝ) x‖ ^ q)) atTop
    (𝓝 (ENNReal.ofReal (∫ x in Sδ, ‖gu x‖ ^ q)))
  rw [htarget]
  simp_rw [hseq_eq]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp (hnorm_lim.comp hns_mono.tendsto_atTop)

private lemma eccentric_shell_energy_delta {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω p)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ v₁ v₂ δ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁) (hv : v₂ ≤ v₁)
    (hδ : 0 < δ) (hδr : δ < r₁)
    (hu₁ : {x : EuclideanSpace ℝ (Fin n) |
      v₁ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₁ r₁)
    (hu₂ : {x : EuclideanSpace ℝ (Fin n) |
      v₂ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₂ r₂) :
    ENNReal.ofReal ((r₁ - δ) ^ (n - 1) * (v₁ - v₂) ^ p.toReal) *
        ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ))⁻¹ ^ (p.toReal - 1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ENNReal.ofReal (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball c₂ (r₂ + δ) \ Metric.ball c₁ (r₁ - δ)),
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let μS := μ.toSphere
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let f : E → ℝ := (Ω : Set E).indicator (W1p.value (u : W1p volume Ω p))
  let B : Set E := Metric.ball c₂ (r₂ + δ)
  let Sδ : Set E := (Ω : Set E) ∩ (Metric.ball c₂ (r₂ + δ) \ Metric.ball c₁ (r₁ - δ))
  have hSδ_meas : MeasurableSet Sδ :=
    Ω.isOpen.measurableSet.inter
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : μ B < ⊤ := MeasureTheory.measure_ball_lt_top
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω p))
  let f₀ : E → ℝ := (Ω : Set E).indicator g₀
  have hf₀_sm : StronglyMeasurable f₀ := hg₀_sm.indicator Ω.isOpen.measurableSet
  have hf₀_ae : f₀ =ᵐ[μ] f := by
    have h := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hg₀_ae
    filter_upwards [h] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp [f₀, f, Set.indicator_of_mem hxΩ, hx hxΩ]
    · simp [f₀, f, Set.indicator_of_notMem hxΩ]
  have hae_f₀ := ae_ray_integrable_and_drop_ge hn u hr₁ hr₁₂ hsep hδ hδr
    hf₀_sm hf₀_ae hu₁ hu₂
  -- Approximating sequence of test functions
  have hu_mem : (u : W1p volume Ω p) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω p)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  obtain ⟨vseq, hvseq_mem, hvseq_lim⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ_eq using hvseq_mem
  have hval_lim : Tendsto (fun k ↦ W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)))
      atTop (𝓝 (W1p.value (u : W1p volume Ω p))) := by
    have h := (TauCeti.W1p.tendsto_iff_value_gradient.mp hvseq_lim).1
    simpa [hφ_eq] using h
  have hgrad_lim : Tendsto (fun k ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Ω p (φ k)))
      atTop (𝓝 (W1p.gradient (u : W1p volume Ω p))) := by
    have h := (TauCeti.W1p.tendsto_iff_value_gradient.mp hvseq_lim).2
    simpa [hφ_eq] using h
  -- L^1 convergence of φ k to f₀ on B
  have hL1_B : Tendsto (fun k ↦ ∫⁻ x in B, ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x| ∂μ)
      atTop (𝓝 0) := by
    have hq_conj : q.HolderConjugate (q / (q - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq, ?_⟩
      field_simp [hq_pos.ne', hq1_pos.ne']
      ring
    have hbound : ∀ k, ∫⁻ x in B, ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x| ∂μ ≤
        ‖W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
          W1p.value (u : W1p volume Ω p)‖ₑ * (μ B) ^ (1 / (q / (q - 1))) := by
      intro k
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hq_conj
        (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
          ((φ k).contDiff.continuous.measurable.sub hf₀_sm.measurable))).aemeasurable
        (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ] at hhold
      refine hhold.trans (mul_le_mul_left ?_ _)
      have hLp_eq : ∫⁻ x : E, (ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x|) ^ q ∂μ =
          ∫⁻ x in (Ω : Set E), ‖(W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
            W1p.value (u : W1p volume Ω p)) x‖ₑ ^ q ∂μ := by
        rw [← lintegral_indicator Ω.isOpen.measurableSet]
        refine lintegral_congr_ae ?_
        have hφ_ae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
          (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := p) (φ k))
        have hsub_ae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
          (Lp.coeFn_sub (W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)))
            (W1p.value (u : W1p volume Ω p)))
        filter_upwards [hf₀_ae, hφ_ae, hsub_ae] with x hxf hxφ hxsub
        by_cases hxΩ : x ∈ (Ω : Set E)
        · rw [Set.indicator_of_mem hxΩ, hxsub hxΩ, Pi.sub_apply, hxφ hxΩ]
          have hfx : f₀ x = W1p.value (u : W1p volume Ω p) x := by
            rw [hxf]; exact Set.indicator_of_mem hxΩ _
          rw [hfx, Real.eNorm_eq_ofReal_abs]
        · have hφ0 : (φ k : E → ℝ) x = 0 := by
            by_contra hne
            exact hxΩ ((φ k).tsupport_subset (subset_tsupport _ hne))
          have hf0 : f₀ x = 0 := by
            rw [hxf]; exact Set.indicator_of_notMem hxΩ _
          simp [hxΩ, hφ0, hf0, ENNReal.zero_rpow_of_pos hq_pos]
      calc (∫⁻ x in B, (ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x|) ^ q ∂μ) ^ (1 / q)
          ≤ (∫⁻ x : E, (ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x|) ^ q ∂μ) ^ (1 / q) :=
              ENNReal.rpow_le_rpow (setLIntegral_le_lintegral B _)
                (by positivity)
        _ = (∫⁻ x in (Ω : Set E), ‖(W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
              W1p.value (u : W1p volume Ω p)) x‖ₑ ^ q ∂μ) ^ (1 / q) := by rw [hLp_eq]
        _ = eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
              W1p.value (u : W1p volume Ω p)) p (μ.restrict (Ω : Set E)) :=
              (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _)).symm
        _ = ‖W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
              W1p.value (u : W1p volume Ω p)‖ₑ := (Lp.eNorm_def _).symm
    have hen_lim : Tendsto (fun k ↦ ‖W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
        W1p.value (u : W1p volume Ω p)‖ₑ) atTop (𝓝 0) := by
      have hnrm : Tendsto (fun k ↦ ‖W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
          W1p.value (u : W1p volume Ω p)‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hval_lim
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hnrm
      simpa [Function.comp_def, ENNReal.ofReal_zero, ofReal_norm] using this
    have hmul_lim : Tendsto (fun k ↦ ‖W1p.value (W1p.ofTestFunctionₗ volume Ω p (φ k)) -
        W1p.value (u : W1p volume Ω p)‖ₑ * (μ B) ^ (1 / (q / (q - 1)))) atTop (𝓝 0) := by
      have hfin : (μ B) ^ (1 / (q / (q - 1))) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hB_fin.ne
      simpa using ENNReal.Tendsto.mul_const hen_lim (Or.inr hfin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ zero_le) hbound
  -- L^1 convergence of rayAvgDrop (φ k) to rayAvgDrop f₀ on sphere
  let Aφ : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun k θ ↦
    rayAvgDrop (φ k : E → ℝ) c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1
  let Af : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦
    rayAvgDrop f₀ c₁ r₁ (rayExitRadius (c₂ - c₁) r₂ θ.1) δ θ.1
  have hAφ_meas : ∀ k, Measurable (Aφ k) := fun k ↦
    measurable_rayAvgDrop_of_stronglyMeasurable (φ k).contDiff.continuous.stronglyMeasurable
      c₁ c₂ r₁ r₂ δ
  have hAf_meas : Measurable Af :=
    measurable_rayAvgDrop_of_stronglyMeasurable hf₀_sm c₁ c₂ r₁ r₂ δ
  have hA_L1 : Tendsto (fun k ↦ eLpNorm (Aφ k - Af) 1 μS) atTop (𝓝 0) := by
    let C : ℝ≥0∞ := ENNReal.ofReal (δ⁻¹ * ((r₁ - δ) ^ (n - 1))⁻¹)
    have hC_fin : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : ∀ k, eLpNorm (Aφ k - Af) 1 μS ≤
        C * ∫⁻ x in B, ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x| ∂μ := by
      intro k
      rw [eLpNorm_one_eq_lintegral_eNorm ((hAφ_meas k).sub hAf_meas).aestronglyMeasurable]
      have hpt_ae : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μS,
          ‖(Aφ k - Af) θ‖ₑ ≤ C * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
            ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E → ℝ) x - f₀ x) (c₁ + s • θ.1)| := by
        filter_upwards [hae_f₀] with θ ⟨hint1, hint2, _⟩
        set R := rayExitRadius (c₂ - c₁) r₂ θ.1
        have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        have hrR : r₁ ≤ R := rayExitRadius_ge hr₁ hr₁₂ hsep hθ
        have hφ_int1 : IntegrableOn (fun s ↦ (φ k : E →
          ℝ) (c₁ + s • θ.1)) (Ioo (r₁ - δ) r₁) volume :=
          ((φ k).contDiff.continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))
              |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hφ_int2 : IntegrableOn (fun s ↦ (φ k : E → ℝ) (c₁ + s • θ.1)) (Ioo R (R + δ)) volume :=
          ((φ k).contDiff.continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))
              |>.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have habs_le : |Aφ k θ - Af θ| ≤
            δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|) +
            δ⁻¹ * (∫ s in Ioo R (R + δ), |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|) := by
          have h1 : |Aφ k θ - Af θ| ≤
              |(δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, (φ k : E → ℝ) (c₁ + s • θ.1)) -
                δ⁻¹ * (∫ s in Ioo R (R + δ), (φ k : E → ℝ) (c₁ + s • θ.1))) -
               (δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, f₀ (c₁ + s • θ.1)) -
                δ⁻¹ * (∫ s in Ioo R (R + δ), f₀ (c₁ + s • θ.1)))| := by
            dsimp only [Aφ, Af, rayAvgDrop]
            rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
            exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
          have h2 : (δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, (φ k : E → ℝ) (c₁ + s • θ.1)) -
                δ⁻¹ * (∫ s in Ioo R (R + δ), (φ k : E → ℝ) (c₁ + s • θ.1))) -
               (δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, f₀ (c₁ + s • θ.1)) -
                δ⁻¹ * (∫ s in Ioo R (R + δ), f₀ (c₁ + s • θ.1))) =
              δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, ((φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1))) -
              δ⁻¹ * (∫ s in Ioo R (R + δ), ((φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1))) := by
            rw [integral_sub hφ_int1 hint1, integral_sub hφ_int2 hint2]
            ring
          rw [h2] at h1
          have htri : |δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, ((φ k : E →
            ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1))) -
              δ⁻¹ * (∫ s in Ioo R (R + δ), ((φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)))| ≤
              |δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, ((φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)))| +
              |δ⁻¹ * (∫ s in Ioo R (R + δ), ((φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)))| :=
            abs_sub _ _
          have hb1 : |δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁, ((φ k : E →
            ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)))| ≤
              δ⁻¹ * ∫ s in Ioo (r₁ - δ) r₁, |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
            exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hδ.le)
          have hb2 : |δ⁻¹ * (∫ s in Ioo R (R + δ), ((φ k : E →
            ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)))| ≤
              δ⁻¹ * ∫ s in Ioo R (R + δ), |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
            exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hδ.le)
          linarith
        have hdiff_int1 : IntegrableOn (fun s ↦ |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)
            (Ioo (r₁ - δ) r₁) volume := (hφ_int1.sub hint1).abs
        have hdiff_int2 : IntegrableOn (fun s ↦ |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)
            (Ioo R (R + δ)) volume := (hφ_int2.sub hint2).abs
        have hdisj : Disjoint (Ioo (r₁ - δ) r₁) (Ioo R (R + δ)) := by
          rw [Set.disjoint_left]
          intro s hs1 hs2
          linarith [hs1.2, hs2.1]
        have hlint_le : ENNReal.ofReal |Aφ k θ - Af θ| ≤
            ENNReal.ofReal δ⁻¹ *
              ∫⁻ s in Ioo (r₁ - δ) r₁ ∪ Ioo R (R + δ),
                ENNReal.ofReal |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| := by
          calc ENNReal.ofReal |Aφ k θ - Af θ|
              ≤ ENNReal.ofReal (δ⁻¹ * (∫ s in Ioo (r₁ - δ) r₁,
                  |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|) +
                  δ⁻¹ * (∫ s in Ioo R (R + δ),
                  |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)) :=
                    ENNReal.ofReal_le_ofReal habs_le
            _ = ENNReal.ofReal δ⁻¹ *
                  (ENNReal.ofReal (∫ s in Ioo (r₁ - δ) r₁,
                    |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|) +
                   ENNReal.ofReal (∫ s in Ioo R (R + δ),
                    |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)) := by
                  have hnn1 : 0 ≤ δ⁻¹ * ∫ s in Ioo (r₁ - δ) r₁,
                      |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| :=
                    mul_nonneg (inv_nonneg.mpr hδ.le) (integral_nonneg fun _ ↦ abs_nonneg _)
                  have hnn2 : 0 ≤ δ⁻¹ * ∫ s in Ioo R (R + δ),
                      |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| :=
                    mul_nonneg (inv_nonneg.mpr hδ.le) (integral_nonneg fun _ ↦ abs_nonneg _)
                  rw [ENNReal.ofReal_add hnn1 hnn2,
                    ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
                    ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), ← mul_add]
            _ = ENNReal.ofReal δ⁻¹ *
                  ((∫⁻ s in Ioo (r₁ - δ) r₁, ENNReal.ofReal |(φ k : E →
                    ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|) +
                   (∫⁻ s in Ioo R (R + δ), ENNReal.ofReal |(φ k : E →
                     ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)) := by
                  have h1 := ofReal_integral_eq_lintegral_ofReal hdiff_int1
                    (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  have h2 := ofReal_integral_eq_lintegral_ofReal hdiff_int2
                    (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  rw [h1, h2]
            _ = ENNReal.ofReal δ⁻¹ *
                  ∫⁻ s in Ioo (r₁ - δ) r₁ ∪ Ioo R (R + δ),
                    ENNReal.ofReal |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| := by
                  rw [lintegral_union measurableSet_Ioo hdisj]
        have hsub_union : Ioo (r₁ - δ) r₁ ∪ Ioo R (R + δ) ⊆ Ioo (r₁ - δ) (R + δ) := by
          intro s hs
          rcases hs with hs | hs
          · exact ⟨hs.1, by linarith [hs.2]⟩
          · exact ⟨by linarith [hs.1], hs.2⟩
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
        refine hlint_le.trans ?_
        have hpos_pow : 0 < (r₁ - δ) ^ (n - 1) := pow_pos (by linarith) _
        have hind_meas : Measurable (B.indicator fun x ↦ (φ k : E → ℝ) x - f₀ x) :=
          ((φ k).contDiff.continuous.measurable.sub hf₀_sm.measurable).indicator hB_meas
        calc ENNReal.ofReal δ⁻¹ *
                ∫⁻ s in Ioo (r₁ - δ) r₁ ∪ Ioo R (R + δ),
                  ENNReal.ofReal |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|
            ≤ ENNReal.ofReal δ⁻¹ *
                ∫⁻ s in Ioo (r₁ - δ) (R + δ),
                  ENNReal.ofReal |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)| :=
                mul_le_mul_right (lintegral_mono_set hsub_union) _
          _ ≤ ENNReal.ofReal δ⁻¹ *
                (ENNReal.ofReal ((r₁ - δ) ^ (n - 1))⁻¹ *
                  ∫⁻ s in Ioo (r₁ - δ) (R + δ),
                    ENNReal.ofReal (s ^ (n - 1)) *
                      ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E →
                        ℝ) x - f₀ x) (c₁ + s • θ.1)|) := by
                refine mul_le_mul_right ?_ _
                rw [← lintegral_const_mul _ (by
                  exact (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (n -
                    1))).mul
                    (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
                      (hind_meas.comp
                        (measurable_const.add (measurable_id.smul_const θ.1))))))]
                refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
                have hs_pos : 0 < s := by linarith [hs.1]
                have hmemB : c₁ + s • θ.1 ∈ B :=
                  mem_ball_add_of_lt_rayExitRadius_add hr₁ hr₁₂ hsep hθ hs_pos hδ hs.2
                rw [Set.indicator_of_mem hmemB, ← mul_assoc,
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_pow.le)]
                have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((r₁ - δ) ^ (n - 1))⁻¹ * s ^ (n - 1)) := by
                  rw [← ENNReal.ofReal_one]
                  apply ENNReal.ofReal_le_ofReal
                  have hpow_le : (r₁ - δ) ^ (n - 1) ≤ s ^ (n - 1) :=
                    pow_le_pow_left₀ (by linarith) hs.1.le _
                  calc (1 : ℝ) = ((r₁ - δ) ^ (n - 1))⁻¹ * (r₁ - δ) ^ (n - 1) :=
                        (inv_mul_cancel₀ hpos_pow.ne').symm
                    _ ≤ ((r₁ - δ) ^ (n - 1))⁻¹ * s ^ (n - 1) :=
                        mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hpos_pow.le)
                simpa using mul_le_mul_left hone
                  (ENNReal.ofReal |(φ k : E → ℝ) (c₁ + s • θ.1) - f₀ (c₁ + s • θ.1)|)
          _ ≤ C * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
                ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E → ℝ) x - f₀ x) (c₁ + s • θ.1)| := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
                exact mul_le_mul_right
                  (lintegral_mono_set fun s hs ↦ show (0 : ℝ) < s by linarith [hs.1, hδr]) _
      have hind_meas : Measurable (B.indicator fun x ↦ (φ k : E → ℝ) x - f₀ x) :=
        ((φ k).contDiff.continuous.measurable.sub hf₀_sm.measurable).indicator hB_meas
      calc ∫⁻ θ, ‖(Aφ k - Af) θ‖ₑ ∂μS
          ≤ ∫⁻ θ, C * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
              ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E → ℝ) x - f₀ x) (c₁ + s • θ.1)|) ∂μS :=
              lintegral_mono_ae hpt_ae
        _ = C * ∫⁻ θ, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
              ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E →
                ℝ) x - f₀ x) (c₁ + s • θ.1)|) ∂μS := by
              refine lintegral_const_mul _ ?_
              have hmeas : Measurable fun p : Metric.sphere (0 : E) 1 × ℝ ↦
                  ENNReal.ofReal (p.2 ^ (n - 1)) *
                    ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E →
                      ℝ) x - f₀ x) (c₁ + p.2 • p.1.1)| :=
                (ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const (n - 1))).mul
                  (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
                    (hind_meas.comp
                      (measurable_const.add
                        (measurable_snd.smul
                          (continuous_subtype_val.measurable.comp measurable_fst))))))
              exact hmeas.lintegral_prod_right'
        _ = C * ∫⁻ x in B, ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x| ∂μ := by
              congr 1
              have hmeas : Measurable fun y : E ↦
                  ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E → ℝ) x - f₀ x) (c₁ + y)| :=
                ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
                  (hind_meas.comp (measurable_const_add c₁)))
              have hfin : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
              rw [← hfin, ← TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
              rw [MeasureTheory.lintegral_add_left_eq_self
                (fun x ↦ ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E → ℝ) x - f₀ x) x|) c₁]
              have hind : (fun x : E ↦ ENNReal.ofReal |B.indicator (fun x ↦ (φ k : E →
                ℝ) x - f₀ x) x|) =
                  B.indicator (fun x ↦ ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x|) := by
                funext x
                by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
              rw [hind, lintegral_indicator hB_meas]
    have hmul_lim : Tendsto (fun k ↦ C * ∫⁻ x in B, ENNReal.ofReal |(φ k : E → ℝ) x - f₀ x| ∂μ)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hL1_B (Or.inr hC_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ zero_le) hle
  -- Extract a.e. convergent subsequence along μS
  have hmeas_lim : TendstoInMeasure μS Aφ atTop Af :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hA_L1
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  -- Apply Fatou on LHS and upper bound RHS using L^p convergence of gradients
  let w : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun θ ↦
    (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ))⁻¹ ^ (q - 1)
  have hw_meas : Measurable w :=
    ((ENNReal.continuous_rpow_const.comp continuous_inv).comp
      (ENNReal.continuous_ofReal.comp
        (((continuous_rayExitRadius_sphere (c₂ -
          c₁) r₂).sub continuous_const).add continuous_const))).measurable
  let Fseq : ℕ → Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun m θ ↦
    ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * w θ * ENNReal.ofReal ((Aφ (ns m) θ) ^ q)
  have hFseq_meas : ∀ m, AEMeasurable (Fseq m) μS := fun m ↦
    ((measurable_const.mul hw_meas).mul
      (ENNReal.continuous_ofReal.measurable.comp
        ((hAφ_meas (ns m)).pow_const q))).aemeasurable
  have hliminf_le : ENNReal.ofReal ((r₁ - δ) ^ (n - 1) * (v₁ - v₂) ^ q) * ∫⁻ θ, w θ ∂μS ≤
      liminf (fun m ↦ ∫⁻ θ, Fseq m θ ∂μS) atTop := by
    rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← lintegral_const_mul _ hw_meas]
    have hpt : ∀ᵐ θ ∂μS,
        ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * ENNReal.ofReal ((v₁ - v₂) ^ q) * w θ ≤
          liminf (fun m ↦ Fseq m θ) atTop := by
      filter_upwards [hae_f₀, hns_ae] with θ ⟨_, _, hdrop⟩ hlim
      have htend : Tendsto (fun m ↦ Fseq m θ) atTop
          (𝓝 (ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * w θ * ENNReal.ofReal ((Af θ) ^ q))) := by
        have hpow_lim : Tendsto (fun m ↦ ENNReal.ofReal ((Aφ (ns m) θ) ^ q)) atTop
            (𝓝 (ENNReal.ofReal ((Af θ) ^ q))) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
            ((Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp hlim)
        exact ENNReal.Tendsto.const_mul hpow_lim
          (Or.inr (by
            have hpos : 0 < rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ := by
              have := rayExitRadius_ge hr₁ hr₁₂ hsep (mem_sphere_zero_iff_norm.mp θ.2)
              linarith
            have hw_fin : w θ ≠ ⊤ := by
              dsimp [w]
              refine ENNReal.rpow_ne_top_of_nonneg hq1_pos.le ?_
              exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin))
      rw [htend.liminf_eq]
      calc ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * ENNReal.ofReal ((v₁ - v₂) ^ q) * w θ
          = ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * w θ * ENNReal.ofReal ((v₁ - v₂) ^ q) := by ring
        _ ≤ ENNReal.ofReal ((r₁ - δ) ^ (n - 1)) * w θ * ENNReal.ofReal ((Af θ) ^ q) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (sub_nonneg.mpr hv) hdrop hq_pos.le)) _
    exact (lintegral_mono_ae hpt).trans (lintegral_liminf_le' hFseq_meas)
  -- Upper bound RHS via gradient L^p convergence
  have hRHS_lim := tendsto_lintegral_gradient_testFunction hp1 hp_top u hSδ_meas
    Set.inter_subset_left hgrad_lim hns_mono
  calc ENNReal.ofReal ((r₁ - δ) ^ (n - 1) * (v₁ - v₂) ^ q) * ∫⁻ θ, w θ ∂μS
      ≤ liminf (fun m ↦ ∫⁻ θ, Fseq m θ ∂μS) atTop := hliminf_le
    _ ≤ liminf (fun m ↦ ∫⁻ x in Sδ, ENNReal.ofReal (‖_root_.gradient (φ (ns m) : E → ℝ) x‖ ^ q))
          atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
          exact eccentric_shell_energy_testFunction hn hp1 hp_top (φ (ns m)) hr₁ hr₁₂ hsep hδ hδr
    _ = ENNReal.ofReal (∫ x in Sδ, ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ q) :=
          hRHS_lim.liminf_eq

/-- Eccentric-shell `W_0^{1,p}` energy lower bound for nested spherical superlevel sets. -/
theorem eccentric_shell_energy_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω p)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ v₁ v₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁) (hv : v₂ ≤ v₁)
    (hu₁ : {x : EuclideanSpace ℝ (Fin n) |
      v₁ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₁ r₁)
    (hu₂ : {x : EuclideanSpace ℝ (Fin n) |
      v₂ < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball c₂ r₂) :
    ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ p.toReal) *
        ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (p.toReal - 1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ENNReal.ofReal (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball c₂ r₂ \ Metric.ball c₁ r₁),
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let μS := μ.toSphere
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  by_cases hv_eq : v₁ = v₂
  · subst hv_eq
    have hq0 : p.toReal ≠ 0 := hq_pos.ne'
    simp [Real.zero_rpow hq0]
  have hv_pos : 0 < v₁ - v₂ := sub_pos.mpr (lt_of_le_of_ne hv (Ne.symm hv_eq))
  let δ : ℕ → ℝ := fun m ↦ r₁ / ((m : ℝ) + 2)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ div_pos hr₁ (by positivity)
  have hδ_lt : ∀ m, δ m < r₁ := fun m ↦ by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ, div_eq_mul_inv] using h1.const_mul r₁
  -- Fatou on LHS as δ m → 0⁺
  let Gseq : ℕ → Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun m θ ↦
    ENNReal.ofReal ((r₁ - δ m) ^ (n - 1) * (v₁ - v₂) ^ q) *
      (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ m))⁻¹ ^ (q - 1)
  have hGseq_meas : ∀ m, AEMeasurable (Gseq m) μS := fun m ↦
    (measurable_const.mul
      (((ENNReal.continuous_rpow_const.comp continuous_inv).comp
        (ENNReal.continuous_ofReal.comp
          (((continuous_rayExitRadius_sphere (c₂ - c₁) r₂).sub continuous_const).add
            continuous_const))).measurable)).aemeasurable
  have hcoeff_lim : Tendsto (fun m ↦ ENNReal.ofReal ((r₁ - δ m) ^ (n - 1) * (v₁ - v₂) ^ q))
      atTop (𝓝 (ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q))) := by
    have hsub : Tendsto (fun m ↦ (r₁ - δ m) ^ (n - 1) * (v₁ - v₂) ^ q)
        atTop (𝓝 (r₁ ^ (n - 1) * (v₁ - v₂) ^ q)) := by
      have h1 : Tendsto (fun m ↦ r₁ - δ m) atTop (𝓝 r₁) := by
        simpa using tendsto_const_nhds.sub hδ_lim
      exact (h1.pow (n - 1)).mul_const _
    exact (ENNReal.continuous_ofReal.tendsto _).comp hsub
  have hcoeff_ne0 : ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr₁ _) (Real.rpow_pos_of_pos hv_pos _))).ne'
  have hG_pt_lim : ∀ θ : Metric.sphere (0 : E) 1,
      Tendsto (fun m ↦ Gseq m θ) atTop
        (𝓝 (ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q) *
          (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1))) := by
    intro θ
    have hrad : Tendsto (fun m ↦ rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ m) atTop
        (𝓝 (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁)) := by
      simpa using tendsto_const_nhds.add (hδ_lim.const_mul 2)
    have hinv : Tendsto (fun m ↦ (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ +
      2 * δ m))⁻¹ ^ (q - 1))
        atTop (𝓝 ((ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1))) :=
      ((ENNReal.continuous_rpow_const.comp continuous_inv).comp ENNReal.continuous_ofReal).tendsto _
        |>.comp hrad
    exact ENNReal.Tendsto.mul hcoeff_lim (Or.inl hcoeff_ne0) hinv (Or.inr ENNReal.ofReal_ne_top)
  have hLHS_le : ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q) *
      ∫⁻ θ : Metric.sphere (0 : E) 1,
        (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1) ∂μS ≤
      liminf (fun m ↦ ∫⁻ θ, Gseq m θ ∂μS) atTop := by
    have hw0_meas : Measurable fun θ : Metric.sphere (0 : E) 1 ↦
        (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1) :=
      ((ENNReal.continuous_rpow_const.comp continuous_inv).comp
        (ENNReal.continuous_ofReal.comp
          ((continuous_rayExitRadius_sphere (c₂ - c₁) r₂).sub continuous_const))).measurable
    rw [← lintegral_const_mul _ hw0_meas]
    have hlim_eq : (fun θ ↦ ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q) *
        (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1)) =
        fun θ ↦ liminf (fun m ↦ Gseq m θ) atTop := by
      funext θ; exact (hG_pt_lim θ).liminf_eq.symm
    rw [hlim_eq]
    exact lintegral_liminf_le' hGseq_meas
  -- Dominated convergence on RHS
  let g : E → ℝ := fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ q
  have hg_int_Ω : IntegrableOn g (Ω : Set E) μ :=
    (Lp.memLp _).integrable_norm_rpow hp0 hp_top
  let S₀ : Set E := (Ω : Set E) ∩ (Metric.ball c₂ r₂ \ Metric.ball c₁ r₁)
  let S : ℕ → Set E := fun m ↦ (Ω : Set E) ∩ (Metric.ball c₂ (r₂ + δ m) \ Metric.ball c₁ (r₁ - δ m))
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦
    Ω.isOpen.measurableSet.inter
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
  have hS₀_meas : MeasurableSet S₀ :=
    Ω.isOpen.measurableSet.inter
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
  have hRHS_real : Tendsto (fun m ↦ ∫ x in S m, g x ∂μ) atTop (𝓝 (∫ x in S₀, g x ∂μ)) := by
    simp_rw [← integral_indicator (hS_meas _), ← integral_indicator hS₀_meas]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (Ω : Set E).indicator g x) ?_
      (hg_int_Ω.integrable_indicator Ω.isOpen.measurableSet) ?_ ?_
    · intro m
      exact (hg_int_Ω.integrable_indicator Ω.isOpen.measurableSet).aestronglyMeasurable.indicator
        (hS_meas m) |>.congr (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S m
          · simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
          · simp [Set.indicator_of_notMem hx])
    · intro m
      refine Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ g x := Real.rpow_nonneg (norm_nonneg _) _
      by_cases hx : x ∈ S m
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1, Real.norm_of_nonneg hnn]
      · by_cases hxΩ : x ∈ (Ω : Set E)
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hxΩ, hnn]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxΩ]
    · have hsphere0 : μ (Metric.sphere c₂ r₂) = 0 := Measure.addHaar_sphere μ c₂ r₂
      have hae_not_sph : ∀ᵐ x ∂μ, x ∉ Metric.sphere c₂ r₂ :=
        (measure_eq_zero_iff_ae_notMem).mp hsphere0
      filter_upwards [hae_not_sph] with x hx_sph
      by_cases hxS₀ : x ∈ S₀
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards with m
        have hxSm : x ∈ S m := by
          refine ⟨hxS₀.1, Metric.ball_subset_ball (by linarith [hδ_pos m]) hxS₀.2.1, ?_⟩
          intro hmem
          exact hxS₀.2.2 (Metric.ball_subset_ball (by linarith [hδ_pos m]) hmem)
        simp [Set.indicator_of_mem hxS₀, Set.indicator_of_mem hxSm]
      · refine tendsto_const_nhds.congr' ?_
        rw [Set.indicator_of_notMem hxS₀]
        have hev : ∀ᶠ m in atTop, x ∉ S m := by
          by_cases hxΩ : x ∉ (Ω : Set E)
          · exact Eventually.of_forall fun m hmem ↦ hxΩ hmem.1
          · push Not at hxΩ
            by_cases h2 : x ∉ Metric.ball c₂ r₂
            · have hdist : r₂ < dist x c₂ := by
                rw [Metric.mem_ball, not_lt] at h2
                exact lt_of_le_of_ne h2 fun heq ↦ hx_sph (Metric.mem_sphere.mpr heq.symm)
              have hevδ : ∀ᶠ m in atTop, δ m < dist x c₂ - r₂ :=
                hδ_lim.eventually (gt_mem_nhds (sub_pos.mpr hdist))
              filter_upwards [hevδ] with m hm hmem
              have := Metric.mem_ball.mp hmem.2.1
              linarith
            · push Not at h2
              have h1 : x ∈ Metric.ball c₁ r₁ := by
                by_contra h1
                exact hxS₀ ⟨hxΩ, h2, h1⟩
              have hdist : dist x c₁ < r₁ := Metric.mem_ball.mp h1
              have hevδ : ∀ᶠ m in atTop, δ m < r₁ - dist x c₁ :=
                hδ_lim.eventually (gt_mem_nhds (sub_pos.mpr hdist))
              filter_upwards [hevδ] with m hm hmem
              have hnot := Metric.mem_ball.not.mp hmem.2.2
              linarith
        filter_upwards [hev] with m hm
        simp [Set.indicator_of_notMem hm]
  have hRHS_lim : Tendsto (fun m ↦ ENNReal.ofReal (∫ x in S m, g x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in S₀, g x ∂μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hRHS_real
  calc ENNReal.ofReal (r₁ ^ (n - 1) * (v₁ - v₂) ^ q) *
          ∫⁻ θ : Metric.sphere (0 : E) 1,
            (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁))⁻¹ ^ (q - 1) ∂μS
      ≤ liminf (fun m ↦ ∫⁻ θ, Gseq m θ ∂μS) atTop := hLHS_le
    _ ≤ liminf (fun m ↦ ENNReal.ofReal (∫ x in S m, g x ∂μ)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
          have hpull : ∫⁻ θ, Gseq m θ ∂μS =
              ENNReal.ofReal ((r₁ - δ m) ^ (n - 1) * (v₁ - v₂) ^ q) *
                ∫⁻ θ, (ENNReal.ofReal (rayExitRadius (c₂ - c₁) r₂ θ.1 - r₁ + 2 * δ m))⁻¹ ^ (q - 1)
                  ∂μS := by
            refine lintegral_const_mul _ ?_
            exact ((ENNReal.continuous_rpow_const.comp continuous_inv).comp
              (ENNReal.continuous_ofReal.comp
                (((continuous_rayExitRadius_sphere (c₂ - c₁) r₂).sub continuous_const).add
                  continuous_const))).measurable
          rw [hpull]
          exact eccentric_shell_energy_delta hn hp1 hp_top u hr₁ hr₁₂ hsep hv
            (hδ_pos m) (hδ_lt m) hu₁ hu₂
    _ = ENNReal.ofReal (∫ x in S₀, g x ∂μ) := hRHS_lim.liminf_eq

end EccentricShellEnergy

end PaperLib.SobolevSymmetrization
