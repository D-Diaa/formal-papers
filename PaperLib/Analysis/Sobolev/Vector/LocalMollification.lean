/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DoublePhase.ShrinkingMollifier
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Local Mollification and Generalized Dominated Convergence

Reusable analytic mollification machinery and Pratt/Fatou-type generalized dominated convergence
for local energy approximation of vectorial Sobolev functionals, proved under standard Lean axioms.

## Main definitions

* `PaperLib.stdMollify`: standard mollification at scale `ε` by convolving with the rescaled
  smooth radial probability kernel `DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε`,
  together with `stdMollify_def`, `stdMollify_eq_integral_sub`, `stdMollify_eq_setIntegral_ball`,
  `stdMollify_congr_on_ball`, `stdMollify_indicator_eq`, and `contDiff_stdMollify`.

## Main results

* `PaperLib.norm_stdMollify_le_holder_ball` and `PaperLib.norm_stdMollify_le_holder`: exact
  `L^∞` Hölder scaling bounds for mollifications at scale `ε > 0`.
* `PaperLib.convexOn_stdMollify_le` and `PaperLib.convexOn_stdMollify_le_of_locallyIntegrable`:
  pointwise Jensen inequality `H (stdMollify ε g x) ≤ stdMollify ε (H ∘ g) x` for any convex
  function `H : F → ℝ` on a finite-dimensional real normed space `F`.
* `PaperLib.HasWeakFDerivOn.hasFDerivAt_stdMollify_indicator` and
  `PaperLib.HasWeakFDerivOn.fderiv_stdMollify_indicator`: commutation of `stdMollify` with weak
  Fréchet derivatives on interior balls.
* `PaperLib.tendsto_eLpNorm_stdMollify_sub`, `PaperLib.tendsto_eLpNorm_stdMollify_indicator_sub`,
  and `PaperLib.ae_tendsto_stdMollify`: global `L^p`, local `L^p`, and pointwise a.e. (Lebesgue
  point) convergence of standard mollifications as `ε → 0⁺`.
* `PaperLib.tendsto_integral_of_dominated_convergence_tendsto` and
  `PaperLib.tendsto_integral_of_dominated_convergence_nhdsWithin_zero`: generalized dominated
  convergence (Pratt's theorem) for sequences and for `𝓝[>] 0`-indexed families.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010 (`doi:10.1090/gsm/019`).
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised ed.,
  CRC Press, 2015 (`doi:10.1201/b18333`).
* V. Maz'ya, *Sobolev Spaces*, 2nd ed., Grundlehren der mathematischen Wissenschaften **342**,
  Springer, 2011 (`doi:10.1007/978-3-642-15564-2`).
* J. W. Pratt, *On Interchanging Limits and Integrals*, Ann. Math. Statist. **31** (1960), no. 1,
  74–77 (`doi:10.1214/aoms/1177705988`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace PaperLib

open TauCeti

/-! ### Standard mollification kernel and basic API -/

section StdMollifyBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Standard mollification of `f : E → F` at scale `ε` using the rescaled radial smooth probability
kernel `DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε`. -/
def stdMollify (ε : ℝ) (f : E → F) (x : E) : F :=
  (DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x

theorem stdMollify_def (ε : ℝ) (f : E → F) (x : E) :
    stdMollify ε f x =
      (DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [stdMollify]

/-- Pointwise integral formula `stdMollify ε f x = ∫ y, ρ_ε (x - y) • f y`. -/
theorem stdMollify_eq_integral_sub (ε : ℝ) (f : E → F) (x : E) :
    stdMollify ε f x =
      ∫ y, DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε (x - y) • f y := by
  rw [stdMollify_def, convolution_def]
  simpa only [ContinuousLinearMap.lsmul_apply, sub_sub_cancel] using
    integral_sub_left_eq_self
      (fun y ↦ DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε (x - y) • f y)
      volume x

/-- For `ε > 0`, `stdMollify ε f x` equals the integral over the open ball `Metric.ball x ε`. -/
theorem stdMollify_eq_setIntegral_ball {ε : ℝ} (hε : 0 < ε) (f : E → F) (x : E) :
    stdMollify ε f x =
      ∫ y in Metric.ball x ε,
        DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε (x - y) • f y := by
  rw [stdMollify_eq_integral_sub]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  have hnot : x - y ∉ tsupport (DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε) := by
    intro hmem
    have hle := DoublePhase.tsupport_mollifierScale_stdMollifier_subset hε hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    apply hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]

/-- `stdMollify ε f x` depends only on the values of `f` on `Metric.closedBall x ε`. -/
theorem stdMollify_congr_on_ball {ε : ℝ} (hε : 0 < ε) {f g : E → F} {x : E}
    (hfg : ∀ y ∈ Metric.closedBall x ε, f y = g y) :
    stdMollify ε f x = stdMollify ε g x := by
  rw [stdMollify_eq_setIntegral_ball hε, stdMollify_eq_setIntegral_ball hε]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [hfg y (Metric.ball_subset_closedBall hy)]

/-- Mollifying `s.indicator f` agrees with mollifying `f` at `x` whenever `closedBall x ε ⊆ s`. -/
theorem stdMollify_indicator_eq {ε : ℝ} (hε : 0 < ε) {s : Set E} {f : E → F} {x : E}
    (hx : Metric.closedBall x ε ⊆ s) :
    stdMollify ε (s.indicator f) x = stdMollify ε f x :=
  stdMollify_congr_on_ball hε fun _ hy ↦ Set.indicator_of_mem (hx hy) f

/-- Standard mollification of a locally integrable function at scale `ε > 0` is smooth. -/
theorem contDiff_stdMollify {ε : ℝ} (hε : 0 < ε) {f : E → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (stdMollify ε f) := by
  have heq : stdMollify ε f =
      DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f := funext (stdMollify_def ε f)
  rw [heq]
  exact (DoublePhase.hasCompactSupport_mollifierScale
    DoublePhase.hasCompactSupport_stdMollifier hε.ne').contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε) hf

private theorem stdMollify_eq_convolution_right (ε : ℝ) (f : E → F) :
    stdMollify ε f =
      f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, volume]
        DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε := by
  ext x
  rw [stdMollify_eq_integral_sub, convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

end StdMollifyBasic

/-! ### Hölder `L^∞` estimate for mollifications -/

section HolderEstimate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_mollifierScale_rpow {ε p' : ℝ} (hε : 0 < ε) :
    ∫ y : E, (DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε y) ^ p' =
      ε ^ ((Module.finrank ℝ E : ℝ) * (1 - p')) *
        ∫ t : E, (DoublePhase.stdMollifier E t) ^ p' := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hrpow : ∀ y : E,
      (DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε y) ^ p' =
        ε ^ (-n * p') * (DoublePhase.stdMollifier E (ε⁻¹ • y)) ^ p' := fun y ↦ by
    rw [DoublePhase.mollifierScale_def,
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (DoublePhase.stdMollifier_nonneg _),
      ← Real.rpow_mul hε.le]
  simp_rw [hrpow]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun t : E ↦ (DoublePhase.stdMollifier E t) ^ p') hε.le,
    smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast ε (Module.finrank ℝ E),
    ← Real.rpow_add hε]
  congr 2
  ring

/-- **Hölder `L^∞` estimate for standard mollifications on the local ball.** For `p, p'` Hölder
conjugate exponents, `ε > 0`, and `g` in `L^p(ball x ε)`,
`‖stdMollify ε g x‖ ≤ (∫_{B(x, ε)} ‖g‖^p)^{1/p} * (∫ ρ^{p'})^{1/p'} * ε^{-n/p}`. -/
theorem norm_stdMollify_le_holder_ball {p p' ε : ℝ} (hp : p.HolderConjugate p') (hε : 0 < ε)
    {g : E → F} {x : E} (hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball x ε)))
    (hg_int : IntegrableOn (fun y ↦ ‖g y‖ ^ p) (Metric.ball x ε) volume) :
    ‖stdMollify ε g x‖ ≤
      (∫ y in Metric.ball x ε, ‖g y‖ ^ p) ^ (1 / p) *
        (∫ t : E, (DoublePhase.stdMollifier E t) ^ p') ^ (1 / p') *
        ε ^ (-(Module.finrank ℝ E : ℝ) / p) := by
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_nn : ∀ y : E, 0 ≤ ρδ y :=
    DoublePhase.mollifierScale_nonneg hε DoublePhase.stdMollifier_nonneg
  have hρ_cont : Continuous ρδ :=
    (DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε).continuous
  have hρ_rpow_int : Integrable (fun y : E ↦ (ρδ y) ^ p') volume := by
    have hcont : Continuous (fun y : E ↦ (ρδ y) ^ p') :=
      hρ_cont.rpow_const fun _ ↦ Or.inr hp.symm.nonneg
    have hcpt : HasCompactSupport (fun y : E ↦ (ρδ y) ^ p') := by
      rw [hasCompactSupport_iff_eventuallyEq]
      filter_upwards [(hasCompactSupport_iff_eventuallyEq.1
        (DoublePhase.hasCompactSupport_mollifierScale
          DoublePhase.hasCompactSupport_stdMollifier hε.ne'))] with y hy
      change ρδ y = 0 at hy
      simp [hy, Real.zero_rpow hp.symm.pos.ne']
    exact hcont.integrable_of_hasCompactSupport hcpt
  have hg_memLp : MemLp (fun y ↦ ‖g y‖) (ENNReal.ofReal p) (volume.restrict (Metric.ball x ε)) := by
    rw [← integrable_norm_rpow_iff hg_meas.norm (by simp [hp.pos]) ENNReal.ofReal_ne_top]
    simpa [ENNReal.toReal_ofReal hp.nonneg, Real.norm_of_nonneg (norm_nonneg _),
      IntegrableOn] using hg_int
  have hρ_memLp : MemLp (fun y ↦ ρδ (x - y)) (ENNReal.ofReal p')
      (volume.restrict (Metric.ball x ε)) := by
    refine (integrable_norm_rpow_iff
      (hρ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (by simp [hp.symm.pos]) ENNReal.ofReal_ne_top).1 ?_
    have hcomp : Integrable (fun y : E ↦ (ρδ (x - y)) ^ p') volume :=
      hρ_rpow_int.comp_sub_left x
    refine hcomp.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_ball
    simp [ENNReal.toReal_ofReal hp.symm.nonneg, Real.norm_of_nonneg (hρ_nn _)]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ hρ_nn _) hg_memLp hρ_memLp
  have hball_le : ∫ y in Metric.ball x ε, (ρδ (x - y)) ^ p' ≤
      ∫ y : E, (ρδ y) ^ p' := by
    calc ∫ y in Metric.ball x ε, (ρδ (x - y)) ^ p'
        ≤ ∫ y : E, (ρδ (x - y)) ^ p' :=
          setIntegral_le_integral (hρ_rpow_int.comp_sub_left x)
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (hρ_nn _) _)
      _ = ∫ y : E, (ρδ y) ^ p' := integral_sub_left_eq_self (fun y : E ↦ (ρδ y) ^ p') volume x
  have hrpow_eval : (∫ y : E, (ρδ y) ^ p') ^ (1 / p') =
      (∫ t : E, (DoublePhase.stdMollifier E t) ^ p') ^ (1 / p') *
        ε ^ (-(Module.finrank ℝ E : ℝ) / p) := by
    rw [integral_mollifierScale_rpow hε,
      Real.mul_rpow (Real.rpow_nonneg hε.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (DoublePhase.stdMollifier_nonneg _) _),
      ← Real.rpow_mul hε.le, mul_comm]
    congr 2
    have hconj : (1 - p') / p' = -(1 / p) := by
      have hp'_ne : p' ≠ 0 := hp.symm.pos.ne'
      have hp_ne : p ≠ 0 := hp.pos.ne'
      have h1 : 1 / p + 1 / p' = 1 := by simpa [one_div] using hp.inv_add_inv_eq_one
      field_simp [hp'_ne, hp_ne] at h1 ⊢
      linarith
    calc (Module.finrank ℝ E : ℝ) * (1 - p') * (1 / p')
        = (Module.finrank ℝ E : ℝ) * ((1 - p') / p') := by ring
      _ = (Module.finrank ℝ E : ℝ) * (-(1 / p)) := by rw [hconj]
      _ = -(Module.finrank ℝ E : ℝ) / p := by ring
  rw [stdMollify_eq_setIntegral_ball hε]
  calc ‖∫ y in Metric.ball x ε, ρδ (x - y) • g y‖
      ≤ ∫ y in Metric.ball x ε, ‖ρδ (x - y) • g y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in Metric.ball x ε, ‖g y‖ * ρδ (x - y) := by
        refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn _), mul_comm]
    _ ≤ (∫ y in Metric.ball x ε, ‖g y‖ ^ p) ^ (1 / p) *
          (∫ y in Metric.ball x ε, (ρδ (x - y)) ^ p') ^ (1 / p') := hholder
    _ ≤ (∫ y in Metric.ball x ε, ‖g y‖ ^ p) ^ (1 / p) *
          (∫ y : E, (ρδ y) ^ p') ^ (1 / p') := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦
            Real.rpow_nonneg (hρ_nn _) _) hball_le (one_div_nonneg.2 hp.symm.nonneg))
          (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) _)
    _ = (∫ y in Metric.ball x ε, ‖g y‖ ^ p) ^ (1 / p) *
          (∫ t : E, (DoublePhase.stdMollifier E t) ^ p') ^ (1 / p') *
          ε ^ (-(Module.finrank ℝ E : ℝ) / p) := by
        rw [hrpow_eval, mul_assoc]

/-- **Hölder `L^∞` estimate for standard mollifications on an enclosing domain `s`.** If
`Metric.closedBall x ε ⊆ s` and `g ∈ L^p(s)`, then
`‖stdMollify ε g x‖ ≤ (∫_s ‖g‖^p)^{1/p} * (∫ ρ^{p'})^{1/p'} * ε^{-n/p}`. -/
theorem norm_stdMollify_le_holder {p p' ε : ℝ} (hp : p.HolderConjugate p') (hε : 0 < ε)
    {s : Set E} {g : E → F} {x : E} (hx : Metric.closedBall x ε ⊆ s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    (hg_int : IntegrableOn (fun y ↦ ‖g y‖ ^ p) s volume) :
    ‖stdMollify ε g x‖ ≤
      (∫ y in s, ‖g y‖ ^ p) ^ (1 / p) *
        (∫ t : E, (DoublePhase.stdMollifier E t) ^ p') ^ (1 / p') *
        ε ^ (-(Module.finrank ℝ E : ℝ) / p) := by
  have hsub : Metric.ball x ε ⊆ s := Metric.ball_subset_closedBall.trans hx
  have h1 := norm_stdMollify_le_holder_ball hp hε (hg_meas.mono_set hsub) (hg_int.mono_set hsub)
  refine h1.trans ?_
  have hle : ∫ y in Metric.ball x ε, ‖g y‖ ^ p ≤ ∫ y in s, ‖g y‖ ^ p :=
    setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsub.eventuallySubset
  have hfac_nn : 0 ≤ (∫ t : E, (DoublePhase.stdMollifier E t) ^ p') ^ (1 / p') *
      ε ^ (-(Module.finrank ℝ E : ℝ) / p) :=
    mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (DoublePhase.stdMollifier_nonneg _) _) _) (Real.rpow_nonneg hε.le _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hle (one_div_nonneg.2 hp.nonneg)) hfac_nn

end HolderEstimate

/-! ### Pointwise Jensen inequality for convex functions on finite-dimensional targets -/

section JensenEstimate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem integrable_mollifierScale_smul_sub {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ε : ℝ} (hε : 0 < ε) {x : E} {u : E → G}
    (hu : IntegrableOn u (Metric.closedBall x ε) volume) :
    Integrable (fun t : E ↦
      DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε t • u (x - t)) volume := by
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_cont : Continuous ρδ :=
    (DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε).continuous
  have hρ_cpt : HasCompactSupport ρδ :=
    DoublePhase.hasCompactSupport_mollifierScale DoublePhase.hasCompactSupport_stdMollifier hε.ne'
  obtain ⟨B, hB⟩ := hρ_cpt.exists_bound_of_continuous hρ_cont
  have hsupp_sub : ∀ {t : E}, t ∉ Metric.closedBall 0 ε → ρδ t = 0 := fun {t} ht ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ?_
    exact Metric.closedBall_subset_closedBall (by linarith)
      (DoublePhase.tsupport_mollifierScale_stdMollifier_subset hε hmem)
  have hu_ind : Integrable ((Metric.closedBall x ε).indicator u) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2 hu
  have hu_comp : Integrable (fun t : E ↦ (Metric.closedBall x ε).indicator u (x - t)) volume :=
    hu_ind.comp_sub_left x
  have hdom : Integrable (fun t : E ↦ ρδ t • (Metric.closedBall x ε).indicator u (x - t))
      volume := by
    refine (hu_comp.norm.const_mul B).mono'
      (hρ_cont.aestronglyMeasurable.smul hu_comp.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)
  refine hdom.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Metric.closedBall 0 ε
  · have hxt : x - t ∈ Metric.closedBall x ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ht
    rw [Set.indicator_of_mem hxt]
  · rw [hsupp_sub ht, zero_smul, zero_smul]

/-- **Pointwise Jensen inequality for standard mollification.** For any convex function `H : F → ℝ`
on a finite-dimensional real normed space `F`, scale `ε > 0`, and `g : E → F` such that `g` and
`H ∘ g` are integrable on `Metric.closedBall x ε`,
`H (stdMollify ε g x) ≤ stdMollify ε (H ∘ g) x`. -/
theorem convexOn_stdMollify_le {H : F → ℝ} (hH : ConvexOn ℝ Set.univ H) {ε : ℝ} (hε : 0 < ε)
    {g : E → F} {x : E} (hg : IntegrableOn g (Metric.closedBall x ε) volume)
    (hHg : IntegrableOn (H ∘ g) (Metric.closedBall x ε) volume) :
    H (stdMollify ε g x) ≤ stdMollify ε (H ∘ g) x := by
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_nn : ∀ t : E, 0 ≤ ρδ t :=
    DoublePhase.mollifierScale_nonneg hε DoublePhase.stdMollifier_nonneg
  have hρ_cont : Continuous ρδ :=
    (DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε).continuous
  have hρ_one : ∫ t : E, ρδ t = 1 := DoublePhase.integral_mollifierScale_stdMollifier hε
  have hρ_meas : Measurable fun t : E ↦ ENNReal.ofReal (ρδ t) :=
    hρ_cont.measurable.ennreal_ofReal
  set ν : Measure E := volume.withDensity fun t : E ↦ ENNReal.ofReal (ρδ t)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.MeasureTheory.lintegral_ofReal_eq_one (Eventually.of_forall hρ_nn) hρ_one]⟩
  have hfin : ∀ᵐ t ∂volume, ENNReal.ofReal (ρδ t) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hg_ν : Integrable (fun t : E ↦ g (x - t)) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hρ_meas hfin]
    refine (integrable_mollifierScale_smul_sub hε hg).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn t)]
  have hHg_ν : Integrable (H ∘ fun t : E ↦ g (x - t)) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hρ_meas hfin]
    refine (integrable_mollifierScale_smul_sub hε hHg).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def]
    rw [ENNReal.toReal_ofReal (hρ_nn t)]
  have hH_cont : ContinuousOn H Set.univ := by
    simpa [interior_univ] using hH.continuousOn_interior
  have hjensen := hH.map_integral_le hH_cont isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hg_ν hHg_ν
  have hconv_g : stdMollify ε g x = ∫ t, g (x - t) ∂ν := by
    rw [stdMollify_def, convolution_def, integral_withDensity_eq_integral_toReal_smul hρ_meas hfin]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ContinuousLinearMap.lsmul_apply]
    rw [ENNReal.toReal_ofReal (hρ_nn t)]
  have hconv_Hg : stdMollify ε (H ∘ g) x = ∫ t, H (g (x - t)) ∂ν := by
    rw [stdMollify_def, convolution_def, integral_withDensity_eq_integral_toReal_smul hρ_meas hfin]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [ContinuousLinearMap.lsmul_apply, Function.comp_def]
    rw [ENNReal.toReal_ofReal (hρ_nn t)]
  rw [hconv_g, hconv_Hg]
  exact hjensen

/-- Corollary of `convexOn_stdMollify_le` for globally locally integrable functions. -/
theorem convexOn_stdMollify_le_of_locallyIntegrable {H : F → ℝ} (hH : ConvexOn ℝ Set.univ H)
    {ε : ℝ} (hε : 0 < ε) {g : E → F} (hg : LocallyIntegrable g volume)
    (hHg : LocallyIntegrable (H ∘ g) volume) (x : E) :
    H (stdMollify ε g x) ≤ stdMollify ε (H ∘ g) x :=
  convexOn_stdMollify_le hH hε (hg.integrableOn_isCompact (isCompact_closedBall x ε))
    (hHg.integrableOn_isCompact (isCompact_closedBall x ε))

end JensenEstimate

/-! ### Commutation with weak derivatives, `L^p` convergence, and a.e. convergence -/

section WeakDerivAndConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Commutation of `stdMollify` with weak Fréchet derivatives.** If `U` is a weak Fréchet
derivative of `u` on `Ω`, `s` is measurable with `closedBall x ε ⊆ s ⊆ Ω`, and `u, U` are
integrable on `s`, then `stdMollify ε (s.indicator u)` has Fréchet derivative
`stdMollify ε (s.indicator U) x` at `x`. -/
theorem HasWeakFDerivOn.hasFDerivAt_stdMollify_indicator {Ω : Opens E} {u : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn volume Ω u U) {ε : ℝ} (hε : 0 < ε)
    {s : Set E} {x : E} (hs_meas : MeasurableSet s) (hxs : Metric.closedBall x ε ⊆ s)
    (hsΩ : s ⊆ (Ω : Set E)) (hu : IntegrableOn u s volume) (hU : IntegrableOn U s volume) :
    HasFDerivAt (stdMollify ε (s.indicator u)) (stdMollify ε (s.indicator U) x) x := by
  let B : Opens E := ⟨Metric.ball x ε, isOpen_ball⟩
  have hBs : (B : Set E) ⊆ s := Metric.ball_subset_closedBall.trans hxs
  have hBΩ : B ≤ Ω := hBs.trans hsΩ
  have hu_ae : u =ᵐ[volume.restrict (B : Set E)] s.indicator u :=
    (ae_restrict_iff' isOpen_ball.measurableSet).2
      (Eventually.of_forall fun y hy ↦ (Set.indicator_of_mem (hBs hy) u).symm)
  have hU_ae : U =ᵐ[volume.restrict (B : Set E)] s.indicator U :=
    (ae_restrict_iff' isOpen_ball.measurableSet).2
      (Eventually.of_forall fun y hy ↦ (Set.indicator_of_mem (hBs hy) U).symm)
  have hweakB : HasWeakFDerivOn volume B (s.indicator u) (s.indicator U) :=
    ((h.mono hBΩ).congr_ae hu_ae).congr_ae_deriv hU_ae
  have hu_loc : LocallyIntegrable (s.indicator u) volume :=
    ((integrable_indicator_iff hs_meas).2 hu).locallyIntegrable
  have hU_loc : LocallyIntegrable (s.indicator U) volume :=
    ((integrable_indicator_iff hs_meas).2 hU).locallyIntegrable
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_cd : ContDiff ℝ ∞ ρδ :=
    DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε
  have hρ_cpt : HasCompactSupport ρδ :=
    DoublePhase.hasCompactSupport_mollifierScale DoublePhase.hasCompactSupport_stdMollifier hε.ne'
  have hxB : ∀ y ∈ tsupport ρδ, x - y ∈ B := fun y hy ↦ by
    have hle := DoublePhase.tsupport_mollifierScale_stdMollifier_subset hε hy
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    change x - y ∈ Metric.ball x ε
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have hd := hweakB.hasFDerivAt_convolution_right hu_loc hU_loc ρδ hρ_cd hρ_cpt x hxB
  rwa [← stdMollify_eq_convolution_right, ← stdMollify_eq_convolution_right] at hd

/-- Fréchet derivative identity for `stdMollify ε (s.indicator u)` on interior balls. -/
theorem HasWeakFDerivOn.fderiv_stdMollify_indicator {Ω : Opens E} {u : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn volume Ω u U) {ε : ℝ} (hε : 0 < ε)
    {s : Set E} {x : E} (hs_meas : MeasurableSet s) (hxs : Metric.closedBall x ε ⊆ s)
    (hsΩ : s ⊆ (Ω : Set E)) (hu : IntegrableOn u s volume) (hU : IntegrableOn U s volume) :
    fderiv ℝ (stdMollify ε (s.indicator u)) x = stdMollify ε (s.indicator U) x :=
  (HasWeakFDerivOn.hasFDerivAt_stdMollify_indicator h hε hs_meas hxs hsΩ hu hU).fderiv

/-- **Global `L^p` convergence of standard mollifications (`1 ≤ p < ∞`).** For `g ∈ L^p(E; F)`,
`eLpNorm (stdMollify ε g - g) p volume → 0` as `ε → 0⁺`. -/
theorem tendsto_eLpNorm_stdMollify_sub [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {g : E → F} (hg : MemLp g p volume) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (stdMollify ε g - g) p volume) (𝓝[>] 0) (𝓝 0) := by
  have htrans : Tendsto (fun t : E ↦ ‖volume.translateLp p (-t) (hg.toLp g) - hg.toLp g‖)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : E ↦ ‖volume.translateLp p (-t) (hg.toLp g) - hg.toLp g‖ :=
      (((Measure.continuous_translateLp hp (hg.toLp g)).comp continuous_neg).sub
        continuous_const).norm
    simpa using hc.tendsto 0
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ := ENNReal.exists_nnreal_pos_mul_lt ENNReal.one_ne_top hδ.ne'
  have hr_pos' : (0 : ℝ) < r := hr_pos
  have hmem := Metric.tendsto_nhds_nhds.1 htrans r hr_pos'
  obtain ⟨η, hη_pos, hη⟩ := hmem
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_nn : ∀ t : E, 0 ≤ ρδ t :=
    DoublePhase.mollifierScale_nonneg hε.1 DoublePhase.stdMollifier_nonneg
  have hρ_int : Integrable ρδ volume := DoublePhase.integrable_mollifierScale_stdMollifier hε.1
  have hρ_one : ∫ t : E, ρδ t = 1 := DoublePhase.integral_mollifierScale_stdMollifier hε.1
  have hG_int : Integrable (fun t : E ↦ ρδ t • (volume.translateLp p (-t) (hg.toLp g) - hg.toLp g))
      volume := by
    refine ((integrable_smul_translateLp hp hρ_int (hg.toLp g)).sub
      (hρ_int.smul_const (hg.toLp g))).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [smul_sub]
  have hdiff_lp :
      convolutionLp hp ρδ volume (hg.toLp g) - hg.toLp g =
        ∫ t : E, ρδ t • (volume.translateLp p (-t) (hg.toLp g) - hg.toLp g) := by
    rw [convolutionLp_apply hp hρ_int]
    have hconst : hg.toLp g = ∫ t : E, ρδ t • hg.toLp g := by
      rw [integral_smul_const, hρ_one, one_smul]
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub (integrable_smul_translateLp hp hρ_int (hg.toLp g))
      (hρ_int.smul_const (hg.toLp g))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← smul_sub]
  have hnorm_le : ‖convolutionLp hp ρδ volume (hg.toLp g) - hg.toLp g‖ ≤ r := by
    rw [hdiff_lp]
    have hbound : ∀ t : E,
        ‖ρδ t • (volume.translateLp p (-t) (hg.toLp g) - hg.toLp g)‖ ≤ ρδ t * r := fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρ_nn t)]
      by_cases ht : t ∈ tsupport ρδ
      · have htle : ‖t‖ < η := by
          have h1 := DoublePhase.tsupport_mollifierScale_stdMollifier_subset hε.1 ht
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          linarith [hε.1, hε.2]
        have ht_small := hη (by simpa [dist_zero_right] using htle)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht_small
        exact mul_le_mul_of_nonneg_left ht_small.le (hρ_nn t)
      · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, zero_mul]
    calc ‖∫ t : E, ρδ t • (volume.translateLp p (-t) (hg.toLp g) - hg.toLp g)‖
        ≤ ∫ t : E, ρδ t * r :=
          norm_integral_le_of_norm_le (hρ_int.mul_const r) (Eventually.of_forall hbound)
      _ = (∫ t : E, ρδ t) * r := integral_mul_const _ _
      _ = r := by rw [hρ_one, one_mul]
  have hae_eq : stdMollify ε g - g =ᵐ[volume]
      ⇑(convolutionLp hp ρδ volume (hg.toLp g) - hg.toLp g) := by
    filter_upwards [convolutionLp_ae_eq_convolution hp hρ_int hg, hg.coeFn_toLp,
      Lp.coeFn_sub (convolutionLp hp ρδ volume (hg.toLp g)) (hg.toLp g)] with x hx1 hx2 hx3
    rw [hx3, Pi.sub_apply, Pi.sub_apply, stdMollify_def, ← hx1, ← hx2]
  calc eLpNorm (stdMollify ε g - g) p volume
      = ‖convolutionLp hp ρδ volume (hg.toLp g) - hg.toLp g‖ₑ := by
        rw [MeasureTheory.Lp.eNorm_def]
        exact eLpNorm_congr_ae hae_eq
    _ ≤ ENNReal.ofReal r := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hnorm_le
    _ = (r : ℝ≥0∞) * 1 := by simp
    _ ≤ δ := hr.le

/-- **Local `L^p` convergence of standard mollifications (`1 ≤ p < ∞`).** For `g ∈ L^p(s)` on a
measurable set `s` and any subset `t ⊆ s`, `eLpNorm (stdMollify ε (s.indicator g) - g) p
(volume.restrict t) → 0` as `ε → 0⁺`. -/
theorem tendsto_eLpNorm_stdMollify_indicator_sub [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    {g : E → F} (hg : MemLp g p (volume.restrict s)) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (stdMollify ε (s.indicator g) - g) p (volume.restrict t))
      (𝓝[>] 0) (𝓝 0) := by
  have hg_ext : MemLp (s.indicator g) p volume :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_stdMollify_sub hp hg_ext) (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine Eventually.of_forall fun ε ↦ ?_
  have heq : eLpNorm (stdMollify ε (s.indicator g) - g) p (volume.restrict t) =
      eLpNorm (stdMollify ε (s.indicator g) - s.indicator g) p (volume.restrict t) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' ht).2 (Eventually.of_forall fun x hx ↦ ?_))
    simp [Set.indicator_of_mem (hts hx)]
  rw [heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Pointwise a.e. convergence of standard mollifications (Lebesgue points).** For every locally
integrable `g : E → F`, `stdMollify ε g x → g x` as `ε → 0⁺` for almost every `x`. -/
theorem ae_tendsto_stdMollify [CompleteSpace F] {g : E → F} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ε : ℝ ↦ stdMollify ε g x) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨C, hC⟩ := DoublePhase.hasCompactSupport_stdMollifier.exists_bound_of_continuous
    (DoublePhase.contDiff_stdMollifier (F := E)).continuous
  have hC_nn : 0 ≤ C := (norm_nonneg (DoublePhase.stdMollifier E 0)).trans (hC 0)
  have hv :=
    VitaliFamily.ae_tendsto_average_norm_sub (Besicovitch.vitaliFamily (volume : Measure E)) hg
  filter_upwards [hv] with x hx
  have hx_balls : Tendsto (fun ε : ℝ ↦ ⨍ y in Metric.closedBall x ε, ‖g y - g x‖) (𝓝[>] 0)
      (𝓝 0) := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure E) x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set K : ℝ := C * volume.real (Metric.closedBall (0 : E) 1)
  have hK_lim : Tendsto (fun ε : ℝ ↦ K * ⨍ y in Metric.closedBall x ε, ‖g y - g x‖) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using hx_balls.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_lim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set ρδ : E → ℝ := DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε
  have hρ_nn : ∀ y : E, 0 ≤ ρδ y :=
    DoublePhase.mollifierScale_nonneg hε DoublePhase.stdMollifier_nonneg
  have hρ_cont : Continuous ρδ :=
    (DoublePhase.contDiff_mollifierScale DoublePhase.contDiff_stdMollifier ε).continuous
  have hρ_one : ∫ y : E, ρδ y = 1 := DoublePhase.integral_mollifierScale_stdMollifier hε
  have hsupp_ball : ∀ y ∉ Metric.closedBall x ε, ρδ (x - y) = 0 := fun y hy ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
    have hle := DoublePhase.tsupport_mollifierScale_stdMollifier_subset hε hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    linarith
  have hg_ball : IntegrableOn g (Metric.closedBall x ε) volume :=
    hg.integrableOn_isCompact (isCompact_closedBall x ε)
  have hsub_ball : IntegrableOn (fun y ↦ ‖g y - g x‖) (Metric.closedBall x ε) volume :=
    (hg_ball.sub (integrableOn_const (hs := measure_closedBall_lt_top.ne))).norm
  have hρ_bound : ∀ y : E, ρδ (x - y) ≤ ε ^ (-(Module.finrank ℝ E : ℝ)) * C := fun y ↦ by
    change DoublePhase.mollifierScale (DoublePhase.stdMollifier E) ε (x - y) ≤ _
    rw [DoublePhase.mollifierScale_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
    have := hC (ε⁻¹ • (x - y))
    rwa [Real.norm_of_nonneg (DoublePhase.stdMollifier_nonneg _)] at this
  have hconv_ball : stdMollify ε g x = ∫ y in Metric.closedBall x ε, ρδ (x - y) • g y := by
    rw [stdMollify_eq_integral_sub]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    change ρδ (x - y) • g y = 0
    rw [hsupp_ball y hy, zero_smul]
  have hconst_ball : g x = ∫ y in Metric.closedBall x ε, ρδ (x - y) • g x := by
    have h1 : ∫ y in Metric.closedBall x ε, ρδ (x - y) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_ball,
        integral_sub_left_eq_self ρδ volume x, hρ_one]
    rw [integral_smul_const, h1, one_smul]
  have hint_g : IntegrableOn (fun y ↦ ρδ (x - y) • g y) (Metric.closedBall x ε) volume := by
    refine (hg_ball.norm.const_mul (ε ^ (-(Module.finrank ℝ E : ℝ)) * C)).mono'
      ((hρ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hg_ball.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ_nn _)]
    exact mul_le_mul_of_nonneg_right (hρ_bound y) (norm_nonneg _)
  have hint_gx : IntegrableOn (fun y ↦ ρδ (x - y) • g x) (Metric.closedBall x ε) volume :=
    ((DoublePhase.integrable_mollifierScale_stdMollifier hε).comp_sub_left
      x).integrableOn.smul_const (g x)
  have hvol_eq : volume.real (Metric.closedBall x ε) =
      ε ^ Module.finrank ℝ E * volume.real (Metric.closedBall (0 : E) 1) := by
    rw [measureReal_def, measureReal_def,
      Measure.addHaar_closedBall' volume x hε.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le _)]
  have hvol_pos : 0 < volume.real (Metric.closedBall x ε) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hε).ne' measure_closedBall_lt_top.ne
  calc ‖stdMollify ε g x - g x‖
      = ‖∫ y in Metric.closedBall x ε, ρδ (x - y) • (g y - g x)‖ := by
        rw [hconv_ball]
        conv_lhs => rw [hconst_ball]
        rw [← integral_sub hint_g hint_gx]
        congr 1
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
        rw [smul_sub]
    _ ≤ ∫ y in Metric.closedBall x ε, ‖ρδ (x - y) • (g y - g x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Metric.closedBall x ε, (ε ^ (-(Module.finrank ℝ E : ℝ)) * C) * ‖g y - g x‖ := by
        refine setIntegral_mono_on
          ((hint_g.sub hint_gx).congr_fun (fun _ _ ↦ (smul_sub _ _ _).symm)
            measurableSet_closedBall).norm
          (hsub_ball.const_mul _) measurableSet_closedBall fun y _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn _)]
        exact mul_le_mul_of_nonneg_right (hρ_bound y) (norm_nonneg _)
    _ = (ε ^ (-(Module.finrank ℝ E : ℝ)) * C) * ∫ y in Metric.closedBall x ε, ‖g y - g x‖ :=
        integral_const_mul _ _
    _ = K * ⨍ y in Metric.closedBall x ε, ‖g y - g x‖ := by
        rw [setAverage_eq, smul_eq_mul, Real.rpow_neg hε.le, Real.rpow_natCast, hvol_eq]
        have hvol0_ne : volume.real (Metric.closedBall (0 : E) 1) ≠ 0 :=
          (ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
            measure_closedBall_lt_top.ne).ne'
        have hpow_ne : ε ^ Module.finrank ℝ E ≠ 0 := (pow_pos hε _).ne'
        simp only [K]
        field_simp [hvol0_ne, hpow_ne]

end WeakDerivAndConvergence

/-! ### Generalized dominated convergence (Pratt / Fatou-type) -/

section GeneralizedDCT

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem liminf_ofReal_integral_le_of_nonneg {h : ℕ → X → ℝ} {h₀ : X → ℝ}
    (hh_int : ∀ k, Integrable (h k) μ) (hh_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ h k x)
    (h₀_int : Integrable h₀ μ) (h₀_nn : ∀ᵐ x ∂μ, 0 ≤ h₀ x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ h k x) atTop (𝓝 (h₀ x)))
    (hcobd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, h k x ∂μ)) :
    ∫ x, h₀ x ∂μ ≤ liminf (fun k ↦ ∫ x, h k x ∂μ) atTop := by
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, h k x ∂μ) :=
    isBoundedUnder_of ⟨0, fun k ↦ integral_nonneg_of_ae (hh_nn k)⟩
  have hfatou : ∫⁻ x, ENNReal.ofReal (h₀ x) ∂μ ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (h k x) ∂μ) atTop := by
    have hae_lim : (fun x ↦ ENNReal.ofReal (h₀ x)) =ᵐ[μ]
        fun x ↦ liminf (fun k ↦ ENNReal.ofReal (h k x)) atTop := by
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto (h₀ x)).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    exact lintegral_liminf_le' fun k ↦ (hh_int k).aemeasurable.ennreal_ofReal
  have h_eq0 : ∫⁻ x, ENNReal.ofReal (h₀ x) ∂μ = ENNReal.ofReal (∫ x, h₀ x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal h₀_int h₀_nn).symm
  have h_eqk : ∀ k, ∫⁻ x, ENNReal.ofReal (h k x) ∂μ = ENNReal.ofReal (∫ x, h k x ∂μ) := fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (hh_int k) (hh_nn k)).symm
  rw [h_eq0] at hfatou
  simp_rw [h_eqk] at hfatou
  have hmap : liminf (fun k ↦ ENNReal.ofReal (∫ x, h k x ∂μ)) atTop =
      ENNReal.ofReal (liminf (fun k ↦ ∫ x, h k x ∂μ) atTop) :=
    (Monotone.map_liminf_of_continuousAt (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) _
      ENNReal.continuous_ofReal.continuousAt hcobd hbd).symm
  rw [hmap] at hfatou
  have hli_nn : 0 ≤ liminf (fun k ↦ ∫ x, h k x ∂μ) atTop :=
    le_liminf_of_le hcobd (Eventually.of_forall fun k ↦ integral_nonneg_of_ae (hh_nn k))
  exact (ENNReal.ofReal_le_ofReal_iff hli_nn).1 hfatou

/-- **Generalized Dominated Convergence Theorem (Pratt's theorem, sequence version).**
Suppose `f k, g k : X → ℝ` satisfy:
* `f k` is a.e.-strongly measurable, `g k` and `g` are integrable;
* `|f k x| ≤ g k x` almost everywhere for each `k`;
* `f k x → f x` and `g k x → g x` almost everywhere;
* `∫ g k → ∫ g`.
Then `f` is integrable and `∫ f k → ∫ f`. -/
theorem tendsto_integral_of_dominated_convergence_tendsto {f g : ℕ → X → ℝ} {f₀ g₀ : X → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) μ)
    (hg_int : ∀ k, Integrable (g k) μ) (hg₀_int : Integrable g₀ μ)
    (hbound : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ g k x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun k ↦ ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Integrable f₀ μ ∧ Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
  have hf_int : ∀ k, Integrable (f k) μ := fun k ↦
    (hg_int k).mono' (hf_meas k) (hbound k)
  have hf₀_meas : AEStronglyMeasurable f₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hf_lim
  have hbound₀ : ∀ᵐ x ∂μ, ‖f₀ x‖ ≤ g₀ x := by
    filter_upwards [ae_all_iff.2 hbound, hf_lim, hg_lim] with x hx hfx hgx
    exact le_of_tendsto_of_tendsto' hfx.norm hgx hx
  have hf₀_int : Integrable f₀ μ := hg₀_int.mono' hf₀_meas hbound₀
  refine ⟨hf₀_int, ?_⟩
  have hplus_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ g k x + f k x := fun k ↦
    (hbound k).mono fun x hx ↦ by
      rw [Real.norm_eq_abs] at hx; linarith [neg_abs_le (f k x)]
  have hminus_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ g k x - f k x := fun k ↦
    (hbound k).mono fun x hx ↦ by
      rw [Real.norm_eq_abs] at hx; linarith [le_abs_self (f k x)]
  have hplus₀_nn : ∀ᵐ x ∂μ, 0 ≤ g₀ x + f₀ x :=
    hbound₀.mono fun x hx ↦ by rw [Real.norm_eq_abs] at hx; linarith [neg_abs_le (f₀ x)]
  have hminus₀_nn : ∀ᵐ x ∂μ, 0 ≤ g₀ x - f₀ x :=
    hbound₀.mono fun x hx ↦ by rw [Real.norm_eq_abs] at hx; linarith [le_abs_self (f₀ x)]
  have hg_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ x, g k x ∂μ) :=
    hg_int_lim.isBoundedUnder_le
  have hf_le_g : ∀ k : ℕ, |∫ x, f k x ∂μ| ≤ ∫ x, g k x ∂μ := fun k ↦ by
    calc |∫ x, f k x ∂μ| = ‖∫ x, f k x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f k x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, g k x ∂μ := integral_mono_ae (hf_int k).norm (hg_int k) (hbound k)
  obtain ⟨M, hM⟩ := hg_bdd_above
  have hM' : ∀ᶠ k : ℕ in atTop, ∫ x, g k x ∂μ ≤ M := eventually_map.1 hM
  have hf_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ x, f k x ∂μ) :=
    ⟨M, eventually_map.2 (hM'.mono fun k hk ↦ (le_abs_self _).trans ((hf_le_g k).trans hk))⟩
  have hf_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, f k x ∂μ) :=
    ⟨-M, eventually_map.2 (hM'.mono fun k hk ↦ by
      have h1 := neg_abs_le (∫ x, f k x ∂μ)
      have h2 := hf_le_g k
      linarith)⟩
  have hplus_cobd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, g k x + f k x ∂μ) := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := 2 * M) ?_
    filter_upwards [hM'] with k hk
    rw [integral_add (hg_int k) (hf_int k)]
    linarith [(le_abs_self _).trans (hf_le_g k)]
  have hminus_cobd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, g k x - f k x ∂μ) := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := 2 * M) ?_
    filter_upwards [hM'] with k hk
    rw [integral_sub (hg_int k) (hf_int k)]
    linarith [neg_abs_le (∫ x, f k x ∂μ), hf_le_g k]
  have hfatou_plus : ∫ x, g₀ x + f₀ x ∂μ ≤ liminf (fun k ↦ ∫ x, g k x + f k x ∂μ) atTop :=
    liminf_ofReal_integral_le_of_nonneg (fun k ↦ (hg_int k).add (hf_int k)) hplus_nn
      (hg₀_int.add hf₀_int) hplus₀_nn
      (by filter_upwards [hg_lim, hf_lim] with x hgx hfx using hgx.add hfx)
      hplus_cobd
  have hfatou_minus : ∫ x, g₀ x - f₀ x ∂μ ≤ liminf (fun k ↦ ∫ x, g k x - f k x ∂μ) atTop :=
    liminf_ofReal_integral_le_of_nonneg (fun k ↦ (hg_int k).sub (hf_int k)) hminus_nn
      (hg₀_int.sub hf₀_int) hminus₀_nn
      (by filter_upwards [hg_lim, hf_lim] with x hgx hfx using hgx.sub hfx)
      hminus_cobd
  have hli_plus : liminf (fun k ↦ ∫ x, g k x + f k x ∂μ) atTop ≤
      (∫ x, g₀ x ∂μ) + liminf (fun k ↦ ∫ x, f k x ∂μ) atTop := by
    simp_rw [fun k ↦ integral_add (hg_int k) (hf_int k)]
    calc liminf (fun k ↦ (∫ x, g k x ∂μ) + ∫ x, f k x ∂μ) atTop
        ≤ limsup (fun k ↦ ∫ x, g k x ∂μ) atTop + liminf (fun k ↦ ∫ x, f k x ∂μ) atTop :=
          liminf_add_le hg_int_lim.isBoundedUnder_ge hg_int_lim.isBoundedUnder_le
            hf_bdd_ge hf_bdd_le.isCoboundedUnder_ge
      _ = (∫ x, g₀ x ∂μ) + liminf (fun k ↦ ∫ x, f k x ∂μ) atTop := by
          rw [hg_int_lim.limsup_eq]
  have hli_minus : liminf (fun k ↦ ∫ x, g k x - f k x ∂μ) atTop ≤
      (∫ x, g₀ x ∂μ) - limsup (fun k ↦ ∫ x, f k x ∂μ) atTop := by
    simp_rw [fun k ↦ integral_sub (hg_int k) (hf_int k), sub_eq_add_neg]
    have hneg_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ -∫ x, f k x ∂μ) := by
      rcases hf_bdd_le with ⟨b, hb⟩
      exact ⟨-b, eventually_map.2 ((eventually_map.1 hb).mono fun k hk ↦ neg_le_neg hk)⟩
    have hneg_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ -∫ x, f k x ∂μ) := by
      rcases hf_bdd_ge with ⟨b, hb⟩
      exact ⟨-b, eventually_map.2 ((eventually_map.1 hb).mono fun k hk ↦ neg_le_neg hk)⟩
    have hliminf_neg :
        liminf (fun k ↦ -∫ x, f k x ∂μ) atTop = -limsup (fun k ↦ ∫ x, f k x ∂μ) atTop :=
      (Antitone.map_limsup_of_continuousAt (fun _ _ hab ↦ neg_le_neg hab) _
        continuous_neg.continuousAt hf_bdd_le hf_bdd_ge.isCoboundedUnder_le).symm
    calc liminf (fun k ↦ (∫ x, g k x ∂μ) + -∫ x, f k x ∂μ) atTop
        ≤ limsup (fun k ↦ ∫ x, g k x ∂μ) atTop + liminf (fun k ↦ -∫ x, f k x ∂μ) atTop :=
          liminf_add_le hg_int_lim.isBoundedUnder_ge hg_int_lim.isBoundedUnder_le
            hneg_bdd_ge hneg_bdd_le.isCoboundedUnder_ge
      _ = (∫ x, g₀ x ∂μ) - limsup (fun k ↦ ∫ x, f k x ∂μ) atTop := by
          rw [hg_int_lim.limsup_eq, hliminf_neg, sub_eq_add_neg]
  rw [integral_add hg₀_int hf₀_int] at hfatou_plus
  rw [integral_sub hg₀_int hf₀_int] at hfatou_minus
  have hle_liminf : ∫ x, f₀ x ∂μ ≤ liminf (fun k ↦ ∫ x, f k x ∂μ) atTop := by linarith
  have hlimsup_le : limsup (fun k ↦ ∫ x, f k x ∂μ) atTop ≤ ∫ x, f₀ x ∂μ := by linarith
  exact tendsto_of_le_liminf_of_limsup_le hle_liminf hlimsup_le hf_bdd_le hf_bdd_ge

/-- **Generalized Dominated Convergence Theorem (`𝓝[>] 0` filter version).**
For families `f ε, g ε : X → ℝ` indexed by `ε > 0` approaching `0⁺`, if for every `ε > 0`
`f ε` is a.e.-strongly measurable, `g ε` and `g₀` are integrable, `‖f ε x‖ ≤ g ε x` a.e.,
`f ε x → f₀ x` and `g ε x → g₀ x` a.e. as `ε → 0⁺`, and `∫ g ε → ∫ g₀`, then `f₀` is integrable
and `∫ f ε → ∫ f₀` as `ε → 0⁺`. -/
theorem tendsto_integral_of_dominated_convergence_nhdsWithin_zero
    {f g : ℝ → X → ℝ} {f₀ g₀ : X → ℝ}
    (hf_meas : ∀ ε > 0, AEStronglyMeasurable (f ε) μ)
    (hg_int : ∀ ε > 0, Integrable (g ε) μ) (hg₀_int : Integrable g₀ μ)
    (hbound : ∀ ε > 0, ∀ᵐ x ∂μ, ‖f ε x‖ ≤ g ε x)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun ε ↦ f ε x) (𝓝[>] 0) (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun ε ↦ g ε x) (𝓝[>] 0) (𝓝 (g₀ x)))
    (hg_int_lim : Tendsto (fun ε ↦ ∫ x, g ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, g₀ x ∂μ))) :
    Integrable f₀ μ ∧ Tendsto (fun ε ↦ ∫ x, f ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f₀ x ∂μ)) := by
  have hseq : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
      Integrable f₀ μ ∧ Tendsto (fun k ↦ ∫ x, f (u k) x ∂μ) atTop (𝓝 (∫ x, f₀ x ∂μ)) := by
    intro u hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually self_mem_nhdsWithin)
    let v : ℕ → ℝ := fun k ↦ u (k + N)
    have hv_pos : ∀ k, 0 < v k := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hv_lim : Tendsto v atTop (𝓝[>] 0) := hu.comp (tendsto_add_atTop_nat N)
    have hmain := tendsto_integral_of_dominated_convergence_tendsto
      (f := fun k ↦ f (v k)) (g := fun k ↦ g (v k)) (f₀ := f₀) (g₀ := g₀)
      (fun k ↦ hf_meas (v k) (hv_pos k))
      (fun k ↦ hg_int (v k) (hv_pos k)) hg₀_int
      (fun k ↦ hbound (v k) (hv_pos k))
      (hf_lim.mono fun x hx ↦ hx.comp hv_lim)
      (hg_lim.mono fun x hx ↦ hx.comp hv_lim)
      (hg_int_lim.comp hv_lim)
    exact ⟨hmain.1, (tendsto_add_atTop_iff_nat N).1 hmain.2⟩
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  refine ⟨(hseq u₀ hu₀).1, tendsto_of_seq_tendsto fun u hu ↦ (hseq u hu).2⟩

end GeneralizedDCT

end PaperLib
