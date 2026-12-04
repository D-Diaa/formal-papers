/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.FractionalHeatSemigroup
public import PaperLib.Analysis.FractionalEvolution.FujitaBlowup
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

import PaperLib.Analysis.Semigroups.Constructions
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Supercritical Small-Data Global Existence for the Fractional Heat Cauchy Problem

Constructs the closed intersection submodules `L1CapCb` and `L1CapC0`, establishes weighted
`C₀`–`L¹` dispersive Duhamel contraction estimates, proves global existence and sharp `(1 + t)^{-γ}`
decay (`exists_fractionalHeat_supercritical_global`) directly for `IsFractionalHeatDuhamelSolution`
when `p > 1 + 2α / m`, and exhibits a nontrivial global supercritical PDE witness.

## Main declarations

* `FractionalEvolution.L1CapCb`, `mem_L1CapCb_iff`, `isClosed_L1CapCb`.
* `FractionalEvolution.L1CapC0`, `mem_L1CapC0_iff`, `isClosed_L1CapC0`.
* `FractionalEvolution.exists_fractionalHeat_supercritical_global`.
* `FractionalEvolution.witness_fractionalHeatDuhamel_supercritical_global`.
-/

public section

noncomputable section

namespace FractionalEvolution

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace Topology
  ZeroAtInfty

private lemma bcf_abs_le_norm {E : Type*} [TopologicalSpace E] (u : E →ᵇ ℝ) (y : E) :
    |u y| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm y

private lemma max_zero_rpow_sub_le {p R a b : ℝ} (hp : 1 < p) (haR : |a| ≤ R) (hbR : |b| ≤ R) :
    |(max a 0) ^ p - (max b 0) ^ p| ≤ p * R ^ (p - 1) * |a - b| := by
  have hR : 0 ≤ R := (abs_nonneg a).trans haR
  have h1 : |(max a 0) ^ p - (max b 0) ^ p| ≤ p * R ^ (p - 1) * |max a 0 - max b 0| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := (· ^ p))
        (f' := fun y : ℝ ↦ p * y ^ (p - 1))
        (fun _ _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp.le)).hasDerivWithinAt)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy.1 _))]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 (by linarith)) (by linarith))
        ⟨le_max_right _ _, max_le ((le_abs_self b).trans hbR) hR⟩
        ⟨le_max_right _ _, max_le ((le_abs_self a).trans haR) hR⟩
  have h2 : |max a 0 - max b 0| ≤ |a - b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [ha, hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-! ### Supercritical small-data global existence directly for `IsFractionalHeatDuhamelSolution` -/

section SupercriticalGlobal

private lemma bcf_integrableOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {s : Set E} (hs : μ s < ∞) (f : E →ᵇ ℝ) :
    IntegrableOn f s μ :=
  (integrableOn_const (C := ‖f‖) hs.ne).mono' f.continuous.aestronglyMeasurable.restrict
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using bcf_abs_le_norm f x)

private def bcfSetIntegralCLM {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) (s : Set E) (hs : μ s < ∞) :
    (E →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x in s, f x ∂μ
      map_add' := fun f g ↦ integral_add (bcf_integrableOn hs f) (bcf_integrableOn hs g)
      map_smul' := fun c f ↦ by simpa using integral_const_mul c (fun x ↦ f x) }
    (μ.real s) fun f ↦ by
      simpa [mul_comm] using MeasureTheory.norm_setIntegral_le_of_norm_le_const hs
        (fun x _ ↦ f.norm_coe_le_norm x)

private def c0ToBCFCLM (E : Type*) [TopologicalSpace E] : C₀(E, ℝ) →L[ℝ] (E →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := ZeroAtInftyContinuousMap.toBCF
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      change ‖f.toBCF‖ ≤ 1 * ‖f‖
      rw [one_mul, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

/-- Closed submodule of `(E →ᵇ ℝ) × Lp ℝ 1 μ` consisting of pairs whose bounded continuous
and `L¹` components agree `μ`-almost everywhere. -/
def L1CapCb (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) : ClosedSubmodule ℝ ((E →ᵇ ℝ) × Lp ℝ 1 μ) :=
  ⨅ s : {s : Set E // MeasurableSet s ∧ μ s < ∞},
    (⊥ : ClosedSubmodule ℝ ℝ).comap
      ((bcfSetIntegralCLM μ s.1 s.2.2).comp (ContinuousLinearMap.fst ℝ _ _) -
        (s.1.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := 1) s.2.2).comp
          (ContinuousLinearMap.snd ℝ _ _))

/-- Characterization of `L1CapCb E μ`: a pair `(f, g)` lies in `L1CapCb E μ` iff `f =ᵐ[μ] g`. -/
@[simp, grind =]
theorem mem_L1CapCb_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (p : (E →ᵇ ℝ) × Lp ℝ 1 μ) :
    p ∈ L1CapCb E μ ↔ (p.1 : E → ℝ) =ᵐ[μ] (p.2 : E → ℝ) := by
  simp only [L1CapCb, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', bcfSetIntegralCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Set.setIntegralLp_apply,
    sub_eq_zero, Subtype.forall, and_imp]
  change (∀ s, MeasurableSet s → μ s < ∞ →
    ∫ x in s, p.1 x ∂μ = ∫ x in s, (p.2 : E → ℝ) x ∂μ) ↔ _
  exact ⟨fun h ↦ MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ hs ↦ bcf_integrableOn hs p.1)
      (fun _ _ _ ↦ (memLp_one_iff_integrable.mp (Lp.memLp p.2)).integrableOn) h,
    fun h _ hs _ ↦ setIntegral_congr_ae hs (h.mono fun _ hx _ ↦ hx)⟩

theorem L1CapCb_def (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    (L1CapCb E μ : Set ((E →ᵇ ℝ) × Lp ℝ 1 μ)) =
      {p | (p.1 : E → ℝ) =ᵐ[μ] (p.2 : E → ℝ)} :=
  Set.ext (mem_L1CapCb_iff μ)

/-- `L1CapCb E μ` is closed in `(E →ᵇ ℝ) × Lp ℝ 1 μ`. -/
theorem isClosed_L1CapCb (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) :
    IsClosed (L1CapCb E μ : Set ((E →ᵇ ℝ) × Lp ℝ 1 μ)) :=
  (L1CapCb E μ).isClosed

/-- Closed submodule of `C₀(E, ℝ) × Lp ℝ 1 μ` consisting of pairs whose `C₀` and `L¹` components
agree `μ`-almost everywhere. -/
def L1CapC0 (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) : ClosedSubmodule ℝ (C₀(E, ℝ) × Lp ℝ 1 μ) :=
  (L1CapCb E μ).comap ((c0ToBCFCLM E).prodMap (ContinuousLinearMap.id ℝ (Lp ℝ 1 μ)))

/-- Characterization of `L1CapC0 E μ`: a pair `(f, g)` lies in `L1CapC0 E μ` iff `f =ᵐ[μ] g`. -/
@[simp, grind =]
theorem mem_L1CapC0_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (p : C₀(E, ℝ) × Lp ℝ 1 μ) :
    p ∈ L1CapC0 E μ ↔ (p.1 : E → ℝ) =ᵐ[μ] (p.2 : E → ℝ) := by
  rw [L1CapC0, ClosedSubmodule.mem_comap]
  exact mem_L1CapCb_iff μ _

theorem L1CapC0_def (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    (L1CapC0 E μ : Set (C₀(E, ℝ) × Lp ℝ 1 μ)) =
      {p | (p.1 : E → ℝ) =ᵐ[μ] (p.2 : E → ℝ)} :=
  Set.ext (mem_L1CapC0_iff μ)

/-- `L1CapC0 E μ` is closed in `C₀(E, ℝ) × Lp ℝ 1 μ`. -/
theorem isClosed_L1CapC0 (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) :
    IsClosed (L1CapC0 E μ : Set (C₀(E, ℝ) × Lp ℝ 1 μ)) :=
  (L1CapC0 E μ).isClosed

private def c0PosRpow {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 0 < p)
    (f : C₀(E, ℝ)) : C₀(E, ℝ) where
  toFun := fun x ↦ (max (f x) 0) ^ p
  continuous_toFun := (f.continuous.max continuous_const).rpow_const fun _ ↦ Or.inr hp.le
  zero_at_infty' := by
    have h0 : Tendsto (fun t : ℝ ↦ (max t 0) ^ p) (𝓝 0) (𝓝 0) := by
      have hc := ((continuous_id.max
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))).rpow_const
        fun _ ↦ Or.inr hp.le).continuousAt (x := (0 : ℝ)).tendsto
      simpa [Real.zero_rpow hp.ne'] using hc
    exact h0.comp (ZeroAtInftyContinuousMapClass.zero_at_infty f)

private lemma norm_c0PosRpow_sub_le {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 1 < p)
    (f g : C₀(E, ℝ)) :
    ‖c0PosRpow (zero_lt_one.trans hp) f - c0PosRpow (zero_lt_one.trans hp) g‖ ≤
      p * (max ‖f‖ ‖g‖) ^ (p - 1) * ‖f - g‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  have hf := ZeroAtInftyContinuousMap.norm_coe_le_norm f x
  have hg := ZeroAtInftyContinuousMap.norm_coe_le_norm g x
  have hfg := ZeroAtInftyContinuousMap.norm_coe_le_norm (f - g) x
  rw [Real.norm_eq_abs] at hf hg hfg ⊢
  exact (max_zero_rpow_sub_le hp (hf.trans (le_max_left _ _))
    (hg.trans (le_max_right _ _))).trans (mul_le_mul_of_nonneg_left hfg (by positivity))

private lemma continuous_c0PosRpow {E : Type*} [TopologicalSpace E] {p : ℝ} (hp : 1 < p) :
    Continuous (c0PosRpow (E := E) (zero_lt_one.trans hp)) := by
  rw [Metric.continuous_iff]; intro f₀ ε hε
  let M : ℝ := p * (‖f₀‖ + 1) ^ (p - 1) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {f} hf ↦ ?_⟩
  rw [dist_eq_norm] at hf ⊢
  have hfn : max ‖f‖ ‖f₀‖ ≤ ‖f₀‖ + 1 :=
    max_le (by linarith [norm_sub_norm_le f f₀, lt_of_lt_of_le hf (min_le_left _ _)]) (by linarith)
  have hle : p * (max ‖f‖ ‖f₀‖) ^ (p - 1) ≤ M := by
    have hpow := Real.rpow_le_rpow (z := p - 1) (le_max_of_le_right (norm_nonneg f₀)) hfn
      (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ p)]
  calc ‖c0PosRpow (zero_lt_one.trans hp) f - c0PosRpow (zero_lt_one.trans hp) f₀‖
      ≤ p * (max ‖f‖ ‖f₀‖) ^ (p - 1) * ‖f - f₀‖ := norm_c0PosRpow_sub_le hp f f₀
    _ ≤ M * ‖f - f₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hf (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma integrable_c0PosRpow_of_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 1 < p) {f : C₀(E, ℝ)}
    {f₂ : Lp ℝ 1 μ} (hf_ae : (f : E → ℝ) =ᵐ[μ] (f₂ : E → ℝ)) :
    Integrable (c0PosRpow (zero_lt_one.trans hp) f) μ := by
  have hf_int : Integrable (f : E → ℝ) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp f₂)).congr hf_ae.symm
  refine (hf_int.abs.const_mul (‖f‖ ^ (p - 1))).mono'
    (c0PosRpow (zero_lt_one.trans hp) f).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  change |max (f x) 0 ^ p| ≤ ‖f‖ ^ (p - 1) * |f x|
  rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rcases le_or_gt (f x) 0 with hx | hx
  · rw [max_eq_right hx, Real.zero_rpow (by linarith)]; positivity
  · rw [max_eq_left hx.le]
    have hfx : f x ≤ ‖f‖ := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm f x)
    have hpow : (f x) ^ p = (f x) ^ (p - 1) * f x := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hx, Real.rpow_one]
    rw [abs_of_pos hx, hpow]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hfx (by linarith)) hx.le

private lemma norm_toLp_c0PosRpow_sub_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {p : ℝ} (hp : 1 < p) {f g : C₀(E, ℝ)}
    {f₂ g₂ : Lp ℝ 1 μ} (hf_ae : (f : E → ℝ) =ᵐ[μ] (f₂ : E → ℝ))
    (hg_ae : (g : E → ℝ) =ᵐ[μ] (g₂ : E → ℝ)) :
    ‖(memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp hf_ae)).toLp
        (c0PosRpow (zero_lt_one.trans hp) f) -
      (memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp hg_ae)).toLp
        (c0PosRpow (zero_lt_one.trans hp) g)‖ ≤
      p * (max ‖f‖ ‖g‖) ^ (p - 1) * ‖f₂ - g₂‖ := by
  have hF := memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp hf_ae)
  have hG := memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp hg_ae)
  have hFG_int : Integrable (fun x ↦
      c0PosRpow (zero_lt_one.trans hp) f x - c0PosRpow (zero_lt_one.trans hp) g x) μ :=
    (integrable_c0PosRpow_of_ae hp hf_ae).sub (integrable_c0PosRpow_of_ae hp hg_ae)
  have hfg_int : Integrable (fun x ↦ f x - g x) μ :=
    ((memLp_one_iff_integrable.mp (Lp.memLp f₂)).congr hf_ae.symm).sub
      ((memLp_one_iff_integrable.mp (Lp.memLp g₂)).congr hg_ae.symm)
  have hL1 : ‖hF.toLp (c0PosRpow (zero_lt_one.trans hp) f) -
      hG.toLp (c0PosRpow (zero_lt_one.trans hp) g)‖ =
      ∫ x, |c0PosRpow (zero_lt_one.trans hp) f x - c0PosRpow (zero_lt_one.trans hp) g x| ∂μ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_congr_ae (((Lp.coeFn_sub _ _).trans
      (hF.coeFn_toLp.sub hG.coeFn_toLp)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  have hL2 : ‖f₂ - g₂‖ = ∫ x, |f x - g x| ∂μ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine integral_congr_ae (((Lp.coeFn_sub f₂ g₂).trans (hf_ae.symm.sub hg_ae.symm)).mono
      fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  rw [hL1, hL2, ← integral_const_mul]
  refine integral_mono hFG_int.abs (hfg_int.abs.const_mul _) fun x ↦ ?_
  have hf_le := ZeroAtInftyContinuousMap.norm_coe_le_norm f x
  have hg_le := ZeroAtInftyContinuousMap.norm_coe_le_norm g x
  rw [Real.norm_eq_abs] at hf_le hg_le
  exact max_zero_rpow_sub_le hp (hf_le.trans (le_max_left _ _)) (hg_le.trans (le_max_right _ _))

private lemma integral_one_add_rpow_neg_le_local {q t : ℝ} (hq : 1 < q) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s) ^ (-q) ≤ (q - 1)⁻¹ := by
  have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-q)) 1 (a := 0) (b := t)
  rw [add_zero] at hcomp; rw [hcomp]
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + t) := by
    rw [uIcc_of_le (by linarith)]; intro hmem; linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow]
  have hpos : 0 < (1 + t) ^ (-q + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hqm : 0 < q - 1 := by linarith
  have hrew : ((1 + t) ^ (-q + 1) - 1) / (-q + 1) = (1 - (1 + t) ^ (-q + 1)) / (q - 1) := by
    field_simp [hqm.ne', (by linarith : (-q + 1 : ℝ) ≠ 0)]; ring
  rw [hrew, div_eq_mul_inv]; nlinarith [inv_pos.mpr hqm]

private lemma rpow_neg_div_two_local {a r : ℝ} (ha : 0 < a) :
    (a / 2) ^ (-r) = 2 ^ r * a ^ (-r) := by
  rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

private lemma norm_fractionalHeatProd_duhamel_le (m : ℕ) {α p : ℝ} (hm : 0 < m)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : fujitaExponent m α < p) {A t : ℝ} (hA : 0 ≤ A)
    (ht : 0 ≤ t) {G : ℝ → (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume)}
    (hG_cont : Continuous G)
    (hG_inf : ∀ s ∈ Set.Icc 0 t,
      ‖(G s).1.1‖ ≤ A * (1 + s) ^ (-(p * ((m : ℝ) / (2 * α)))))
    (hG_l1 : ∀ s ∈ Set.Icc 0 t,
      ‖(G s).1.2‖ ≤ A * (1 + s) ^ (-((p - 1) * ((m : ℝ) / (2 * α))))) :
    let γ : ℝ := (m : ℝ) / (2 * α)
    let K_inf : ℝ := 3 ^ γ / (p * γ - 1) +
      fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) + 2 ^ (p * γ)
    let K_1 : ℝ := ((p - 1) * γ - 1)⁻¹
    (1 + t) ^ γ * ‖∫ s in Set.Ioc 0 t,
        (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.1‖ ≤ A * K_inf ∧
      ‖∫ s in Set.Ioc 0 t,
        (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.2‖ ≤ A * K_1 := by
  intro γ K_inf K_1
  have hγ : 0 < γ := by positivity
  have hp1 : 1 < p := lt_trans (fujitaExponent_gt_one hm hα₀) hp
  have hpγ1 : 1 < (p - 1) * γ := by
    have h := (gt_fujitaExponent_iff hm hα₀).mp hp; rwa [mul_div_assoc] at h
  have hpγ : γ + 1 < p * γ := by nlinarith
  have hpγ_gt1 : 1 < p * γ := by linarith
  have hG0 := fractionalHeatKernel_nonneg m hα₀ hα₁ one_pos 0
  let S_C0 := fractionalHeatC0Semigroup m hα₀ hα₁
  let S_L1 := fractionalHeatL1Semigroup m hα₀ hα₁
  let f₁ : ℝ → C₀(EuclideanSpace ℝ (Fin m), ℝ) := fun s ↦ S_C0.realOperator (t - s) (G s).1.1
  let f₂ : ℝ → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    fun s ↦ S_L1.realOperator (t - s) (G s).1.2
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 t) :=
    S_C0.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((continuous_fst.comp (continuous_subtype_val.comp hG_cont)).continuousOn)
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 t) :=
    S_L1.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((continuous_snd.comp (continuous_subtype_val.comp hG_cont)).continuousOn)
  have hf₁_bd_inf : ∀ s ∈ Set.Icc 0 t, ‖f₁ s‖ ≤ A * (1 + s) ^ (-(p * γ)) := fun s hs ↦
    ((S_C0.realOperator (t - s)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_fractionalHeatC0Semigroup_le m hα₀ hα₁ _)
        (norm_nonneg _)).trans (by rw [one_mul]; exact hG_inf s hs))
  have hf₁_bd_l1 : ∀ s, 0 ≤ s → s < t → ‖f₁ s‖ ≤
      fractionalHeatKernel m α 1 0 * (t - s) ^ (-γ) * ‖(G s).1.2‖ := fun s _ hst ↦ by
    have hts : 0 < t - s := sub_pos.mpr hst
    have hG_ae : ((G s).1.1 : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume] ((G s).1.2 : _ → ℝ) :=
      (mem_L1CapC0_iff volume _).mp (G s).2
    have hG_int : Integrable ((G s).1.1 : EuclideanSpace ℝ (Fin m) → ℝ) :=
      (memLp_one_iff_integrable.mp (Lp.memLp (G s).1.2)).congr hG_ae.symm
    have hnorm_l1 : ∫ y, |(G s).1.1 y| = ‖(G s).1.2‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      exact integral_congr_ae (hG_ae.mono fun y hy ↦ by dsimp only; rw [← hy, Real.norm_eq_abs])
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hG0
      (Real.rpow_nonneg hts.le _)) (norm_nonneg _))).mpr fun x ↦ ?_
    rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs]
    change |S_C0.realOperator (t - s) (G s).1.1 x| ≤ _
    rw [fractionalHeatC0Semigroup_apply m hα₀ hα₁ (t - s)]
    split_ifs with hle
    · exact absurd hle hts.not_ge
    · refine (abs_fractionalHeatSemigroup_le m hα₀ hts hG_int x).trans_eq ?_
      rw [hnorm_l1, show -(m : ℝ) / (2 * α) = -γ by dsimp [γ]; ring]
  have hf₁_norm_int : IntervalIntegrable (fun s ↦ ‖f₁ s‖) volume 0 t :=
    (uIcc_of_le ht ▸ hf₁_cont).intervalIntegrable.norm
  have h1_rhs_cont : ContinuousOn (fun s : ℝ ↦ A * (1 + s) ^ (-(p * γ))) (Set.Icc 0 t) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (show 1 + s ≠ 0 by linarith [hs.1]))
  have h1_l1_rhs_cont : ContinuousOn (fun s : ℝ ↦ A * (1 + s) ^ (-((p - 1) * γ)))
      (Set.Icc 0 t) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun s hs ↦ Or.inl (show 1 + s ≠ 0 by linarith [hs.1]))
  have hint_inf : (1 + t) ^ γ * ‖∫ s in Set.Ioc 0 t, f₁ s‖ ≤ A * K_inf := by
    rw [← intervalIntegral.integral_of_le ht]
    have hnorm_le : ‖∫ s in (0 : ℝ)..t, f₁ s‖ ≤ ∫ s in (0 : ℝ)..t, ‖f₁ s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    rcases le_or_gt t 2 with ht2 | ht2
    · have h0t : ∫ s in (0 : ℝ)..t, ‖f₁ s‖ ≤ A * (p * γ - 1)⁻¹ :=
        calc ∫ s in (0 : ℝ)..t, ‖f₁ s‖
            ≤ ∫ s in (0 : ℝ)..t, A * (1 + s) ^ (-(p * γ)) :=
              intervalIntegral.integral_mono_on ht hf₁_norm_int
                (uIcc_of_le ht ▸ h1_rhs_cont).intervalIntegrable hf₁_bd_inf
          _ = A * ∫ s in (0 : ℝ)..t, (1 + s) ^ (-(p * γ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ A * (p * γ - 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (integral_one_add_rpow_neg_le_local hpγ_gt1 ht) hA
      have h3γ : (1 + t) ^ γ ≤ 3 ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ.le
      have hK_le : 3 ^ γ / (p * γ - 1) ≤ K_inf := by
        have hpos1 : 0 ≤ fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) := by positivity
        have hpos2 : 0 ≤ (2 : ℝ) ^ (p * γ) := by positivity
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hpos1) hpos2
      calc (1 + t) ^ γ * ‖∫ s in (0 : ℝ)..t, f₁ s‖
          ≤ 3 ^ γ * (A * (p * γ - 1)⁻¹) := mul_le_mul h3γ (hnorm_le.trans h0t)
            (norm_nonneg _) (by positivity)
        _ = A * (3 ^ γ / (p * γ - 1)) := by ring
        _ ≤ A * K_inf := mul_le_mul_of_nonneg_left hK_le hA
    · have hhalf_mem : t / 2 ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact ⟨by linarith, by linarith⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf₁_norm_int.mono_set (uIcc_subset_uIcc_left hhalf_mem))
        (hf₁_norm_int.mono_set (uIcc_subset_uIcc_right hhalf_mem))] at hnorm_le
      have hleft : (1 + t) ^ γ * ∫ s in (0 : ℝ)..(t / 2), ‖f₁ s‖ ≤
          A * (fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1)) := by
        set C_l : ℝ := fractionalHeatKernel m α 1 0 * 3 ^ γ * (1 + t) ^ (-γ) * A
        have hC_l : 0 ≤ C_l := by positivity
        have hmono : ∫ s in (0 : ℝ)..(t / 2), ‖f₁ s‖ ≤
            ∫ s in (0 : ℝ)..(t / 2), C_l * (1 + s) ^ (-((p - 1) * γ)) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hf₁_norm_int.mono_set (uIcc_subset_uIcc_left hhalf_mem)) ?_ fun s hs ↦ ?_
          · have hcont_sub : ContinuousOn (fun σ : ℝ ↦ C_l * (1 + σ) ^ (-((p - 1) * γ)))
                (Set.Icc 0 (t / 2)) :=
              continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
                fun σ hσ ↦ Or.inl (show 1 + σ ≠ 0 by linarith [hσ.1]))
            exact (uIcc_of_le (by linarith : 0 ≤ t / 2) ▸ hcont_sub).intervalIntegrable
          · have hts_gt : 0 < t - s := by linarith [hs.2]
            have hpow_ts : (t - s) ^ (-γ) ≤ 3 ^ γ * (1 + t) ^ (-γ) := by
              rw [show (t - s) ^ (-γ) = ((3 : ℝ)⁻¹ * (3 * (t - s))) ^ (-γ) by congr 1; ring,
                Real.mul_rpow (by positivity) (by linarith),
                Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
                (by linarith [hs.2] : 1 + t ≤ 3 * (t - s)) (by linarith)) (by positivity)
            calc ‖f₁ s‖ ≤ fractionalHeatKernel m α 1 0 * (t - s) ^ (-γ) * ‖(G s).1.2‖ :=
                  hf₁_bd_l1 s hs.1 (sub_pos.mp hts_gt)
              _ ≤ fractionalHeatKernel m α 1 0 * (3 ^ γ * (1 + t) ^ (-γ)) *
                    (A * (1 + s) ^ (-((p - 1) * γ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_ts hG0)
                    (hG_l1 s ⟨hs.1, hs.2.trans (by linarith)⟩) (norm_nonneg _) (by positivity)
              _ = C_l * (1 + s) ^ (-((p - 1) * γ)) := by dsimp [C_l]; ring
        have hI := integral_one_add_rpow_neg_le_local hpγ1 (by linarith : 0 ≤ t / 2)
        rw [intervalIntegral.integral_const_mul] at hmono
        have hwt : (1 + t) ^ γ * (1 + t) ^ (-γ) = 1 := by
          rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
        calc (1 + t) ^ γ * ∫ s in (0 : ℝ)..(t / 2), ‖f₁ s‖
            ≤ (1 + t) ^ γ * (C_l * ((p - 1) * γ - 1)⁻¹) :=
              mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hI hC_l))
                (by positivity)
          _ = A * (fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1)) *
                ((1 + t) ^ γ * (1 + t) ^ (-γ)) := by dsimp [C_l]; ring
          _ = A * (fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1)) := by rw [hwt, mul_one]
      have hright : (1 + t) ^ γ * ∫ s in (t / 2)..t, ‖f₁ s‖ ≤ A * 2 ^ (p * γ) := by
        have hmono : ∫ s in (t / 2)..t, ‖f₁ s‖ ≤
            ∫ _s in (t / 2)..t, (A * 2 ^ (p * γ) * (1 + t) ^ (-(p * γ))) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf₁_norm_int.mono_set (uIcc_subset_uIcc_right hhalf_mem)) intervalIntegrable_const
            fun s hs ↦ by
              have hsp : (1 + s) ^ (-(p * γ)) ≤ 2 ^ (p * γ) * (1 + t) ^ (-(p * γ)) :=
                (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.1])
                  (by linarith)).trans_eq (rpow_neg_div_two_local (by linarith))
              exact (hf₁_bd_inf s ⟨by linarith [hs.1], hs.2⟩).trans
                ((mul_le_mul_of_nonneg_left hsp hA).trans_eq (by ring))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : (t - t / 2) * (A * 2 ^ (p * γ) * (1 + t) ^ (-(p * γ))) ≤
            A * 2 ^ (p * γ) * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-(p * γ))) := by
          rw [Real.rpow_one]
          calc (t - t / 2) * (A * 2 ^ (p * γ) * (1 + t) ^ (-(p * γ)))
              ≤ (1 + t) * (A * 2 ^ (p * γ) * (1 + t) ^ (-(p * γ))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = _ := by ring
        have hwt : (1 + t) ^ γ * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-(p * γ))) ≤ 1 := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        calc (1 + t) ^ γ * ∫ s in (t / 2)..t, ‖f₁ s‖
            ≤ (1 + t) ^ γ * (A * 2 ^ (p * γ) * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-(p * γ)))) :=
              mul_le_mul_of_nonneg_left (hmono.trans hlen) (by positivity)
          _ = A * 2 ^ (p * γ) * ((1 + t) ^ γ * ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-(p * γ)))) := by
              ring
          _ ≤ A * 2 ^ (p * γ) * 1 := mul_le_mul_of_nonneg_left hwt (by positivity)
          _ = A * 2 ^ (p * γ) := mul_one _
      have hpos3 : 0 ≤ A * (3 ^ γ / (p * γ - 1)) := by positivity
      calc (1 + t) ^ γ * ‖∫ s in (0 : ℝ)..t, f₁ s‖
          ≤ (1 + t) ^ γ * (∫ s in (0 : ℝ)..(t / 2), ‖f₁ s‖) +
              (1 + t) ^ γ * (∫ s in (t / 2)..t, ‖f₁ s‖) := by
            nlinarith [mul_le_mul_of_nonneg_left hnorm_le
              (Real.rpow_nonneg (show 0 ≤ 1 + t by linarith) γ)]
        _ ≤ A * (fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1)) +
              A * 2 ^ (p * γ) := add_le_add hleft hright
        _ ≤ A * K_inf := by dsimp [K_inf]; linarith
  have hint_l1 : ‖∫ s in Set.Ioc 0 t, f₂ s‖ ≤ A * K_1 := by
    rw [← intervalIntegral.integral_of_le ht]
    have hf₂_int : IntervalIntegrable f₂ volume 0 t :=
      (uIcc_of_le ht ▸ hf₂_cont).intervalIntegrable
    calc ‖∫ s in (0 : ℝ)..t, f₂ s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖f₂ s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, A * (1 + s) ^ (-((p - 1) * γ)) :=
          intervalIntegral.integral_mono_on ht hf₂_int.norm
            (uIcc_of_le ht ▸ h1_l1_rhs_cont).intervalIntegrable fun s hs ↦
              ((S_L1.realOperator (t - s)).le_opNorm _).trans
                ((mul_le_mul_of_nonneg_right (norm_fractionalHeatL1Semigroup_le m hα₀ hα₁ _)
                  (norm_nonneg _)).trans (by rw [one_mul]; exact hG_l1 s hs))
      _ = A * ∫ s in (0 : ℝ)..t, (1 + s) ^ (-((p - 1) * γ)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ A * K_1 := mul_le_mul_of_nonneg_left
          (integral_one_add_rpow_neg_le_local hpγ1 ht) hA
  exact ⟨hint_inf, hint_l1⟩

private lemma l1CapC0_prod_mem (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (t : ℝ≥0)
    {q : C₀(EuclideanSpace ℝ (Fin m), ℝ) × Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hq : q ∈ (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule) :
    ((fractionalHeatC0Semigroup m hα₀ hα₁).prod (fractionalHeatL1Semigroup m hα₀ hα₁)) t q ∈
      (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule := by
  let S_C0 := fractionalHeatC0Semigroup m hα₀ hα₁
  let S_L1 := fractionalHeatL1Semigroup m hα₀ hα₁
  rw [ClosedSubmodule.mem_toSubmodule_iff, mem_L1CapC0_iff] at hq ⊢
  rcases (NNReal.coe_nonneg t).eq_or_lt with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.prod_apply] using hq
  · have hf_mem := memLp_one_iff_integrable.mpr
      ((memLp_one_iff_integrable.mp (Lp.memLp q.2)).congr hq.symm)
    have hq2 : q.2 = hf_mem.toLp (q.1 : EuclideanSpace ℝ (Fin m) → ℝ) :=
      Lp.ext (hq.symm.trans hf_mem.coeFn_toLp.symm)
    have h1 : ((S_C0.prod S_L1) t q).1 = S_C0.realOperator (t : ℝ) q.1 := by
      rw [S_C0.realOperator_def, Real.toNNReal_coe]
      exact congrArg Prod.fst
        (TauCeti.Semigroups.StronglyContinuousSemigroup.prod_apply_apply S_C0 S_L1 t q)
    have h2 : ((S_C0.prod S_L1) t q).2 = S_L1.realOperator (t : ℝ) q.2 := by
      rw [S_L1.realOperator_def, Real.toNNReal_coe]
      exact congrArg Prod.snd
        (TauCeti.Semigroups.StronglyContinuousSemigroup.prod_apply_apply S_C0 S_L1 t q)
    have hl_eq : (((S_C0.prod S_L1) t q).1 : EuclideanSpace ℝ (Fin m) → ℝ) =
        fractionalHeatSemigroup m α (t : ℝ) q.1 := by
      ext x; rw [h1, fractionalHeatC0Semigroup_apply m hα₀ hα₁ (t : ℝ)]
      split_ifs with hle
      · exact absurd hle ht_pos.not_ge
      · rfl
    rw [hl_eq, h2, hq2]
    exact (fractionalHeatL1Semigroup_ae_eq_convolution m hα₀ hα₁ ht_pos hf_mem).symm

private def scSemigroup (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule :=
  ((fractionalHeatC0Semigroup m hα₀ hα₁).prod (fractionalHeatL1Semigroup m hα₀ hα₁)).restrict
    (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule
    (fun t _ hq ↦ l1CapC0_prod_mem m hα₀ hα₁ t hq)

private lemma scSemigroup_realOperator_coe (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (r : ℝ) (z : (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule) :
    (((scSemigroup m hα₀ hα₁).realOperator r z :
        (L1CapC0 (EuclideanSpace ℝ (Fin m)) volume).toSubmodule) :
      C₀(EuclideanSpace ℝ (Fin m), ℝ) × Lp ℝ 1 (volume : Measure _)) =
      ((fractionalHeatC0Semigroup m hα₀ hα₁).realOperator r z.1.1,
        (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator r z.1.2) := by
  dsimp only [scSemigroup]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.coe_restrict_realOperator_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.prod_realOperator_apply]

private def scBall (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) (γ R : ℝ) : Set (Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) :=
  {v | (∀ t : Set.Ici (0 : ℝ), ((1 + (t : ℝ)) ^ (-γ) • (v t).1, (v t).2) ∈ L1CapC0 E μ) ∧
    (∀ t : Set.Ici (0 : ℝ), ∀ x : E, 0 ≤ (v t).1 x) ∧ ‖v‖ ≤ R}

private lemma isClosed_scBall (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) (γ R : ℝ) : IsClosed (scBall E μ γ R) := by
  let Cur := Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)
  have heval : ∀ t : Set.Ici (0 : ℝ), Continuous fun v : Cur ↦ v t := fun t ↦
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have h1 : IsClosed {v : Cur |
      ∀ t : Set.Ici (0 : ℝ), ((1 + (t : ℝ)) ^ (-γ) • (v t).1, (v t).2) ∈ L1CapC0 E μ} := by
    rw [show {v : Cur |
        ∀ t : Set.Ici (0 : ℝ), ((1 + (t : ℝ)) ^ (-γ) • (v t).1, (v t).2) ∈ L1CapC0 E μ} =
        ⋂ t : Set.Ici (0 : ℝ), (fun v : Cur ↦ ((1 + (t : ℝ)) ^ (-γ) • (v t).1, (v t).2)) ⁻¹'
          (L1CapC0 E μ : Set _) from by ext; simp]
    exact isClosed_iInter fun t ↦ (isClosed_L1CapC0 E μ).preimage
      (((continuous_const : Continuous fun _ : Cur ↦ (1 + (t : ℝ)) ^ (-γ)).smul
        (continuous_fst.comp (heval t))).prodMk (continuous_snd.comp (heval t)))
  have h2 : IsClosed {v : Cur | ∀ t : Set.Ici (0 : ℝ), ∀ x : E, 0 ≤ (v t).1 x} := by
    have hev : ∀ (t : Set.Ici (0 : ℝ)) (x : E),
        (fun v : Cur ↦ (v t).1 x) =
          (ZeroAtInftyContinuousMap.evalCLM ℝ x) ∘ Prod.fst ∘ fun v : Cur ↦ v t :=
      fun t x ↦ funext fun v ↦ (ZeroAtInftyContinuousMap.evalCLM_apply ℝ x (v t).1).symm
    rw [show {v : Cur | ∀ t : Set.Ici (0 : ℝ), ∀ x : E, 0 ≤ (v t).1 x} =
        ⋂ (t : Set.Ici (0 : ℝ)) (x : E), (fun v : Cur ↦ (v t).1 x) ⁻¹' Set.Ici 0 from by
      ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun x ↦ by
      rw [hev t x]
      exact (isClosed_Ici (a := (0 : ℝ))).preimage
        ((ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous.comp (continuous_fst.comp (heval t)))
  exact h1.inter (h2.inter (isClosed_le (continuous_norm (E := Cur)) continuous_const))

private def scU1 {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} (γ : ℝ)
    (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) (s : ℝ) : C₀(E, ℝ) :=
  (1 + max s 0) ^ (-γ) • (v ⟨max s 0, le_max_right s 0⟩).1

private def scU2 {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) (s : ℝ) : Lp ℝ 1 μ :=
  (v ⟨max s 0, le_max_right s 0⟩).2

private lemma continuous_scU1 {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    (γ : ℝ) (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) : Continuous (scU1 γ v) :=
  ((continuous_const.add (continuous_id.max continuous_const)).rpow_const fun s ↦
    Or.inl (show 1 + max s 0 ≠ 0 by linarith [le_max_right s 0])).smul
    (continuous_fst.comp (v.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)))

private lemma continuous_scU2 {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) : Continuous (scU2 v) :=
  continuous_snd.comp (v.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))

private lemma scU1_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    (γ : ℝ) (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) {s : ℝ} (hs : 0 ≤ s) :
    scU1 γ v s = (1 + s) ^ (-γ) • (v ⟨s, hs⟩).1 := by
  simp only [scU1, max_eq_left hs]

private lemma scU2_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    (v : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 μ)) {s : ℝ} (hs : 0 ≤ s) :
    scU2 v s = (v ⟨s, hs⟩).2 := by
  have hmk : (⟨max s 0, le_max_right s 0⟩ : Set.Ici (0 : ℝ)) = ⟨s, hs⟩ :=
    Subtype.ext (max_eq_left hs)
  simp only [scU2, hmk]

private lemma norm_scU1_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {γ R : ℝ} (v : scBall E μ γ R) (s : ℝ) :
    ‖scU1 γ v.1 s‖ ≤ R * (1 + max s 0) ^ (-γ) := by
  dsimp [scU1]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right s 0]) _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (((le_max_left _ _).trans (v.1.norm_coe_le_norm _)).trans v.2.2.2)
    (Real.rpow_nonneg (by linarith [le_max_right s 0]) _)

private lemma scU_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] {γ R : ℝ} (v : scBall E μ γ R) (s : ℝ) :
    (scU1 γ v.1 s : E → ℝ) =ᵐ[μ] (scU2 v.1 s : E → ℝ) :=
  (mem_L1CapC0_iff μ _).mp (v.2.1 ⟨max s 0, le_max_right s 0⟩)

private def scNonlin {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] {p : ℝ} (hp : 1 < p) (γ R : ℝ) (v : scBall E μ γ R)
    (s : ℝ) : L1CapC0 E μ :=
  ⟨(c0PosRpow (zero_lt_one.trans hp) (scU1 γ v.1 s),
    (memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp (scU_ae v s))).toLp
      (c0PosRpow (zero_lt_one.trans hp) (scU1 γ v.1 s))),
   by
     rw [mem_L1CapC0_iff]
     exact (memLp_one_iff_integrable.mpr
       (integrable_c0PosRpow_of_ae hp (scU_ae v s))).coeFn_toLp.symm⟩

private lemma continuous_scNonlin {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {p : ℝ} (hp : 1 < p)
    {γ R : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R) (v : scBall E μ γ R) :
    Continuous (scNonlin hp γ R v) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine Continuous.subtype_mk
    (Continuous.prodMk ((continuous_c0PosRpow hp).comp (continuous_scU1 γ v.1)) ?_) _
  rw [Metric.continuous_iff]; intro s₀ δ hδ
  have hM : 0 < p * R ^ (p - 1) + 1 := by positivity
  obtain ⟨η, hη, huη⟩ := Metric.continuousAt_iff.mp ((continuous_scU2 v.1).continuousAt (x := s₀))
    (δ / (p * R ^ (p - 1) + 1)) (div_pos hδ hM)
  refine ⟨η, hη, fun {s} hs ↦ ?_⟩
  let hs_int := memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp (scU_ae v s))
  let hs₀_int := memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp (scU_ae v s₀))
  change dist (hs_int.toLp (c0PosRpow hp0 (scU1 γ v.1 s)))
    (hs₀_int.toLp (c0PosRpow hp0 (scU1 γ v.1 s₀))) < δ
  rw [dist_eq_norm]
  have h1 : ‖scU1 γ v.1 s‖ ≤ R := (norm_scU1_le v s).trans (mul_le_of_le_one_right hR
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right s 0]) (neg_nonpos.mpr hγ)))
  have h2 : ‖scU1 γ v.1 s₀‖ ≤ R := (norm_scU1_le v s₀).trans (mul_le_of_le_one_right hR
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [le_max_right s₀ 0]) (neg_nonpos.mpr hγ)))
  have hpow : p * (max ‖scU1 γ v.1 s‖ ‖scU1 γ v.1 s₀‖) ^ (p - 1) ≤ p * R ^ (p - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _))
      (max_le h1 h2) (by linarith)) hp0.le
  calc ‖hs_int.toLp (c0PosRpow hp0 (scU1 γ v.1 s)) -
        hs₀_int.toLp (c0PosRpow hp0 (scU1 γ v.1 s₀))‖
      ≤ p * (max ‖scU1 γ v.1 s‖ ‖scU1 γ v.1 s₀‖) ^ (p - 1) * ‖scU2 v.1 s - scU2 v.1 s₀‖ :=
        norm_toLp_c0PosRpow_sub_le hp (scU_ae v s) (scU_ae v s₀)
    _ ≤ (p * R ^ (p - 1) + 1) * ‖scU2 v.1 s - scU2 v.1 s₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (p * R ^ (p - 1) + 1) * (δ / (p * R ^ (p - 1) + 1)) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using huη hs) hM
    _ = δ := mul_div_cancel₀ δ hM.ne'

private lemma scDuhamel_proj (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {F : ℝ → L1CapC0 (EuclideanSpace ℝ (Fin m)) volume} (hF : Continuous F)
    (u₀_Z : L1CapC0 (EuclideanSpace ℝ (Fin m)) volume) (t : ℝ) :
    ((scSemigroup m hα₀ hα₁).duhamel F u₀_Z t).1.1 =
      (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u₀_Z.1.1 +
        ∫ s in Set.Ioc 0 t,
          (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s) (F s).1.1 ∧
    ((scSemigroup m hα₀ hα₁).duhamel F u₀_Z t).1.2 =
      (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t u₀_Z.1.2 +
        ∫ s in Set.Ioc 0 t,
          (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s) (F s).1.2 := by
  let Z := L1CapC0 (EuclideanSpace ℝ (Fin m)) (volume : Measure (EuclideanSpace ℝ (Fin m)))
  let W : Submodule ℝ (C₀(EuclideanSpace ℝ (Fin m), ℝ) × Lp ℝ 1 (volume : Measure _)) :=
    Z.toSubmodule
  let S_Z : TauCeti.Semigroups.StronglyContinuousSemigroup W := scSemigroup m hα₀ hα₁
  let F_W : ℝ → W := fun s ↦ F s
  let u₀_W : W := u₀_Z
  have hF_W : Continuous F_W := hF
  have : CompleteSpace W := Z.isClosed.completeSpace_coe
  let π₁ : W →L[ℝ] C₀(EuclideanSpace ℝ (Fin m), ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp W.subtypeL
  let π₂ : W →L[ℝ] Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    (ContinuousLinearMap.snd ℝ _ _).comp W.subtypeL
  have hint : IntegrableOn (fun s ↦ S_Z.realOperator (t - s) (F_W s)) (Set.Ioc 0 t) volume :=
    ((S_Z.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hF_W.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 := congrArg π₁
    (TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply S_Z F_W u₀_W t)
  have h2 := congrArg π₂
    (TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply S_Z F_W u₀_W t)
  rw [map_add, ← π₁.integral_comp_comm hint] at h1
  rw [map_add, ← π₂.integral_comp_comm hint] at h2
  have hπ1 : ∀ r (z : W),
      π₁ (S_Z.realOperator r z) = (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator r z.1.1 :=
    fun r z ↦ by
      simp only [π₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact congrArg Prod.fst (scSemigroup_realOperator_coe m hα₀ hα₁ r z)
  have hπ2 : ∀ r (z : W),
      π₂ (S_Z.realOperator r z) = (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator r z.1.2 :=
    fun r z ↦ by
      simp only [π₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact congrArg Prod.snd (scSemigroup_realOperator_coe m hα₀ hα₁ r z)
  simp_rw [hπ1, hπ2] at h1 h2; exact ⟨h1, h2⟩


private lemma scDuhamel_lin_bound (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (u₀ : C₀(EuclideanSpace ℝ (Fin m), ℝ)) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_int : Integrable (u₀ : _ → ℝ)) {γ ε R : ℝ} (hγ : 0 < γ)
    (hγ_eq : γ = (m : ℝ) / (2 * α)) (hε_eq : ε = (∫ x, u₀ x) + ‖u₀‖)
    (hR_eq : R = 2 * (2 ^ γ * max 1 (fractionalHeatKernel m α 1 0)) * ε)
    {u₀_L1 : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu₀_L1_norm : ‖u₀_L1‖ = ∫ x, u₀ x) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ γ * ‖(fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u₀‖ ≤ R / 2 ∧
      ‖(fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t u₀_L1‖ ≤ R / 2 := by
  set S_C0 := fractionalHeatC0Semigroup m hα₀ hα₁
  set S_L1 := fractionalHeatL1Semigroup m hα₀ hα₁
  set C_lin : ℝ := 2 ^ γ * max 1 (fractionalHeatKernel m α 1 0)
  have hG0 := fractionalHeatKernel_nonneg m hα₀ hα₁ one_pos 0
  have hC_lin : 1 ≤ C_lin :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hγ.le) (le_max_left _ _)
  have hu₀_int_nn : 0 ≤ ∫ x, u₀ x := integral_nonneg hu₀_nn
  have hε_nn : 0 ≤ ε := by rw [hε_eq]; exact add_nonneg hu₀_int_nn (norm_nonneg u₀)
  refine ⟨?_, ?_⟩
  · rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : ‖S_C0.realOperator t u₀‖ ≤ ‖u₀‖ :=
        ((S_C0.realOperator t).le_opNorm u₀).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_fractionalHeatC0Semigroup_le m hα₀ hα₁ t))
      have h2 : (1 + t) ^ γ ≤ 2 ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ.le
      have h3 : ‖u₀‖ ≤ max 1 (fractionalHeatKernel m α 1 0) * ε :=
        (show ‖u₀‖ ≤ ε by rw [hε_eq]; linarith).trans
          (le_mul_of_one_le_left hε_nn (le_max_left _ _))
      calc (1 + t) ^ γ * ‖S_C0.realOperator t u₀‖ ≤ 2 ^ γ * ‖u₀‖ :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ ≤ 2 ^ γ * (max 1 (fractionalHeatKernel m α 1 0) * ε) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) γ).le
        _ = R / 2 := by rw [hR_eq]; ring
    · have h1 : ‖S_C0.realOperator t u₀‖ ≤
          fractionalHeatKernel m α 1 0 * t ^ (-γ) * ∫ x, u₀ x := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hG0
          (Real.rpow_nonneg ht _)) hu₀_int_nn)).mpr fun x ↦ ?_
        rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs]
        change |S_C0.realOperator t u₀ x| ≤ _
        rw [fractionalHeatC0Semigroup_apply m hα₀ hα₁ t]; split_ifs with hle
        · exact absurd hle (zero_lt_one.trans ht1).not_ge
        · exact (abs_fractionalHeatSemigroup_le m hα₀ (by linarith) hu₀_int x).trans_eq (by
            rw [show -(m : ℝ) / (2 * α) = -γ by rw [hγ_eq]; ring]
            congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ abs_of_nonneg (hu₀_nn y)))
      have htp : t ^ (-γ) ≤ 2 ^ γ * (1 + t) ^ (-γ) := by
        rw [show t ^ (-γ) = ((2 : ℝ)⁻¹ * (2 * t)) ^ (-γ) by congr 1; ring,
          Real.mul_rpow (by positivity) (by linarith),
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) (by positivity)
      have hwt : (1 + t) ^ γ * (1 + t) ^ (-γ) = 1 := by
        rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      have hC' : fractionalHeatKernel m α 1 0 * 2 ^ γ * (∫ x, u₀ x) ≤ C_lin * ε := by
        have hint_le : ∫ x, u₀ x ≤ ε := by rw [hε_eq]; linarith [norm_nonneg u₀]
        calc fractionalHeatKernel m α 1 0 * 2 ^ γ * ∫ x, u₀ x
            ≤ max 1 (fractionalHeatKernel m α 1 0) * 2 ^ γ * ε :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                hint_le hu₀_int_nn (by positivity)
          _ = C_lin * ε := by dsimp [C_lin]; ring
      calc (1 + t) ^ γ * ‖S_C0.realOperator t u₀‖
          ≤ (1 + t) ^ γ * (fractionalHeatKernel m α 1 0 * (2 ^ γ * (1 + t) ^ (-γ)) *
              ∫ x, u₀ x) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htp hG0) hu₀_int_nn)) (by positivity)
        _ = fractionalHeatKernel m α 1 0 * 2 ^ γ * (∫ x, u₀ x) *
              ((1 + t) ^ γ * (1 + t) ^ (-γ)) := by ring
        _ = fractionalHeatKernel m α 1 0 * 2 ^ γ * ∫ x, u₀ x := by rw [hwt, mul_one]
        _ ≤ R / 2 := hC'.trans_eq (by rw [hR_eq]; dsimp [C_lin]; ring)
  · calc ‖S_L1.realOperator t u₀_L1‖
        ≤ ‖S_L1.realOperator t‖ * ‖u₀_L1‖ := (S_L1.realOperator t).le_opNorm _
      _ ≤ 1 * ‖u₀_L1‖ := mul_le_mul_of_nonneg_right
          (norm_fractionalHeatL1Semigroup_le m hα₀ hα₁ t) (norm_nonneg _)
      _ = ∫ x, u₀ x := by rw [one_mul, hu₀_L1_norm]
      _ ≤ C_lin * ε :=
          ((one_mul (∫ x, u₀ x)).symm.trans_le
            (mul_le_mul hC_lin (show ∫ x, u₀ x ≤ ε by rw [hε_eq]; linarith [norm_nonneg u₀])
              hu₀_int_nn (by positivity)))
      _ = R / 2 := by rw [hR_eq]; dsimp [C_lin]; ring

private lemma scNonlin_sub_inf_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {p γ R : ℝ} (hp1 : 1 < p) (hR : 0 ≤ R)
    (v w : scBall E μ γ R) {t s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖(scNonlin hp1 γ R v s - scNonlin hp1 γ R w s).1.1‖ ≤
      p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-(p * γ)) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  have hpow_max : (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1) ≤
      R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ)) := by
    have hv_s := (norm_scU1_le v s).trans_eq (by rw [max_eq_left hs.1])
    have hw_s := (norm_scU1_le w s).trans_eq (by rw [max_eq_left hs.1])
    calc (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1)
        ≤ (R * (1 + s) ^ (-γ)) ^ (p - 1) := Real.rpow_le_rpow
          (le_max_of_le_left (norm_nonneg _)) (max_le hv_s hw_s) (by linarith)
      _ = R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ)) := by
          rw [Real.mul_rpow hR (Real.rpow_nonneg (by linarith [hs.1]) _),
            ← Real.rpow_mul (by linarith [hs.1])]; congr 2; ring
  have hu1_diff : ‖scU1 γ v.1 s - scU1 γ w.1 s‖ ≤ ‖v.1 - w.1‖ * (1 + s) ^ (-γ) := by
    rw [scU1_eq γ v.1 hs.1, scU1_eq γ w.1 hs.1, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _), mul_comm]
    have hvw : ‖(v.1 ⟨s, hs.1⟩).1 - (w.1 ⟨s, hs.1⟩).1‖ ≤ ‖v.1 - w.1‖ :=
      (le_max_left _ _).trans ((v.1 - w.1).norm_coe_le_norm ⟨s, hs.1⟩)
    exact mul_le_mul_of_nonneg_right hvw (Real.rpow_nonneg (by linarith [hs.1]) _)
  have hcomb : (1 + s) ^ (-((p - 1) * γ)) * (1 + s) ^ (-γ) = (1 + s) ^ (-(p * γ)) := by
    rw [← Real.rpow_add (by linarith [hs.1])]; congr 1; ring
  have hmul_nn : 0 ≤ p * (R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) :=
    mul_nonneg hp0 (mul_nonneg (Real.rpow_nonneg hR _)
      (Real.rpow_nonneg (by linarith [hs.1]) _))
  calc ‖(scNonlin hp1 γ R v s - scNonlin hp1 γ R w s).1.1‖
      ≤ p * (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1) *
          ‖scU1 γ v.1 s - scU1 γ w.1 s‖ :=
        norm_c0PosRpow_sub_le hp1 (scU1 γ v.1 s) (scU1 γ w.1 s)
    _ ≤ p * (R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) *
          (‖v.1 - w.1‖ * (1 + s) ^ (-γ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_max hp0) hu1_diff (norm_nonneg _) hmul_nn
    _ = p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-(p * γ)) := by rw [← hcomb]; ring

private lemma scNonlin_sub_l1_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {p γ R : ℝ} (hp1 : 1 < p) (hR : 0 ≤ R)
    (v w : scBall E μ γ R) {t s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖(scNonlin hp1 γ R v s - scNonlin hp1 γ R w s).1.2‖ ≤
      p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-((p - 1) * γ)) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  have hpow_max : (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1) ≤
      R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ)) := by
    have hv_s := (norm_scU1_le v s).trans_eq (by rw [max_eq_left hs.1])
    have hw_s := (norm_scU1_le w s).trans_eq (by rw [max_eq_left hs.1])
    calc (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1)
        ≤ (R * (1 + s) ^ (-γ)) ^ (p - 1) := Real.rpow_le_rpow
          (le_max_of_le_left (norm_nonneg _)) (max_le hv_s hw_s) (by linarith)
      _ = R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ)) := by
          rw [Real.mul_rpow hR (Real.rpow_nonneg (by linarith [hs.1]) _),
            ← Real.rpow_mul (by linarith [hs.1])]; congr 2; ring
  have hu2_diff : ‖scU2 v.1 s - scU2 w.1 s‖ ≤ ‖v.1 - w.1‖ := by
    rw [scU2_eq v.1 hs.1, scU2_eq w.1 hs.1]
    exact (le_max_right _ _).trans ((v.1 - w.1).norm_coe_le_norm ⟨s, hs.1⟩)
  have hmul_nn : 0 ≤ p * (R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) :=
    mul_nonneg hp0 (mul_nonneg (Real.rpow_nonneg hR _)
      (Real.rpow_nonneg (by linarith [hs.1]) _))
  calc ‖(scNonlin hp1 γ R v s - scNonlin hp1 γ R w s).1.2‖
      ≤ p * (max ‖scU1 γ v.1 s‖ ‖scU1 γ w.1 s‖) ^ (p - 1) * ‖scU2 v.1 s - scU2 w.1 s‖ :=
        norm_toLp_c0PosRpow_sub_le hp1 (scU_ae v s) (scU_ae w s)
    _ ≤ p * (R ^ (p - 1) * (1 + s) ^ (-((p - 1) * γ))) * ‖v.1 - w.1‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_max hp0) hu2_diff (norm_nonneg _) hmul_nn
    _ = p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-((p - 1) * γ)) := by ring

private lemma scDuhamel_lip_bound (m : ℕ) {α p : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hp : fujitaExponent m α < p) {γ R : ℝ} (hγ_eq : γ = (m : ℝ) / (2 * α)) (hR_nn : 0 ≤ R)
    {u₀ : C₀(EuclideanSpace ℝ (Fin m), ℝ)} {u₀_L1 : Lp ℝ 1 (volume : Measure _)}
    (hK_small : p * max
      (3 ^ γ / (p * γ - 1) +
        fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) + 2 ^ (p * γ))
      (((p - 1) * γ - 1)⁻¹) * R ^ (p - 1) ≤ 1 / 2)
    (v w : scBall (EuclideanSpace ℝ (Fin m)) volume γ R) {t : ℝ} (ht : 0 ≤ t)
    {d1v d1w : C₀(EuclideanSpace ℝ (Fin m), ℝ)}
    {d2v d2w : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    {hp1 : 1 < p}
    (hv1 : d1v = (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u₀ +
      ∫ s in Set.Ioc 0 t, (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s)
        (scNonlin hp1 γ R v s).1.1)
    (hw1 : d1w = (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u₀ +
      ∫ s in Set.Ioc 0 t, (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s)
        (scNonlin hp1 γ R w s).1.1)
    (hv2 : d2v = (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t u₀_L1 +
      ∫ s in Set.Ioc 0 t, (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s)
        (scNonlin hp1 γ R v s).1.2)
    (hw2 : d2w = (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t u₀_L1 +
      ∫ s in Set.Ioc 0 t, (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s)
        (scNonlin hp1 γ R w s).1.2) :
    (1 + t) ^ γ * ‖d1v - d1w‖ ≤ (1 / 2) * ‖v.1 - w.1‖ ∧
      ‖d2v - d2w‖ ≤ (1 / 2) * ‖v.1 - w.1‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hγ : 0 ≤ γ := by rw [hγ_eq]; positivity
  have hcont_v := continuous_scNonlin hp1 hγ hR_nn v
  have hcont_w := continuous_scNonlin hp1 hγ hR_nn w
  have hint_sc : ∀ z : scBall _ volume γ R, Continuous (scNonlin hp1 γ R z) →
      IntegrableOn (fun s ↦
        (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s) (scNonlin hp1 γ R z s).1.1)
        (Set.Ioc 0 t) volume := fun z hz ↦
    (((fractionalHeatC0Semigroup m hα₀ hα₁).continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (continuous_fst.comp (continuous_subtype_val.comp hz)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_l1 : ∀ z : scBall _ volume γ R, Continuous (scNonlin hp1 γ R z) →
      IntegrableOn (fun s ↦
        (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s) (scNonlin hp1 γ R z s).1.2)
        (Set.Ioc 0 t) volume := fun z hz ↦
    (((fractionalHeatL1Semigroup m hα₀ hα₁).continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (continuous_snd.comp (continuous_subtype_val.comp hz)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  let G : ℝ → L1CapC0 (EuclideanSpace ℝ (Fin m)) volume :=
    fun s ↦ scNonlin hp1 γ R v s - scNonlin hp1 γ R w s
  have hG_cont : Continuous G := hcont_v.sub hcont_w
  have hdiff1 : d1v - d1w = ∫ s in Set.Ioc 0 t,
      (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.1 := by
    rw [hv1, hw1, add_sub_add_left_eq_sub, ← integral_sub (hint_sc v hcont_v) (hint_sc w hcont_w)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (map_sub _ _ _).symm
  have hdiff2 : d2v - d2w = ∫ s in Set.Ioc 0 t,
      (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.2 := by
    rw [hv2, hw2, add_sub_add_left_eq_sub, ← integral_sub (hint_l1 v hcont_v) (hint_l1 w hcont_w)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (map_sub _ _ _).symm
  have hbd := norm_fractionalHeatProd_duhamel_le m hm hα₀ hα₁ hp
    (A := p * R ^ (p - 1) * ‖v.1 - w.1‖) (by positivity) ht hG_cont
    (fun s hs ↦ (scNonlin_sub_inf_le hp1 hR_nn v w hs).trans_eq
      (congrArg (fun x ↦ p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-(p * x))) hγ_eq))
    (fun s hs ↦ (scNonlin_sub_l1_le hp1 hR_nn v w hs).trans_eq
      (congrArg (fun x ↦ p * R ^ (p - 1) * ‖v.1 - w.1‖ * (1 + s) ^ (-((p - 1) * x))) hγ_eq))
  let K_inf : ℝ := 3 ^ γ / (p * γ - 1) +
    fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) + 2 ^ (p * γ)
  let K_1 : ℝ := ((p - 1) * γ - 1)⁻¹
  have hKinf_eq : 3 ^ ((m : ℝ) / (2 * α)) / (p * ((m : ℝ) / (2 * α)) - 1) +
      fractionalHeatKernel m α 1 0 * 3 ^ ((m : ℝ) / (2 * α)) /
        ((p - 1) * ((m : ℝ) / (2 * α)) - 1) + 2 ^ (p * ((m : ℝ) / (2 * α))) = K_inf := by
    dsimp only [K_inf]; rw [hγ_eq]
  have hK1_eq : ((p - 1) * ((m : ℝ) / (2 * α)) - 1)⁻¹ = K_1 := by
    dsimp only [K_1]; rw [hγ_eq]
  have hk1 : p * R ^ (p - 1) * K_inf ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hp0.le)
      (Real.rpow_nonneg hR_nn _)).trans' (by rw [mul_right_comm]) |>.trans hK_small
  have hk2 : p * R ^ (p - 1) * K_1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hp0.le)
      (Real.rpow_nonneg hR_nn _)).trans' (by rw [mul_right_comm]) |>.trans hK_small
  refine ⟨?_, ?_⟩
  · calc (1 + t) ^ γ * ‖d1v - d1w‖
        = (1 + t) ^ ((m : ℝ) / (2 * α)) * ‖∫ s in Set.Ioc 0 t,
            (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.1‖ := by
          rw [hdiff1, hγ_eq]
      _ ≤ p * R ^ (p - 1) * ‖v.1 - w.1‖ * K_inf := hbd.1.trans_eq (by rw [hKinf_eq])
      _ = (p * R ^ (p - 1) * K_inf) * ‖v.1 - w.1‖ := by ring
      _ ≤ (1 / 2) * ‖v.1 - w.1‖ := mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
  · calc ‖d2v - d2w‖
        = ‖∫ s in Set.Ioc 0 t,
            (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator (t - s) (G s).1.2‖ := by
          rw [hdiff2]
      _ ≤ p * R ^ (p - 1) * ‖v.1 - w.1‖ * K_1 := hbd.2.trans_eq (by rw [hK1_eq])
      _ = (p * R ^ (p - 1) * K_1) * ‖v.1 - w.1‖ := by ring
      _ ≤ (1 / 2) * ‖v.1 - w.1‖ := mul_le_mul_of_nonneg_right hk2 (norm_nonneg _)

/-- **Supercritical small-data global existence directly for `IsFractionalHeatDuhamelSolution`**:
for `0 < m`, `0 < α ≤ 1`, and `fujitaExponent m α < p`, there exist `ε₀ > 0` and `C > 0` such that
every nonnegative `u₀ ∈ C₀(ℝ^m, ℝ) ∩ L¹(ℝ^m)` with `(∫ x, u₀ x) + ‖u₀‖ ≤ ε₀` yields a global
nonnegative Duhamel mild solution `u` satisfying `‖u t‖ ≤ C * ((∫ x, u₀ x) + ‖u₀‖) * (1 + t)^{-γ}`
and `Integrable (u t)` for all `t ≥ 0`. -/
theorem exists_fractionalHeat_supercritical_global (m : ℕ) {α p : ℝ} (hm : 0 < m)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : fujitaExponent m α < p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ u₀ : C₀(EuclideanSpace ℝ (Fin m), ℝ),
      (∀ x, 0 ≤ u₀ x) → Integrable (u₀ : EuclideanSpace ℝ (Fin m) → ℝ) →
      (∫ x, u₀ x) + ‖u₀‖ ≤ ε₀ →
      ∃ u : ℝ → EuclideanSpace ℝ (Fin m) →ᵇ ℝ,
        (∀ T ≥ 0, IsFractionalHeatDuhamelSolution m α p u₀.toBCF T u) ∧
        (∀ t ≥ 0, ‖u t‖ ≤ C * ((∫ x, u₀ x) + ‖u₀‖) * (1 + t) ^ (-(m : ℝ) / (2 * α))) ∧
        (∀ t ≥ 0, Integrable (u t : EuclideanSpace ℝ (Fin m) → ℝ)) := by
  let E := EuclideanSpace ℝ (Fin m)
  set γ : ℝ := (m : ℝ) / (2 * α)
  have hγ : 0 < γ := by positivity
  have hp1 : 1 < p := lt_trans (fujitaExponent_gt_one hm hα₀) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hG0 := fractionalHeatKernel_nonneg m hα₀ hα₁ one_pos 0
  set C_lin : ℝ := 2 ^ γ * max 1 (fractionalHeatKernel m α 1 0)
  have hC_lin : 1 ≤ C_lin :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hγ.le) (le_max_left _ _)
  set K_inf : ℝ := 3 ^ γ / (p * γ - 1) +
    fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) + 2 ^ (p * γ)
  set K_1 : ℝ := ((p - 1) * γ - 1)⁻¹
  set K_nl : ℝ := p * max K_inf K_1
  have hpγ1 : 1 < (p - 1) * γ := by
    have h := (gt_fujitaExponent_iff hm hα₀).mp hp; rwa [mul_div_assoc] at h
  have hpγ : γ + 1 < p * γ := by nlinarith
  have hpγ_gt1 : 1 < p * γ := by linarith
  have hK_inf_pos : 0 < K_inf := by
    have h1 : 0 < 3 ^ γ / (p * γ - 1) := by positivity
    have h2 : 0 ≤ fractionalHeatKernel m α 1 0 * 3 ^ γ / ((p - 1) * γ - 1) := by positivity
    have h3 : 0 < (2 : ℝ) ^ (p * γ) := by positivity
    linarith
  have hK_nl_pos : 0 < K_nl := mul_pos hp0 (lt_of_lt_of_le hK_inf_pos (le_max_left _ _))
  set R₀ : ℝ := (1 / (2 * K_nl)) ^ ((p - 1)⁻¹)
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (by positivity) _
  set ε₀ : ℝ := R₀ / (2 * C_lin)
  refine ⟨ε₀, div_pos hR₀_pos (by positivity), 2 * C_lin, by positivity,
    fun u₀ hu₀_nn hu₀_int hε_le ↦ ?_⟩
  let S_C0 := fractionalHeatC0Semigroup m hα₀ hα₁
  let S_L1 := fractionalHeatL1Semigroup m hα₀ hα₁
  let Z := L1CapC0 E (volume : Measure E)
  have : CompleteSpace Z.toSubmodule := Z.isClosed.completeSpace_coe
  let S_Z := scSemigroup m hα₀ hα₁
  let u₀_mem := memLp_one_iff_integrable.mpr hu₀_int
  let u₀_L1 : Lp ℝ 1 (volume : Measure E) := u₀_mem.toLp u₀
  have hu₀_mem : (u₀, u₀_L1) ∈ Z := by
    rw [mem_L1CapC0_iff]; exact u₀_mem.coeFn_toLp.symm
  let u₀_Z : Z := ⟨(u₀, u₀_L1), hu₀_mem⟩
  have hu₀_L1_norm : ‖u₀_L1‖ = ∫ x, u₀ x := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact integral_congr_ae (u₀_mem.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_of_nonneg (hu₀_nn x)])
  set ε : ℝ := (∫ x, u₀ x) + ‖u₀‖
  set R : ℝ := 2 * C_lin * ε
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
    (add_nonneg (integral_nonneg hu₀_nn) (norm_nonneg u₀))
  have hR_le : R ≤ R₀ := calc
    R = 2 * C_lin * ε := rfl
    _ ≤ 2 * C_lin * ε₀ := mul_le_mul_of_nonneg_left hε_le (by positivity)
    _ = R₀ := by dsimp [ε₀]; field_simp [show (0 : ℝ) < C_lin by linarith]
  have hK_small : K_nl * R ^ (p - 1) ≤ 1 / 2 := calc
    K_nl * R ^ (p - 1) ≤ K_nl * R₀ ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR_nn hR_le (by linarith)) hK_nl_pos.le
    _ = K_nl * (1 / (2 * K_nl)) := by
      congr 1; dsimp [R₀]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    _ = 1 / 2 := by field_simp [hK_nl_pos.ne']
  let B := scBall E (volume : Measure E) γ R
  have : CompleteSpace B := (isClosed_scBall E volume γ R).completeSpace_coe
  let D : B → ℝ → Z := fun v t ↦ S_Z.duhamel (scNonlin hp1 γ R v) u₀_Z t
  have hint_sc : ∀ v : B, ∀ {t : ℝ}, 0 ≤ t → IntegrableOn
      (fun s ↦ S_C0.realOperator (t - s) (scNonlin hp1 γ R v s).1.1) (Set.Ioc 0 t) volume :=
    fun v t _ ↦ ((S_C0.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_scNonlin hp1 hγ.le hR_nn v))).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hD_proj : ∀ v : B, ∀ {t : ℝ}, 0 ≤ t →
      (D v t).1.1 = S_C0.realOperator t u₀ +
        ∫ s in Set.Ioc 0 t, S_C0.realOperator (t - s) (scNonlin hp1 γ R v s).1.1 ∧
      (D v t).1.2 = S_L1.realOperator t u₀_L1 +
        ∫ s in Set.Ioc 0 t, S_L1.realOperator (t - s) (scNonlin hp1 γ R v s).1.2 :=
    fun v t _ ↦ scDuhamel_proj m hα₀ hα₁ (continuous_scNonlin hp1 hγ.le hR_nn v) u₀_Z t
  have hD_lin : ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ γ * ‖S_C0.realOperator t u₀‖ ≤ R / 2 ∧ ‖S_L1.realOperator t u₀_L1‖ ≤ R / 2 :=
    fun _ ht ↦ scDuhamel_lin_bound m hα₀ hα₁ u₀ hu₀_nn hu₀_int hγ rfl rfl rfl hu₀_L1_norm ht
  have hD_lip : ∀ v w : B, ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ γ * ‖(D v t).1.1 - (D w t).1.1‖ ≤ (1 / 2) * ‖v.1 - w.1‖ ∧
      ‖(D v t).1.2 - (D w t).1.2‖ ≤ (1 / 2) * ‖v.1 - w.1‖ :=
    fun v w _ ht ↦ scDuhamel_lip_bound m hm hα₀ hα₁ hp rfl hR_nn hK_small v w ht
      (hD_proj v ht).1 (hD_proj w ht).1 (hD_proj v ht).2 (hD_proj w ht).2
  have h0_mem : (0 : Set.Ici (0 : ℝ) →ᵇ (C₀(E, ℝ) × Lp ℝ 1 (volume : Measure E))) ∈ B :=
    ⟨fun _ ↦ by
      rw [FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
        smul_zero, mem_L1CapC0_iff]
      exact (Lp.coeFn_zero ℝ 1 (volume : Measure E)).mono fun _ hx ↦ hx.symm,
      fun _ _ ↦ le_rfl, by simpa using hR_nn⟩
  let v0 : B := ⟨0, h0_mem⟩
  have hD_v0 : ∀ t : ℝ, 0 ≤ t → (D v0 t).1.1 = S_C0.realOperator t u₀ ∧
      (D v0 t).1.2 = S_L1.realOperator t u₀_L1 := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hD_proj v0 ht
    have hF0_1 : ∀ s, (scNonlin hp1 γ R v0 s).1.1 = 0 := fun s ↦ by
      ext y
      change (max (scU1 γ v0.1 s y) 0) ^ p = 0
      simp [scU1, v0, Real.zero_rpow hp0.ne']
    have hF0_2 : ∀ s, (scNonlin hp1 γ R v0 s).1.2 = 0 := fun s ↦ Lp.ext <|
      (memLp_one_iff_integrable.mpr (integrable_c0PosRpow_of_ae hp1 (scU_ae v0 s))).coeFn_toLp.trans
        (by
          filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure E)] with y hy
          rw [hy]; exact congrFun (congrArg DFunLike.coe (hF0_1 s)) y)
    simp_rw [hF0_1, hF0_2, map_zero, integral_zero, add_zero] at h1 h2; exact ⟨h1, h2⟩
  let rawΦ : B → Set.Ici (0 : ℝ) → (C₀(E, ℝ) × Lp ℝ 1 (volume : Measure E)) := fun v t ↦
    ((1 + (t : ℝ)) ^ γ • (D v (t : ℝ)).1.1, (D v (t : ℝ)).1.2)
  have hrawΦ_cont : ∀ v : B, Continuous (rawΦ v) := fun v ↦ by
    have hD_sub : Continuous (fun t : Set.Ici (0 : ℝ) ↦ D v (t : ℝ)) :=
      (S_Z.continuousOn_duhamel (continuous_scNonlin hp1 hγ.le hR_nn v).continuousOn
        u₀_Z).comp_continuous continuous_subtype_val fun t ↦ t.2
    refine Continuous.prodMk (((continuous_const.add continuous_subtype_val).rpow_const fun t ↦
      Or.inl (show 1 + (t : ℝ) ≠ 0 by linarith [mem_Ici.mp t.2])).smul
      (continuous_fst.comp (continuous_subtype_val.comp hD_sub)))
      (continuous_snd.comp (continuous_subtype_val.comp hD_sub))
  have hrawΦ_bd : ∀ v : B, ∀ t : Set.Ici (0 : ℝ), ‖rawΦ v t‖ ≤ R := fun v t ↦ by
    obtain ⟨h1, h2⟩ := hD_lip v v0 (t : ℝ) t.2
    obtain ⟨hl1, hl2⟩ := hD_lin (t : ℝ) t.2
    obtain ⟨hz1, hz2⟩ := hD_v0 (t : ℝ) t.2
    rw [hz1] at h1
    rw [hz2] at h2
    have hv_norm : ‖v.1 - v0.1‖ ≤ R := by simpa [v0] using v.2.2.2
    rw [Prod.norm_def]; apply max_le
    · change ‖(1 + (t : ℝ)) ^ γ • (D v (t : ℝ)).1.1‖ ≤ R
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp t.2]) _)]
      have htri := norm_le_norm_sub_add (D v (t : ℝ)).1.1 (S_C0.realOperator (t : ℝ) u₀)
      have hmul := mul_le_mul_of_nonneg_left htri
        (Real.rpow_nonneg (show 0 ≤ 1 + (t : ℝ) by linarith [mem_Ici.mp t.2]) γ)
      rw [mul_add] at hmul; linarith
    · change ‖(D v (t : ℝ)).1.2‖ ≤ R
      have htri := norm_le_norm_sub_add (D v (t : ℝ)).1.2 (S_L1.realOperator (t : ℝ) u₀_L1)
      linarith
  have hrawΦ_mem : ∀ v : B, BoundedContinuousFunction.ofNormedAddCommGroup (rawΦ v)
      (hrawΦ_cont v) R (hrawΦ_bd v) ∈ B := fun v ↦ by
    refine ⟨fun t ↦ ?_, fun t x ↦ ?_,
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hR_nn (hrawΦ_bd v)⟩
    · change ((1 + (t : ℝ)) ^ (-γ) • ((1 + (t : ℝ)) ^ γ • (D v (t : ℝ)).1.1),
        (D v (t : ℝ)).1.2) ∈ Z
      rw [smul_smul, ← Real.rpow_add (by linarith [mem_Ici.mp t.2]), neg_add_cancel,
        Real.rpow_zero, one_smul]
      exact (D v (t : ℝ)).2
    · change 0 ≤ ((1 + (t : ℝ)) ^ γ * ((D v (t : ℝ)).1.1 x))
      refine mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp t.2]) _) ?_
      obtain ⟨h1, _⟩ := hD_proj v t.2
      have hev := congrArg (ZeroAtInftyContinuousMap.evalCLM ℝ x) h1
      rw [map_add, ← (ZeroAtInftyContinuousMap.evalCLM ℝ x).integral_comp_comm (hint_sc v t.2)]
        at hev
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply] at hev
      rw [hev]
      refine add_nonneg ?_ (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ ?_)
      · rw [fractionalHeatC0Semigroup_apply m hα₀ hα₁ (t : ℝ)]; split_ifs with ht0
        · exact hu₀_nn x
        · exact fractionalHeatSemigroup_nonneg m hα₀ hα₁ (lt_of_not_ge ht0) hu₀_nn x
      · rw [fractionalHeatC0Semigroup_apply m hα₀ hα₁ ((t : ℝ) - s)]
        have hF_nn : ∀ y, 0 ≤ (scNonlin hp1 γ R v s).1.1 y :=
          fun y ↦ Real.rpow_nonneg (le_max_right _ _) _
        split_ifs with hts0
        · exact hF_nn x
        · exact fractionalHeatSemigroup_nonneg m hα₀ hα₁ (lt_of_not_ge hts0) hF_nn x
  let Φ : B → B := fun v ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (rawΦ v) (hrawΦ_cont v) R (hrawΦ_bd v),
     hrawΦ_mem v⟩
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; push_cast
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    obtain ⟨h1, h2⟩ := hD_lip v w (t : ℝ) t.2
    rw [sub_apply, Prod.norm_def]; apply max_le
    · change ‖(1 + (t : ℝ)) ^ γ • (D v (t : ℝ)).1.1 -
          (1 + (t : ℝ)) ^ γ • (D w (t : ℝ)).1.1‖ ≤ _
      rw [← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp t.2]) _)]
      exact h1
    · exact h2
  obtain ⟨vstar, hvstar_fix, _, _⟩ := hcontract.exists_fixedPoint v0 (edist_ne_top _ _)
  let u_C0 : ℝ → C₀(E, ℝ) := fun t ↦ scU1 γ vstar.1 t
  refine ⟨fun t ↦ (u_C0 t).toBCF, fun T hT ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [isFractionalHeatDuhamelSolution_iff]
    refine ⟨hT, ?_, ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · ext x
      have hv0 : (vstar.1 ⟨0, le_rfl⟩).1 = (1 + (0 : ℝ)) ^ γ • (D vstar 0).1.1 :=
        (congrArg (fun z : B ↦ (z.1 ⟨0, le_rfl⟩).1) hvstar_fix).symm
      have hz0 : (D vstar 0).1.1 = u₀ := by
        obtain ⟨h1, _⟩ := hD_proj vstar le_rfl
        simpa [S_C0.realOperator_zero_apply] using h1
      dsimp [u_C0]
      rw [scU1_eq γ vstar.1 le_rfl, hv0, hz0, smul_smul, ← Real.rpow_add (by norm_num),
        neg_add_cancel, Real.rpow_zero, one_smul]
    · exact (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
        (continuous_scU1 γ vstar.1)).continuousOn
    · dsimp [u_C0]; rw [scU1_eq γ vstar.1 ht.1, ZeroAtInftyContinuousMap.toBCF_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (vstar.2.2.1 ⟨t, ht.1⟩ x)
    · have hv_t := congrArg (fun z : B ↦ (z.1 ⟨t, ht.1.le⟩).1) hvstar_fix
      have hu_t : u_C0 t = (D vstar t).1.1 := by
        dsimp [u_C0]; rw [scU1_eq γ vstar.1 ht.1.le, ← hv_t]
        change (1 + t) ^ (-γ) • ((1 + t) ^ γ • (D vstar t).1.1) = _
        rw [smul_smul, ← Real.rpow_add (by linarith [ht.1]), neg_add_cancel, Real.rpow_zero,
          one_smul]
      obtain ⟨h1, _⟩ := hD_proj vstar ht.1.le
      have hev := congrArg (ZeroAtInftyContinuousMap.evalCLM ℝ x) h1
      rw [map_add, ← (ZeroAtInftyContinuousMap.evalCLM ℝ x).integral_comp_comm
        (hint_sc vstar ht.1.le)] at hev
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply] at hev
      rw [ZeroAtInftyContinuousMap.toBCF_apply, hu_t, hev,
        fractionalHeatC0Semigroup_apply m hα₀ hα₁ t]
      split_ifs with ht0
      · exact absurd ht0 ht.1.not_ge
      · congr 1; rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        change (S_C0.realOperator (t - s) (scNonlin hp1 γ R vstar s).1.1) x = _
        rw [fractionalHeatC0Semigroup_apply m hα₀ hα₁ (t - s)]; split_ifs with hts0
        · exact absurd hts0 (sub_pos.mpr hs.2).not_ge
        · congr 1; ext y; change (max (u_C0 s y) 0) ^ p = (u_C0 s y) ^ p
          rw [max_eq_left (by
            dsimp [u_C0]; rw [scU1_eq γ vstar.1 hs.1.le, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
              (vstar.2.2.1 ⟨s, hs.1.le⟩ y))]
  · rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      show -(m : ℝ) / (2 * α) = -γ by dsimp [γ]; ring]
    exact (norm_scU1_le vstar t).trans_eq (by rw [max_eq_left ht])
  · exact (memLp_one_iff_integrable.mp (Lp.memLp (scU2 vstar.1 t))).congr (scU_ae vstar t).symm

end SupercriticalGlobal

section GlobalWitness

private def gaussianProfile (m : ℕ) : C₀(EuclideanSpace ℝ (Fin m), ℝ) where
  toFun := fractionalHeatKernel m 1 1
  continuous_toFun := continuous_fractionalHeatKernel m zero_lt_one one_pos
  zero_at_infty' := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖) (cocompact _) atTop :=
      Metric.cobounded_eq_cocompact (α := EuclideanSpace ℝ (Fin m)) ▸ tendsto_norm_cobounded_atTop
    have hexp : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦
        (4 * Real.pi * 1) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * 1)))
        (cocompact _) (𝓝 0) := by
      have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦ -‖x‖ ^ 2 / (4 * 1))
          (cocompact _) atBot := by
        have h1 := Filter.tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm)
        have h2 : Tendsto (fun r : ℝ ↦ r / 4) atBot atBot :=
          tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 4)
        exact (h2.comp h1).congr fun x ↦ by dsimp [Function.comp_apply]; ring
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)
    exact hexp.congr fun x ↦ (fractionalHeatKernel_one_eq_gaussian m one_pos x).symm


/-- Nontrivial global supercritical witness (`m = 1, α = 1, p = 4 > 3 = p_F(1, 1)`). -/
theorem witness_fractionalHeatDuhamel_supercritical_global :
    ∃ (u₀ : C₀(EuclideanSpace ℝ (Fin 1), ℝ)) (u : ℝ → EuclideanSpace ℝ (Fin 1) →ᵇ ℝ),
      u₀ ≠ 0 ∧ (∀ T ≥ 0, IsFractionalHeatDuhamelSolution 1 1 4 u₀.toBCF T u) ∧
      (∀ t ≥ 0, Integrable (u t : EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
      ∃ C > 0, ∀ t ≥ 0, ‖u t‖ ≤ C * (1 + t) ^ (-(1 : ℝ) / 2) := by
  have hp : fujitaExponent 1 1 < (4 : ℝ) := by simp [fujitaExponent_apply]; norm_num
  obtain ⟨ε₀, hε₀, C, hC, hsol⟩ := exists_fractionalHeat_supercritical_global 1
    Nat.zero_lt_one zero_lt_one le_rfl hp
  let g₀ := gaussianProfile 1
  set δ : ℝ := ε₀ / (1 + ‖g₀‖ + 1)
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let u₀ : C₀(EuclideanSpace ℝ (Fin 1), ℝ) := δ • g₀
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦
    mul_nonneg hδ.le (fractionalHeatKernel_nonneg 1 zero_lt_one le_rfl one_pos x)
  have hu₀_int : Integrable (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    (integrable_fractionalHeatKernel 1 zero_lt_one le_rfl one_pos).const_mul δ
  have hu₀_val : (∫ x, u₀ x) + ‖u₀‖ ≤ ε₀ := by
    have hint : ∫ x, u₀ x = δ := by
      change ∫ x, δ * fractionalHeatKernel 1 1 1 x = δ
      rw [integral_const_mul, integral_fractionalHeatKernel 1 zero_lt_one le_rfl one_pos, mul_one]
    have hnorm : ‖u₀‖ = δ * ‖g₀‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
    rw [hint, hnorm]
    calc δ + δ * ‖g₀‖ = δ * (1 + ‖g₀‖) := by ring
      _ ≤ δ * (1 + ‖g₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε₀ := div_mul_cancel₀ ε₀ (by positivity)
  obtain ⟨u, hu_sol, hu_bd, hu_int⟩ := hsol u₀ hu₀_nn hu₀_int hu₀_val
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : C₀(EuclideanSpace ℝ (Fin 1), ℝ) ↦ f 0) h
    have hpos : 0 < u₀ 0 := mul_pos hδ (fractionalHeatKernel_pos 1 zero_lt_one le_rfl one_pos 0)
    change u₀ 0 = 0 at h0; linarith
  have hint_nn : 0 ≤ ∫ x, u₀ x := integral_nonneg hu₀_nn
  refine ⟨u₀, u, hu₀_ne, hu_sol, hu_int, C * ((∫ x, u₀ x) + ‖u₀‖) + 1, by positivity,
    fun t ht ↦ ?_⟩
  have h1 := hu_bd t ht
  rw [show -((1 : ℕ) : ℝ) / (2 * 1) = -(1 : ℝ) / 2 by norm_num] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))


end GlobalWitness


end FractionalEvolution
end
end
