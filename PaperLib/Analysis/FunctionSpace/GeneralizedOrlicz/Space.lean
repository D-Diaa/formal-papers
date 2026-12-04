/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.GeneralizedOrlicz.Norm
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Generalized Orlicz Spaces: Membership, Inequalities, and Completeness

This module develops generalized Orlicz function spaces, modular-norm inequalities, and
completeness on top of the Luxemburg quasi-norm:
1. Space membership predicates `MemPhiOrliczExt` and `MemPhiOrlicz`, equivalence with finiteness
   of the Luxemburg quasi-norm (`memPhiOrlicz_iff_ePhiNorm_lt_top`) and scalar action
   (`memPhiOrlicz_iff_tendsto_smul`), and the vector-space submodule `phiOrliczSubmodule`.
2. Small-norm modular bound (`phiExtModular_le_of_ePhiNormExt_lt_one`), `(aDec)_q` norm-modular
   bound (`ePhiNormExt_le_of_aDec`), Orlicz–Hölder inequality with constant `2`
   (`lintegral_mul_le_two_mul_ePhiNormExt`), and local integrability under weak `(A0)`
   (`locallyIntegrableOn_of_memPhiOrlicz`).
3. Pointwise a.e. limit identification for Cauchy sequences
   (`tendsto_ePhiNormExt_of_cauchySeq_of_tendsto_ae`,
   `tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae_ereal`), Riesz–Fischer completeness
   (`exists_subseq_tendsto_ae_of_cauchySeq`, `exists_memPhiOrlicz_tendsto_of_cauchySeq`),
   `(aDec)_q` dominated convergence (`tendsto_ePhiNormExt_of_dominated`), exact `L^p` norm
   recovery (`ePhiNorm_powerPhi`), and a double-phase separation witness.

## Main definitions

* `PaperLib.MeasureTheory.GeneralizedOrlicz.MemPhiOrliczExt`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.MemPhiOrlicz`: membership predicates for
  extended-nonnegative profiles and normed-group-valued functions in `L^φ(Ω)`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.phiOrliczSubmodule`: the generalized Orlicz space
  `L^φ(Ω)` as a `𝕜`-linear submodule of `α → E`.

## Main results

* `PaperLib.MeasureTheory.GeneralizedOrlicz.phiExtModular_le_of_ePhiNormExt_lt_one`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNormExt_le_of_aDec`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.lintegral_mul_le_two_mul_ePhiNormExt`, and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.locallyIntegrableOn_of_memPhiOrlicz`: modular-norm
  estimates, Orlicz–Hölder inequality, and local integrability under weak `(A0)`.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.tendsto_ePhiNormExt_of_cauchySeq_of_tendsto_ae`,
  `PaperLib.MeasureTheory.GeneralizedOrlicz.tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae`, and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae_ereal`:
  pointwise a.e. limit identification for Cauchy sequences.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.exists_subseq_tendsto_ae_of_cauchySeq` and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.exists_memPhiOrlicz_tendsto_of_cauchySeq`:
  Riesz–Fischer completeness of generalized Orlicz spaces.
* `PaperLib.MeasureTheory.GeneralizedOrlicz.tendsto_ePhiNormExt_of_dominated` and
  `PaperLib.MeasureTheory.GeneralizedOrlicz.ePhiNorm_powerPhi`: dominated convergence under
  `(aDec)_q` and exact recovery of the `L^p(Ω)` norm.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, doi:10.1007/978-3-030-15100-3.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, doi:10.1007/bfb0072210.
* P. A. Hästö, *The maximal operator on generalized Orlicz spaces*, J. Funct. Anal. 269 (2015),
  4038–4048, doi:10.1016/j.jfa.2015.10.002.
* L. Diening, *Maximal function on Musielak–Orlicz spaces and generalized Lebesgue spaces*,
  Bull. Sci. Math. 129 (2005), 657–700, doi:10.1016/j.bulsci.2003.10.003.
* X. Fan and C.-X. Guan, *Uniform convexity of Musielak–Orlicz–Sobolev spaces and applications*,
  Nonlinear Anal. 73 (2010), 163–175, doi:10.1016/j.na.2010.03.009.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.GeneralizedOrlicz

section MembershipAndSubmodule

variable {α : Type*} [MeasurableSpace α]

/-- Membership of an extended-nonnegative measurable profile `u : α → ℝ≥0∞` in `L^φ(Ω)`:
`AEMeasurable u (μ.restrict Ω)` and `lim_{λ → 0⁺} ρ_φ(λ u) = 0`. -/
@[expose] def MemPhiOrliczExt (μ : Measure α) (Ω : Set α) (φ : α → ℝ≥0 → ℝ≥0∞)
    (u : α → ℝ≥0∞) : Prop :=
  AEMeasurable u (μ.restrict Ω) ∧
    Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x)) (𝓝[>] 0) (𝓝 0)

/-- Membership of a vector-valued function `f : α → E` in the generalized Orlicz space `L^φ(Ω)`:
`AEStronglyMeasurable f (μ.restrict Ω)` and `lim_{λ → 0⁺} ρ_φ(λ ‖f‖ₑ) = 0`. -/
@[expose] def MemPhiOrlicz {E : Type*} [SeminormedAddCommGroup E] (μ : Measure α) (Ω : Set α)
    (φ : α → ℝ≥0 → ℝ≥0∞) (f : α → E) : Prop :=
  AEStronglyMeasurable f (μ.restrict Ω) ∧
    Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * ‖f x‖ₑ))
      (𝓝[>] 0) (𝓝 0)

/-- Characterization of `PaperLib.MeasureTheory.GeneralizedOrlicz.MemPhiOrliczExt`. -/
@[simp, grind =]
theorem memPhiOrliczExt_iff {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {u : α → ℝ≥0∞} :
    MemPhiOrliczExt μ Ω φ u ↔ AEMeasurable u (μ.restrict Ω) ∧
      Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x))
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.GeneralizedOrlicz.MemPhiOrlicz`. -/
@[simp, grind =]
theorem memPhiOrlicz_iff {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E} :
    MemPhiOrlicz μ Ω φ f ↔ AEStronglyMeasurable f (μ.restrict Ω) ∧
      Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * ‖f x‖ₑ))
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Any profile in `L^φ(Ω)` is `μ.restrict Ω`-a.e. measurable. -/
theorem MemPhiOrliczExt.aemeasurable {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u : α → ℝ≥0∞} (h : MemPhiOrliczExt μ Ω φ u) : AEMeasurable u (μ.restrict Ω) := h.1

/-- Any profile in `L^φ(Ω)` satisfies `lim_{λ → 0⁺} ρ_φ(λ u) = 0`. -/
theorem MemPhiOrliczExt.tendsto_modular {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u : α → ℝ≥0∞} (h : MemPhiOrliczExt μ Ω φ u) :
    Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x))
      (𝓝[>] 0) (𝓝 0) := h.2

/-- Any function in `L^φ(Ω)` is `μ.restrict Ω`-a.e. strongly measurable. -/
theorem MemPhiOrlicz.aestronglyMeasurable {E : Type*} [SeminormedAddCommGroup E]
    {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E}
    (h : MemPhiOrlicz μ Ω φ f) : AEStronglyMeasurable f (μ.restrict Ω) := h.1

/-- The pointwise extended norm of a function in `L^φ(Ω)` belongs to `MemPhiOrliczExt`. -/
theorem MemPhiOrlicz.memPhiOrliczExt {E : Type*} [SeminormedAddCommGroup E]
    {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E}
    (h : MemPhiOrlicz μ Ω φ f) : MemPhiOrliczExt μ Ω φ (fun x ↦ ‖f x‖ₑ) :=
  ⟨h.1.eNorm, h.2⟩

/-- `MemPhiOrliczExt` respects `μ.restrict Ω`-a.e. equality. -/
theorem MemPhiOrliczExt.congr_ae {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞}
    {u v : α → ℝ≥0∞} (hu : MemPhiOrliczExt μ Ω φ u) (huv : u =ᵐ[μ.restrict Ω] v) :
    MemPhiOrliczExt μ Ω φ v := by
  refine ⟨hu.1.congr huv, ?_⟩
  have hmod : (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x)) =
      fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * v x) := by
    funext lam
    exact phiExtModular_congr_ae (huv.mono fun _ hx ↦ congrArg ((lam : ℝ≥0∞) * ·) hx)
  exact hmod ▸ hu.2

/-- `MemPhiOrlicz` respects `μ.restrict Ω`-a.e. equality. -/
theorem MemPhiOrlicz.congr_ae {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α}
    {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {f g : α → E} (hf : MemPhiOrlicz μ Ω φ f)
    (hfg : f =ᵐ[μ.restrict Ω] g) : MemPhiOrlicz μ Ω φ g := by
  refine ⟨hf.1.congr hfg, ?_⟩
  have heq : (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * ‖f x‖ₑ)) =
      fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * ‖g x‖ₑ) := by
    funext lam
    exact phiExtModular_congr_ae (hfg.mono fun _ hx ↦ congrArg (fun y ↦ (lam : ℝ≥0∞) * ‖y‖ₑ) hx)
  exact heq ▸ hf.2

/-- Existence of a finite scaled modular implies `MemPhiOrliczExt`
(Harjulehto–Hästö 2019, Proposition 3.2.4). -/
theorem tendsto_phiExtModular_zero_of_exists_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} {lam₀ : ℝ≥0} (hlam₀ : 0 < lam₀)
    (hfin : phiExtModular μ Ω φ (fun x ↦ (lam₀ : ℝ≥0∞) * u x) < ⊤) :
    Tendsto (fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x))
      (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ≥0∞ := phiExtModular μ Ω φ (fun x ↦ (lam₀ : ℝ≥0∞) * u x)
  have hM : M ≠ ⊤ := hfin.ne
  have hlim_mul : Tendsto (fun lam : ℝ≥0 ↦ ((L / lam₀ : ℝ≥0∞) * M) * (lam : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ≥0 ↦ (lam : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.coe_zero] using
        (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    have hfin_c : (L / lam₀ : ℝ≥0∞) * M ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.2 hlam₀.ne')) hM
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hfin_c)
  have hev : ∀ᶠ lam : ℝ≥0 in 𝓝[>] 0, lam ≤ lam₀ :=
    nhdsWithin_le_nhds (Iic_mem_nhds hlam₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_mul
    (Eventually.of_forall fun _ ↦ bot_le) (hev.mono fun lam hlam ↦ ?_)
  have hle : phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x) ≤
      (L : ℝ≥0∞) * ((lam / lam₀ : ℝ≥0) : ℝ≥0∞) * M := by
    have hpt : (fun x ↦ phiExt φ x ((lam : ℝ≥0∞) * u x)) ≤ᵐ[μ.restrict Ω]
        fun x ↦ (L : ℝ≥0∞) * ((lam / lam₀ : ℝ≥0) : ℝ≥0∞) *
          phiExt φ x ((lam₀ : ℝ≥0∞) * u x) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      have heq : (lam : ℝ≥0∞) * u x = ((lam / lam₀ : ℝ≥0) : ℝ≥0∞) * ((lam₀ : ℝ≥0∞) * u x) := by
        rw [← mul_assoc, ENNReal.coe_div hlam₀.ne',
          ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 hlam₀.ne') ENNReal.coe_ne_top]
      rw [heq]
      exact hφ.phiExt_mul_le_of_le_one hx (div_le_one_of_le₀ hlam hlam₀.le) _
    rw [phiExtModular_def]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ← phiExtModular_def]
  refine hle.trans_eq ?_
  rw [ENNReal.coe_div hlam₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Equivalence of `MemPhiOrliczExt` with finiteness of `ePhiNormExt`. -/
theorem memPhiOrliczExt_iff_ePhiNormExt_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} :
    MemPhiOrliczExt μ Ω φ u ↔ AEMeasurable u (μ.restrict Ω) ∧ ePhiNormExt μ Ω φ u < ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun htend ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨lam, hmod, hlam0⟩ :=
      ((htend.eventually (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
    have heq : (fun x ↦ u x / ((lam⁻¹ : ℝ≥0) : ℝ≥0∞)) = fun x ↦ (lam : ℝ≥0∞) * u x := by
      funext x
      rw [div_eq_mul_inv, ENNReal.coe_inv hlam0.ne', inv_inv, mul_comm]
    have hnorm_le : ePhiNormExt μ Ω φ u ≤ ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ePhiNormExt_def]
      exact iInf₂_le_of_le lam⁻¹ (inv_pos.2 hlam0) (iInf_le _ (by simpa only [heq] using hmod.le))
    exact hnorm_le.trans_lt ENNReal.coe_lt_top
  · simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨r, hr0, hmod, _⟩ := hlt
    have heq : (fun x ↦ ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * u x) = fun x ↦ u x / (r : ℝ≥0∞) := by
      funext x
      rw [ENNReal.coe_inv hr0.ne', div_eq_mul_inv, mul_comm]
    exact tendsto_phiExtModular_zero_of_exists_lt_top hφ hΩ (inv_pos.2 hr0)
      (by simpa only [heq] using hmod.trans_lt ENNReal.one_lt_top)

/-- Equivalence of `MemPhiOrliczExt` with existence of a positive scale having finite modular. -/
theorem memPhiOrliczExt_iff_exists_modular_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} :
    MemPhiOrliczExt μ Ω φ u ↔ AEMeasurable u (μ.restrict Ω) ∧
      ∃ lam : ℝ≥0, 0 < lam ∧ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x) < ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun htend ↦ ?_, fun ⟨lam₀, hlam₀, hfin⟩ ↦ ?_⟩
  · obtain ⟨lam, hmod, hlam0⟩ :=
      ((htend.eventually (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
    exact ⟨lam, hlam0, hmod.trans ENNReal.one_lt_top⟩
  · exact tendsto_phiExtModular_zero_of_exists_lt_top hφ hΩ hlam₀ hfin

/-- `ePhiNormExt μ Ω φ u < ⊤` from existence of a positive scale with finite modular. -/
theorem ePhiNormExt_lt_top_of_exists_modular_lt_top {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} {lam₀ : ℝ≥0} (hlam₀ : 0 < lam₀)
    (hfin : phiExtModular μ Ω φ (fun x ↦ (lam₀ : ℝ≥0∞) * u x) < ⊤) :
    ePhiNormExt μ Ω φ u < ⊤ := by
  have htend := tendsto_phiExtModular_zero_of_exists_lt_top hφ hΩ hlam₀ hfin
  obtain ⟨lam, hmod, hlam⟩ :=
    ((htend.eventually (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  have heq : (fun x ↦ u x / ((lam⁻¹ : ℝ≥0) : ℝ≥0∞)) = fun x ↦ (lam : ℝ≥0∞) * u x := by
    funext x
    rw [div_eq_mul_inv, ENNReal.coe_inv hlam.ne', inv_inv, mul_comm]
  rw [ePhiNormExt_def]
  exact (iInf₂_le_of_le lam⁻¹ (inv_pos.2 hlam)
    (iInf_le _ (by simpa only [heq] using hmod.le))).trans_lt ENNReal.coe_lt_top

/-- Equivalence of `MemPhiOrlicz` with finiteness of `ePhiNorm`. -/
theorem memPhiOrlicz_iff_ePhiNorm_lt_top {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α}
    {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f : α → E} :
    MemPhiOrlicz μ Ω φ f ↔ AEStronglyMeasurable f (μ.restrict Ω) ∧ ePhiNorm μ Ω φ f < ⊤ := by
  refine and_congr_right fun hf ↦ ?_
  have hiff := memPhiOrliczExt_iff_ePhiNormExt_lt_top (μ := μ) hφ hΩ (u := fun x ↦ ‖f x‖ₑ)
  simpa [memPhiOrliczExt_iff, hf.eNorm, ePhiNorm_def] using hiff

/-- Literal scalar-action characterization of `MemPhiOrlicz` over `ℝ` (`λ • f`). -/
theorem memPhiOrlicz_iff_tendsto_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {Ω : Set α} {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E} :
    MemPhiOrlicz μ Ω φ f ↔ AEStronglyMeasurable f (μ.restrict Ω) ∧
      Tendsto (fun lam : ℝ≥0 ↦ phiModular μ Ω φ (fun x ↦ (lam : ℝ) • f x)) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun lam : ℝ≥0 ↦ phiModular μ Ω φ (fun x ↦ (lam : ℝ) • f x)) =
      fun lam : ℝ≥0 ↦ phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * ‖f x‖ₑ) := by
    funext lam
    rw [phiModular_def]
    congr 1; funext x
    rw [eNorm_smul, eNorm_eq_nnNorm, Real.nnNorm_of_nonneg (NNReal.coe_nonneg lam)]
    rfl
  rw [heq, memPhiOrlicz_iff]

/-- Every function in `L^φ(Ω)` has finite Luxemburg quasi-norm. -/
theorem MemPhiOrlicz.ePhiNorm_lt_top {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α}
    {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f : α → E} (hf : MemPhiOrlicz μ Ω φ f) :
    ePhiNorm μ Ω φ f < ⊤ :=
  ((memPhiOrlicz_iff_ePhiNorm_lt_top hφ hΩ).1 hf).2

/-- The zero function belongs to `L^φ(Ω)`. -/
theorem MemPhiOrlicz.zero {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) :
    MemPhiOrlicz μ Ω φ (0 : α → E) :=
  (memPhiOrlicz_iff_ePhiNorm_lt_top hφ hΩ).2
    ⟨aestronglyMeasurable_zero, by simp [ePhiNorm_zero hφ hΩ]⟩

/-- `L^φ(Ω)` is closed under addition. -/
theorem MemPhiOrlicz.add {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f g : α → E} (hf : MemPhiOrlicz μ Ω φ f)
    (hg : MemPhiOrlicz μ Ω φ g) :
    MemPhiOrlicz μ Ω φ (f + g) :=
  (memPhiOrlicz_iff_ePhiNorm_lt_top hφ hΩ).2
    ⟨hf.1.add hg.1, (ePhiNorm_add_le hφ hΩ hf.1 hg.1).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.2 ⟨hf.ePhiNorm_lt_top hφ hΩ, hg.ePhiNorm_lt_top hφ hΩ⟩))⟩

/-- `L^φ(Ω)` is closed under negation. -/
theorem MemPhiOrlicz.neg {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} {f : α → E} (hf : MemPhiOrlicz μ Ω φ f) :
    MemPhiOrlicz μ Ω φ (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  simpa using hf.2

/-- `L^φ(Ω)` is closed under subtraction. -/
theorem MemPhiOrlicz.sub {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) {f g : α → E} (hf : MemPhiOrlicz μ Ω φ f)
    (hg : MemPhiOrlicz μ Ω φ g) :
    MemPhiOrlicz μ Ω φ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hφ hΩ hg.neg

/-- `L^φ(Ω)` is closed under scalar multiplication. -/
theorem MemPhiOrlicz.const_smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) (k : 𝕜) {f : α → E}
    (hf : MemPhiOrlicz μ Ω φ f) :
    MemPhiOrlicz μ Ω φ (k • f) :=
  (memPhiOrlicz_iff_ePhiNorm_lt_top hφ hΩ).2
    ⟨hf.1.const_smul k, (ePhiNorm_const_smul hφ hΩ k f).symm ▸
      ENNReal.mul_lt_top eNorm_lt_top (hf.ePhiNorm_lt_top hφ hΩ)⟩

variable (𝕜 E) in
/-- Generalized Orlicz space $L^\varphi(\Omega)$ as a `𝕜`-linear submodule of `α → E`. -/
def phiOrliczSubmodule [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (μ : Measure α) {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) :
    Submodule 𝕜 (α → E) where
  carrier := {f | MemPhiOrlicz μ Ω φ f}
  zero_mem' := MemPhiOrlicz.zero hφ hΩ
  add_mem' hf hg := hf.add hφ hΩ hg
  smul_mem' k _ hf := hf.const_smul hφ hΩ k

/-- Membership characterization for
`PaperLib.MeasureTheory.GeneralizedOrlicz.phiOrliczSubmodule`. -/
@[simp, grind =]
theorem mem_phiOrliczSubmodule_iff {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {f : α → E} :
    f ∈ phiOrliczSubmodule 𝕜 E μ hφ hΩ ↔ MemPhiOrlicz μ Ω φ f := by
  unfold phiOrliczSubmodule; rfl

end MembershipAndSubmodule

section Inequalities

variable {α : Type*} [MeasurableSpace α]

/-- Small-norm modular bound (Harjulehto–Hästö 2019, Corollary 3.2.8): if
`ePhiNormExt μ Ω φ u < 1`, then `phiExtModular μ Ω φ u ≤ (L : ℝ≥0∞) * ePhiNormExt μ Ω φ u`. -/
theorem phiExtModular_le_of_ePhiNormExt_lt_one {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict Ω))
    (hlt : ePhiNormExt μ Ω φ u < 1) :
    phiExtModular μ Ω φ u ≤ (L : ℝ≥0∞) * ePhiNormExt μ Ω φ u := by
  rcases eq_or_ne (ePhiNormExt μ Ω φ u) 0 with h0 | h0
  · have hae : u =ᵐ[μ.restrict Ω] 0 := (ePhiNormExt_eq_zero_iff hφ hΩ hu).1 h0
    rw [phiExtModular_congr_ae hae, phiExtModular_zero hφ hΩ, h0, mul_zero]
  · have hfin : ePhiNormExt μ Ω φ u ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
    lift ePhiNormExt μ Ω φ u to ℝ≥0 using hfin with a ha
    have ha1 : a < 1 := ENNReal.coe_lt_one_iff.1 (ha.symm ▸ hlt)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0 := min (ε / L) ((1 - a) / 2)
    have hL_pos : 0 < L := zero_lt_one.trans_le hφ.one_le
    have hδ_pos : 0 < δ := lt_min (div_pos hε hL_pos) (half_pos (tsub_pos_of_lt ha1))
    have hlt_aδ : ePhiNormExt μ Ω φ u < ((a + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← ha, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right a hδ_pos
    simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hlt_aδ
    obtain ⟨lam, hlam0, hmod, hlam_lt⟩ := hlt_aδ
    have hlam1 : lam ≤ 1 := by
      have hlam_aδ : lam ≤ a + δ := (ENNReal.coe_lt_coe.1 hlam_lt).le
      have hδ2 : δ ≤ (1 - a) / 2 := min_le_right _ _
      have ha1' : (a : ℝ) < 1 := by exact_mod_cast ha1
      have ha_half : a + (1 - a) / 2 ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_div,
          NNReal.coe_sub ha1.le, NNReal.coe_one, NNReal.coe_ofNat]
        linarith
      exact hlam_aδ.trans ((add_le_add le_rfl hδ2).trans ha_half)
    have hmod_u : phiExtModular μ Ω φ u ≤ (L : ℝ≥0∞) * (lam : ℝ≥0∞) := by
      have hpt : (fun x ↦ phiExt φ x (u x)) ≤ᵐ[μ.restrict Ω]
          fun x ↦ ((L : ℝ≥0∞) * (lam : ℝ≥0∞)) * phiExt φ x (u x / (lam : ℝ≥0∞)) := by
        filter_upwards [ae_restrict_mem hΩ] with x hx
        have heq : u x = (lam : ℝ≥0∞) * (u x / (lam : ℝ≥0∞)) :=
          (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hlam0.ne') ENNReal.coe_ne_top).symm
        conv_lhs => rw [heq]
        exact hφ.phiExt_mul_le_of_le_one hx hlam1 _
      rw [phiExtModular_def]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
        ← phiExtModular_def]
      exact (mul_le_mul_of_nonneg_left hmod bot_le).trans_eq (mul_one _)
    have hLδ : ((L * δ : ℝ≥0) : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe]
      calc L * δ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
        _ = ε := mul_div_cancel₀ _ hL_pos.ne'
    calc phiExtModular μ Ω φ u ≤ (L : ℝ≥0∞) * (lam : ℝ≥0∞) := hmod_u
      _ ≤ (L : ℝ≥0∞) * ((a + δ : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hlam_lt.le bot_le
      _ = (L : ℝ≥0∞) * (a : ℝ≥0∞) + ((L * δ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, mul_add]
      _ ≤ (L : ℝ≥0∞) * (a : ℝ≥0∞) + (ε : ℝ≥0∞) := add_le_add le_rfl hLδ

/-- Norm-modular estimate under `(aDec)_q` (Harjulehto–Hästö 2019, Lemma 3.2.9):
`‖u‖_φ ≤ max L K * max (ρ_φ(u)) (ρ_φ(u) ^ (1 / q))`. -/
theorem ePhiNormExt_le_of_aDec {μ : Measure α} {Ω : Set α} {L K : ℝ≥0} {q : ℝ}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (hdec : HasADecWith Ω q K φ) (hq : 1 ≤ q) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ u ≤
      ((max L K : ℝ≥0) : ℝ≥0∞) *
        max (phiExtModular μ Ω φ u) ((phiExtModular μ Ω φ u) ^ (1 / q)) := by
  let ρ : ℝ≥0∞ := phiExtModular μ Ω φ u
  change ePhiNormExt μ Ω φ u ≤ ((max L K : ℝ≥0) : ℝ≥0∞) * max ρ (ρ ^ (1 / q))
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1_le : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq0.le
  have hq_inv_pos : 0 < 1 / q := one_div_pos.2 hq0
  rcases eq_or_ne ρ ⊤ with htop | hfin
  · have hmax_top : max ρ (ρ ^ (1 / q)) = ⊤ := by simp [htop]
    have hC0 : ((max L K : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le (hφ.one_le.trans (le_max_left _ _))).ne'
    rw [hmax_top, ENNReal.mul_top hC0]
    exact le_top
  rcases eq_or_ne ρ 0 with h0 | hpos
  · have hmax0 : max ρ (ρ ^ (1 / q)) = 0 := by
      rw [h0, ENNReal.zero_rpow_of_pos hq_inv_pos, max_self]
    rw [hmax0, mul_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    let lam : ℝ≥0 := min ε 1
    have hlam_pos : 0 < lam := lt_min hε zero_lt_one
    have hlam_le1 : lam ≤ 1 := min_le_right _ _
    have hmod_le0 : phiExtModular μ Ω φ (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ 1 := by
      have hpt : (fun x ↦ phiExt φ x (u x / (lam : ℝ≥0∞))) ≤ᵐ[μ.restrict Ω]
          fun x ↦ (K : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q * phiExt φ x (u x) := by
        filter_upwards [ae_restrict_mem hΩ] with x hx
        have heq : u x / (lam : ℝ≥0∞) = ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * u x := by
          rw [ENNReal.coe_inv hlam_pos.ne', div_eq_mul_inv, mul_comm]
        rw [heq]
        exact hdec.phiExt_mul_le_of_one_le hq0.le hφ hx (one_le_inv₀ hlam_pos |>.2 hlam_le1) _
      rw [phiExtModular_def]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top)), ← phiExtModular_def]
      change _ * ρ ≤ 1
      rw [h0, mul_zero]
      exact zero_le_one
    rw [ePhiNormExt_def]
    exact (iInf₂_le_of_le lam hlam_pos (iInf_le _ hmod_le0)).trans
      (ENNReal.coe_le_coe.2 (min_le_left _ _))
  lift ρ to ℝ≥0 using hfin with ρ₀ hρ₀
  have hρ₀_pos : 0 < ρ₀ := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hpos)
  rcases le_or_gt ρ₀ 1 with hρ_le1 | h1_lt_ρ
  · have hmax_eq : max (ρ₀ : ℝ≥0∞) ((ρ₀ : ℝ≥0∞) ^ (1 / q)) = (ρ₀ : ℝ≥0∞) ^ (1 / q) :=
      max_eq_right ((ENNReal.rpow_one _).symm.trans_le
        (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.coe_le_one_iff.2 hρ_le1) hq1_le))
    rw [hmax_eq]
    rcases le_or_gt 1 (K * ρ₀) with hK1 | hK_lt1
    · have hmod1 : phiExtModular μ Ω φ (fun x ↦ u x / (1 : ℝ≥0∞)) ≤ 1 := by
        simpa [← hρ₀, ρ, phiExtModular_def] using ENNReal.coe_le_one_iff.2 hρ_le1
      have hle1 : ePhiNormExt μ Ω φ u ≤ 1 := by
        rw [ePhiNormExt_def]
        exact (iInf₂_le_of_le (1 : ℝ≥0) zero_lt_one (iInf_le _ hmod1)).trans_eq
          ENNReal.coe_one
      have h1_le_rhs : (1 : ℝ≥0∞) ≤ ((max L K : ℝ≥0) : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) ^ (1 / q) := by
        have hK_le : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) := by
          rw [← ENNReal.coe_mul, ENNReal.one_le_coe_iff]
          exact hK1
        have hK_le_q : (K : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) ≤
            ((max L K : ℝ≥0) : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) ^ (1 / q) :=
          mul_le_mul (ENNReal.coe_le_coe.2 (le_max_right L K))
            ((ENNReal.rpow_one _).symm.trans_le
              (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.coe_le_one_iff.2 hρ_le1) hq1_le))
            zero_le zero_le
        exact hK_le.trans hK_le_q
      exact hle1.trans h1_le_rhs
    · let lam : ℝ≥0 := (K * ρ₀) ^ (1 / q)
      have hK_pos : 0 < K := zero_lt_one.trans_le hdec.1
      have hlam_pos : 0 < lam := NNReal.rpow_pos (mul_pos hK_pos hρ₀_pos)
      have hlam_lt1 : lam < 1 := NNReal.rpow_lt_one hK_lt1 hq_inv_pos
      have hlam_q : lam ^ q = K * ρ₀ := by
        dsimp [lam]
        rw [← NNReal.rpow_mul, one_div_mul_cancel hq0.ne', NNReal.rpow_one]
      have hmod_le : phiExtModular μ Ω φ (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ 1 := by
        have hpt : (fun x ↦ phiExt φ x (u x / (lam : ℝ≥0∞))) ≤ᵐ[μ.restrict Ω]
            fun x ↦ (K : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q * phiExt φ x (u x) := by
          filter_upwards [ae_restrict_mem hΩ] with x hx
          have heq : u x / (lam : ℝ≥0∞) = ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * u x := by
            rw [ENNReal.coe_inv hlam_pos.ne', div_eq_mul_inv, mul_comm]
          rw [heq]
          exact hdec.phiExt_mul_le_of_one_le hq0.le hφ hx
            (one_le_inv₀ hlam_pos |>.2 hlam_lt1.le) _
        rw [phiExtModular_def]
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top)), ← phiExtModular_def]
        change _ * ρ ≤ 1
        rw [← hρ₀]
        have hlam_inv_q : (((lam⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q) = ((K * ρ₀ : ℝ≥0) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.coe_inv hlam_pos.ne', ENNReal.inv_rpow,
            ← ENNReal.coe_rpow_of_nonneg _ hq0.le, hlam_q]
        rw [hlam_inv_q, mul_right_comm, ← ENNReal.coe_mul,
          ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (mul_pos hK_pos hρ₀_pos).ne')
            ENNReal.coe_ne_top]
      have hle_lam : ePhiNormExt μ Ω φ u ≤ (lam : ℝ≥0∞) := by
        rw [ePhiNormExt_def]
        exact iInf₂_le_of_le lam hlam_pos (iInf_le _ hmod_le)
      have hlam_bound : (lam : ℝ≥0∞) ≤ ((max L K : ℝ≥0) : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) ^ (1 / q) := by
        have hKq : (K : ℝ≥0∞) ^ (1 / q) ≤ (K : ℝ≥0∞) :=
          (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 hdec.1) hq1_le).trans_eq
            (ENNReal.rpow_one _)
        calc (lam : ℝ≥0∞) = ((K * ρ₀ : ℝ≥0) : ℝ≥0∞) ^ (1 / q) := by
              rw [← ENNReal.coe_rpow_of_nonneg _ hq_inv_pos.le]
          _ = (K : ℝ≥0∞) ^ (1 / q) * (ρ₀ : ℝ≥0∞) ^ (1 / q) := by
              rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_inv_pos.le]
          _ ≤ ((max L K : ℝ≥0) : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) ^ (1 / q) :=
              mul_le_mul_of_nonneg_right
                (hKq.trans (ENNReal.coe_le_coe.2 (le_max_right L K))) zero_le
      exact hle_lam.trans hlam_bound
  · have hmax_eq : max (ρ₀ : ℝ≥0∞) ((ρ₀ : ℝ≥0∞) ^ (1 / q)) = (ρ₀ : ℝ≥0∞) :=
      max_eq_left ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 h1_lt_ρ.le)
        hq1_le).trans_eq (ENNReal.rpow_one _))
    rw [hmax_eq]
    let lam : ℝ≥0 := L * ρ₀
    have hlam1 : 1 ≤ lam := one_le_mul hφ.one_le h1_lt_ρ.le
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
    have hmod_le : phiExtModular μ Ω φ (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ 1 := by
      have hpt : (fun x ↦ phiExt φ x (u x / (lam : ℝ≥0∞))) ≤ᵐ[μ.restrict Ω]
          fun x ↦ (L : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * phiExt φ x (u x) := by
        filter_upwards [ae_restrict_mem hΩ] with x hx
        have heq : u x / (lam : ℝ≥0∞) = ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * u x := by
          rw [ENNReal.coe_inv hlam_pos.ne', div_eq_mul_inv, mul_comm]
        rw [heq]
        exact hφ.phiExt_mul_le_of_le_one hx (inv_le_one_of_one_le₀ hlam1) _
      rw [phiExtModular_def]
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
        ← phiExtModular_def]
      change (L : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ ≤ 1
      rw [← hρ₀]
      have heq_one : (L : ℝ≥0∞) * ((lam⁻¹ : ℝ≥0) : ℝ≥0∞) * (ρ₀ : ℝ≥0∞) = 1 := by
        rw [ENNReal.coe_inv hlam_pos.ne', ENNReal.coe_mul, mul_assoc, mul_comm _ (ρ₀ : ℝ≥0∞),
          ← mul_assoc, ← ENNReal.coe_mul,
          ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hlam_pos.ne') ENNReal.coe_ne_top]
      exact heq_one.le
    have hle_lam : ePhiNormExt μ Ω φ u ≤ (lam : ℝ≥0∞) := by
      rw [ePhiNormExt_def]
      exact iInf₂_le_of_le lam hlam_pos (iInf_le _ hmod_le)
    exact hle_lam.trans (by
      rw [ENNReal.coe_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (le_max_left L K)) bot_le)

/-- Under `(aDec)_q` (`0 ≤ q`), finite Luxemburg norm implies finite modular at all finite
nonnegative scales. -/
theorem phiExtModular_const_mul_lt_top_of_aDec {μ : Measure α} {Ω : Set α} {L K : ℝ≥0} {q : ℝ}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (hdec : HasADecWith Ω q K φ) (hq : 0 ≤ q) {u : α → ℝ≥0∞}
    (hu : ePhiNormExt μ Ω φ u < ⊤) (lam : ℝ≥0) :
    phiExtModular μ Ω φ (fun x ↦ (lam : ℝ≥0∞) * u x) < ⊤ := by
  rcases eq_or_ne lam 0 with rfl | _
  · have hz : (fun x ↦ ((0 : ℝ≥0) : ℝ≥0∞) * u x) = 0 := funext fun _ ↦ zero_mul _
    rw [hz, phiExtModular_zero hφ hΩ]
    exact ENNReal.zero_lt_top
  simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hu
  obtain ⟨r, hr0, hmod, _⟩ := hu
  rcases le_or_gt (lam * r) 1 with hle1 | hgt1
  · have hpt : (fun x ↦ phiExt φ x ((lam : ℝ≥0∞) * u x)) ≤ᵐ[μ.restrict Ω]
        fun x ↦ (L : ℝ≥0∞) * ((lam * r : ℝ≥0) : ℝ≥0∞) * phiExt φ x (u x / (r : ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      have heq : (lam : ℝ≥0∞) * u x = ((lam * r : ℝ≥0) : ℝ≥0∞) * (u x / (r : ℝ≥0∞)) := by
        rw [ENNReal.coe_mul, mul_assoc,
          ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hr0.ne') ENNReal.coe_ne_top]
      rw [heq]
      exact hφ.phiExt_mul_le_of_le_one hx hle1 _
    rw [phiExtModular_def]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ← phiExtModular_def]
    exact (mul_le_mul_of_nonneg_left hmod bot_le).trans_lt
      (by rw [mul_one]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  · have hpt : (fun x ↦ phiExt φ x ((lam : ℝ≥0∞) * u x)) ≤ᵐ[μ.restrict Ω]
        fun x ↦ (K : ℝ≥0∞) * ((lam * r : ℝ≥0) : ℝ≥0∞) ^ q * phiExt φ x (u x / (r : ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      have heq : (lam : ℝ≥0∞) * u x = ((lam * r : ℝ≥0) : ℝ≥0∞) * (u x / (r : ℝ≥0∞)) := by
        rw [ENNReal.coe_mul, mul_assoc,
          ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hr0.ne') ENNReal.coe_ne_top]
      rw [heq]
      exact hdec.phiExt_mul_le_of_one_le hq hφ hx hgt1.le _
    rw [phiExtModular_def]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    have hC_top : (K : ℝ≥0∞) * ((lam * r : ℝ≥0) : ℝ≥0∞) ^ q < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.coe_ne_top)
    rw [lintegral_const_mul' _ _ hC_top.ne, ← phiExtModular_def]
    exact (mul_le_mul_of_nonneg_left hmod bot_le).trans_lt (by simpa [mul_one] using hC_top)

/-- Under `(aDec)_q` (`1 ≤ q`), finiteness of `ePhiNormExt` is equivalent to finiteness of the
unit-scale modular `phiExtModular`. -/
theorem ePhiNormExt_lt_top_iff_phiExtModular_lt_top_of_aDec {μ : Measure α} {Ω : Set α}
    {L K : ℝ≥0} {q : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) (hdec : HasADecWith Ω q K φ) (hq : 1 ≤ q) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω φ u < ⊤ ↔ phiExtModular μ Ω φ u < ⊤ := by
  refine ⟨fun hlt ↦ ?_, fun hmod ↦ ?_⟩
  · simpa [phiExtModular_def] using
      phiExtModular_const_mul_lt_top_of_aDec hφ hΩ hdec (zero_le_one.trans hq) hlt 1
  · refine (ePhiNormExt_le_of_aDec hφ hΩ hdec hq u).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (max_lt hmod (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (zero_le_one.trans hq))
        hmod.ne))

/-- **Generalized Orlicz–Hölder inequality** (Harjulehto–Hästö 2019, Lemma 3.2.13) with sharp
constant `2`, holding without regularity restrictions on `φ ∈ Φ_w(Ω)`. -/
theorem lintegral_mul_le_two_mul_ePhiNormExt {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict Ω))
    (hv : AEMeasurable v (μ.restrict Ω)) :
    ∫⁻ x in Ω, u x * v x ∂μ ≤
      2 * ePhiNormExt μ Ω φ u * ePhiNormExt μ Ω (phiConjugate φ) v := by
  have hconj := isConvexPhiFunctionOn_phiConjugate hφ
  rcases eq_or_ne (ePhiNormExt μ Ω φ u) 0 with hu0 | hu0
  · have hae : (fun x ↦ u x * v x) =ᵐ[μ.restrict Ω] fun _ ↦ 0 :=
      (ePhiNormExt_eq_zero_iff hφ hΩ hu).1 hu0 |>.mono fun _ hx ↦ by simp [hx]
    calc ∫⁻ x in Ω, u x * v x ∂μ = ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae hae
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  rcases eq_or_ne (ePhiNormExt μ Ω (phiConjugate φ) v) 0 with hv0 | hv0
  · have hae : (fun x ↦ u x * v x) =ᵐ[μ.restrict Ω] fun _ ↦ 0 :=
      (ePhiNormExt_eq_zero_iff hconj.1 hΩ hv).1 hv0 |>.mono fun _ hx ↦ by simp [hx]
    calc ∫⁻ x in Ω, u x * v x ∂μ = ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae hae
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  rcases eq_or_ne (ePhiNormExt μ Ω φ u) ⊤ with hutop | hufin
  · rw [hutop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hv0]
    exact le_top
  rcases eq_or_ne (ePhiNormExt μ Ω (phiConjugate φ) v) ⊤ with hvtop | hvfin
  · rw [hvtop, mul_assoc, ENNReal.mul_top hu0, ENNReal.mul_top two_ne_zero]
    exact le_top
  lift ePhiNormExt μ Ω φ u to ℝ≥0 using hufin with a ha
  lift ePhiNormExt μ Ω (phiConjugate φ) v to ℝ≥0 using hvfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hu0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hv0)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let η : ℝ≥0 := min 1 (ε / (2 * (a + b + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have ha' : ePhiNormExt μ Ω φ u < ((a + η : ℝ≥0) : ℝ≥0∞) := by
    rw [← ha, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right a hη_pos
  have hb' : ePhiNormExt μ Ω (phiConjugate φ) v < ((b + η : ℝ≥0) : ℝ≥0∞) := by
    rw [← hb, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right b hη_pos
  simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at ha' hb'
  obtain ⟨a₁, ha₁_pos, ha₁_mod, ha₁_lt⟩ := ha'
  obtain ⟨b₁, hb₁_pos, hb₁_mod, hb₁_lt⟩ := hb'
  have ha₁_lt' : a₁ < a + η := ENNReal.coe_lt_coe.1 ha₁_lt
  have hb₁_lt' : b₁ < b + η := ENNReal.coe_lt_coe.1 hb₁_lt
  have hu_lt : ∀ᵐ x ∂(μ.restrict Ω), u x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hφ hΩ hu (ha ▸ ENNReal.coe_lt_top)
  have hv_lt : ∀ᵐ x ∂(μ.restrict Ω), v x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hconj.1 hΩ hv (hb ▸ ENNReal.coe_lt_top)
  have hab₁ : ((a₁ * b₁ : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (mul_pos ha₁_pos hb₁_pos).ne'
  have hint_young : (((a₁ * b₁ : ℝ≥0) : ℝ≥0∞))⁻¹ * ∫⁻ x in Ω, u x * v x ∂μ ≤ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hab₁)]
    have hpt : (fun x ↦ (((a₁ * b₁ : ℝ≥0) : ℝ≥0∞))⁻¹ * (u x * v x)) ≤ᵐ[μ.restrict Ω]
        fun x ↦ phiExt φ x (u x / (a₁ : ℝ≥0∞)) +
          phiExt (phiConjugate φ) x (v x / (b₁ : ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem hΩ, hu_lt, hv_lt] with x hx hux hvx
      lift u x to ℝ≥0 using hux.ne with u₀ hu₀
      lift v x to ℝ≥0 using hvx.ne with v₀ hv₀
      have hprod : (((a₁ * b₁ : ℝ≥0) : ℝ≥0∞))⁻¹ * ((u₀ : ℝ≥0∞) * (v₀ : ℝ≥0∞)) =
          ((u₀ / a₁ : ℝ≥0) : ℝ≥0∞) * ((v₀ / b₁ : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_inv (mul_pos ha₁_pos hb₁_pos).ne',
          ← ENNReal.coe_mul, ← ENNReal.coe_mul]
        congr 1; field_simp [ha₁_pos.ne', hb₁_pos.ne']
      rw [hprod, ← ENNReal.coe_div ha₁_pos.ne', ← ENNReal.coe_div hb₁_pos.ne',
        hφ.phiExt_coe hx, hconj.1.phiExt_coe hx]
      exact mul_le_add_phiConjugate φ x (u₀ / a₁) (v₀ / b₁)
    have hm1 : AEMeasurable (fun x ↦ phiExt φ x (u x / (a₁ : ℝ≥0∞))) (μ.restrict Ω) :=
      aemeasurable_phiExt_comp hφ hΩ (hu.div_const _)
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left' hm1, ← phiExtModular_def, ← phiExtModular_def]
    exact (add_le_add ha₁_mod hb₁_mod).trans_eq one_add_one_eq_two
  have hmul_le : ∫⁻ x in Ω, u x * v x ∂μ ≤ 2 * (a₁ : ℝ≥0∞) * (b₁ : ℝ≥0∞) := by
    rw [ENNReal.inv_mul_le_iff hab₁ ENNReal.coe_ne_top, mul_comm] at hint_young
    exact hint_young.trans_eq (by rw [ENNReal.coe_mul, mul_assoc])
  have hnn_eps : 2 * (a + η) * (b + η) ≤ 2 * a * b + ε := by
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηε : η ≤ ε / (2 * (a + b + 1)) := min_le_right _ _
    have hcalc : (2 : ℝ≥0) * (a + η) * (b + η) = 2 * a * b + 2 * η * (a + b + η) := by ring
    rw [hcalc]
    refine add_le_add le_rfl ?_
    calc 2 * η * (a + b + η) ≤ 2 * η * (a + b + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hη1) bot_le
      _ = η * (2 * (a + b + 1)) := by ring
      _ ≤ (ε / (2 * (a + b + 1))) * (2 * (a + b + 1)) :=
          mul_le_mul_of_nonneg_right hηε bot_le
      _ = ε := div_mul_cancel₀ ε (by positivity)
  calc ∫⁻ x in Ω, u x * v x ∂μ
      ≤ 2 * (a₁ : ℝ≥0∞) * (b₁ : ℝ≥0∞) := hmul_le
    _ ≤ 2 * ((a + η : ℝ≥0) : ℝ≥0∞) * ((b + η : ℝ≥0) : ℝ≥0∞) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 ha₁_lt'.le) bot_le)
          (ENNReal.coe_le_coe.2 hb₁_lt'.le) bot_le bot_le
    _ = ((2 * (a + η) * (b + η) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
    _ ≤ ((2 * a * b + ε : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hnn_eps
    _ = 2 * (a : ℝ≥0∞) * (b : ℝ≥0∞) + (ε : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]

/-- Orlicz–Hölder inequality (Harjulehto–Hästö 2019, Lemma 3.2.13) with constant `2` for
normed-group-valued functions. -/
theorem lintegral_enorm_mul_le_two_mul_ePhiNorm {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {f : α → E₁} {g : α → E₂}
    (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    ∫⁻ x in Ω, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      2 * ePhiNorm μ Ω φ f * ePhiNorm μ Ω (phiConjugate φ) g := by
  rw [ePhiNorm_def, ePhiNorm_def]
  exact lintegral_mul_le_two_mul_ePhiNormExt hφ hΩ hf.eNorm hg.eNorm

/-- Under weak `(A0)`, any `u ∈ L^φ(Ω)` is `μ`-integrable on every finite-measure subset `K ⊆ Ω`. -/
theorem lintegral_lt_top_of_memPhiOrliczExt {μ : Measure α} {Ω K : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (hw : HasWeakA0 μ Ω φ) {u : α → ℝ≥0∞} (hu : ePhiNormExt μ Ω φ u < ⊤)
    (hK_sub : K ⊆ Ω) (hK_fin : μ K < ⊤) :
    ∫⁻ x in K, u x ∂μ < ⊤ := by
  obtain ⟨β, hβ0, hβ_ae⟩ := hw
  simp only [ePhiNormExt_def, iInf_lt_iff, exists_prop] at hu
  obtain ⟨lam, hlam0, hmod, _⟩ := hu
  rw [phiExtModular_def] at hmod
  have hpt : (fun x ↦ u x / (lam : ℝ≥0∞)) ≤ᵐ[μ.restrict K]
      fun x ↦ ((L * β : ℝ≥0) : ℝ≥0∞) * phiExt φ x (u x / (lam : ℝ≥0∞)) + (β : ℝ≥0∞) := by
    have hres : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hK_sub le_rfl
    filter_upwards [ae_mono hres (ae_restrict_mem hΩ), ae_mono hres hβ_ae] with x hxΩ hxβ
    exact hφ.le_mul_phiExt_add_of_one_le hxΩ hβ0 hxβ (u x / (lam : ℝ≥0∞))
  have hdiv_fin : ∫⁻ x in K, u x / (lam : ℝ≥0∞) ∂μ < ⊤ := by
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · have hmodK : ∫⁻ x in K, phiExt φ x (u x / (lam : ℝ≥0∞)) ∂μ ≤ 1 :=
        (lintegral_mono_set hK_sub).trans hmod
      exact (mul_le_mul_of_nonneg_left hmodK bot_le).trans_lt
        (by rw [mul_one]; exact ENNReal.coe_lt_top)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by simpa using hK_fin)
  have heq : (fun x ↦ u x) = fun x ↦ (lam : ℝ≥0∞) * (u x / (lam : ℝ≥0∞)) := by
    funext x
    exact (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hlam0.ne') ENNReal.coe_ne_top).symm
  rw [heq, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hdiv_fin

/-- Under weak `(A0)`, every `f ∈ L^φ(Ω)` is Bochner integrable on every finite-measure subset
`K ⊆ Ω`. -/
theorem integrableOn_of_memPhiOrlicz {E : Type*} [NormedAddCommGroup E] {μ : Measure α}
    {Ω K : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) (hw : HasWeakA0 μ Ω φ) {f : α → E}
    (hf : MemPhiOrlicz μ Ω φ f) (hK_sub : K ⊆ Ω) (hK_fin : μ K < ⊤) :
    IntegrableOn f K μ :=
  ⟨hf.1.mono_set hK_sub,
    lintegral_lt_top_of_memPhiOrliczExt hφ hΩ hw
      (by simpa [ePhiNorm_def] using hf.ePhiNorm_lt_top hφ hΩ) hK_sub hK_fin⟩

/-- Under weak `(A0)`, every `f ∈ L^φ(Ω)` is locally integrable on `Ω` for any locally finite
measure (Harjulehto–Hästö 2019, Theorem 3.7.7;
$L^\varphi(\Omega) \subseteq L^1_{\mathrm{loc}}(\Omega)$). -/
theorem locallyIntegrableOn_of_memPhiOrlicz {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {L : ℝ≥0} {φ : X → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ)
    (hΩ : MeasurableSet Ω) (hw : HasWeakA0 μ Ω φ) {f : X → E}
    (hf : MemPhiOrlicz μ Ω φ f) :
    LocallyIntegrableOn f Ω μ := by
  intro x _
  obtain ⟨U, hxU, hU_open, hU_fin⟩ := μ.exists_isOpen_measure_lt_top x
  refine ⟨U ∩ Ω, inter_mem (mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hxU)) self_mem_nhdsWithin,
    ?_⟩
  exact integrableOn_of_memPhiOrlicz hφ hΩ hw hf inter_subset_right
    ((measure_mono inter_subset_left).trans_lt hU_fin)

end Inequalities

section ConvergenceAndCompleteness

variable {α : Type*} [MeasurableSpace α]

/-- Shared Fatou–Cauchy step for pointwise a.e. limit identification of Cauchy sequences. -/
private lemma tendsto_ePhiNormExt_of_liminf_le_ae {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {D : ℕ → α → ℝ≥0∞} {d : ℕ → ℕ → α → ℝ≥0∞}
    (hd_meas : ∀ m n : ℕ, AEMeasurable (d m n) (μ.restrict Ω))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNormExt μ Ω φ (d m n) ≤ (ε : ℝ≥0∞))
    (hliminf : ∀ N : ℕ, ∀ n ≥ N,
      D n ≤ᵐ[μ.restrict Ω] fun x ↦ liminf (fun m ↦ d (m + N) n x) atTop) :
    Tendsto (fun n ↦ ePhiNormExt μ Ω φ (D n)) atTop (𝓝 0) := by
  have hconv := isConvexPhiFunctionOn_convexSurrogatePhi hφ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · simp [hε_top]
  lift ε to ℝ≥0 using hε_top with ε₀
  have hε₀ : 0 < ε₀ := ENNReal.coe_pos.1 hε
  let δ : ℝ≥0 := ε₀ / (2 * L)
  have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
  have hδ : 0 < δ := div_pos hε₀ (mul_pos two_pos hL0)
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  filter_upwards [Filter.Ici_mem_atTop N] with n hn
  have hm : ∀ m : ℕ, AEMeasurable (d (m + N) n) (μ.restrict Ω) := fun m ↦ hd_meas (m + N) n
  have hbd : ∀ m : ℕ,
      ePhiNormExt μ Ω (convexSurrogatePhi φ) (d (m + N) n) ≤ (L : ℝ≥0∞) * (δ : ℝ≥0∞) :=
    fun m ↦ (ePhiNormExt_convexSurrogate_le hφ hΩ _).trans
      (mul_le_mul_of_nonneg_left (hN (m + N) (Nat.le_add_left N m) n hn) bot_le)
  have hnorm_lim : ePhiNormExt μ Ω φ (D n) ≤ 2 * ((L : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
    calc ePhiNormExt μ Ω φ (D n)
        ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ) (D n) :=
          ePhiNormExt_le_two_mul_convexSurrogate hφ hΩ _
      _ ≤ 2 * ePhiNormExt μ Ω (convexSurrogatePhi φ)
            (fun x ↦ liminf (fun m ↦ d (m + N) n x) atTop) :=
          mul_le_mul_of_nonneg_left (ePhiNormExt_mono_ae (hliminf N n hn)) bot_le
      _ ≤ 2 * liminf (fun m ↦ ePhiNormExt μ Ω (convexSurrogatePhi φ) (d (m + N) n)) atTop :=
          mul_le_mul_of_nonneg_left (ePhiNormExt_liminf_le_of_convex hconv hΩ hm) bot_le
      _ ≤ 2 * ((L : ℝ≥0∞) * (δ : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left (liminf_le_of_frequently_le' (Frequently.of_forall hbd)) bot_le
  refine hnorm_lim.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  congr 1
  dsimp [δ]
  exact mul_div_cancel₀ ε₀ (mul_pos two_pos hL0).ne'

/-- Pointwise lower semicontinuity of `y ↦ max (y - c) (c - y)` in `ℝ≥0∞`. -/
private lemma ennrealAbsDiff_le_liminf {u : ℕ → ℝ≥0∞} {v c : ℝ≥0∞}
    (hlim : Tendsto u atTop (𝓝 v)) :
    max (v - c) (c - v) ≤ liminf (fun m ↦ max (u m - c) (c - u m)) atTop := by
  have hnn_max : ∀ a b : ℝ≥0,
      ((nndist a b : ℝ≥0) : ℝ≥0∞) = max ((a : ℝ≥0∞) - b) ((b : ℝ≥0∞) - a) := by
    intro a b
    rcases le_total a b with hab | hba
    · have h1 : (a : ℝ≥0∞) - b = 0 := tsub_eq_zero_of_le (ENNReal.coe_le_coe.2 hab)
      have h2 : nndist a b = b - a := by
        rw [← NNReal.coe_inj, coe_nndist, NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hab)), neg_sub, NNReal.coe_sub hab]
      rw [h1, max_eq_right zero_le, h2, ENNReal.coe_sub]
    · have h1 : (b : ℝ≥0∞) - a = 0 := tsub_eq_zero_of_le (ENNReal.coe_le_coe.2 hba)
      have h2 : nndist a b = a - b := by
        rw [← NNReal.coe_inj, coe_nndist, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hba)), NNReal.coe_sub hba]
      rw [h1, max_eq_left zero_le, h2, ENNReal.coe_sub]
  cases v with
  | top =>
    cases c with
    | top => simp
    | coe c₀ =>
      have htop : Tendsto (fun m ↦ max (u m - (c₀ : ℝ≥0∞)) ((c₀ : ℝ≥0∞) - u m)) atTop (𝓝 ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hev : ∀ᶠ m in atTop, ((M + c₀ + 1 : ℝ≥0) : ℝ≥0∞) < u m :=
          ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim (M + c₀ + 1)
        refine hev.mono fun m hm ↦ ?_
        have hlt : (M : ℝ≥0∞) < u m - (c₀ : ℝ≥0∞) := by
          rw [lt_tsub_iff_right]
          have : (M : ℝ≥0∞) + (c₀ : ℝ≥0∞) < ((M + c₀ + 1 : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_add, ENNReal.coe_lt_coe]
            exact lt_add_one (M + c₀)
          exact this.trans hm
        exact hlt.trans_le (le_max_left _ _)
      rw [htop.liminf_eq]; exact le_top
  | coe v₀ =>
    cases c with
    | top =>
      have hev : ∀ᶠ m in atTop, u m < ((v₀ + 1 : ℝ≥0) : ℝ≥0∞) :=
        hlim.eventually (Iio_mem_nhds (ENNReal.coe_lt_coe.2 (lt_add_one v₀)))
      have hev_top : ∀ᶠ m in atTop, max (u m - ⊤) (⊤ - u m) = ⊤ := hev.mono fun m hm ↦ by
        lift u m to ℝ≥0 using (hm.trans ENNReal.coe_lt_top).ne with um
        simp
      rw [liminf_congr hev_top, liminf_const]; exact le_top
    | coe c₀ =>
      have hev_ne : ∀ᶠ m in atTop, u m ≠ ⊤ :=
        (hlim.eventually (Iio_mem_nhds ENNReal.coe_lt_top)).mono fun _ h ↦ h.ne
      have hlim_sub : Tendsto (fun m ↦ (u m).toNNReal) atTop (𝓝 v₀) := by
        simpa only [Function.comp_def, ENNReal.toNNReal_coe] using
          (ENNReal.tendsto_toNNReal (ENNReal.coe_ne_top : (v₀ : ℝ≥0∞) ≠ ⊤)).comp hlim
      have hev_eq : (fun m ↦ max (u m - (c₀ : ℝ≥0∞)) ((c₀ : ℝ≥0∞) - u m)) =ᶠ[atTop]
          fun m ↦ (nndist (u m).toNNReal c₀ : ℝ≥0∞) :=
        hev_ne.mono fun m hm ↦ by
          dsimp only
          conv_lhs => rw [← ENNReal.coe_toNNReal hm]
          exact (hnn_max (u m).toNNReal c₀).symm
      have hlim_edist : Tendsto (fun m ↦ (nndist (u m).toNNReal c₀ : ℝ≥0∞)) atTop
          (𝓝 (nndist v₀ c₀ : ℝ≥0∞)) :=
        ENNReal.tendsto_coe.2 (hlim_sub.nndist tendsto_const_nhds)
      rw [liminf_congr hev_eq, hlim_edist.liminf_eq, hnn_max]

/-- **Pointwise Cauchy convergence** for `ℝ≥0∞`-valued sequences: an `L^φ(Ω)`-Cauchy sequence
converging `μ`-a.e. to `v` converges to `v` in `L^φ(Ω)`. -/
theorem tendsto_ePhiNormExt_of_cauchySeq_of_tendsto_ae {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {u : ℕ → α → ℝ≥0∞} {v : α → ℝ≥0∞} (hu : ∀ m : ℕ, AEMeasurable (u m) (μ.restrict Ω))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNormExt μ Ω φ (fun x ↦ max (u m x - u n x) (u n x - u m x)) ≤ (ε : ℝ≥0∞))
    (hlim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun i ↦ u i x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦ ePhiNormExt μ Ω φ (fun x ↦ max (u n x - v x) (v x - u n x)))
      atTop (𝓝 0) := by
  refine tendsto_ePhiNormExt_of_liminf_le_ae hφ hΩ
    (fun m n ↦ ((hu m).sub (hu n)).max ((hu n).sub (hu m))) hcauchy fun N n _ ↦ ?_
  filter_upwards [hlim] with x hx
  rw [max_comm]
  exact ennrealAbsDiff_le_liminf (hx.comp (tendsto_add_atTop_nat N))

/-- **Pointwise Cauchy convergence** for normed-group-valued sequences: an `L^φ(Ω)`-Cauchy sequence
converging `μ`-a.e. to `g` converges to `g` in `L^φ(Ω)`. -/
theorem tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {f : ℕ → α → E} {g : α → E} (hf : ∀ m : ℕ, AEStronglyMeasurable (f m) (μ.restrict Ω))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) ≤ (ε : ℝ≥0∞))
    (hlim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun i ↦ f i x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ePhiNorm μ Ω φ (f n - g)) atTop (𝓝 0) := by
  simp_rw [ePhiNorm_def] at hcauchy ⊢
  refine tendsto_ePhiNormExt_of_liminf_le_ae hφ hΩ
    (fun m n ↦ ((hf m).sub (hf n)).eNorm) hcauchy fun N n _ ↦ ?_
  filter_upwards [hlim] with x hx
  have htend : Tendsto (fun m ↦ ‖(f (m + N) - f n) x‖ₑ) atTop (𝓝 ‖g x - f n x‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp
      ((hx.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds)
  rw [Pi.sub_apply, eNorm_sub_rev, htend.liminf_eq]

/-- Helper for `EReal` `±∞`-valued pointwise limits: `‖f n x - g.toReal‖ₑ` (or `⊤` at `±∞`) is
bounded below by `liminf_m ‖f (m + N) x - f n x‖ₑ`. -/
private lemma ereal_enorm_diff_le_liminf {u : ℕ → ℝ} {g : EReal} {c : ℝ}
    (hlim : Tendsto (fun m ↦ (u m : EReal)) atTop (𝓝 g)) :
    (if g = ⊤ ∨ g = ⊥ then ⊤ else ‖c - g.toReal‖ₑ) ≤
      liminf (fun m ↦ ‖u m - c‖ₑ) atTop := by
  by_cases hinf : g = ⊤ ∨ g = ⊥
  · simp only [hinf, ↓reduceIte]
    have htop : Tendsto (fun m ↦ ‖u m - c‖ₑ) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      rcases hinf with rfl | rfl
      · have hev : ∀ᶠ m in atTop, (((c + M + 1 : ℝ) : EReal)) < (u m : EReal) :=
          hlim.eventually (Ioi_mem_nhds (EReal.coe_lt_top _))
        refine hev.mono fun m hm ↦ ?_
        have hlt : c + (M : ℝ) + 1 < u m := by exact_mod_cast hm
        have hpos : 0 < u m - c := by linarith [M.coe_nonneg]
        have hdist : (M : ℝ) < |u m - c| := by rw [abs_of_pos hpos]; linarith [M.coe_nonneg]
        simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 hpos.ne')).2 hdist
      · have hev : ∀ᶠ m in atTop, (u m : EReal) < (((c - M - 1 : ℝ) : EReal)) :=
          hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe _))
        refine hev.mono fun m hm ↦ ?_
        have hlt : u m < c - (M : ℝ) - 1 := by exact_mod_cast hm
        have hneg : u m - c < 0 := by linarith [M.coe_nonneg]
        have hdist : (M : ℝ) < |u m - c| := by rw [abs_of_neg hneg]; linarith [M.coe_nonneg]
        simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 hneg.ne)).2 hdist
    rw [htop.liminf_eq]
  · simp only [hinf, ↓reduceIte]
    push Not at hinf
    lift g to ℝ using hinf with r
    have hr_lim : Tendsto u atTop (𝓝 r) := by
      simpa only [EReal.tendsto_coe] using hlim
    have htend : Tendsto (fun m ↦ ‖u m - c‖ₑ) atTop (𝓝 ‖r - c‖ₑ) :=
      continuous_eNorm.continuousAt.tendsto.comp (hr_lim.sub tendsto_const_nhds)
    rw [htend.liminf_eq, EReal.toReal_coe, eNorm_sub_rev]

/-- **Pointwise Cauchy convergence allowing `±∞` limits (`EReal`)**: a Cauchy sequence in
`L^φ(Ω)` converging a.e. in `[-∞, ∞]` to `g` converges in `L^φ(Ω)` to `fun x ↦ (g x).toReal`,
and `g` is finite a.e. on `Ω`. -/
theorem tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae_ereal {μ : Measure α} {Ω : Set α} {L : ℝ≥0}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    {f : ℕ → α → ℝ} {g : α → EReal} (hf : ∀ m : ℕ, AEStronglyMeasurable (f m) (μ.restrict Ω))
    (hg : AEMeasurable g (μ.restrict Ω))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) ≤ (ε : ℝ≥0∞))
    (hlim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun i ↦ (f i x : EReal)) atTop (𝓝 (g x))) :
    (∀ᵐ x ∂(μ.restrict Ω), g x ≠ ⊤ ∧ g x ≠ ⊥) ∧
      Tendsto (fun n ↦ ePhiNorm μ Ω φ (fun x ↦ f n x - (g x).toReal)) atTop (𝓝 0) := by
  let D : ℕ → α → ℝ≥0∞ := fun n x ↦ if g x = ⊤ ∨ g x = ⊥ then ⊤ else ‖f n x - (g x).toReal‖ₑ
  have hD_lim : Tendsto (fun n ↦ ePhiNormExt μ Ω φ (D n)) atTop (𝓝 0) := by
    simp only [ePhiNorm_def] at hcauchy
    refine tendsto_ePhiNormExt_of_liminf_le_ae hφ hΩ
      (fun m n ↦ ((hf m).sub (hf n)).eNorm) hcauchy fun N n _ ↦ ?_
    filter_upwards [hlim] with x hx
    exact ereal_enorm_diff_le_liminf (hx.comp (tendsto_add_atTop_nat N))
  obtain ⟨N₀, hN₀⟩ := ((ENNReal.tendsto_nhds_zero.1 hD_lim 1 zero_lt_one).and
    (Filter.Ici_mem_atTop 0)).exists
  have hD_meas : AEMeasurable (D N₀) (μ.restrict Ω) := by
    have hg_top : MeasurableSet {x : α | hg.mk g x = ⊤ ∨ hg.mk g x = ⊥} :=
      (measurableSet_eq_fun hg.measurable_mk measurable_const).union
        (measurableSet_eq_fun hg.measurable_mk measurable_const)
    have hmk_top : AEMeasurable
        (fun x ↦ if hg.mk g x = ⊤ ∨ hg.mk g x = ⊥ then (⊤ : ℝ≥0∞) else
          ‖f N₀ x - (g x).toReal‖ₑ) (μ.restrict Ω) := by
      have hm1 : Measurable (fun x ↦ if hg.mk g x = ⊤ ∨ hg.mk g x = ⊥ then (⊤ : ℝ≥0∞) else
          ‖(hf N₀).mk (f N₀) x - (hg.mk g x).toReal‖ₑ) :=
        Measurable.ite hg_top measurable_const
          (((hf N₀).measurable_mk.sub hg.measurable_mk.ereal_toReal).eNorm)
      refine hm1.aemeasurable.congr ?_
      filter_upwards [(hf N₀).ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
      simp [hfx, hgx]
    refine hmk_top.congr ?_
    filter_upwards [hg.ae_eq_mk] with x hx
    simp [D, hx]
  have hD_lt : ∀ᵐ x ∂(μ.restrict Ω), D N₀ x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hφ hΩ hD_meas (hN₀.1.trans_lt ENNReal.one_lt_top)
  have hg_fin : ∀ᵐ x ∂(μ.restrict Ω), g x ≠ ⊤ ∧ g x ≠ ⊥ := by
    filter_upwards [hD_lt] with x hx
    by_contra! hbad
    have hdisj : g x = ⊤ ∨ g x = ⊥ := or_iff_not_imp_left.2 fun h1 ↦ hbad h1
    simp [D, hdisj] at hx
  refine ⟨hg_fin, hD_lim.congr' ?_⟩
  filter_upwards with n
  rw [ePhiNorm_def]
  refine ePhiNormExt_congr_ae ?_
  filter_upwards [hg_fin] with x hx
  have hnot : ¬ (g x = ⊤ ∨ g x = ⊥) := by tauto
  simp [D, hnot]

/-- Helper constructing a strictly increasing subsequence with exponentially decaying consecutive
distances from a Cauchy sequence. -/
private lemma exists_subseq_decay {E : Type*} [NormedAddCommGroup E] {μ : Measure α} {Ω : Set α}
    {φ : α → ℝ≥0 → ℝ≥0∞} {f : ℕ → α → E}
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) < (ε : ℝ≥0∞)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k : ℕ, ePhiNorm μ Ω φ (f (σ (k + 1)) - f (σ k)) < ((2⁻¹ : ℝ≥0∞) ^ k) := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) < ((2⁻¹ : ℝ≥0∞) ^ k) := fun k ↦ by
    have hk_pos : (0 : ℝ≥0) < (2⁻¹ : ℝ≥0) ^ k := pow_pos (by norm_num) k
    simpa only [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat] using
      hcauchy ((2⁻¹ : ℝ≥0) ^ k) hk_pos
  choose N hN using hstep
  let σ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
  have hge_k : N k ≤ σ k := by
    cases k with
    | zero => exact le_rfl
    | succ k' => exact le_max_right _ _
  have hge_succ : N k ≤ σ (k + 1) := hge_k.trans (hσ_mono (Nat.lt_succ_self k)).le
  exact hN k (σ (k + 1)) hge_succ (σ k) hge_k

/-- **Riesz–Fischer subsequence convergence** (Harjulehto–Hästö 2019, Lemma 3.3.6): any Cauchy
sequence in `L^φ(Ω)` valued in a complete normed group has a subsequence converging `μ`-a.e. on
`Ω` and in `L^φ(Ω)` to an a.e. strongly measurable limit. -/
theorem exists_subseq_tendsto_ae_of_cauchySeq {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {f : ℕ → α → E}
    (hf : ∀ m : ℕ, AEStronglyMeasurable (f m) (μ.restrict Ω))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) < (ε : ℝ≥0∞)) :
    ∃ (σ : ℕ → ℕ) (g : α → E), StrictMono σ ∧ AEStronglyMeasurable g (μ.restrict Ω) ∧
      (∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x))) ∧
      Tendsto (fun k ↦ ePhiNorm μ Ω φ (f (σ k) - g)) atTop (𝓝 0) := by
  classical
  obtain ⟨σ, hσ_mono, hσ_lt⟩ := exists_subseq_decay hcauchy
  let d : ℕ → α → ℝ≥0∞ := fun k x ↦ ‖f (σ (k + 1)) x - f (σ k) x‖ₑ
  let w : α → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, d k x
  have hd_meas : ∀ k : ℕ, AEMeasurable (d k) (μ.restrict Ω) := fun k ↦
    ((hf (σ (k + 1))).sub (hf (σ k))).eNorm
  have hw_meas : AEMeasurable w (μ.restrict Ω) := AEMeasurable.tsum hd_meas
  have hw_norm : ePhiNormExt μ Ω φ w < ⊤ := by
    have hsum_le : (∑' k : ℕ, ePhiNormExt μ Ω φ (d k)) ≤ 2 := by
      have hterm : ∀ k : ℕ, ePhiNormExt μ Ω φ (d k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
        simpa [ePhiNorm_def, d] using (hσ_lt k).le
      exact (tsum_le_tsum hterm).trans_eq ENNReal.tsum_geometric_two
    exact (ePhiNormExt_tsum_le hφ hΩ hd_meas).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hsum_le.trans_lt (by norm_num)))
  have hw_ae_lt : ∀ᵐ x ∂(μ.restrict Ω), w x < ⊤ :=
    ae_lt_top_of_ePhiNormExt_lt_top hφ hΩ hw_meas hw_norm
  have hcauchy_ae : ∀ᵐ x ∂(μ.restrict Ω), CauchySeq (fun k ↦ f (σ k) x) := by
    filter_upwards [hw_ae_lt] with x hx
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun k ↦ d k x) (fun k ↦ ?_) hx.ne
    rw [edist_comm, eDist_eq_eNorm_sub]
  let g : α → E := fun x ↦
    if hx : CauchySeq (fun k ↦ f (σ k) x) then (cauchySeq_tendsto_of_complete hx).choose else 0
  have hg_lim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x)) := by
    filter_upwards [hcauchy_ae] with x hx
    simpa [g, hx] using (cauchySeq_tendsto_of_complete hx).choose_spec
  have hg_meas : AEStronglyMeasurable g (μ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hf (σ k)) hg_lim
  have hσ_cauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f (σ m) - f (σ n)) ≤ (ε : ℝ≥0∞) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm n hn ↦
      (hN (σ m) (hm.trans (hσ_mono.id_le m)) (σ n) (hn.trans (hσ_mono.id_le n))).le⟩
  exact ⟨σ, g, hσ_mono, hg_meas, hg_lim,
    tendsto_ePhiNorm_of_cauchySeq_of_tendsto_ae hφ hΩ (fun k ↦ hf (σ k)) hσ_cauchy hg_lim⟩

/-- **Completeness of `L^φ(Ω)` (Riesz–Fischer)**: every Cauchy sequence in `L^φ(Ω)` valued in a
complete normed group converges in `L^φ(Ω)` to an element of `L^φ(Ω)`. -/
theorem exists_memPhiOrlicz_tendsto_of_cauchySeq {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {μ : Measure α} {Ω : Set α} {L : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω) {f : ℕ → α → E}
    (hf : ∀ m : ℕ, MemPhiOrlicz μ Ω φ (f m))
    (hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ePhiNorm μ Ω φ (f m - f n) < (ε : ℝ≥0∞)) :
    ∃ g : α → E, MemPhiOrlicz μ Ω φ g ∧ Tendsto (fun n ↦ ePhiNorm μ Ω φ (f n - g)) atTop (𝓝 0) := by
  obtain ⟨σ, g, hσ_mono, hg_meas, _, hsub⟩ :=
    exists_subseq_tendsto_ae_of_cauchySeq hφ hΩ (fun m ↦ (hf m).1) hcauchy
  have htend : Tendsto (fun n ↦ ePhiNorm μ Ω φ (f n - g)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    lift ε to ℝ≥0 using hε_top with ε₀
    have hε₀ : 0 < ε₀ := ENNReal.coe_pos.1 hε
    have hL0 : 0 < L := zero_lt_one.trans_le hφ.one_le
    let δ : ℝ≥0 := ε₀ / (4 * L)
    have hδ : 0 < δ := div_pos hε₀ (mul_pos (by norm_num) hL0)
    obtain ⟨N₁, hN₁⟩ := hcauchy δ hδ
    obtain ⟨N₂, hN₂⟩ := (Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hsub
      (δ : ℝ≥0∞) (ENNReal.coe_pos.2 hδ)))
    filter_upwards [Filter.Ici_mem_atTop (max N₁ N₂)] with n hn
    have hsplit : f n - g = (f n - f (σ n)) + (f (σ n) - g) := by
      funext x; simp [sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ePhiNorm μ Ω φ (f n - f (σ n)) ≤ (δ : ℝ≥0∞) :=
      (hN₁ n ((le_max_left _ _).trans hn) (σ n)
        (((le_max_left _ _).trans hn).trans (hσ_mono.id_le n))).le
    have h2 : ePhiNorm μ Ω φ (f (σ n) - g) ≤ (δ : ℝ≥0∞) := hN₂ n ((le_max_right _ _).trans hn)
    calc ePhiNorm μ Ω φ ((f n - f (σ n)) + (f (σ n) - g))
        ≤ ((2 * L : ℝ≥0) : ℝ≥0∞) *
            (ePhiNorm μ Ω φ (f n - f (σ n)) + ePhiNorm μ Ω φ (f (σ n) - g)) :=
          ePhiNorm_add_le hφ hΩ ((hf n).1.sub (hf (σ n)).1) ((hf (σ n)).1.sub hg_meas)
      _ ≤ ((2 * L : ℝ≥0) : ℝ≥0∞) * ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le
      _ = ((2 * L * (2 * δ) : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring
      _ = (ε₀ : ℝ≥0∞) := by
          congr 1; dsimp [δ]; field_simp [hL0.ne']; norm_num
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 htend 1 zero_lt_one))
  have hg_mem : MemPhiOrlicz μ Ω φ g := by
    refine (memPhiOrlicz_iff_ePhiNorm_lt_top hφ hΩ).2 ⟨hg_meas, ?_⟩
    have hg_eq : g = -(f N₀ - g) + f N₀ := by funext x; simp
    have hm1 : AEStronglyMeasurable (-(f N₀ - g)) (μ.restrict Ω) := ((hf N₀).1.sub hg_meas).neg
    have hnorm1 : ePhiNorm μ Ω φ (-(f N₀ - g)) ≤ 1 := by
      rw [ePhiNorm_neg]; exact hN₀ N₀ le_rfl
    rw [hg_eq]
    exact (ePhiNorm_add_le hφ hΩ hm1 (hf N₀).1).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.2 ⟨hnorm1.trans_lt ENNReal.one_lt_top,
          (hf N₀).ePhiNorm_lt_top hφ hΩ⟩))
  exact ⟨g, hg_mem, htend⟩

/-- Dominated convergence in `L^φ(Ω)` for weak $\Phi$-functions satisfying `(aDec)_q` (`1 ≤ q`). -/
theorem tendsto_ePhiNormExt_of_dominated {μ : Measure α} {Ω : Set α} {L K : ℝ≥0} {q : ℝ}
    {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (hdec : HasADecWith Ω q K φ) (hq : 1 ≤ q) {u : ℕ → α → ℝ≥0∞}
    (hu : ∀ n : ℕ, AEMeasurable (u n) (μ.restrict Ω)) {bound : α → ℝ≥0∞}
    (hbound_fin : ePhiNormExt μ Ω φ bound < ⊤) (hle : ∀ n : ℕ, u n ≤ᵐ[μ.restrict Ω] bound)
    (hlim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun n ↦ u n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ePhiNormExt μ Ω φ (u n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · simp [hε_top]
  lift ε to ℝ≥0 using hε_top with ε₀
  have hε₀ : 0 < ε₀ := ENNReal.coe_pos.1 hε
  let M : ℝ≥0 := max L K
  have hM0 : 0 < M := zero_lt_one.trans_le (hφ.one_le.trans (le_max_left _ _))
  let c : ℝ≥0 := (M + 1) / ε₀
  have hc0 : 0 < c := div_pos (by positivity) hε₀
  have hmod_bound_fin : phiExtModular μ Ω φ (fun x ↦ (c : ℝ≥0∞) * bound x) ≠ ∞ :=
    (phiExtModular_const_mul_lt_top_of_aDec hφ hΩ hdec (zero_le_one.trans hq) hbound_fin c).ne
  have hm : ∀ n : ℕ, AEMeasurable (fun x ↦ phiExt φ x ((c : ℝ≥0∞) * u n x)) (μ.restrict Ω) :=
    fun n ↦ aemeasurable_phiExt_comp hφ hΩ ((hu n).const_mul _)
  have hdom : ∀ n : ℕ, (fun x ↦ phiExt φ x ((c : ℝ≥0∞) * u n x)) ≤ᵐ[μ.restrict Ω]
      fun x ↦ phiExt φ x ((c : ℝ≥0∞) * bound x) := fun n ↦
    (hle n).mono fun x hx ↦ phiExt_mono φ x (mul_le_mul_of_nonneg_left hx bot_le)
  have hpt_lim : ∀ᵐ x ∂(μ.restrict Ω),
      Tendsto (fun n ↦ phiExt φ x ((c : ℝ≥0∞) * u n x)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hΩ, hlim] with x hx hux
    have hmul_lim : Tendsto (fun n ↦ (c : ℝ≥0∞) * u n x) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hux (Or.inr ENNReal.coe_ne_top)
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.1 ((hφ.tendsto_zero hx) (Iic_mem_nhds hδ))
    let r₀ : ℝ≥0 := ⟨r / 2, (half_pos hr0).le⟩
    have hev_lt : ∀ᶠ n in atTop, (c : ℝ≥0∞) * u n x ≤ (r₀ : ℝ≥0∞) :=
      (ENNReal.tendsto_nhds_zero.1 hmul_lim) (r₀ : ℝ≥0∞) (ENNReal.coe_pos.2 (half_pos hr0))
    refine hev_lt.mono fun n hn ↦ ?_
    rcases eq_or_ne ((c : ℝ≥0∞) * u n x) 0 with hz | hnz
    · simp [hz, hφ.map_zero hx]
    · have hne : (c : ℝ≥0∞) * u n x ≠ ⊤ := (hn.trans_lt ENNReal.coe_lt_top).ne
      lift ((c : ℝ≥0∞) * u n x) to ℝ≥0 using hne with t ht
      have ht_pos : 0 < t := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 (ht ▸ hnz))
      have ht_ball : t ∈ Metric.ball 0 r ∩ Ioi 0 := by
        refine ⟨Metric.mem_ball.2 ?_, ht_pos⟩
        have ht_le : t ≤ r₀ := ENNReal.coe_le_coe.1 (ht.symm ▸ hn)
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
        exact (NNReal.coe_le_coe.2 ht_le).trans_lt (half_lt_self hr0)
      rw [hφ.phiExt_coe hx t]
      exact hr ht_ball
  have hmod_tend : Tendsto (fun n ↦ phiExtModular μ Ω φ (fun x ↦ (c : ℝ≥0∞) * u n x))
      atTop (𝓝 0) := by
    rw [phiExtModular_def] at hmod_bound_fin
    have htend := tendsto_lintegral_of_dominated_convergence'
      (fun x ↦ phiExt φ x ((c : ℝ≥0∞) * bound x)) hm hdom hmod_bound_fin hpt_lim
    simpa [phiExtModular_def] using htend
  have hev_le1 : ∀ᶠ n in atTop, phiExtModular μ Ω φ (fun x ↦ (c : ℝ≥0∞) * u n x) ≤ 1 :=
    (ENNReal.tendsto_nhds_zero.1 hmod_tend) 1 zero_lt_one
  filter_upwards [hev_le1] with n hn
  have hnorm_mul := ePhiNormExt_le_of_aDec (μ := μ) hφ hΩ hdec hq (fun x ↦ (c : ℝ≥0∞) * u n x)
  rw [ePhiNormExt_const_mul hφ hΩ c (u n)] at hnorm_mul
  have hmax_le1 : max (phiExtModular μ Ω φ (fun x ↦ (c : ℝ≥0∞) * u n x))
      ((phiExtModular μ Ω φ (fun x ↦ (c : ℝ≥0∞) * u n x)) ^ (1 / q)) ≤ 1 :=
    max_le hn (ENNReal.rpow_le_one hn (one_div_nonneg.2 (zero_le_one.trans hq)))
  have hM_bound : ePhiNormExt μ Ω φ (u n) * (c : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    rw [mul_comm]
    exact hnorm_mul.trans ((mul_le_mul_of_nonneg_left hmax_le1 bot_le).trans_eq (mul_one _))
  have hc0' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc0.ne'
  have hdiv : ePhiNormExt μ Ω φ (u n) ≤ (M : ℝ≥0∞) / (c : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc0') (Or.inl ENNReal.coe_ne_top)).2 hM_bound
  have hMc : M / c ≤ ε₀ := by
    rw [div_le_iff₀ hc0]
    calc M ≤ M + 1 := le_add_right le_rfl
      _ = ε₀ * c := by dsimp [c]; field_simp [hε₀.ne']
  exact hdiv.trans (by rw [← ENNReal.coe_div hc0.ne', ENNReal.coe_le_coe]; exact hMc)

/-- Dominated convergence in `L^φ(Ω)` for normed-group-valued functions under `(aDec)_q`. -/
theorem tendsto_ePhiNorm_of_dominated {E : Type*} [SeminormedAddCommGroup E] {μ : Measure α}
    {Ω : Set α} {L K : ℝ≥0} {q : ℝ} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsWeakPhiFunctionOnWith Ω L φ) (hΩ : MeasurableSet Ω)
    (hdec : HasADecWith Ω q K φ) (hq : 1 ≤ q) {f : ℕ → α → E}
    (hf : ∀ n : ℕ, AEStronglyMeasurable (f n) (μ.restrict Ω)) {bound : α → ℝ≥0∞}
    (hbound_fin : ePhiNormExt μ Ω φ bound < ⊤)
    (hle : ∀ n : ℕ, (fun x ↦ ‖f n x‖ₑ) ≤ᵐ[μ.restrict Ω] bound)
    (hlim : ∀ᵐ x ∂(μ.restrict Ω), Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ePhiNorm μ Ω φ (f n)) atTop (𝓝 0) := by
  simp_rw [ePhiNorm_def]
  exact tendsto_ePhiNormExt_of_dominated hφ hΩ hdec hq (fun n ↦ (hf n).eNorm) hbound_fin hle
    (hlim.mono fun _ hx ↦ by
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto (0 : E)).comp hx)

end ConvergenceAndCompleteness

section PowerAndSeparationWitnesses

/-- Pointwise evaluation of `phiExt (powerPhi p)` on `ℝ≥0∞` for `1 ≤ p`. -/
theorem phiExt_powerPhi {α : Type*} {p : ℝ} (hp : 1 ≤ p) (x : α) (u : ℝ≥0∞) :
    phiExt (powerPhi p) x u = u ^ p := by
  let _ : MeasurableSpace α := ⊤
  have hconv := isConvexPhiFunction_powerPhi (α := α) hp
  cases u with
  | top =>
    rw [hconv.1.phiExt_top (x := x) trivial, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp)]
  | coe r =>
    rw [hconv.1.phiExt_coe (x := x) trivial, powerPhi_apply]

/-- **Exact `L^p(Ω)` extended-profile norm recovery (`1 ≤ p < ∞`)**:
`ePhiNormExt μ Ω (powerPhi p) u = (∫⁻ x in Ω, u x ^ p ∂μ) ^ (1 / p)`. -/
theorem ePhiNormExt_powerPhi {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    {p : ℝ} (hp : 1 ≤ p) (u : α → ℝ≥0∞) :
    ePhiNormExt μ Ω (powerPhi p) u = (∫⁻ x in Ω, u x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (phiExtModular μ Ω (powerPhi p) (fun x ↦ u x / (c : ℝ≥0∞)) ≤ 1 ↔
        (∫⁻ x in Ω, u x ^ p ∂μ) ^ (1 / p) ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcp0 : (c : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
    have hcp_top : (c : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
    have hfn : ∀ x, phiExt (powerPhi p) x (u x / (c : ℝ≥0∞)) =
        ((c : ℝ≥0∞) ^ p)⁻¹ * u x ^ p := fun x ↦ by
      rw [phiExt_powerPhi hp, ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, mul_comm]
    rw [phiExtModular_def]
    simp_rw [hfn, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hcp0)]
    rw [ENNReal.inv_mul_le_iff hcp0 hcp_top, mul_one, one_div,
      ENNReal.rpow_inv_le_iff hp0]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_) ?_
  · have hc : 0 < ((∫⁻ x in Ω, u x ^ p ∂μ) ^ (1 / p)).toNNReal + ε :=
      add_pos_of_nonneg_of_pos zero_le hε
    rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add, ePhiNormExt_def]
    exact iInf₂_le_of_le _ hc <| iInf_le _ <| (hcond hc).2 <|
      (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add
  · rw [ePhiNormExt_def]
    exact le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint

/-- **Exact `L^p(Ω)` norm recovery (`1 ≤ p < ∞`)**:
`ePhiNorm μ Ω (powerPhi p) f = eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω)`. -/
theorem ePhiNorm_powerPhi {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {μ : Measure α} {Ω : Set α} {p : ℝ} (hp : 1 ≤ p) {f : α → E}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    ePhiNorm μ Ω (powerPhi p) f = eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [ePhiNorm_def, ePhiNormExt_powerPhi hp,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le, eLpNorm', one_div]

/-- Unconditional `L^p(Ω)` membership recovery (`1 ≤ p < ∞`) for `powerPhi p`. -/
theorem memPhiOrlicz_powerPhi_iff {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {μ : Measure α} {Ω : Set α} (hΩ : MeasurableSet Ω) {p : ℝ} (hp : 1 ≤ p) {f : α → E} :
    MemPhiOrlicz μ Ω (powerPhi p) f ↔ MemLp f (ENNReal.ofReal p) (μ.restrict Ω) := by
  have hweak := (isConvexPhiFunction_powerPhi (α := α) hp).1.mono (subset_univ Ω)
  rw [memPhiOrlicz_iff_ePhiNorm_lt_top hweak hΩ]
  exact ⟨fun ⟨hf, hlt⟩ ↦ by rwa [MemLp, ← ePhiNorm_powerPhi hp hf],
    fun h ↦ ⟨h.aestronglyMeasurable, (ePhiNorm_powerPhi hp h.aestronglyMeasurable).trans_lt h⟩⟩

/-- Negative separation witness on `(ℝ², volume)`: the constant function `1 : ℝ² → ℝ` fails
`MemPhiOrlicz` for `doublePhasePhi 1 2 (fun _ ↦ 1)`. -/
theorem not_memPhiOrlicz_doublePhasePhi_const_one :
    ¬ MemPhiOrlicz (volume : Measure (EuclideanSpace ℝ (Fin 2))) univ
      (doublePhasePhi 1 2 (fun _ ↦ 1)) (fun _ ↦ (1 : ℝ)) := by
  intro h
  have hweak := (isConvexPhiFunction_doublePhasePhi (a := fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1)
    le_rfl (by norm_num : (1 : ℝ) ≤ 2) measurable_const).1
  have hlt := h.ePhiNorm_lt_top hweak MeasurableSet.univ
  simp only [ePhiNorm_def, ePhiNormExt_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨lam, hlam0, hmod, _⟩ := hlt
  have hpos :
      (0 : ℝ≥0∞) < doublePhasePhi 1 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) 0 (1 / lam) := by
    simp only [doublePhasePhi_apply, ENNReal.coe_one, one_mul, ENNReal.rpow_one]
    exact lt_of_lt_of_le (ENNReal.coe_pos.2 (div_pos one_pos hlam0)) le_self_add
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ phiExt (doublePhasePhi 1 2 (fun _ ↦ 1)) x
      (‖(1 : ℝ)‖ₑ / (lam : ℝ≥0∞))) =
      fun _ ↦ doublePhasePhi 1 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) 0 (1 / lam) := by
    funext x
    have he : ‖(1 : ℝ)‖ₑ / (lam : ℝ≥0∞) = ((1 / lam : ℝ≥0) : ℝ≥0∞) := by
      rw [eNorm_one, ← ENNReal.coe_one, ENNReal.coe_div hlam0.ne']
    rw [he, hweak.phiExt_coe trivial]
    simp only [doublePhasePhi_apply]
  have htop : phiExtModular (volume : Measure (EuclideanSpace ℝ (Fin 2))) univ
      (doublePhasePhi 1 2 (fun _ ↦ 1)) (fun _ ↦ ‖(1 : ℝ)‖ₑ / (lam : ℝ≥0∞)) = ⊤ := by
    rw [phiExtModular_def, Measure.restrict_univ, heq, lintegral_const,
      measure_univ_of_isAddLeftInvariant, ENNReal.mul_top hpos.ne']
  exact (htop ▸ hmod).not_gt ENNReal.one_lt_top

end PowerAndSeparationWitnesses

end PaperLib.MeasureTheory.GeneralizedOrlicz
