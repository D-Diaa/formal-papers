/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.UnboundedLiouvillian

import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# Generator Identification and Semigroup Laws for Unbounded GKSL Dynamics

This module proves Stone–Liouvillian generator identification for
`PaperLib.QuantumDynamics.unitaryConjSemigroup`, trace annihilation of
`unboundedHamiltonianLiouvillian` and `unboundedLindbladian`, constructs
`PaperLib.QuantumDynamics.unboundedLindbladSemigroup` via Phillips' bounded perturbation theorem on
`PaperLib.OperatorIdeal.TraceClassEnd H`, and establishes its generator identification, semigroup
laws, strong continuity, and strong differentiability on `[0, ∞)`.

## Main declarations

- `PaperLib.QuantumDynamics.complexGenerator_unitaryConjSemigroup`: the complex generator of
  `unitaryConjSemigroup H₀ hH₀` equals `unboundedHamiltonianLiouvillian H₀ hH₀`.
- `PaperLib.QuantumDynamics.traceClassTraceCLM_unboundedHamiltonianLiouvillian`,
  `PaperLib.QuantumDynamics.traceClassTraceCLM_unboundedLindbladian`: trace annihilation on the
  domain.
- `PaperLib.QuantumDynamics.unboundedLindbladStronglyContinuousSemigroup`,
  `PaperLib.QuantumDynamics.generator_unboundedLindbladStronglyContinuousSemigroup`,
  `PaperLib.QuantumDynamics.isComplexLinear_unboundedLindbladStronglyContinuousSemigroup`,
  `PaperLib.QuantumDynamics.complexGenerator_unboundedLindbladStronglyContinuousSemigroup`:
  real/complex semigroup construction and generator identification.
- `PaperLib.QuantumDynamics.unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.unboundedLindbladSemigroup_def`,
  `PaperLib.QuantumDynamics.unboundedLindbladSemigroup_zero`,
  `PaperLib.QuantumDynamics.unboundedLindbladSemigroup_zero_apply`,
  `PaperLib.QuantumDynamics.unboundedLindbladSemigroup_add`,
  `PaperLib.QuantumDynamics.unboundedLindbladSemigroup_add_apply`,
  `PaperLib.QuantumDynamics.continuous_unboundedLindbladSemigroup_apply`,
  `PaperLib.QuantumDynamics.hasDerivWithinAt_unboundedLindbladSemigroup`,
  `PaperLib.QuantumDynamics.hasDerivWithinAt_unboundedLindbladSemigroup_apply`: unbounded quantum
  dynamical semigroup and strong differentiability.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Filter Finset InnerProductSpace MeasureTheory Set TauCeti intervalIntegral
open PaperLib.OperatorIdeal
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.QuantumDynamics

universe u

private lemma linearPMap_eq_apply_complex {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {f g : E →ₗ.[ℂ] F} (h : f = g) {x : E}
    (hf : x ∈ f.domain) (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
  subst h
  rfl

private lemma linearPMap_eq_apply_real {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f g : E →ₗ.[ℝ] F} (h : f = g) {x : E}
    (hf : x ∈ f.domain) (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
  subst h
  rfl

section UnitaryDomainHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma unitary_mem_domain_of_gen {U : TauCeti.Semigroups.StronglyContinuousGroup H}
    {hU : U.IsUnitary} {H₀ : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = Complex.I • H₀)
    {w : H} (hw : w ∈ H₀.domain) : w ∈ U.domain := by
  rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen, LinearPMap.smul_domain]
  exact hw

private lemma unitary_generator_apply_of_gen {U : TauCeti.Semigroups.StronglyContinuousGroup H}
    {hU : U.IsUnitary} {H₀ : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = Complex.I • H₀)
    {w : H} (hwU : w ∈ U.domain) (hwH : w ∈ H₀.domain) :
    U.generator ⟨w, by rw [U.generator_domain]; exact hwU⟩ = Complex.I • H₀ ⟨w, hwH⟩ := by
  have h1 := U.complexGenerator_apply hU
    ⟨w, by rw [U.complexGenerator_domain, U.mem_complexDomain_iff]; exact hwU⟩
  have h2 := linearPMap_eq_apply_complex hgen
    (by rw [U.complexGenerator_domain, U.mem_complexDomain_iff]; exact hwU)
    (by rw [LinearPMap.smul_domain]; exact hwH)
  rw [LinearPMap.smul_apply] at h2
  exact h1.symm.trans h2

private lemma norm_unitaryGroupCLM_le_one (U : TauCeti.Semigroups.StronglyContinuousGroup H)
    (hU : U.IsUnitary) (t : ℝ) :
    ‖PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply]
    exact (U t).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (hU.opNorm_le_one t))

end UnitaryDomainHelpers

section UnboundedGeneratorSec

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasDerivAt_unitaryConjCLM_eval
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary)
    {H₀ : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = Complex.I • H₀)
    {ρ τ : TraceClassEnd H} (hdom : ∀ x ∈ H₀.domain, ρ.toContinuousLinearMap x ∈ H₀.domain)
    (hτ : ∀ (x : H) (hx : x ∈ H₀.domain), τ.toContinuousLinearMap x =
      H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ - ρ.toContinuousLinearMap (H₀ ⟨x, hx⟩))
    {x : H} (hx : x ∈ H₀.domain) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ (unitaryConjCLM
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-r)) ρ).toContinuousLinearMap x)
      ((unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
        ((-Complex.I) • τ)).toContinuousLinearMap x)
      s := by
  have hxU := unitary_mem_domain_of_gen hgen hx
  have hsxU : U s x ∈ U.domain := U.map_mem_domain ⟨x, hxU⟩ s
  have hsxH : U s x ∈ H₀.domain := by
    rwa [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen,
      LinearPMap.smul_domain] at hsxU
  have hUx_deriv : HasDerivAt (fun r : ℝ ↦ U r x) (Complex.I • U s (H₀ ⟨x, hx⟩)) s := by
    have hd := U.hasDerivAt ⟨x, hxU⟩ s
    rw [unitary_generator_apply_of_gen hgen hxU hx, hU.map_smul] at hd
    exact hd
  let y : ℝ → H := fun r ↦ ρ.toContinuousLinearMap (U r x)
  have hy_deriv : HasDerivAt y (Complex.I • ρ.toContinuousLinearMap (H₀ ⟨U s x, hsxH⟩)) s := by
    have hd := (ρ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hUx_deriv
    have hcomm : U.generator ⟨U s x, by rw [U.generator_domain]; exact hsxU⟩ =
        U s (U.generator ⟨x, by rw [U.generator_domain]; exact hxU⟩) := U.generator_map ⟨x, hxU⟩ s
    rw [unitary_generator_apply_of_gen hgen hsxU hsxH, unitary_generator_apply_of_gen hgen hxU hx,
      hU.map_smul] at hcomm
    change HasDerivAt y (ρ.toContinuousLinearMap (Complex.I • U s (H₀ ⟨x, hx⟩))) s at hd
    rw [← hcomm, ContinuousLinearMap.map_smul] at hd
    exact hd
  have hys_H : y s ∈ H₀.domain := hdom (U s x) hsxH
  have hys_U := unitary_mem_domain_of_gen hgen hys_H
  have hUys_deriv :
      HasDerivAt (fun r : ℝ ↦ U (-r) (y s)) (-U (-s) (Complex.I • H₀ ⟨y s, hys_H⟩)) s := by
    have hd := (U.hasDerivAt ⟨y s, hys_U⟩ (-s)).scomp s (hasDerivAt_neg s)
    rw [unitary_generator_apply_of_gen hgen hys_U hys_H] at hd
    simpa only [Function.comp_def, neg_smul, one_smul] using hd
  have hval_eq (r : ℝ) :
      (unitaryConjCLM
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-r)) ρ).toContinuousLinearMap x =
        U (-r) (y r) := by
    simp [y, PaperLib.ContinuousLinearMap.adjoint_unitaryGroupCLM]
  have hrhs_eq :
      (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
        ((-Complex.I) • τ)).toContinuousLinearMap x =
        U (-s) (Complex.I • ρ.toContinuousLinearMap (H₀ ⟨U s x, hsxH⟩)) -
          U (-s) (Complex.I • H₀ ⟨y s, hys_H⟩) := by
    simp only [toContinuousLinearMap_unitaryConjCLM, ContinuousLinearMap.comp_apply,
      PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply,
      PaperLib.ContinuousLinearMap.adjoint_unitaryGroupCLM, neg_neg,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, hτ (U s x) hsxH, y]
    rw [← (U (-s)).map_sub]
    congr 1
    module
  simp_rw [hval_eq]
  rw [hrhs_eq, hasDerivAt_iff_tendsto_slope]
  set y' : H := Complex.I • ρ.toContinuousLinearMap (H₀ ⟨U s x, hsxH⟩)
  have hterm1 : Tendsto (fun r : ℝ ↦ U (-r) (slope y s r)) (𝓝[≠] s) (𝓝 (U (-s) y')) := by
    have hdiff : Tendsto (fun r : ℝ ↦ U (-r) (slope y s r - y')) (𝓝[≠] s) (𝓝 0) :=
      squeeze_zero_norm (fun r ↦ (U (-r)).le_opNorm _ |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) (hU.opNorm_le_one (-r))))
        (tendsto_iff_norm_sub_tendsto_zero.1 (hasDerivAt_iff_tendsto_slope.1 hy_deriv))
    simpa only [Function.comp_def, map_sub, sub_add_cancel, zero_add] using
      hdiff.add (((U.continuous_orbit y').comp continuous_neg).continuousWithinAt)
  have hsum := hterm1.add (hasDerivAt_iff_tendsto_slope.1 hUys_deriv)
  rw [← sub_eq_add_neg] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_module, map_sub, map_smul]
  module

private lemma tendsto_unitaryConjCLM_genQuot
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary)
    {H₀ : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = Complex.I • H₀)
    (hH₀_dense : Dense (H₀.domain : Set H)) {ρ τ : TraceClassEnd H}
    (hdom : ∀ x ∈ H₀.domain, ρ.toContinuousLinearMap x ∈ H₀.domain)
    (hτ : ∀ (x : H) (hx : x ∈ H₀.domain), τ.toContinuousLinearMap x =
      H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ - ρ.toContinuousLinearMap (H₀ ⟨x, hx⟩)) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
      (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ - ρ))
      (𝓝[>] 0) (𝓝 ((-Complex.I) • τ)) := by
  have hcont_orb : Continuous fun s : ℝ ↦
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)) ((-Complex.I) • τ) :=
    continuous_unitaryConjCLM_orbit
      (fun s ↦ PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
      (fun s ↦ norm_unitaryGroupCLM_le_one U hU (-s))
      (fun y ↦ by simpa only [Function.comp_def,
        PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply] using
        (U.continuous_orbit y).comp continuous_neg)
      ((-Complex.I) • τ)
  let toCLM := OperatorGauge.Carrier.toContinuousLinearMapL
    ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  have hint_eq {t : ℝ} (_ht : 0 ≤ t) :
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ - ρ =
      ∫ s in (0 : ℝ)..t,
        unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
          ((-Complex.I) • τ) := by
    have hint_clm : IntervalIntegrable
        (fun s ↦ toCLM (unitaryConjCLM
          (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)) ((-Complex.I) • τ)))
        volume 0 t := (toCLM.continuous.comp hcont_orb).intervalIntegrable 0 t
    have hint_eq_clm :
        (∫ s in (0 : ℝ)..t,
            unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
              ((-Complex.I) • τ)).toContinuousLinearMap =
          ∫ s in (0 : ℝ)..t, toCLM (unitaryConjCLM
            (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)) ((-Complex.I) • τ)) := by
      simpa only [toCLM, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        toContinuousLinearMap_intervalIntegral (hcont_orb.intervalIntegrable 0 t)
    apply OperatorGauge.Carrier.ext
    rw [hint_eq_clm]
    have hfun_eq :
        ⇑((unitaryConjCLM
            (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ -
              ρ).toContinuousLinearMap) =
          ⇑(∫ s in (0 : ℝ)..t,
            toCLM (unitaryConjCLM
              (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)) ((-Complex.I) • τ))) := by
      refine Continuous.ext_on hH₀_dense
        ((unitaryConjCLM
          (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ -
            ρ).toContinuousLinearMap.continuous)
        ((∫ s in (0 : ℝ)..t,
          toCLM (unitaryConjCLM
            (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
              ((-Complex.I) • τ))).continuous)
        fun y hy ↦ ?_
      rw [ContinuousLinearMap.intervalIntegral_apply hint_clm y]
      have hcont_y : Continuous (fun s : ℝ ↦
          ((unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)))
            ((-Complex.I) • τ)).toContinuousLinearMap y) := by
        simpa only [Function.comp_def, toCLM,
          OperatorGauge.Carrier.toContinuousLinearMapL_apply, ContinuousLinearMap.apply_apply]
          using ((ContinuousLinearMap.apply ℂ H y).continuous.comp
            (toCLM.continuous.comp hcont_orb))
      have hint_y : IntervalIntegrable (fun s : ℝ ↦
          ((unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s)))
            ((-Complex.I) • τ)).toContinuousLinearMap y) volume 0 t :=
        hcont_y.intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_unitaryConjCLM_eval U hU hgen hdom hτ hy s) hint_y
      simpa [toCLM, PaperLib.ContinuousLinearMap.unitaryGroupCLM_zero,
        ContinuousLinearMap.adjoint_id] using hftc.symm
    exact ContinuousLinearMap.ext (congrFun hfun_eq)
  have h0 : unitaryConjCLM (ContinuousLinearMap.id ℂ H) τ = τ := by
    ext x
    simp [unitaryConjCLM_def, sandwichCLM_def, ContinuousLinearMap.adjoint_id]
  have hd : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-s))
        ((-Complex.I) • τ)) ((-Complex.I) • τ) 0 := by
    simpa [h0] using intervalIntegral.integral_hasDerivAt_right (hcont_orb.intervalIntegrable 0 0)
      (hcont_orb.stronglyMeasurableAtFilter volume (𝓝 0)) hcont_orb.continuousAt
  refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [slope_def_module, sub_zero, intervalIntegral.integral_same, one_div, hint_eq ht.le]

private lemma tendsto_reflect_of_tendsto_unitaryConjCLM
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary)
    {H₀ : H →ₗ.[ℂ] H} (hgen : U.complexGenerator hU = Complex.I • H₀) {ρ σ : TraceClassEnd H}
    (hσ : Tendsto (fun t : ℝ ↦ (1 / t) •
      (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ - ρ))
      (𝓝[>] 0) (𝓝 σ)) {x : H} (hx : x ∈ H₀.domain) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (U.reflect t (ρ.toContinuousLinearMap x) -
        ρ.toContinuousLinearMap x)) (𝓝[>] 0)
      (𝓝 (σ.toContinuousLinearMap x - ρ.toContinuousLinearMap (Complex.I • H₀ ⟨x, hx⟩))) := by
  have hxU := unitary_mem_domain_of_gen hgen hx
  have hUx_tend : Tendsto (fun t : ℝ ↦ (1 / t) • (U t x - x)) (𝓝[>] 0)
      (𝓝 (Complex.I • H₀ ⟨x, hx⟩)) := by
    have h1 := U.generator_tendsto ⟨x, hxU⟩
    rwa [unitary_generator_apply_of_gen hgen hxU hx] at h1
  have hUneg_tend : Tendsto (fun t : ℝ ↦ U (-t) (ρ.toContinuousLinearMap ((1 / t) • (U t x - x))))
      (𝓝[>] 0) (𝓝 (ρ.toContinuousLinearMap (Complex.I • H₀ ⟨x, hx⟩))) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using U.tendsto_apply hneg ((ρ.toContinuousLinearMap.continuous.tendsto _).comp hUx_tend)
  have hσx_tend : Tendsto (fun t : ℝ ↦
      ((1 / t) •
        (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ -
          ρ)).toContinuousLinearMap x)
      (𝓝[>] 0) (𝓝 (σ.toContinuousLinearMap x)) := by
    have h := (((ContinuousLinearMap.apply ℂ H x).continuous.comp
      (OperatorGauge.Carrier.toContinuousLinearMapL _).continuous).tendsto σ).comp hσ
    simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      ContinuousLinearMap.apply_apply] using h
  refine (hσx_tend.sub hUneg_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have hreal_smul : ∀ (r : ℝ) (τ' : TraceClassEnd H),
      ((r • τ').toContinuousLinearMap) = (r : ℂ) • τ'.toContinuousLinearMap := fun r τ' ↦ by
    rw [← algebraMap_smul ℂ r τ', OperatorGauge.Carrier.toContinuousLinearMap_smul,
      Complex.coe_algebraMap]
  rw [hreal_smul, smul_apply, OperatorGauge.Carrier.toContinuousLinearMap_sub, sub_apply,
    toContinuousLinearMap_unitaryConjCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply,
    PaperLib.ContinuousLinearMap.adjoint_unitaryGroupCLM,
    neg_neg, PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply, U.reflect_apply]
  have h1 : U (-t) (ρ.toContinuousLinearMap ((1 / t) • (U t x - x))) =
      ((1 / t : ℝ) : ℂ) • (U (-t) (ρ.toContinuousLinearMap (U t x)) -
        U (-t) (ρ.toContinuousLinearMap x)) := by
    rw [← Complex.coe_smul, ρ.toContinuousLinearMap.map_smul, ρ.toContinuousLinearMap.map_sub,
      hU.map_smul, map_sub]
  rw [h1]
  module

/-- **Stone–Liouvillian Generator Identification.** The complex generator of
`unitaryConjSemigroup H₀ hH₀` equals `unboundedHamiltonianLiouvillian H₀ hH₀`. -/
theorem complexGenerator_unitaryConjSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) :
    (unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup.complexGenerator
      (isComplexLinear_unitaryConjSemigroup H₀ hH₀) = unboundedHamiltonianLiouvillian H₀ hH₀ := by
  set U := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
  have hU : U.IsUnitary := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  have hgen : U.complexGenerator hU = Complex.I • H₀ :=
    (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.2
  set T₀ := (unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup
  set hT₀ := isComplexLinear_unitaryConjSemigroup H₀ hH₀
  set G := T₀.complexGenerator hT₀
  set L₀ := unboundedHamiltonianLiouvillian H₀ hH₀
  have hdom_iff (ρ : TraceClassEnd H) : ρ ∈ G.domain ↔ ∃ σ : TraceClassEnd H,
      Tendsto (fun t : ℝ ↦ (1 / t) •
        (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ - ρ))
        (𝓝[>] 0) (𝓝 σ) := by
    rw [T₀.complexGenerator_domain, T₀.mem_complexDomain_iff, T₀.mem_domain_iff_tendsto]
    refine exists_congr fun σ ↦ tendsto_congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [T₀.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      unitaryConjSemigroup_apply]
    exact congrArg
      (fun r ↦ (1 / t) •
        (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-r)) ρ - ρ))
      (Real.coe_toNNReal t ht.le)
  have hle : L₀ ≤ G := by
    refine ⟨fun ρ hρL ↦ ?_, fun ρ y hρy ↦ ?_⟩
    · obtain ⟨hdom, τ, hτ⟩ := (mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ).1
        ((mem_unboundedHamiltonianLiouvillian_domain H₀ hH₀ ρ).1 hρL)
      exact (hdom_iff ρ).2
        ⟨(-Complex.I) • τ, tendsto_unitaryConjCLM_genQuot U hU hgen hH₀.dense_domain hdom hτ⟩
    · obtain ⟨hdom, τ, hτ⟩ := (mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1
        ((mem_unboundedHamiltonianLiouvillian_domain H₀ hH₀ ρ.1).1 ρ.2)
      have hρG : ρ.1 ∈ G.domain := (hdom_iff ρ.1).2
        ⟨(-Complex.I) • τ, tendsto_unitaryConjCLM_genQuot U hU hgen hH₀.dense_domain hdom hτ⟩
      have hρT : ρ.1 ∈ T₀.domain := (T₀.mem_complexDomain_iff hT₀ ρ.1).1
        (by rw [← T₀.complexGenerator_domain hT₀]; exact hρG)
      have hG_tend : Tendsto (fun t : ℝ ↦
          (1 / t) •
            (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t)) ρ.1 - ρ.1))
          (𝓝[>] 0) (𝓝 (G ⟨ρ.1, hρG⟩)) := by
        have htend := T₀.generator_tendsto ⟨ρ.1, hρT⟩
        rw [T₀.complexGenerator_apply hT₀ ⟨ρ.1, hρG⟩]
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [T₀.realOperator_def,
          TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
          unitaryConjSemigroup_apply]
        exact congrArg
          (fun r ↦ (1 / t) •
            (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-r)) ρ.1 - ρ.1))
          (Real.coe_toNNReal t ht.le)
      have hy : y = ⟨ρ.1, hρG⟩ := Subtype.ext hρy.symm
      subst hy
      exact (unboundedHamiltonianLiouvillian_apply_eq H₀ hH₀ ρ τ hτ).trans
        (tendsto_nhds_unique (tendsto_unitaryConjCLM_genQuot U hU hgen hH₀.dense_domain hdom hτ)
          hG_tend)
  have hdom_le : G.domain ≤ L₀.domain := by
    intro ρ hρG
    obtain ⟨σ, hσ⟩ := (hdom_iff ρ).1 hρG
    have hrefl := fun {x : H} (hx : x ∈ H₀.domain) ↦
      tendsto_reflect_of_tendsto_unitaryConjCLM U hU hgen hσ hx
    have hdom : ∀ x ∈ H₀.domain, ρ.toContinuousLinearMap x ∈ H₀.domain := fun x hx ↦ by
      have hmem_refl : ρ.toContinuousLinearMap x ∈ U.reflect.domain :=
        (U.reflect.mem_domain_iff_tendsto (ρ.toContinuousLinearMap x)).2 ⟨_, hrefl hx⟩
      rwa [U.reflect_domain, ← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen,
        LinearPMap.smul_domain] at hmem_refl
    rw [mem_unboundedHamiltonianLiouvillian_domain, mem_unboundedHamiltonianLiouvillianDomain_iff]
    refine ⟨hdom, Complex.I • σ, fun x hx ↦ ?_⟩
    have hρxU : ρ.toContinuousLinearMap x ∈ U.reflect.domain := by
      rw [U.reflect_domain, ← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU, hgen,
        LinearPMap.smul_domain]
      exact hdom x hx
    have hgen_refl := U.reflect.generator_eq_of_tendsto hρxU (hrefl hx)
    have hrefl_eq : U.reflect.generator ⟨ρ.toContinuousLinearMap x, by
        rw [U.reflect.generator_domain]; exact hρxU⟩ =
        (-Complex.I) • H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ := by
      have h1 := linearPMap_eq_apply_real (f := U.reflect.generator) (g := -U.generator)
        U.reflect_generator (x := ρ.toContinuousLinearMap x)
        (by rw [U.reflect.generator_domain]; exact hρxU)
        (by rw [LinearPMap.neg_domain, U.generator_domain, ← U.reflect_domain]; exact hρxU)
      rw [LinearPMap.neg_apply] at h1
      have h2 := U.complexGenerator_apply hU ⟨ρ.toContinuousLinearMap x, by
        rw [U.complexGenerator_domain, U.mem_complexDomain_iff, ← U.reflect_domain]; exact hρxU⟩
      have h3 := linearPMap_eq_apply_complex (f := U.complexGenerator hU) (g := Complex.I • H₀) hgen
        (x := ρ.toContinuousLinearMap x)
        (by rw [U.complexGenerator_domain, U.mem_complexDomain_iff, ← U.reflect_domain]; exact hρxU)
        (by rw [LinearPMap.smul_domain]; exact hdom x hx)
      rw [LinearPMap.smul_apply] at h3
      rw [h1, ← h2, h3, neg_smul]
    rw [hrefl_eq] at hgen_refl
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
    have hσ_eq : σ.toContinuousLinearMap x =
        (-Complex.I) • H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ +
          Complex.I • ρ.toContinuousLinearMap (H₀ ⟨x, hx⟩) := by
      rw [← ρ.toContinuousLinearMap.map_smul]
      exact eq_add_of_sub_eq hgen_refl.symm
    rw [hσ_eq, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    module
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm

/-- The unbounded Hamiltonian Liouvillian annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_unboundedHamiltonianLiouvillian (H₀ : H →ₗ.[ℂ] H)
    (hH₀ : IsSelfAdjoint H₀) (ρ : (unboundedHamiltonianLiouvillian H₀ hH₀).domain) :
    traceClassTraceCLM ℂ H (unboundedHamiltonianLiouvillian H₀ hH₀ ρ) = 0 := by
  set U := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
  have hU : U.IsUnitary := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  set T₀ := (unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup
  set hT₀ := isComplexLinear_unitaryConjSemigroup H₀ hH₀
  have hgen : T₀.complexGenerator hT₀ = unboundedHamiltonianLiouvillian H₀ hH₀ :=
    complexGenerator_unitaryConjSemigroup H₀ hH₀
  have hρT : ρ.1 ∈ T₀.domain := by
    rw [← T₀.mem_complexDomain_iff hT₀, ← T₀.complexGenerator_domain hT₀, hgen]
    exact ρ.2
  have heq : unboundedHamiltonianLiouvillian H₀ hH₀ ρ =
      T₀.generator ⟨ρ.1, by rw [T₀.generator_domain]; exact hρT⟩ := by
    have h1 := linearPMap_eq_apply_complex hgen
      (by rw [T₀.complexGenerator_domain, T₀.mem_complexDomain_iff hT₀]; exact hρT) ρ.2
    rw [← h1, T₀.complexGenerator_apply hT₀]
  rw [heq]
  have htr_tend := ((traceClassTraceCLM ℂ H).continuous.tendsto _).comp
    (T₀.generator_tendsto ⟨ρ.1, hρT⟩)
  have htr_zero : Tendsto
      (fun t : ℝ ↦ traceClassTraceCLM ℂ H ((1 / t) • (T₀.realOperator t ρ.1 - ρ.1)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ht : 0 < t)
    rw [T₀.realOperator_def, ← algebraMap_smul ℂ (1 / t), map_smul, map_sub]
    have htr : traceClassTraceCLM ℂ H ((unitaryConjSemigroup H₀ hH₀) t.toNNReal ρ.1) =
        traceClassTraceCLM ℂ H ρ.1 := by
      rw [unitaryConjSemigroup_apply]
      exact traceClassTraceCLM_unitaryConjCLM_of_mem_unitary
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM_mem_unitary U hU (-t.toNNReal.1)) ρ.1
    change _ = (algebraMap ℝ ℂ (1 / t)) •
      (traceClassTraceCLM ℂ H ((unitaryConjSemigroup H₀ hH₀) t.toNNReal ρ.1) -
        traceClassTraceCLM ℂ H ρ.1)
    rw [htr, sub_self, smul_zero]
  exact tendsto_nhds_unique htr_tend htr_zero

/-- The unbounded GKSL Lindbladian annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_unboundedLindbladian (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : (unboundedLindbladian H₀ hH₀ W hW).domain) :
    traceClassTraceCLM ℂ H (unboundedLindbladian H₀ hH₀ W hW ρ) = 0 := by
  rw [unboundedLindbladian_apply, map_add, traceClassTraceCLM_jumpDissipatorSeriesCLM,
    traceClassTraceCLM_unboundedHamiltonianLiouvillian, add_zero]

/-- Real strongly continuous semigroup on `TraceClassEnd H` generated by
`(unboundedLindbladian H₀ hH₀ W hW).restrictScalars ℝ` via Phillips' bounded perturbation. -/
def unboundedLindbladStronglyContinuousSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (TraceClassEnd H) :=
  ((unitaryConjSemigroup H₀ hH₀).exists_generator_eq_vadd
    ((jumpDissipatorSeriesCLM W hW).restrictScalars ℝ)).choose

/-- Real-generator identification for `unboundedLindbladStronglyContinuousSemigroup`. -/
theorem generator_unboundedLindbladStronglyContinuousSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).generator =
      (unboundedLindbladian H₀ hH₀ W hW).restrictScalars ℝ := by
  have hspec := ((unitaryConjSemigroup H₀ hH₀).exists_generator_eq_vadd
    ((jumpDissipatorSeriesCLM W hW).restrictScalars ℝ)).choose_spec.1
  change (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).generator = _ at hspec
  have hT₀_gen : (unitaryConjSemigroup H₀ hH₀).generator =
      (unboundedHamiltonianLiouvillian H₀ hH₀).restrictScalars ℝ := by
    rw [← complexGenerator_unitaryConjSemigroup H₀ hH₀]
    exact
      ((unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup.complexGenerator_restrictScalars
        (isComplexLinear_unitaryConjSemigroup H₀ hH₀)).symm
  rw [hspec, hT₀_gen]
  refine LinearPMap.ext ?_ fun ρ _ h2 ↦ ?_
  · ext ρ
    simp [LinearPMap.vadd_domain, LinearPMap.restrictScalars_domain,
      unboundedLindbladian_domain]
  · have h2' : ρ ∈ (unboundedLindbladian H₀ hH₀ W hW).domain :=
      (LinearPMap.mem_restrictScalars_domain _ _).1 h2
    rw [LinearPMap.vadd_apply, LinearPMap.restrictScalars_apply, LinearPMap.restrictScalars_apply]
    exact (unboundedLindbladian_apply H₀ hH₀ W hW ⟨ρ, h2'⟩).symm

/-- The unbounded Lindblad semigroup is complex linear. -/
theorem isComplexLinear_unboundedLindbladStronglyContinuousSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).IsComplexLinear :=
  (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W
    hW).isComplexLinear_of_generator_eq_restrictScalars
    (generator_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW)

/-- The complex generator of `unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW` is
`unboundedLindbladian H₀ hH₀ W hW`. -/
theorem complexGenerator_unboundedLindbladStronglyContinuousSemigroup
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).complexGenerator
      (isComplexLinear_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW) =
      unboundedLindbladian H₀ hH₀ W hW :=
  (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W
    hW).complexGenerator_eq_of_generator_eq_restrictScalars
    (isComplexLinear_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW)
    (generator_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW)

/-- Unbounded quantum dynamical semigroup `t ↦ e^{t L}` as a family of `ℂ`-linear continuous
superoperators on `TraceClassEnd H` (extended by `id` for `t ≤ 0`). -/
def unboundedLindbladSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (t : ℝ) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).complexLinearOperator
    (isComplexLinear_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW) t.toNNReal

/-- Definitional characterization of `PaperLib.QuantumDynamics.unboundedLindbladSemigroup`. -/
theorem unboundedLindbladSemigroup_def (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (t : ℝ) :
    unboundedLindbladSemigroup H₀ hH₀ W hW t =
      (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).complexLinearOperator
        (isComplexLinear_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW) t.toNNReal :=
  (rfl)

private lemma unboundedLindbladSemigroup_apply_eq_realOperator
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (t : ℝ) (ρ : TraceClassEnd H) :
    unboundedLindbladSemigroup H₀ hH₀ W hW t ρ =
      (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).realOperator t ρ := by
  rw [unboundedLindbladSemigroup_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    ← TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]

/-- At time `t = 0`, `unboundedLindbladSemigroup H₀ hH₀ W hW 0` is the identity superoperator. -/
@[simp]
theorem unboundedLindbladSemigroup_zero (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    unboundedLindbladSemigroup H₀ hH₀ W hW 0 = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  ext ρ x
  simp [unboundedLindbladSemigroup_apply_eq_realOperator]

/-- Pointwise evaluation of `unboundedLindbladSemigroup` at `t = 0`. -/
theorem unboundedLindbladSemigroup_zero_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) : unboundedLindbladSemigroup H₀ hH₀ W hW 0 ρ = ρ := by
  rw [unboundedLindbladSemigroup_zero, ContinuousLinearMap.id_apply]

/-- Semigroup composition law `S(s + t) = S(s) ∘L S(t)` for `0 ≤ s` and `0 ≤ t`. -/
theorem unboundedLindbladSemigroup_add (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    unboundedLindbladSemigroup H₀ hH₀ W hW (s + t) =
      (unboundedLindbladSemigroup H₀ hH₀ W hW s).comp (unboundedLindbladSemigroup H₀ hH₀ W hW t) :=
        by
  ext ρ x
  rw [ContinuousLinearMap.comp_apply, unboundedLindbladSemigroup_apply_eq_realOperator,
    unboundedLindbladSemigroup_apply_eq_realOperator,
    unboundedLindbladSemigroup_apply_eq_realOperator,
    (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).realOperator_add_apply s t hs ht ρ]

/-- Pointwise semigroup law `S(s + t) ρ = S(s) (S(t) ρ)` for `0 ≤ s` and `0 ≤ t`. -/
theorem unboundedLindbladSemigroup_add_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : TraceClassEnd H) :
    unboundedLindbladSemigroup H₀ hH₀ W hW (s + t) ρ =
      unboundedLindbladSemigroup H₀ hH₀ W hW s (unboundedLindbladSemigroup H₀ hH₀ W hW t ρ) := by
  rw [unboundedLindbladSemigroup_add H₀ hH₀ W hW hs ht, ContinuousLinearMap.comp_apply]

/-- Strong continuity of `t ↦ unboundedLindbladSemigroup H₀ hH₀ W hW t ρ` in trace norm. -/
theorem continuous_unboundedLindbladSemigroup_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    Continuous fun t : ℝ ↦ unboundedLindbladSemigroup H₀ hH₀ W hW t ρ := by
  simpa only [unboundedLindbladSemigroup_apply_eq_realOperator] using
    (unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW).continuous_realOperator_apply ρ

/-- Strong differentiability of `t ↦ unboundedLindbladSemigroup H₀ hH₀ W hW t ρ` on `[0, ∞)`,
with derivative `S(t) (L ρ)`. -/
theorem hasDerivWithinAt_unboundedLindbladSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {ρ : TraceClassEnd H} (hρ : ρ ∈ (unboundedLindbladian H₀ hH₀ W hW).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ unboundedLindbladSemigroup H₀ hH₀ W hW s ρ)
      (unboundedLindbladSemigroup H₀ hH₀ W hW t (unboundedLindbladian H₀ hH₀ W hW ⟨ρ, hρ⟩))
      (Set.Ici 0) t := by
  set S := unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW
  have hgen := generator_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW
  have hρS : ρ ∈ S.domain := by
    rw [← S.generator_domain, hgen, LinearPMap.mem_restrictScalars_domain]
    exact hρ
  have hd := S.realOperator_hasDerivWithinAt_Ici ⟨ρ, hρS⟩ ht
  rw [S.realOperator_generator_map ⟨ρ, hρS⟩,
    LinearPMap.congr_fun_restrictScalars ℝ hgen _ hρ] at hd
  simpa only [unboundedLindbladSemigroup_apply_eq_realOperator] using hd

/-- Domain-evaluation form of `hasDerivWithinAt_unboundedLindbladSemigroup`, with derivative
`L (S(t) ρ)`. -/
theorem hasDerivWithinAt_unboundedLindbladSemigroup_apply
    (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    {ρ : TraceClassEnd H} (hρ : ρ ∈ (unboundedLindbladian H₀ hH₀ W hW).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ hSt : unboundedLindbladSemigroup H₀ hH₀ W hW t ρ ∈ (unboundedLindbladian H₀ hH₀ W hW).domain,
      HasDerivWithinAt (fun s : ℝ ↦ unboundedLindbladSemigroup H₀ hH₀ W hW s ρ)
        (unboundedLindbladian H₀ hH₀ W hW ⟨unboundedLindbladSemigroup H₀ hH₀ W hW t ρ, hSt⟩)
        (Set.Ici 0) t := by
  set S := unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW
  have hgen := generator_unboundedLindbladStronglyContinuousSemigroup H₀ hH₀ W hW
  have hρS : ρ ∈ S.domain := by
    rw [← S.generator_domain, hgen, LinearPMap.mem_restrictScalars_domain]
    exact hρ
  have hStS : S.realOperator t ρ ∈ S.domain := S.realOperator_mem_domain hρS
  have hSt : unboundedLindbladSemigroup H₀ hH₀ W hW t ρ ∈
      (unboundedLindbladian H₀ hH₀ W hW).domain := by
    rw [unboundedLindbladSemigroup_apply_eq_realOperator,
      ← (unboundedLindbladian H₀ hH₀ W hW).mem_restrictScalars_domain ℝ, ← hgen,
      S.generator_domain]
    exact hStS
  refine ⟨hSt, ?_⟩
  have hd := S.realOperator_hasDerivWithinAt_Ici ⟨ρ, hρS⟩ ht
  have hStS' : unboundedLindbladSemigroup H₀ hH₀ W hW t ρ ∈ S.generator.domain := by
    rw [S.generator_domain, unboundedLindbladSemigroup_apply_eq_realOperator]
    exact hStS
  have heq_dom :
      (⟨S.realOperator t ρ, by rw [S.generator_domain]; exact hStS⟩ : S.generator.domain) =
        ⟨unboundedLindbladSemigroup H₀ hH₀ W hW t ρ, hStS'⟩ :=
    Subtype.ext (unboundedLindbladSemigroup_apply_eq_realOperator H₀ hH₀ W hW t ρ).symm
  rw [heq_dom, LinearPMap.congr_fun_restrictScalars ℝ hgen hStS' hSt] at hd
  simpa only [unboundedLindbladSemigroup_apply_eq_realOperator] using hd

end UnboundedGeneratorSec

end PaperLib.QuantumDynamics
