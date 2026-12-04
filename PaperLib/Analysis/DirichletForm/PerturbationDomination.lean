/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.PerturbationDensity

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Domination Characterization for Measure Perturbations of Regular Dirichlet Forms

Characterization of when one measure perturbation `Q_{O₁, μ₁}` of a regular Dirichlet form `Q`
dominates another `Q_{O₂, μ₂}` (`[KLSSW25, Prop 3.3]`), together with concrete `Bool` witnesses.

## Main declarations

* `Analysis.DirichletForm.measurePerturbClosedForm_orderIdeal_domination_iff`: order-ideal and
  bilinear-form characterization of domination between `measurePerturbClosedForm Q hreg O₁ μ₁`
  and `measurePerturbClosedForm Q hreg O₂ μ₂`.
* `Analysis.DirichletForm.measurePerturbForm_dominates_iff`: full semigroup-domination
  equivalence `(measurePerturbForm ...).Dominates (measurePerturbForm ...) ↔
  IsPolar Q (O₁ \ O₂) ∧ ∀ A measurable ⊆ O₁ ∩ O₂, μ₂(A) ≤ μ₁(A)`.
* `Analysis.DirichletForm.isAdmissiblePair_boolTwoPoint`,
  `Analysis.DirichletForm.boolTwoPoint_measurePerturb_count_dominates_zero`: concrete
  non-degenerate domination and separation witnesses on `Bool`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open TopologicalSpace (Opens)
open scoped CompactlySupported ENNReal InnerProductSpace

namespace Analysis

namespace DirichletForm

section DominationCharacterization

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.Regular] [m.IsOpenPosMeasure]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [m.Regular] [m.IsOpenPosMeasure] in
private lemma integrable_sq_of_tsupport_subset_open {O : Opens X} (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] {ψ : C_c(X, ℝ)} (hψO : tsupport (ψ : X → ℝ) ⊆ (O : Set X)) :
    Integrable (fun x : O ↦ ψ x.1 ^ 2) μ := by
  have hK : IsCompact (Subtype.val ⁻¹' tsupport (ψ : X → ℝ) : Set O) := by
    have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' tsupport (ψ : X → ℝ)) =
        tsupport (ψ : X → ℝ) :=
      Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hψO hx⟩, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ ψ.hasCompactSupport)
  refine ((ψ.continuous.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) hK.isClosed))
  rw [Function.mem_support, Pi.pow_apply, Function.comp_apply, ne_eq, sq_eq_zero_iff] at hx
  exact subset_tsupport _ hx

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X]
  [m.Regular] [m.IsOpenPosMeasure] in
private lemma quasiEverywhere_nonneg_of_lp_nonneg (Q : DirichletForm m) {u : Lp ℝ 2 m}
    (hu : 0 ≤ u) {f : X → ℝ} (hf : IsQuasiContinuous Q f) (huf : (u : X → ℝ) =ᵐ[m] f) :
    QuasiEverywhere Q (fun x ↦ 0 ≤ f x) := by
  have hf_max : f =ᵐ[m] fun x ↦ max (f x) 0 := by
    filter_upwards [(Lp.coeFn_nonneg u).mpr hu, huf] with x hx hfx
    rw [Pi.zero_apply, hfx] at hx
    exact (max_eq_left hx).symm
  have hqe := quasiEverywhere_eq_of_isQuasiContinuous Q hf
    (hf.comp (continuous_id.max continuous_const)) hf_max
  exact hqe.subset fun x hx ↦ by
    simp only [mem_ofPred_eq, not_le] at hx ⊢
    intro heq
    dsimp only [id_eq] at heq
    linarith [le_max_right (f x) 0]

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] in
private lemma lintegral_comp_subtype_le_of_map_le {O₁ O₂ : Opens X} {μ₁ : Measure O₁}
    {μ₂ : Measure O₂}
    (hμ : ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
      μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A))
    {h : X → ℝ≥0∞} (hm_h : Measurable h)
    (hvanish : ∀ᵐ x ∂μ₂, x.1 ∉ (O₁ : Set X) → h x.1 = 0) :
    ∫⁻ x : O₂, h x.1 ∂μ₂ ≤ ∫⁻ x : O₁, h x.1 ∂μ₁ := by
  let S : Set X := (O₁ : Set X) ∩ (O₂ : Set X)
  have hS_meas : MeasurableSet S := (O₁.isOpen.inter O₂.isOpen).measurableSet
  let ν₁ : Measure X := Measure.map (Subtype.val : O₁ → X) μ₁
  let ν₂ : Measure X := Measure.map (Subtype.val : O₂ → X) μ₂
  have hres_le : ν₂.restrict S ≤ ν₁.restrict S := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    have hE₁ : MeasurableSet (E ∩ S) := hE.inter hS_meas
    rw [Measure.map_apply continuous_subtype_val.measurable hE₁,
      Measure.map_apply continuous_subtype_val.measurable hE₁]
    exact hμ (E ∩ S) hE₁ inter_subset_right
  have heq₂ : (fun x : O₂ ↦ h x.1) =ᵐ[μ₂]
      (Subtype.val ⁻¹' S).indicator (fun x : O₂ ↦ h x.1) := by
    filter_upwards [hvanish] with x hx
    by_cases hx₁ : x.1 ∈ (O₁ : Set X)
    · have hxS : x ∈ Subtype.val ⁻¹' S := ⟨hx₁, x.2⟩
      rw [Set.indicator_of_mem hxS]
    · have hxS : x ∉ Subtype.val ⁻¹' S := fun hmem ↦ hx₁ hmem.1
      rw [Set.indicator_of_notMem hxS, hx hx₁]
  have hind : (Subtype.val ⁻¹' S).indicator (fun x : O₂ ↦ h x.1) =
      fun x : O₂ ↦ S.indicator h x.1 := by
    ext x
    by_cases hx : x.1 ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hx)]
  have hlhs : ∫⁻ x : O₂, h x.1 ∂μ₂ = ∫⁻ x in S, h x ∂ν₂ := by
    rw [lintegral_congr_ae heq₂, hind,
      ← lintegral_map (hm_h.indicator hS_meas) continuous_subtype_val.measurable,
      lintegral_indicator hS_meas]
  have hrhs : ∫⁻ x in S, h x ∂ν₁ ≤ ∫⁻ x : O₁, h x.1 ∂μ₁ :=
    (setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_map hm_h continuous_subtype_val.measurable)
  exact hlhs.trans_le ((lintegral_mono' hres_le le_rfl).trans hrhs)

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [m.Regular] [m.IsOpenPosMeasure] in
private lemma mem_measurePerturbDomain_of_dom_cond (Q : DirichletForm m)
    {O₁ O₂ : Opens X} {μ₁ : Measure O₁} {μ₂ : Measure O₂}
    (hadm₂ : IsAdmissiblePair Q O₂ μ₂) (hpol : IsPolar Q ((O₁ : Set X) \ (O₂ : Set X)))
    (hμ : ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
      μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A))
    {u : Lp ℝ 2 m} (hu : u ∈ measurePerturbDomain Q O₁ μ₁) :
    u ∈ measurePerturbDomain Q O₂ μ₂ := by
  obtain ⟨huQ, f, hf_qc, huf, hf_O₁, hf_int₁⟩ := hu
  have hf_O₂ : QuasiEverywhere Q (fun x ↦ x ∉ (O₂ : Set X) → f x = 0) := by
    rw [quasiEverywhere_iff] at hf_O₁ ⊢
    refine (hpol.union hf_O₁).subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq, not_imp] at hx
    by_cases hx₁ : x ∈ (O₁ : Set X)
    · exact Or.inl ⟨hx₁, hx.1⟩
    · exact Or.inr (by simp only [mem_ofPred_eq, not_imp]; exact ⟨hx₁, hx.2⟩)
  have hvanish : ∀ᵐ x ∂μ₂, x.1 ∉ (O₁ : Set X) → ENNReal.ofReal (f x.1 ^ 2) = 0 := by
    filter_upwards [hadm₂.ae_of_quasiEverywhere hf_O₁] with x hx hx₁
    rw [hx hx₁, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hlint_le : ∫⁻ x : O₂, ENNReal.ofReal (f x.1 ^ 2) ∂μ₂ ≤
      ∫⁻ x : O₁, ENNReal.ofReal (f x.1 ^ 2) ∂μ₁ :=
    lintegral_comp_subtype_le_of_map_le hμ
      (ENNReal.continuous_ofReal.measurable.comp (hf_qc.1.pow_const 2)) hvanish
  have hfin₁ : ∫⁻ x : O₁, ENNReal.ofReal (f x.1 ^ 2) ∂μ₁ < ⊤ := by
    have heq : (fun x : O₁ ↦ ENNReal.ofReal (f x.1 ^ 2)) = fun x : O₁ ↦ ‖f x.1 ^ 2‖ₑ := by
      ext x; rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hf_int₁.hasFiniteIntegral
  have hfin₂ : HasFiniteIntegral (fun x : O₂ ↦ f x.1 ^ 2) μ₂ := by
    have heq : (fun x : O₂ ↦ ‖f x.1 ^ 2‖ₑ) = fun x : O₂ ↦ ENNReal.ofReal (f x.1 ^ 2) := by
      ext x; rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    rw [HasFiniteIntegral, heq]
    exact hlint_le.trans_lt hfin₁
  exact ⟨huQ, f, hf_qc, huf, hf_O₂,
    ⟨((hf_qc.1.comp continuous_subtype_val.measurable).pow_const 2).aestronglyMeasurable, hfin₂⟩⟩

private lemma isOrderIdeal_of_dom_cond (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    {O₁ O₂ : Opens X} {μ₁ : Measure O₁} {μ₂ : Measure O₂}
    (hadm₁ : IsAdmissiblePair Q O₁ μ₁) (hadm₂ : IsAdmissiblePair Q O₂ μ₂)
    (hpol : IsPolar Q ((O₁ : Set X) \ (O₂ : Set X)))
    (hμ : ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
      μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A)) :
    IsOrderIdeal (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain
      (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain := by
  rw [measurePerturbClosedForm_domain, measurePerturbClosedForm_domain, isOrderIdeal_iff]
  refine ⟨fun u hu ↦ mem_measurePerturbDomain_of_dom_cond Q hadm₂ hpol hμ hu, ?_⟩
  intro u hu v hv huv
  obtain ⟨_, f, hf_qc, huf, hf_O₁, hf_int₁⟩ := hu
  obtain ⟨hvQ, g, hg_qc, hvg, _, _⟩ := hv
  let g_trunc : X → ℝ := fun x ↦ max (-|f x|) (min (g x) |f x|)
  have hg_trunc_qc : IsQuasiContinuous Q g_trunc :=
    IsQuasiContinuous.comp₂ continuous_max
      (hf_qc.comp (continuous_abs.neg))
      (IsQuasiContinuous.comp₂ continuous_min hg_qc (hf_qc.comp continuous_abs))
  have hg_eq_trunc : g =ᵐ[m] g_trunc := by
    filter_upwards [(Lp.coeFn_le |v| |u|).mpr huv, Lp.coeFn_abs v, Lp.coeFn_abs u,
      hvg, huf] with x hx hvv huu hgx hfx
    have hle : |g x| ≤ |f x| := by
      rw [← hgx, ← hfx, ← hvv, ← huu]
      exact hx
    rw [abs_le] at hle
    dsimp only [g_trunc]
    rw [min_eq_left hle.2, max_eq_right hle.1]
  have hqe : QuasiEverywhere Q (fun x ↦ g x = g_trunc x) :=
    quasiEverywhere_eq_of_isQuasiContinuous Q hg_qc hg_trunc_qc hg_eq_trunc
  have hg_O₁ : QuasiEverywhere Q (fun x ↦ x ∉ (O₁ : Set X) → g x = 0) := by
    rw [quasiEverywhere_iff] at hqe hf_O₁ ⊢
    refine (hqe.union hf_O₁).subset fun x hx ↦ ?_
    by_cases hgt : g x = g_trunc x
    · right
      simp only [mem_ofPred_eq, not_imp] at hx ⊢
      refine ⟨hx.1, fun hfx ↦ hx.2 ?_⟩
      rw [hgt]
      dsimp only [g_trunc]
      simp [hfx]
    · exact Or.inl hgt
  have hg_int₁ : Integrable (fun x : O₁ ↦ g x.1 ^ 2) μ₁ := by
    refine hf_int₁.mono' (((hg_qc.1.comp continuous_subtype_val.measurable).pow_const
      2).aestronglyMeasurable) ?_
    filter_upwards [hadm₁.ae_of_quasiEverywhere hqe] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g x.1), ← sq_abs (f x.1)]
    have hle : |g x.1| ≤ |f x.1| := by
      rw [hx]
      dsimp only [g_trunc]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg _)) (min_le_right _ _)⟩
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact ⟨hvQ, g, hg_qc, hvg, hg_O₁, hg_int₁⟩

private lemma form_le_of_dom_cond (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    {O₁ O₂ : Opens X} {μ₁ : Measure O₁} {μ₂ : Measure O₂}
    (hadm₁ : IsAdmissiblePair Q O₁ μ₁) (hadm₂ : IsAdmissiblePair Q O₂ μ₂)
    (hμ : ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
      μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A))
    (u v : (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain)
    (hu₂ : u.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain)
    (hv₂ : v.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain)
    (hu0 : 0 ≤ (u : Lp ℝ 2 m)) (hv0 : 0 ≤ (v : Lp ℝ 2 m)) :
    (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).form ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩ ≤
      (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).form u v := by
  have hu_mem : u.1 ∈ measurePerturbDomain Q O₁ μ₁ :=
    (measurePerturbClosedForm_domain Q hreg O₁ μ₁ hadm₁) ▸ u.2
  have hv_mem : v.1 ∈ measurePerturbDomain Q O₁ μ₁ :=
    (measurePerturbClosedForm_domain Q hreg O₁ μ₁ hadm₁) ▸ v.2
  obtain ⟨huQ, f, hf_qc, huf, hf_O₁, hf_int₁⟩ := hu_mem
  obtain ⟨hvQ, g, hg_qc, hvg, hg_O₁, hg_int₁⟩ := hv_mem
  rw [measurePerturbClosedForm_form_eq Q hreg O₂ μ₂ hadm₂ ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩
      (hu := huQ) (hv := hvQ) hf_qc hg_qc huf hvg,
    measurePerturbClosedForm_form_eq Q hreg O₁ μ₁ hadm₁ u v
      (hu := huQ) (hv := hvQ) hf_qc hg_qc huf hvg]
  refine add_le_add_right ?_ _
  have hf_nn : QuasiEverywhere Q (fun x ↦ 0 ≤ f x) :=
    quasiEverywhere_nonneg_of_lp_nonneg Q hu0 hf_qc huf
  have hg_nn : QuasiEverywhere Q (fun x ↦ 0 ≤ g x) :=
    quasiEverywhere_nonneg_of_lp_nonneg Q hv0 hg_qc hvg
  let k : X → ℝ := fun x ↦ max (f x * g x) 0
  have hk_meas : Measurable k := (hf_qc.1.mul hg_qc.1).max measurable_const
  have heq₂ : (fun x : O₂ ↦ f x.1 * g x.1) =ᵐ[μ₂] fun x : O₂ ↦ k x.1 := by
    filter_upwards [hadm₂.ae_of_quasiEverywhere hf_nn,
      hadm₂.ae_of_quasiEverywhere hg_nn] with x hfx hgx
    exact (max_eq_left (mul_nonneg hfx hgx)).symm
  have heq₁ : (fun x : O₁ ↦ f x.1 * g x.1) =ᵐ[μ₁] fun x : O₁ ↦ k x.1 := by
    filter_upwards [hadm₁.ae_of_quasiEverywhere hf_nn,
      hadm₁.ae_of_quasiEverywhere hg_nn] with x hfx hgx
    exact (max_eq_left (mul_nonneg hfx hgx)).symm
  have hvanish : ∀ᵐ x ∂μ₂, x.1 ∉ (O₁ : Set X) → ENNReal.ofReal (k x.1) = 0 := by
    filter_upwards [hadm₂.ae_of_quasiEverywhere hf_O₁] with x hx hx₁
    dsimp only [k]
    rw [hx hx₁, zero_mul, max_self, ENNReal.ofReal_zero]
  have hlint_le : ∫⁻ x : O₂, ENNReal.ofReal (k x.1) ∂μ₂ ≤
      ∫⁻ x : O₁, ENNReal.ofReal (k x.1) ∂μ₁ :=
    lintegral_comp_subtype_le_of_map_le hμ (ENNReal.continuous_ofReal.measurable.comp hk_meas)
      hvanish
  have hk_int₁ : Integrable (fun x : O₁ ↦ k x.1) μ₁ := by
    have hfg_int₁ : Integrable (fun x : O₁ ↦ f x.1 * g x.1) μ₁ := by
      refine (hf_int₁.add hg_int₁).mono' (((hf_qc.1.mul hg_qc.1).comp
        continuous_subtype_val.measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|f x.1| - |g x.1|), sq_abs (f x.1), sq_abs (g x.1),
        abs_nonneg (f x.1), abs_nonneg (g x.1)]
    exact hfg_int₁.congr heq₁
  have hfin₁ : ∫⁻ x : O₁, ENNReal.ofReal (k x.1) ∂μ₁ ≠ ⊤ := by
    have heq : (fun x : O₁ ↦ ENNReal.ofReal (k x.1)) = fun x : O₁ ↦ ‖k x.1‖ₑ := by
      ext x; rw [Real.eNorm_of_nonneg (le_max_right _ _)]
    rw [heq]
    exact hk_int₁.hasFiniteIntegral.ne
  have h2 : ∫ x : O₂, k x.1 ∂μ₂ = (∫⁻ x : O₂, ENNReal.ofReal (k x.1) ∂μ₂).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ (le_max_right _ _ : 0 ≤ k x.1))
      (hk_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable
  have h1 : ∫ x : O₁, k x.1 ∂μ₁ = (∫⁻ x : O₁, ENNReal.ofReal (k x.1) ∂μ₁).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ (le_max_right _ _ : 0 ≤ k x.1))
      (hk_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable
  rw [integral_congr_ae heq₂, integral_congr_ae heq₁, h2, h1]
  exact ENNReal.toReal_mono hfin₁ hlint_le

private lemma isPolar_sdiff_of_dom (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    {O₁ O₂ : Opens X} {μ₁ : Measure O₁} {μ₂ : Measure O₂}
    [IsFiniteMeasureOnCompacts μ₁]
    (hadm₁ : IsAdmissiblePair Q O₁ μ₁) (hadm₂ : IsAdmissiblePair Q O₂ μ₂)
    (hsub : (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain ≤
      (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain) :
    IsPolar Q ((O₁ : Set X) \ (O₂ : Set X)) := by
  by_contra hnp
  have hpos : 0 < cap Q ((O₁ : Set X) \ (O₂ : Set X)) :=
    lt_of_le_of_ne bot_le (Ne.symm hnp)
  rw [cap_eq_iSup_isCompact Q (O₁.isOpen.measurableSet.diff O₂.isOpen.measurableSet)] at hpos
  obtain ⟨K, h1⟩ := lt_iSup_iff.mp hpos
  obtain ⟨hK_comp, h2⟩ := lt_iSup_iff.mp h1
  obtain ⟨hK_sub, hK_pos⟩ := lt_iSup_iff.mp h2
  obtain ⟨ψ, hψQ, _, hψK, hψO₁⟩ :=
    exists_cc_cutoff_between Q hreg hK_comp O₁.isOpen (hK_sub.trans Set.sdiff_subset)
  have hψ_dom₁ : toLpOfCc m ψ ∈ (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain := by
    rw [measurePerturbClosedForm_domain]
    exact prePerturbDomain_le_measurePerturbDomain Q O₁ μ₁ ⟨ψ, hψQ, hψO₁, rfl⟩
  have hψ_dom₂ : toLpOfCc m ψ ∈ measurePerturbDomain Q O₂ μ₂ := by
    have := hsub hψ_dom₁
    rwa [measurePerturbClosedForm_domain] at this
  obtain ⟨_, g, hg_qc, hψg, hg_O₂, _⟩ := hψ_dom₂
  have hqe : QuasiEverywhere Q (fun x ↦ g x = ψ x) :=
    quasiEverywhere_eq_of_isQuasiContinuous Q hg_qc (IsQuasiContinuous.of_continuous Q ψ.continuous)
      (hψg.symm.trans (toLpOfCc_coeFn m ψ))
  have hpol_K : IsPolar Q K := by
    rw [quasiEverywhere_iff] at hg_O₂ hqe
    refine (hqe.union hg_O₂).subset fun x hxK ↦ ?_
    by_cases hgx : g x = ψ x
    · right
      simp only [mem_ofPred_eq, not_imp]
      exact ⟨(hK_sub hxK).2, by rw [hgx, hψK hxK]; exact one_ne_zero⟩
    · exact Or.inl hgx
  exact hK_pos.ne' hpol_K

private lemma measure_le_on_compact_of_dom (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    {O₁ O₂ : Opens X} {μ₁ : Measure O₁} {μ₂ : Measure O₂}
    [μ₁.Regular] [IsFiniteMeasureOnCompacts μ₂]
    (hadm₁ : IsAdmissiblePair Q O₁ μ₁) (hadm₂ : IsAdmissiblePair Q O₂ μ₂)
    (hform : ∀ (u v : (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain)
      (hu₂ : u.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain)
      (hv₂ : v.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain),
      0 ≤ (u : Lp ℝ 2 m) → 0 ≤ (v : Lp ℝ 2 m) →
      (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).form ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩ ≤
        (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).form u v)
    {K : Set X} (hK : IsCompact K) (hKO : K ⊆ (O₁ : Set X) ∩ (O₂ : Set X)) :
    μ₂ (Subtype.val ⁻¹' K) ≤ μ₁ (Subtype.val ⁻¹' K) := by
  have hK₁ : IsCompact (Subtype.val ⁻¹' K : Set O₁) := by
    have heq : (Subtype.val : O₁ → X) '' (Subtype.val ⁻¹' K) = K :=
      Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, (hKO hx).1⟩, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ hK)
  have hK₂ : IsCompact (Subtype.val ⁻¹' K : Set O₂) := by
    have heq : (Subtype.val : O₂ → X) '' (Subtype.val ⁻¹' K) = K :=
      Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, (hKO hx).2⟩, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ hK)
  have hK₁_lt : μ₁ (Subtype.val ⁻¹' K) < ⊤ := hK₁.measure_lt_top
  have hK₂_lt : μ₂ (Subtype.val ⁻¹' K) < ⊤ := hK₂.measure_lt_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt_r : μ₁ (Subtype.val ⁻¹' K) < μ₁ (Subtype.val ⁻¹' K) + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hK₁_lt.ne (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨U₁, hKU₁, hU₁_open, hmU₁⟩ :=
    Set.exists_isOpen_lt_of_lt (Subtype.val ⁻¹' K : Set O₁) _ hlt_r
  let G : Set X := (Subtype.val '' U₁) ∩ (O₂ : Set X)
  have hG_open : IsOpen G := (O₁.isOpen.isOpenMap_subtype_val U₁ hU₁_open).inter O₂.isOpen
  have hKG : K ⊆ G := fun x hx ↦ ⟨⟨⟨x, (hKO hx).1⟩, hKU₁ hx, rfl⟩, (hKO hx).2⟩
  have hGO : G ⊆ (O₁ : Set X) ∩ (O₂ : Set X) := fun _ hx ↦ ⟨Subtype.coe_image_subset _ _ hx.1, hx.2⟩
  obtain ⟨ψ, hψQ, hψ_Icc, hψK, hψG⟩ := exists_cc_cutoff_between Q hreg hK hG_open hKG
  have hψO₁ : tsupport (ψ : X → ℝ) ⊆ (O₁ : Set X) := hψG.trans (hGO.trans inter_subset_left)
  have hψO₂ : tsupport (ψ : X → ℝ) ⊆ (O₂ : Set X) := hψG.trans (hGO.trans inter_subset_right)
  have hψ₁ : toLpOfCc m ψ ∈ (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain := by
    rw [measurePerturbClosedForm_domain]
    exact prePerturbDomain_le_measurePerturbDomain Q O₁ μ₁ ⟨ψ, hψQ, hψO₁, rfl⟩
  have hψ₂ : toLpOfCc m ψ ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain := by
    rw [measurePerturbClosedForm_domain]
    exact prePerturbDomain_le_measurePerturbDomain Q O₂ μ₂ ⟨ψ, hψQ, hψO₂, rfl⟩
  have hψ_nn : 0 ≤ toLpOfCc m ψ :=
    (Lp.coeFn_nonneg _).mp <| (toLpOfCc_coeFn m ψ).mono fun _ hx ↦ by
      rw [Pi.zero_apply, hx]; exact (hψ_Icc _).1
  have hle := hform ⟨toLpOfCc m ψ, hψ₁⟩ ⟨toLpOfCc m ψ, hψ₁⟩ hψ₂ hψ₂ hψ_nn hψ_nn
  rw [measurePerturbClosedForm_form_self Q hreg O₂ μ₂ hadm₂ _ (hu := hψQ)
      (IsQuasiContinuous.of_continuous Q ψ.continuous) (toLpOfCc_coeFn m ψ),
    measurePerturbClosedForm_form_self Q hreg O₁ μ₁ hadm₁ _ (hu := hψQ)
      (IsQuasiContinuous.of_continuous Q ψ.continuous) (toLpOfCc_coeFn m ψ)] at hle
  have hint_le : ∫ x : O₂, ψ x.1 ^ 2 ∂μ₂ ≤ ∫ x : O₁, ψ x.1 ^ 2 ∂μ₁ := by
    change Q.form ⟨toLpOfCc m ψ, hψQ⟩ ⟨toLpOfCc m ψ, hψQ⟩ + ∫ x : O₂, ψ x.1 ^ 2 ∂μ₂ ≤
        Q.form ⟨toLpOfCc m ψ, hψQ⟩ ⟨toLpOfCc m ψ, hψQ⟩ + ∫ x : O₁, ψ x.1 ^ 2 ∂μ₁ at hle
    linarith
  have hμ₁G_lt : μ₁ (Subtype.val ⁻¹' G) < ⊤ := by
    have hsub : (Subtype.val ⁻¹' G : Set O₁) ⊆ U₁ := by
      rintro y ⟨⟨z, hz, hyz⟩, _⟩
      rwa [← Subtype.val_injective hyz]
    exact (measure_mono hsub).trans_lt
      (hmU₁.trans (ENNReal.add_lt_top.mpr ⟨hK₁_lt, ENNReal.coe_lt_top⟩))
  have hlhs : (μ₂ (Subtype.val ⁻¹' K)).toReal ≤ ∫ x : O₂, ψ x.1 ^ 2 ∂μ₂ := by
    have h1 : (μ₂ (Subtype.val ⁻¹' K)).toReal =
        ∫ _ in (Subtype.val ⁻¹' K : Set O₂), (1 : ℝ) ∂μ₂ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rw [h1]
    have hint₂ := integrable_sq_of_tsupport_subset_open μ₂ hψO₂
    refine (setIntegral_mono_on (integrableOn_const (hs := hK₂_lt.ne)) hint₂.integrableOn
      hK₂.measurableSet fun x hx ↦ ?_).trans
      (setIntegral_le_integral hint₂ (ae_of_all _ fun _ ↦ sq_nonneg _))
    rw [hψK hx, Pi.one_apply, one_pow]
  have hrhs : ∫ x : O₁, ψ x.1 ^ 2 ∂μ₁ ≤ (μ₁ (Subtype.val ⁻¹' G)).toReal := by
    have hpt (x : O₁) : ψ x.1 ^ 2 ≤ (Subtype.val ⁻¹' G : Set O₁).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hxG : x ∈ (Subtype.val ⁻¹' G : Set O₁)
      · rw [Set.indicator_of_mem hxG]
        nlinarith [(hψ_Icc x.1).1, (hψ_Icc x.1).2]
      · rw [Set.indicator_of_notMem hxG]
        have hz : ψ x.1 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxG (hψG hmem)
        rw [hz, zero_pow two_ne_zero]
    have hG_meas : MeasurableSet (Subtype.val ⁻¹' G : Set O₁) :=
      hG_open.measurableSet.preimage continuous_subtype_val.measurable
    have hintG : Integrable ((Subtype.val ⁻¹' G : Set O₁).indicator fun _ ↦ (1 : ℝ)) μ₁ :=
      (integrableOn_const (hs := hμ₁G_lt.ne)).integrable_indicator hG_meas
    refine (integral_mono (integrable_sq_of_tsupport_subset_open μ₁ hψO₁) hintG hpt).trans_eq ?_
    rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hreal_le : (μ₂ (Subtype.val ⁻¹' K)).toReal ≤ (μ₁ (Subtype.val ⁻¹' G)).toReal :=
    hlhs.trans (hint_le.trans hrhs)
  have hsub : (Subtype.val ⁻¹' G : Set O₁) ⊆ U₁ := by
    rintro y ⟨⟨z, hz, hyz⟩, _⟩
    rwa [← Subtype.val_injective hyz]
  calc μ₂ (Subtype.val ⁻¹' K)
      = ENNReal.ofReal (μ₂ (Subtype.val ⁻¹' K)).toReal := (ENNReal.ofReal_toReal hK₂_lt.ne).symm
    _ ≤ ENNReal.ofReal (μ₁ (Subtype.val ⁻¹' G)).toReal := ENNReal.ofReal_le_ofReal hreal_le
    _ = μ₁ (Subtype.val ⁻¹' G) := ENNReal.ofReal_toReal hμ₁G_lt.ne
    _ ≤ μ₁ U₁ := measure_mono hsub
    _ ≤ μ₁ (Subtype.val ⁻¹' K) + (ε : ℝ≥0∞) := hmU₁.le

/-- **Characterization of Domination for Measure Perturbations (`[KLSSW25, Prop 3.3]`)**,
order-ideal and form-inequality version for `measurePerturbClosedForm`. -/
theorem measurePerturbClosedForm_orderIdeal_domination_iff (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O₁ O₂ : Opens X) (μ₁ : Measure O₁) (μ₂ : Measure O₂)
    [μ₁.Regular] [μ₂.Regular] (hadm₁ : IsAdmissiblePair Q O₁ μ₁)
    (hadm₂ : IsAdmissiblePair Q O₂ μ₂) :
    (IsOrderIdeal (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain
        (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain ∧
      ∀ (u v : (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).domain)
        (hu₂ : u.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain)
        (hv₂ : v.1 ∈ (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).domain),
        0 ≤ (u : Lp ℝ 2 m) → 0 ≤ (v : Lp ℝ 2 m) →
        (measurePerturbClosedForm Q hreg O₂ μ₂ hadm₂).form ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩ ≤
          (measurePerturbClosedForm Q hreg O₁ μ₁ hadm₁).form u v) ↔
      IsPolar Q ((O₁ : Set X) \ (O₂ : Set X)) ∧
        ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
          μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A) := by
  constructor
  · rintro ⟨hord, hform⟩
    refine ⟨isPolar_sdiff_of_dom Q hreg hadm₁ hadm₂ hord.1, fun A hA hAO ↦ ?_⟩
    have : LocallyCompactSpace O₂ := O₂.isOpen.locallyCompactSpace
    let K_ex : CompactExhaustion O₂ := CompactExhaustion.choice O₂
    have hpre_eq : (Subtype.val ⁻¹' A : Set O₂) =
        ⋃ n : ℕ, (Subtype.val ⁻¹' A : Set O₂) ∩ K_ex n := by
      rw [← Set.inter_iUnion, K_ex.iUnion_eq, Set.inter_univ]
    have hmono : Monotone fun n : ℕ ↦ (Subtype.val ⁻¹' A : Set O₂) ∩ K_ex n :=
      fun _ _ hmn ↦ inter_subset_inter_right _ (K_ex.subset hmn)
    rw [hpre_eq, hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    have hAm : MeasurableSet ((Subtype.val ⁻¹' A : Set O₂) ∩ K_ex n) :=
      (hA.preimage continuous_subtype_val.measurable).inter (K_ex.isClosed n).measurableSet
    have hne : μ₂ ((Subtype.val ⁻¹' A : Set O₂) ∩ K_ex n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (K_ex.isCompact n).measure_lt_top).ne
    rw [hAm.measure_eq_iSup_isCompact_of_ne_top hne]
    refine iSup₂_le fun C hC ↦ iSup_le fun hCc ↦ ?_
    have hK_comp : IsCompact (Subtype.val '' C) := hCc.image continuous_subtype_val
    have hKA : Subtype.val '' C ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hC hy).1
    have hKO : Subtype.val '' C ⊆ (O₁ : Set X) ∩ (O₂ : Set X) := hKA.trans hAO
    have hle := measure_le_on_compact_of_dom Q hreg hadm₁ hadm₂ hform hK_comp hKO
    rw [Subtype.val_injective.preimage_image C] at hle
    exact hle.trans (measure_mono fun y hy ↦ hKA hy)
  · rintro ⟨hpol, hμ⟩
    exact ⟨isOrderIdeal_of_dom_cond Q hreg hadm₁ hadm₂ hpol hμ,
      fun u v hu₂ hv₂ hu0 hv0 ↦ form_le_of_dom_cond Q hreg hadm₁ hadm₂ hμ u v hu₂ hv₂ hu0 hv0⟩

/-- **Characterization of Domination for Measure Perturbations (`[KLSSW25, Prop 3.3]`)**:
for admissible pairs `(O₁, μ₁)` and `(O₂, μ₂)` with Radon measures `μ₁, μ₂` whose perturbed domains
are dense in `Lp ℝ 2 m`, `Q_{O₂, μ₂}` dominates `Q_{O₁, μ₁}` if and only if `O₁ \ O₂` is
`Q`-polar and `μ₂ ≤ μ₁` on Borel subsets of `O₁ ∩ O₂`. -/
theorem measurePerturbForm_dominates_iff (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    (O₁ O₂ : Opens X) (μ₁ : Measure O₁) (μ₂ : Measure O₂) [μ₁.Regular] [μ₂.Regular]
    (hadm₁ : IsAdmissiblePair Q O₁ μ₁) (hadm₂ : IsAdmissiblePair Q O₂ μ₂)
    (hdense₁ : Dense (measurePerturbDomain Q O₁ μ₁ : Set (Lp ℝ 2 m)))
    (hdense₂ : Dense (measurePerturbDomain Q O₂ μ₂ : Set (Lp ℝ 2 m))) :
    (measurePerturbForm Q hreg O₁ μ₁ hadm₁ hdense₁).Dominates
        (measurePerturbForm Q hreg O₂ μ₂ hadm₂ hdense₂) ↔
      IsPolar Q ((O₁ : Set X) \ (O₂ : Set X)) ∧
        ∀ A : Set X, MeasurableSet A → A ⊆ (O₁ : Set X) ∩ (O₂ : Set X) →
          μ₂ (Subtype.val ⁻¹' A) ≤ μ₁ (Subtype.val ⁻¹' A) := by
  rw [DirichletForm.dominates_iff_isOrderIdeal]
  exact measurePerturbClosedForm_orderIdeal_domination_iff Q hreg O₁ O₂ μ₁ μ₂ hadm₁ hadm₂

end DominationCharacterization

section BoolWitnesses

local instance instBoolCountIsOpenPosMeasure :
    (Measure.count : Measure Bool).IsOpenPosMeasure :=
  ⟨fun U _ hU ↦ by simp [hU.ne_empty]⟩

private lemma bool_top_count_regular :
    (Measure.count : Measure (⊤ : Opens Bool)).Regular where
  lt_top_of_isCompact K _ := by
    rw [Measure.count_apply_finite K (Set.toFinite K)]
    exact ENNReal.natCast_lt_top _
  outerRegular := fun A _ _ hr ↦ ⟨A, subset_rfl, isOpen_discrete A, hr⟩
  innerRegular := fun U _ _ hr ↦ ⟨U, subset_rfl, (Set.toFinite U).isCompact, hr⟩

local instance instBoolTopCountRegular :
    (Measure.count : Measure (⊤ : Opens Bool)).Regular :=
  bool_top_count_regular

/-- Every Borel measure on an open subset `O ⊆ Bool` forms an admissible pair for
`DirichletForm.boolTwoPoint`, because no nonempty subset of `Bool` is `boolTwoPoint`-polar. -/
theorem isAdmissiblePair_boolTwoPoint (O : Opens Bool) (μ : Measure O) :
    IsAdmissiblePair DirichletForm.boolTwoPoint O μ := by
  intro A _ hAp
  have hsub : Subtype.val '' A = ∅ := by
    by_contra hne
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < DirichletForm.boolTwoPoint.cap ({b} : Set Bool) := by
      cases b
      · exact boolTwoPoint_cap_singleton_pos.2
      · exact boolTwoPoint_cap_singleton_pos.1
    have hzero : DirichletForm.boolTwoPoint.cap ({b} : Set Bool) = 0 :=
      (isPolar_iff _).mp (hAp.subset (Set.singleton_subset_iff.mpr hb))
    exact hpos.ne' hzero
  have hA : A = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have : y.1 ∈ (∅ : Set Bool) := hsub ▸ ⟨y, hy, rfl⟩
    exact this
  simp [hA]

/-- On `Bool`, `measurePerturbDomain` is dense in `Lp ℝ 2 Measure.count` for `O = ⊤`, but fails
to be dense when `O = {false}` (since `Measure.count {true} = 1 ≠ 0`). -/
theorem dense_measurePerturbDomain_bool_top_and_not_singleton
    (μ₁ : Measure (⊤ : Opens Bool)) [IsFiniteMeasure μ₁]
    (μ₂ : Measure (⟨{false}, isOpen_discrete _⟩ : Opens Bool)) [IsFiniteMeasure μ₂] :
    Dense (measurePerturbDomain DirichletForm.boolTwoPoint ⊤ μ₁ :
        Set (Lp ℝ 2 (Measure.count : Measure Bool))) ∧
      ¬ Dense (measurePerturbDomain DirichletForm.boolTwoPoint
        ⟨{false}, isOpen_discrete _⟩ μ₂ : Set (Lp ℝ 2 (Measure.count : Measure Bool))) := by
  refine ⟨?_, ?_⟩
  · rw [dense_measurePerturbDomain_iff DirichletForm.boolTwoPoint
      isRegularDirichletForm_boolTwoPoint ⊤ μ₁]
    simp
  · rw [dense_measurePerturbDomain_iff DirichletForm.boolTwoPoint
      isRegularDirichletForm_boolTwoPoint ⟨{false}, isOpen_discrete _⟩ μ₂]
    simp

/-- Positive domination witness on `Bool`: increasing the perturbing measure from `0` to
`Measure.count` on `⊤ : Opens Bool` yields a dominated perturbed Dirichlet form. -/
theorem boolTwoPoint_measurePerturb_count_dominates_zero
    (hd₁ : Dense (measurePerturbDomain DirichletForm.boolTwoPoint ⊤
      (Measure.count : Measure (⊤ : Opens Bool)) :
      Set (Lp ℝ 2 (Measure.count : Measure Bool))))
    (hd₂ : Dense (measurePerturbDomain DirichletForm.boolTwoPoint ⊤
      (0 : Measure (⊤ : Opens Bool)) :
      Set (Lp ℝ 2 (Measure.count : Measure Bool)))) :
    (measurePerturbForm DirichletForm.boolTwoPoint isRegularDirichletForm_boolTwoPoint ⊤
        (Measure.count : Measure (⊤ : Opens Bool))
        (isAdmissiblePair_boolTwoPoint ⊤ Measure.count) hd₁).Dominates
      (measurePerturbForm DirichletForm.boolTwoPoint isRegularDirichletForm_boolTwoPoint ⊤
        (0 : Measure (⊤ : Opens Bool))
        (isAdmissiblePair_boolTwoPoint ⊤ 0) hd₂) := by
  rw [measurePerturbForm_dominates_iff DirichletForm.boolTwoPoint
    isRegularDirichletForm_boolTwoPoint ⊤ ⊤ (Measure.count : Measure (⊤ : Opens Bool))
    (0 : Measure (⊤ : Opens Bool)) (isAdmissiblePair_boolTwoPoint ⊤ Measure.count)
    (isAdmissiblePair_boolTwoPoint ⊤ 0) hd₁ hd₂]
  refine ⟨?_, fun A _ _ ↦ by simp⟩
  rw [sdiff_self]
  exact IsPolar.empty _

/-- Negative domination witness on `Bool`: the zero-measure perturbation on `⊤` does not dominate
the counting-measure perturbation on `⊤`. -/
theorem not_boolTwoPoint_measurePerturb_zero_dominates_count
    (hd₁ : Dense (measurePerturbDomain DirichletForm.boolTwoPoint ⊤
      (0 : Measure (⊤ : Opens Bool)) :
      Set (Lp ℝ 2 (Measure.count : Measure Bool))))
    (hd₂ : Dense (measurePerturbDomain DirichletForm.boolTwoPoint ⊤
      (Measure.count : Measure (⊤ : Opens Bool)) :
      Set (Lp ℝ 2 (Measure.count : Measure Bool)))) :
    ¬ (measurePerturbForm DirichletForm.boolTwoPoint isRegularDirichletForm_boolTwoPoint ⊤
        (0 : Measure (⊤ : Opens Bool))
        (isAdmissiblePair_boolTwoPoint ⊤ 0) hd₁).Dominates
      (measurePerturbForm DirichletForm.boolTwoPoint isRegularDirichletForm_boolTwoPoint ⊤
        (Measure.count : Measure (⊤ : Opens Bool))
        (isAdmissiblePair_boolTwoPoint ⊤ Measure.count) hd₂) := by
  rw [measurePerturbForm_dominates_iff DirichletForm.boolTwoPoint
    isRegularDirichletForm_boolTwoPoint ⊤ ⊤ (0 : Measure (⊤ : Opens Bool))
    (Measure.count : Measure (⊤ : Opens Bool)) (isAdmissiblePair_boolTwoPoint ⊤ 0)
    (isAdmissiblePair_boolTwoPoint ⊤ Measure.count) hd₁ hd₂]
  rintro ⟨_, hμ⟩
  have hle := hμ Set.univ MeasurableSet.univ (by simp)
  have hmem : (⟨true, trivial⟩ : (⊤ : Opens Bool)) ∈ Subtype.val ⁻¹' (Set.univ : Set Bool) :=
    trivial
  simp only [FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero,
    Measure.count_eq_zero_iff] at hle
  rw [hle] at hmem
  exact hmem

end BoolWitnesses

end DirichletForm

end Analysis
