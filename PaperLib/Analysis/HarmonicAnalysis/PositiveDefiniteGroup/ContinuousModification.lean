/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.IntegrallyPosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.CompactConvergence
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Sasvári's Continuous Modification Theorem for Integrally Positive-Definite Functions

This module proves Sasvári's continuous modification theorem (Theorem 1.7.3) on locally compact
abelian (LCA) groups via the Gelfand--Naimark--Segal (GNS) Hilbert space construction on
compactly supported continuous test functions:

1. **Weak continuous modification against $C_c(G)$**:
   `existsUnique_continuous_isPositiveDefiniteSub_eq_integral_cc` (in
   `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`) shows that every essentially bounded
   measurable integrally positive-definite function `f : G → ℂ` on an LCA group agrees against all
   compactly supported continuous test functions with a unique continuous positive-definite
   function `f_cont : G → ℂ`.
2. **Almost-everywhere continuous modification on $\sigma$-compact LCA groups**:
   `existsUnique_continuous_isPositiveDefiniteSub_ae_eq` and
   `existsUnique_continuous_isPositiveDefiniteSub_real_ae_eq` (in
   `PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`) show that when `G` is $\sigma$-compact,
   `f_cont` agrees with `f` almost everywhere with respect to Haar measure.

## Main declarations

In `namespace PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite`:
* `existsUnique_continuous_isPositiveDefiniteSub_eq_integral_cc`
* `existsUnique_continuous_isPositiveDefiniteSub_ae_eq`
* `existsUnique_continuous_isPositiveDefiniteSub_real_ae_eq`
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Pointwise Topology

namespace PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite

section GNSConstruction

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma isCompact_sub {A B : Set G} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (A - B) := by rw [sub_eq_add_neg]; exact hA.add hB.neg

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma memLp_cc (h : CompactlySupportedContinuousMap G ℂ) : MemLp h 2 μ :=
  (map_continuous h).memLp_of_hasCompactSupport h.hasCompactSupport

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [μ.Regular] in
private lemma memLp_indicator_of_isCompact
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    {K : Set G} (hK : IsCompact K) : MemLp (K.indicator f) 2 μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine (memLp_indicator_const (2 : ℝ≥0∞) hKm.nullMeasurableSet (max C 0)
    (Or.inr hK.measure_lt_top.ne)).mono' (hf_meas.indicator hKm) ?_
  filter_upwards [hf_bdd] with g hg
  by_cases hgK : g ∈ K
  · simp only [Set.indicator_of_mem hgK]; exact hg.trans (le_max_left C 0)
  · simp [Set.indicator_of_notMem hgK]

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [μ.Regular] in
private lemma integrable_mul_cc_of_bdd
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h : CompactlySupportedContinuousMap G ℂ) : Integrable (fun x ↦ f x * h x) μ := by
  have heq : (fun x ↦ f x * h x) = fun x ↦ ((tsupport h).indicator f) x * h x := by
    ext x; by_cases hx : x ∈ tsupport h <;>
      simp [Set.indicator, hx, image_eq_zero_of_notMem_tsupport]
  rw [heq]
  exact (memLp_indicator_of_isCompact hf_meas hf_bdd h.hasCompactSupport.isCompact).integrable_mul
    (memLp_cc h)

private lemma integrable_neg_mul_cc_of_bdd
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h : CompactlySupportedContinuousMap G ℂ) : Integrable (fun x ↦ f (-x) * h x) μ := by
  have heq : (fun x ↦ f (-x) * h x) = fun x ↦ ((-tsupport h).indicator f) (-x) * h x := by
    ext x; by_cases hx : x ∈ tsupport h <;>
      simp [Set.indicator, hx, image_eq_zero_of_notMem_tsupport]
  rw [heq]
  exact ((memLp_indicator_of_isCompact hf_meas hf_bdd
    h.hasCompactSupport.isCompact.neg).comp_measurePreserving
    (Measure.measurePreserving_neg μ)).integrable_mul (memLp_cc h)

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [μ.Regular] in
private lemma integrable_indicator_const_of_isCompact {K : Set G} (hK : IsCompact K) (c : ℝ) :
    Integrable (K.indicator fun _ ↦ c) μ :=
  (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.isClosed.measurableSet

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_nhds_zero_norm_sub_lt
    (h : CompactlySupportedContinuousMap G ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ ∀ x y : G, y - x ∈ W → ‖h y - h x‖ < δ := by
  have hloc (x : G) : ∃ U W : Set G, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ (0 : G) ∈ W ∧
      ∀ u ∈ U, ∀ w ∈ W, ‖h (u + w) - h u‖ < δ := by
    have hopen : IsOpen {p : G × G | ‖h (p.1 + p.2) - h p.1‖ < δ} :=
      isOpen_lt ((((map_continuous h).comp (continuous_fst.add continuous_snd)).sub
        ((map_continuous h).comp continuous_fst)).norm) continuous_const
    obtain ⟨U, V, hU, hV, hxU, h0V, hsub⟩ := isOpen_prod_iff.mp hopen x 0 (by simpa using hδ)
    exact ⟨U, V, hU, hxU, hV, h0V, fun u hu w hw ↦ hsub (Set.mk_mem_prod hu hw)⟩
  choose U W hU_open hxU hW_open h0W hUW using hloc
  obtain ⟨t, ht_cov⟩ := h.hasCompactSupport.isCompact.elim_finite_subcover U hU_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let W₀ : Set G := ⋂ x ∈ t, W x
  have hW₀_open : IsOpen W₀ := isOpen_biInter_finset fun x _ ↦ hW_open x
  have h0W₀ : (0 : G) ∈ W₀ := Set.mem_iInter₂.mpr fun x _ ↦ h0W x
  refine ⟨W₀ ∩ (-W₀), hW₀_open.inter hW₀_open.neg, ⟨h0W₀, by simpa using h0W₀⟩, fun x y hxy ↦ ?_⟩
  by_cases hxK : x ∈ tsupport h
  · obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov hxK)
    simpa [add_sub_cancel] using hUW z x hxz _ (Set.mem_iInter₂.mp hxy.1 z hzt)
  · by_cases hyK : y ∈ tsupport h
    · rw [norm_sub_rev]
      obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hyK)
      have hneg_xy : x - y ∈ W₀ := by convert Set.mem_neg.mp hxy.2 using 1; abel
      simpa [add_sub_cancel] using hUW z y hyz _ (Set.mem_iInter₂.mp hneg_xy z hzt)
    · simp [image_eq_zero_of_notMem_tsupport hxK, image_eq_zero_of_notMem_tsupport hyK, hδ]

omit [T2Space G] [μ.Regular] in
private lemma exists_unit_bump_of_mem_nhds {x₀ : G} {U : Set G} (hU : U ∈ 𝓝 x₀) :
    ∃ φ : CompactlySupportedContinuousMap G ℂ,
      (∀ x : G, 0 ≤ (φ x).re ∧ (φ x).im = 0) ∧
      (∀ x ∉ U, φ x = 0) ∧ (∫ x, φ x ∂μ) = 1 ∧ (∫ x, ‖φ x‖ ∂μ) = 1 := by
  obtain ⟨V, hV_nhds, hV_sub, hV_cpt⟩ := local_compact_nhds hU
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := mem_nhds_iff.mp hV_nhds
  obtain ⟨χ, hχx₀, hχ_compl, _, hχ01⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hW_open.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr hx₀W))
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hV_cpt fun x hx ↦ by
      by_contra hxV; exact Function.mem_support.mp hx (hχ_compl fun hxW ↦ hxV (hW_sub hxW))
  have hχ_int : Integrable χ μ := (map_continuous χ).integrable_of_hasCompactSupport hχ_cpt
  have hχ_pos : 0 < ∫ x, χ x ∂μ := by
    let S : Set G := {x : G | (1 / 2 : ℝ) < χ x}
    have hS_open : IsOpen S := isOpen_lt continuous_const (map_continuous χ)
    have hx₀S : x₀ ∈ S := by change (1 / 2 : ℝ) < χ x₀; rw [hχx₀ (Set.mem_singleton x₀)]; norm_num
    have hS_sub : S ⊆ V := fun x hx ↦ by
      by_contra hxV; have hx0 : χ x = 0 := hχ_compl fun hxW ↦ hxV (hW_sub hxW)
      change (1 / 2 : ℝ) < χ x at hx; linarith
    have hS_fin : μ S ≠ ⊤ := ((measure_mono hS_sub).trans_lt hV_cpt.measure_lt_top).ne
    have hS_meas_pos : 0 < μ.real S :=
      ENNReal.toReal_pos (hS_open.measure_pos μ ⟨x₀, hx₀S⟩).ne' hS_fin
    have hle : (1 / 2 : ℝ) * μ.real S ≤ ∫ x, χ x ∂μ :=
      calc (1 / 2 : ℝ) * μ.real S = ∫ _ in S, (1 / 2 : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in S, χ x ∂μ := setIntegral_mono_on (integrableOn_const hS_fin)
            hχ_int.integrableOn hS_open.measurableSet fun _ hx ↦ le_of_lt hx
        _ ≤ ∫ x, χ x ∂μ := setIntegral_le_integral hχ_int (ae_of_all _ fun x ↦ (hχ01 x).1)
    linarith
  let c : ℝ := (∫ x, χ x ∂μ)⁻¹; have hc_pos : 0 < c := inv_pos.mpr hχ_pos
  let φ : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨fun x ↦ ((c * χ x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.mul (map_continuous χ))⟩,
      (hχ_cpt.mul_left).comp_left Complex.ofReal_zero⟩
  have hφ_nonneg : ∀ x : G, 0 ≤ c * χ x := fun x ↦ mul_nonneg hc_pos.le (hχ01 x).1
  have hφ_int_one : (∫ x, c * χ x ∂μ) = 1 := by
    rw [integral_const_mul]; exact inv_mul_cancel₀ hχ_pos.ne'
  refine ⟨φ, fun x ↦ ⟨hφ_nonneg x, rfl⟩,
    fun x hxU ↦ by simp [φ, hχ_compl fun hxW ↦ hxU (hV_sub (hW_sub hxW))], ?_, ?_⟩
  · have hcoe : (∫ x, φ x ∂μ) = ((∫ x, c * χ x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hcoe, hφ_int_one, Complex.ofReal_one]
  · have heq : (fun x ↦ ‖φ x‖) = fun x ↦ c * χ x := funext fun x ↦ by
      dsimp [φ]; rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg x)]
    rw [heq, hφ_int_one]

omit [T2Space G] in
private lemma inner_kernel_eq_mul_addGroupConv
    {f : G → ℂ} (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) (y : G) :
    (∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) =
      starRingEnd ℂ (h₁ y) * addGroupConv μ ((tsupport h₁ - tsupport h₂).indicator f) h₂ y := by
  let L : Set G := tsupport h₁ - tsupport h₂
  rw [addGroupConv_apply, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun a ↦ starRingEnd ℂ (h₁ y) * (L.indicator f a * h₂ (y - a))) μ y]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  by_cases hy : y ∈ tsupport h₁
  · by_cases hx : x ∈ tsupport h₂
    · simp only [L, Set.indicator_of_mem (Set.sub_mem_sub hy hx), sub_sub_cancel]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma integrable_inner_kernel
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) (y : G) :
    Integrable (fun x ↦ f (y - x) * h₂ x * starRingEnd ℂ (h₁ y)) μ := by
  let L : Set G := tsupport h₁ - tsupport h₂
  have hfL := memLp_indicator_of_isCompact hf_meas hf_bdd
    (isCompact_sub h₁.hasCompactSupport.isCompact h₂.hasCompactSupport.isCompact)
  have hint : Integrable (fun x ↦ starRingEnd ℂ (h₁ y) * (L.indicator f (y - x) * h₂ x)) μ :=
    ((hfL.comp_measurePreserving (Measure.measurePreserving_sub_left μ y)).integrable_mul
      (memLp_cc h₂)).const_mul _
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hy : y ∈ tsupport h₁
  · by_cases hx : x ∈ tsupport h₂
    · simp only [L, Set.indicator_of_mem (Set.sub_mem_sub hy hx)]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma integrable_outer_kernel
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    Integrable (fun y ↦ ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) μ := by
  rw [funext (inner_kernel_eq_mul_addGroupConv (μ := μ) h₁ h₂)]
  have hconv := continuous_addGroupConv_of_memLp_two
    (memLp_indicator_of_isCompact hf_meas hf_bdd
      (isCompact_sub h₁.hasCompactSupport.isCompact h₂.hasCompactSupport.isCompact)) (memLp_cc h₂)
  exact ((map_continuous h₁).star.mul hconv).integrable_of_hasCompactSupport
    ((h₁.hasCompactSupport.comp_left (star_zero (R := ℂ))).mul_right)

private noncomputable def ipdKernel (μ : Measure G) (f : G → ℂ)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) : ℂ :=
  ∫ y, ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ ∂μ

private lemma ipdKernel_add_right
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ h₃ : CompactlySupportedContinuousMap G ℂ) :
    ipdKernel μ f h₁ (h₂ + h₃) = ipdKernel μ f h₁ h₂ + ipdKernel μ f h₁ h₃ := by
  dsimp [ipdKernel]
  have hinner : ∀ y : G, (∫ x, f (y - x) * (h₂ x + h₃ x) * starRingEnd ℂ (h₁ y) ∂μ) =
      (∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) +
        ∫ x, f (y - x) * h₃ x * starRingEnd ℂ (h₁ y) ∂μ := fun y ↦ by
    simp only [mul_add, add_mul]
    exact integral_add (integrable_inner_kernel hf_meas hf_bdd h₁ h₂ y)
      (integrable_inner_kernel hf_meas hf_bdd h₁ h₃ y)
  simp_rw [hinner]
  exact integral_add (integrable_outer_kernel hf_meas hf_bdd h₁ h₂)
    (integrable_outer_kernel hf_meas hf_bdd h₁ h₃)

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
private lemma ipdKernel_smul_right
    (f : G → ℂ) (c : ℂ) (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    ipdKernel μ f h₁ (c • h₂) = c * ipdKernel μ f h₁ h₂ := by
  dsimp [ipdKernel]
  have hinner : ∀ y : G, (∫ x, f (y - x) * (c * h₂ x) * starRingEnd ℂ (h₁ y) ∂μ) =
      c * ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ := fun y ↦ by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  simp_rw [hinner, integral_const_mul]

private lemma ipdKernel_add_left
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h₁ h₂ h₃ : CompactlySupportedContinuousMap G ℂ) :
    ipdKernel μ f (h₁ + h₂) h₃ = ipdKernel μ f h₁ h₃ + ipdKernel μ f h₂ h₃ := by
  dsimp [ipdKernel]
  have hinner : ∀ y : G, (∫ x, f (y - x) * h₃ x * starRingEnd ℂ (h₁ y + h₂ y) ∂μ) =
      (∫ x, f (y - x) * h₃ x * starRingEnd ℂ (h₁ y) ∂μ) +
        ∫ x, f (y - x) * h₃ x * starRingEnd ℂ (h₂ y) ∂μ := fun y ↦ by
    simp only [map_add, mul_add]
    exact integral_add (integrable_inner_kernel hf_meas hf_bdd h₁ h₃ y)
      (integrable_inner_kernel hf_meas hf_bdd h₂ h₃ y)
  simp_rw [hinner]
  exact integral_add (integrable_outer_kernel hf_meas hf_bdd h₁ h₃)
    (integrable_outer_kernel hf_meas hf_bdd h₂ h₃)

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
private lemma ipdKernel_smul_left
    (f : G → ℂ) (c : ℂ) (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    ipdKernel μ f (c • h₁) h₂ = starRingEnd ℂ c * ipdKernel μ f h₁ h₂ := by
  dsimp [ipdKernel]
  have hinner : ∀ y : G, (∫ x, f (y - x) * h₂ x * starRingEnd ℂ (c * h₁ y) ∂μ) =
      starRingEnd ℂ c * ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ := fun y ↦ by
    simp only [map_mul]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  simp_rw [hinner, integral_const_mul]

private lemma ipdKernel_hermitian
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hf_ipd : IsIntegrallyPositiveDefinite μ f)
    (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    starRingEnd ℂ (ipdKernel μ f h₂ h₁) = ipdKernel μ f h₁ h₂ := by
  have him_zero : ∀ h : CompactlySupportedContinuousMap G ℂ, (ipdKernel μ f h h).im = 0 :=
    fun h ↦
      ((Complex.nonneg_iff.mp
        (((PaperLib.MeasureTheory.isIntegrallyPositiveDefinite_def μ f).mp hf_ipd) h)).2).symm
  have h1 := him_zero (h₁ + h₂)
  rw [ipdKernel_add_left hf_meas hf_bdd, ipdKernel_add_right hf_meas hf_bdd,
    ipdKernel_add_right hf_meas hf_bdd] at h1
  have h1' : (ipdKernel μ f h₁ h₂).im + (ipdKernel μ f h₂ h₁).im = 0 := by
    simp [Complex.add_im, him_zero h₁, him_zero h₂] at h1; linarith
  have h2 := him_zero (h₁ + Complex.I • h₂)
  rw [ipdKernel_add_left hf_meas hf_bdd, ipdKernel_add_right hf_meas hf_bdd,
    ipdKernel_add_right hf_meas hf_bdd, ipdKernel_smul_left, ipdKernel_smul_right,
    ipdKernel_smul_left, ipdKernel_smul_right] at h2
  have h2' : (ipdKernel μ f h₁ h₂).re - (ipdKernel μ f h₂ h₁).re = 0 := by
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re, him_zero h₁, him_zero h₂] at h2; linarith
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

private lemma ipdKernel_posSemidef
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hf_ipd : IsIntegrallyPositiveDefinite μ f) : Matrix.PosSemidef (ipdKernel μ f) := by
  classical
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨?_, fun {_ι : Type} _ v x ↦ ?_⟩
  · intro h₁ h₂; simpa only [RCLike.star_def] using ipdKernel_hermitian hf_meas hf_bdd hf_ipd h₂ h₁
  · let h : CompactlySupportedContinuousMap G ℂ := ∑ i, x i • v i
    have hsum : ipdKernel μ f h h = ∑ i, ∑ j, star (x i) * ipdKernel μ f (v i) (v j) * x j := by
      have hleft : ∀ k : CompactlySupportedContinuousMap G ℂ,
          ipdKernel μ f (∑ i, x i • v i) k = ∑ i, starRingEnd ℂ (x i) * ipdKernel μ f (v i) k := by
        intro k; induction (Finset.univ : Finset _ι) using Finset.induction_on with
        | empty => dsimp [ipdKernel]; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ipdKernel_add_left hf_meas hf_bdd, ipdKernel_smul_left,
            Finset.sum_insert ha, ih]
      have hright : ∀ k : CompactlySupportedContinuousMap G ℂ,
          ipdKernel μ f k (∑ j, x j • v j) = ∑ j, x j * ipdKernel μ f k (v j) := by
        intro k; induction (Finset.univ : Finset _ι) using Finset.induction_on with
        | empty => dsimp [ipdKernel]; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ipdKernel_add_right hf_meas hf_bdd, ipdKernel_smul_right,
            Finset.sum_insert ha, ih]
      dsimp [h]; rw [hleft]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hright, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hsum]; exact ((PaperLib.MeasureTheory.isIntegrallyPositiveDefinite_def μ f).mp hf_ipd) h

private noncomputable def gnsFeature
    {f : G → ℂ} {hK : Matrix.PosSemidef (ipdKernel μ f)}
    (h : CompactlySupportedContinuousMap G ℂ) : hK.KolmogorovSpace :=
  hK.kolmogorovFeature h

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
private lemma kolmogorovSpace_eq_on_span
    {f : G → ℂ} {hK : Matrix.PosSemidef (ipdKernel μ f)}
    {X : Type*} [TopologicalSpace X] [T2Space X] {F₁ F₂ : hK.KolmogorovSpace → X}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hspan : ∀ w ∈ Submodule.span ℂ (Set.range hK.kolmogorovFeature), F₁ w = F₂ w) :
    F₁ = F₂ :=
  Continuous.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense)
    hF₁ hF₂ hspan

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
private lemma kolmogorovSpace_eq_of_inner_eq
    {f : G → ℂ} {hK : Matrix.PosSemidef (ipdKernel μ f)} {u v : hK.KolmogorovSpace}
    (h : ∀ ψ : CompactlySupportedContinuousMap G ℂ,
      ⟪gnsFeature (hK := hK) ψ, u⟫_ℂ = ⟪gnsFeature (hK := hK) ψ, v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ; intro w
  refine congrFun (kolmogorovSpace_eq_on_span
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_) w
  intro z hz; induction hz using Submodule.span_induction with
  | mem _ hx => obtain ⟨ψ, rfl⟩ := hx; exact h ψ
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    dsimp only [id_eq] at ih1 ih2 ⊢; rw [inner_add_left, inner_add_left, ih1, ih2]
  | smul c _ _ ih =>
    dsimp only [id_eq] at ih ⊢; rw [inner_smul_left, inner_smul_left, ih]

private lemma gnsFeature_add
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    gnsFeature (hK := hK) (h₁ + h₂) = gnsFeature (hK := hK) h₁ + gnsFeature (hK := hK) h₂ :=
  kolmogorovSpace_eq_of_inner_eq fun ψ ↦ by
    dsimp [gnsFeature]; simp only [inner_add_right, Matrix.PosSemidef.inner_kolmogorovFeature]
    exact ipdKernel_add_right hf_meas hf_bdd ψ h₁ h₂

omit [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [μ.Regular] in
private lemma gnsFeature_smul
    {f : G → ℂ} (hK : Matrix.PosSemidef (ipdKernel μ f))
    (c : ℂ) (h : CompactlySupportedContinuousMap G ℂ) :
    gnsFeature (hK := hK) (c • h) = c • gnsFeature (hK := hK) h :=
  kolmogorovSpace_eq_of_inner_eq fun ψ ↦ by
    dsimp [gnsFeature]; simp only [inner_smul_right, Matrix.PosSemidef.inner_kolmogorovFeature]
    exact ipdKernel_smul_right f c ψ h

omit [T2Space G] in
private lemma norm_gnsFeature_sq_le
    {f : G → ℂ} {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (h : CompactlySupportedContinuousMap G ℂ) :
    ‖gnsFeature (hK := hK) h‖ ^ 2 ≤ max C 0 * (∫ x, ‖h x‖ ∂μ) ^ 2 := by
  dsimp [gnsFeature]; rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq, RCLike.re_to_complex]
  dsimp [ipdKernel]
  have hint_norm_h : Integrable (fun x ↦ ‖h x‖) μ :=
    ((map_continuous h).integrable_of_hasCompactSupport h.hasCompactSupport).norm
  have houter_le : ‖∫ y, ∫ x, f (y - x) * h x * starRingEnd ℂ (h y) ∂μ ∂μ‖ ≤
      max C 0 * (∫ x, ‖h x‖ ∂μ) ^ 2 := by
    refine (norm_integral_le_of_norm_le
      (hint_norm_h.const_mul (max C 0 * ∫ x, ‖h x‖ ∂μ)) (ae_of_all _ fun y ↦ ?_)).trans ?_
    · refine (norm_integral_le_of_norm_le
        (hint_norm_h.const_mul (max C 0 * ‖h y‖)) ?_).trans ?_
      · filter_upwards [(Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae hf_bdd]
          with x hx
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        calc ‖f (y - x)‖ * ‖h x‖ * ‖h y‖
            ≤ max C 0 * ‖h x‖ * ‖h y‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hx.trans (le_max_left C 0)) (norm_nonneg _))
              (norm_nonneg _)
          _ = max C 0 * ‖h y‖ * ‖h x‖ := by ring
      · rw [integral_const_mul]; ring_nf; exact le_rfl
    · rw [integral_const_mul]; ring_nf; exact le_rfl
  exact (Complex.re_le_norm _).trans houter_le

private def ccLeftTranslate (g : G) (h : CompactlySupportedContinuousMap G ℂ) :
    CompactlySupportedContinuousMap G ℂ where
  toFun x := h (x - g)
  continuous_toFun := (map_continuous h).comp (continuous_id.sub continuous_const)
  hasCompactSupport' := h.hasCompactSupport.comp_homeomorph (Homeomorph.subRight g)

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp]
private lemma ccLeftTranslate_apply (g x : G) (h : CompactlySupportedContinuousMap G ℂ) :
    ccLeftTranslate g h x = h (x - g) := rfl

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma ccLeftTranslate_zero (h : CompactlySupportedContinuousMap G ℂ) :
    ccLeftTranslate 0 h = h := by ext x; simp

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma ccLeftTranslate_add (g₁ g₂ : G) (h : CompactlySupportedContinuousMap G ℂ) :
    ccLeftTranslate (g₁ + g₂) h = ccLeftTranslate g₁ (ccLeftTranslate g₂ h) := by
  ext x; simp [sub_sub]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma ipdKernel_ccLeftTranslate
    (f : G → ℂ) (g : G) (h₁ h₂ : CompactlySupportedContinuousMap G ℂ) :
    ipdKernel μ f (ccLeftTranslate g h₁) (ccLeftTranslate g h₂) = ipdKernel μ f h₁ h₂ := by
  have hinner : ∀ y : G,
      (∫ x, f (y - x) * ccLeftTranslate g h₂ x * starRingEnd ℂ (ccLeftTranslate g h₁ y) ∂μ) =
        ∫ x, f ((y - g) - x) * h₂ x * starRingEnd ℂ (h₁ (y - g)) ∂μ := fun y ↦ by
    have hshift := integral_add_left_eq_self (μ := μ)
      (fun x ↦ f ((y - g) - x) * h₂ x * starRingEnd ℂ (h₁ (y - g))) (-g)
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hshift
    have hsub1 : y - g - (-g + x) = y - x := by abel
    have hsub2 : -g + x = x - g := by abel
    rw [ccLeftTranslate_apply, ccLeftTranslate_apply, hsub1, hsub2]
  change (∫ y, ∫ x,
      f (y - x) * ccLeftTranslate g h₂ x * starRingEnd ℂ (ccLeftTranslate g h₁ y) ∂μ ∂μ) =
    ∫ y, ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ ∂μ
  simp_rw [hinner]
  have houter := integral_add_left_eq_self (μ := μ)
    (fun y ↦ ∫ x, f (y - x) * h₂ x * starRingEnd ℂ (h₁ y) ∂μ) (-g)
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans houter
  have hsub : -g + y = y - g := by abel
  rw [hsub]

private noncomputable def gnsUnitary
    {f : G → ℂ} (hK : Matrix.PosSemidef (ipdKernel μ f)) (g : G) :
    hK.KolmogorovSpace ≃ₗᵢ[ℂ] hK.KolmogorovSpace :=
  hK.kolmogorovEquiv (fun h ↦ gnsFeature (hK := hK) (ccLeftTranslate g h))
    (fun h₁ h₂ ↦ by
      simp only [gnsFeature, Matrix.PosSemidef.inner_kolmogorovFeature]
      exact ipdKernel_ccLeftTranslate f g h₁ h₂)
    (by
      have heq : Set.range (fun h ↦ gnsFeature (hK := hK) (ccLeftTranslate g h)) =
          Set.range (hK.kolmogorovFeature) := by
        ext v; constructor
        · rintro ⟨h, rfl⟩; exact ⟨ccLeftTranslate g h, rfl⟩
        · rintro ⟨h, rfl⟩
          exact ⟨ccLeftTranslate (-g) h, by dsimp [gnsFeature]; congr 1; ext x; simp⟩
      rw [heq]; exact hK.kolmogorovFeature_dense)

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma gnsUnitary_apply_feature
    {f : G → ℂ} (hK : Matrix.PosSemidef (ipdKernel μ f)) (g : G)
    (h : CompactlySupportedContinuousMap G ℂ) :
    gnsUnitary hK g (gnsFeature (hK := hK) h) = gnsFeature (hK := hK) (ccLeftTranslate g h) :=
  hK.kolmogorovEquiv_apply _ _ _ h

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma gnsUnitary_zero
    {f : G → ℂ} (hK : Matrix.PosSemidef (ipdKernel μ f)) :
    gnsUnitary hK 0 = LinearIsometryEquiv.refl ℂ hK.KolmogorovSpace := by
  refine LinearIsometryEquiv.ext fun v ↦ congrFun (kolmogorovSpace_eq_on_span
    (gnsUnitary hK 0).continuous continuous_id fun z hz ↦ ?_) v
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨h, rfl⟩ := hx
    change gnsUnitary hK 0 (gnsFeature (hK := hK) h) = gnsFeature (hK := hK) h
    rw [gnsUnitary_apply_feature, ccLeftTranslate_zero]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [map_add, id_eq, ih1, ih2]
  | smul c _ _ ih => simp only [map_smul, id_eq, ih]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma gnsUnitary_add
    {f : G → ℂ} (hK : Matrix.PosSemidef (ipdKernel μ f)) (g₁ g₂ : G) :
    gnsUnitary hK (g₁ + g₂) = (gnsUnitary hK g₂).trans (gnsUnitary hK g₁) := by
  refine LinearIsometryEquiv.ext fun v ↦ congrFun (kolmogorovSpace_eq_on_span
    (gnsUnitary hK (g₁ + g₂)).continuous
    ((gnsUnitary hK g₁).continuous.comp (gnsUnitary hK g₂).continuous) fun z hz ↦ ?_) v
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨h, rfl⟩ := hx
    change gnsUnitary hK (g₁ + g₂) (gnsFeature (hK := hK) h) =
      gnsUnitary hK g₁ (gnsUnitary hK g₂ (gnsFeature (hK := hK) h))
    rw [gnsUnitary_apply_feature, gnsUnitary_apply_feature, gnsUnitary_apply_feature,
      ccLeftTranslate_add]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [Function.comp_apply, map_add, ih1, ih2]
  | smul c _ _ ih => simp only [Function.comp_apply, map_smul, ih]

private lemma continuous_gnsUnitary_apply
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (v : hK.KolmogorovSpace) :
    Continuous (fun g ↦ gnsUnitary hK g v) := by
  have hfeat : ∀ h : CompactlySupportedContinuousMap G ℂ,
      Continuous (fun g ↦ gnsUnitary hK g (gnsFeature (hK := hK) h)) := by
    intro h; rw [continuous_iff_continuousAt]; intro g₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨V, hV_nhds, _, hV_cpt⟩ := local_compact_nhds (Filter.univ_mem : Set.univ ∈ 𝓝 g₀)
    let KV : Set G := tsupport h + V
    have hKV_cpt : IsCompact KV := h.hasCompactSupport.isCompact.add hV_cpt
    let M₀ : ℝ := max C 0; let A : ℝ := Real.sqrt M₀ * (μ.real KV + 1) + 1
    have hA_pos : 0 < A := by positivity
    let δ : ℝ := ε / A; have hδ_pos : 0 < δ := by positivity
    obtain ⟨W, hW_open, h0W, hW⟩ := exists_nhds_zero_norm_sub_lt h hδ_pos
    have hnhds_g₀ : V ∩ (fun g ↦ g - g₀) ⁻¹' (W ∩ (-W)) ∈ 𝓝 g₀ :=
      Filter.inter_mem hV_nhds
        ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (Filter.inter_mem (hW_open.mem_nhds (by simpa using h0W))
            (hW_open.neg.mem_nhds (by simpa using h0W))))
    filter_upwards [hnhds_g₀] with g hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      gnsUnitary_apply_feature, gnsUnitary_apply_feature]
    have hsub_eq : gnsFeature (hK := hK) (ccLeftTranslate g h) -
        gnsFeature (hK := hK) (ccLeftTranslate g₀ h) =
        gnsFeature (hK := hK) (ccLeftTranslate g h - ccLeftTranslate g₀ h) := by
      have hneg : -(ccLeftTranslate g₀ h) = (-1 : ℂ) • ccLeftTranslate g₀ h := by ext x; simp
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg, gnsFeature_add hf_meas hf_bdd,
        gnsFeature_smul, neg_one_smul]
    rw [hsub_eq]
    have hint_le : (∫ x, ‖(ccLeftTranslate g h - ccLeftTranslate g₀ h) x‖ ∂μ) ≤ δ * μ.real KV := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (norm_integral_le_of_norm_le
        (integrable_indicator_const_of_isCompact hKV_cpt δ) (ae_of_all _ fun x ↦ ?_)).trans ?_
      · by_cases hxKV : x ∈ KV
        · rw [Set.indicator_of_mem hxKV, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          simp only [CompactlySupportedContinuousMap.sub_apply, ccLeftTranslate_apply]
          have hdiff : (x - g) - (x - g₀) ∈ W := by
            have hW_mem : -(g - g₀) ∈ W := by simpa using hg.2.2
            convert hW_mem using 1; abel
          exact (hW (x - g₀) (x - g) hdiff).le
        · rw [Set.indicator_of_notMem hxKV, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          simp only [CompactlySupportedContinuousMap.sub_apply, ccLeftTranslate_apply]
          have hx1 : x - g ∉ tsupport h := fun hxg ↦
            hxKV ⟨x - g, hxg, g, hg.1, sub_add_cancel x g⟩
          have hx2 : x - g₀ ∉ tsupport h := fun hxg₀ ↦
            hxKV ⟨x - g₀, hxg₀, g₀, mem_of_mem_nhds hV_nhds, sub_add_cancel x g₀⟩
          simp [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2]
      · rw [integral_indicator hKV_cpt.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
          mul_comm]
    have hnorm_le : ‖gnsFeature (hK := hK) (ccLeftTranslate g h - ccLeftTranslate g₀ h)‖ ≤
        Real.sqrt M₀ * (δ * μ.real KV) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc ‖gnsFeature (hK := hK) (ccLeftTranslate g h - ccLeftTranslate g₀ h)‖ ^ 2
          ≤ M₀ * (∫ x, ‖(ccLeftTranslate g h - ccLeftTranslate g₀ h) x‖ ∂μ) ^ 2 :=
            norm_gnsFeature_sq_le hf_bdd hK _
        _ ≤ M₀ * (δ * μ.real KV) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hint_le 2) (le_max_right C 0)
        _ = (Real.sqrt M₀ * (δ * μ.real KV)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right C 0)]; ring
    calc ‖gnsFeature (hK := hK) (ccLeftTranslate g h - ccLeftTranslate g₀ h)‖
        ≤ Real.sqrt M₀ * (δ * μ.real KV) := hnorm_le
      _ = δ * (Real.sqrt M₀ * μ.real KV) := by ring
      _ < δ * A := mul_lt_mul_of_pos_left (by linarith [Real.sqrt_nonneg M₀]) hδ_pos
      _ = ε := by dsimp [δ]; field_simp [hA_pos.ne']
  have hspan : ∀ w ∈ Submodule.span ℂ (Set.range (gnsFeature (hK := hK))),
      Continuous (fun g ↦ gnsUnitary hK g w) := by
    intro w hw; induction hw using Submodule.span_induction with
    | mem _ hx => obtain ⟨h, rfl⟩ := hx; exact hfeat h
    | zero => simp_rw [map_zero]; exact continuous_const
    | add _ _ _ _ hx hy => simp_rw [map_add]; exact hx.add hy
    | smul c _ _ hx => simp_rw [map_smul]; exact hx.const_smul c
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨w, hw_dist, hw_span⟩ := Metric.dense_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense)
    v (ε / 3) (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hw_dist
  have hw_cont : ∀ᶠ g in 𝓝 g₀, ‖gnsUnitary hK g w - gnsUnitary hK g₀ w‖ < ε / 3 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp
      (tendsto_iff_norm_sub_tendsto_zero.mp (hspan w hw_span).continuousAt) (ε / 3) (by linarith)
  filter_upwards [hw_cont] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖gnsUnitary hK g v - gnsUnitary hK g w‖ < ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hw_dist
  have h3 : ‖gnsUnitary hK g₀ w - gnsUnitary hK g₀ v‖ < ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hw_dist
  have htri1 := dist_triangle (gnsUnitary hK g v) (gnsUnitary hK g w) (gnsUnitary hK g₀ v)
  have htri2 := dist_triangle (gnsUnitary hK g w) (gnsUnitary hK g₀ w) (gnsUnitary hK g₀ v)
  simp only [dist_eq_norm] at htri1 htri2; linarith

private lemma exists_approx_identity_cc
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (h : CompactlySupportedContinuousMap G ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : CompactlySupportedContinuousMap G ℂ,
      (∫ y, ‖φ y‖ ∂μ) = 1 ∧ ‖(∫ x, f (-x) * h x ∂μ) - ipdKernel μ f φ h‖ ≤ ε := by
  let K : Set G := tsupport h; have hK : IsCompact K := h.hasCompactSupport.isCompact
  let M₀ : ℝ := max C 0; let A : ℝ := M₀ * (2 * μ.real K + 1) + 1
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := ε / A; have hδ_pos : 0 < δ := by positivity
  obtain ⟨W₀, hW₀_open, h0W₀, hW₀⟩ := exists_nhds_zero_norm_sub_lt h hδ_pos
  obtain ⟨φ, hφ_real, hφ_supp, hφ_int_one, hφ_norm_one⟩ :=
    exists_unit_bump_of_mem_nhds (μ := μ) (hW₀_open.mem_nhds h0W₀)
  refine ⟨φ, hφ_norm_one, ?_⟩; dsimp [ipdKernel]
  have h1_int : Integrable (fun y ↦ φ y * ∫ x, f (-x) * h x ∂μ) μ :=
    ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport).mul_const _
  have hconst_eq : (∫ x, f (-x) * h x ∂μ) = ∫ y, φ y * ∫ x, f (-x) * h x ∂μ ∂μ := by
    rw [integral_mul_const, hφ_int_one, one_mul]
  rw [hconst_eq, ← integral_sub h1_int (integrable_outer_kernel hf_meas hf_bdd φ h)]
  have hpt : ∀ y : G,
      ‖φ y * (∫ x, f (-x) * h x ∂μ) - ∫ x, f (y - x) * h x * starRingEnd ℂ (φ y) ∂μ‖ ≤
        (φ y).re * (M₀ * δ * (2 * μ.real K + 1)) := by
    intro y; by_cases hy : y ∈ W₀
    · have hstar_φ : starRingEnd ℂ (φ y) = φ y := Complex.ext rfl (by simp [(hφ_real y).2])
      have hinner_eq : (∫ x, f (y - x) * h x * starRingEnd ℂ (φ y) ∂μ) =
          φ y * ∫ x, f (y - x) * h x ∂μ := by
        simp_rw [hstar_φ, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hshift_eq : (∫ x, f (-x) * h x ∂μ) = ∫ x, f (y - x) * h (x - y) ∂μ := by
        refine (integral_add_left_eq_self (μ := μ) (fun x ↦ f (-x) * h x) (-y)).symm.trans
          (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        dsimp only
        have h1 : -(-y + x) = y - x := by abel
        have h2 : -y + x = x - y := by abel
        rw [h1, h2]
      have hφ_norm : ‖φ y‖ = (φ y).re := by
        have heq_c : φ y = ((φ y).re : ℂ) := Complex.ext rfl (hφ_real y).2
        rw [heq_c, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (hφ_real y).1]
      rw [hinner_eq, hshift_eq, ← mul_sub, norm_mul, hφ_norm]
      refine mul_le_mul_of_nonneg_left ?_ (hφ_real y).1
      have hint_a : Integrable (fun x ↦ f (y - x) * h (x - y)) μ := by
        have heq : (fun x ↦ f (y - x) * h (x - y)) =
            fun x ↦ (({y} - (K + {y})).indicator f) (y - x) * h (x - y) := by
          ext x; by_cases hx : x - y ∈ K
          · have hmem : y - x ∈ ({y} : Set G) - (K + {y}) :=
              Set.sub_mem_sub (Set.mem_singleton y) ⟨x - y, hx, y, rfl, sub_add_cancel x y⟩
            rw [Set.indicator_of_mem hmem]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [heq]; exact ((memLp_indicator_of_isCompact hf_meas hf_bdd
          (isCompact_sub isCompact_singleton (hK.add isCompact_singleton))).comp_measurePreserving
          (Measure.measurePreserving_sub_left μ y)).integrable_mul
          ((memLp_cc h).comp_measurePreserving (measurePreserving_sub_right μ y))
      have hint_b : Integrable (fun x ↦ f (y - x) * h x) μ := by
        have heq : (fun x ↦ f (y - x) * h x) = fun x ↦ (({y} - K).indicator f) (y - x) * h x := by
          ext x; by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem (Set.sub_mem_sub (Set.mem_singleton y) hx)]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [heq]; exact ((memLp_indicator_of_isCompact hf_meas hf_bdd
          (isCompact_sub isCompact_singleton hK)).comp_measurePreserving
          (Measure.measurePreserving_sub_left μ y)).integrable_mul (memLp_cc h)
      rw [← integral_sub hint_a hint_b]
      let Ky : Set G := K ∪ (K + {y})
      have hKy_cpt : IsCompact Ky := hK.union (hK.add isCompact_singleton)
      have hKy_meas_le : μ.real Ky ≤ 2 * μ.real K + 1 := by
        have hsub_meas : μ (K + {y}) = μ K := by
          have heq_pre : (fun x ↦ x - y) ⁻¹' K = K + {y} := by ext x; simp [sub_eq_add_neg]
          rw [← heq_pre, (measurePreserving_sub_right μ y).measure_preimage
            hK.isClosed.measurableSet.nullMeasurableSet]
        have hunion_le := measureReal_union_le (μ := μ) K (K + {y})
        have h2 : μ.real (K + {y}) = μ.real K := by rw [Measure.real, Measure.real, hsub_meas]
        linarith
      have hinner_diff :
          ‖∫ x, f (y - x) * h (x - y) - f (y - x) * h x ∂μ‖ ≤ M₀ * δ * μ.real Ky := by
        refine (norm_integral_le_of_norm_le
          (integrable_indicator_const_of_isCompact hKy_cpt (M₀ * δ)) ?_).trans ?_
        · filter_upwards [(Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae hf_bdd]
            with x hx
          by_cases hxKy : x ∈ Ky
          · rw [Set.indicator_of_mem hxKy, ← mul_sub, norm_mul]
            have hyW : x - (x - y) ∈ W₀ := by convert hy using 1; abel
            have hdiff : ‖h (x - y) - h x‖ ≤ δ := by
              rw [norm_sub_rev]; exact (hW₀ (x - y) x hyW).le
            exact mul_le_mul (hx.trans (le_max_left C 0)) hdiff (norm_nonneg _) (by positivity)
          · rw [Set.indicator_of_notMem hxKy]
            have hx1 : x ∉ K := fun hxK ↦ hxKy (Set.mem_union_left _ hxK)
            have hx2 : x - y ∉ K := fun hxyK ↦
              hxKy (Set.mem_union_right _ ⟨x - y, hxyK, y, rfl, sub_add_cancel x y⟩)
            simp [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2]
        · rw [integral_indicator hKy_cpt.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
            mul_comm]
      exact hinner_diff.trans (mul_le_mul_of_nonneg_left hKy_meas_le (by positivity))
    · simp [hφ_supp y hy]
  have hre_int : Integrable (fun y ↦ (φ y).re) μ :=
    ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport).re
  have hre_one : (∫ y, (φ y).re ∂μ) = 1 := by
    simp only [← RCLike.re_to_complex,
      integral_re ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport),
      hφ_int_one, RCLike.one_re]
  calc ‖∫ y, φ y * (∫ x, f (-x) * h x ∂μ) - ∫ x, f (y - x) * h x * starRingEnd ℂ (φ y) ∂μ ∂μ‖
      ≤ ∫ y, (φ y).re * (M₀ * δ * (2 * μ.real K + 1)) ∂μ :=
        norm_integral_le_of_norm_le (hre_int.mul_const _) (ae_of_all _ hpt)
    _ = δ * (M₀ * (2 * μ.real K + 1)) := by rw [integral_mul_const, hre_one, one_mul]; ring
    _ ≤ δ * A := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    _ = ε := by dsimp [δ]; field_simp [hA_pos.ne']

private lemma abs_integral_neg_mul_le
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (h : CompactlySupportedContinuousMap G ℂ) :
    ‖∫ x, f (-x) * h x ∂μ‖ ≤ Real.sqrt (max C 0) * ‖gnsFeature (hK := hK) h‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨φ, hφ_norm, hφ_close⟩ := exists_approx_identity_cc hf_meas hf_bdd h hε
  have hker_le : ‖ipdKernel μ f φ h‖ ≤ Real.sqrt (max C 0) * ‖gnsFeature (hK := hK) h‖ := by
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hK φ h]
    have hφ_le : ‖gnsFeature (hK := hK) φ‖ ≤ Real.sqrt (max C 0) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      calc ‖gnsFeature (hK := hK) φ‖ ^ 2
          ≤ max C 0 * (∫ y, ‖φ y‖ ∂μ) ^ 2 := norm_gnsFeature_sq_le hf_bdd hK φ
        _ = Real.sqrt (max C 0) ^ 2 := by
            rw [hφ_norm, one_pow, mul_one, Real.sq_sqrt (le_max_right C 0)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hφ_le (norm_nonneg _))
  have htri := dist_triangle (∫ x, f (-x) * h x ∂μ) (ipdKernel μ f φ h) 0
  simp only [sub_zero, dist_eq_norm] at htri; linarith

private lemma exists_gnsCyclicVector
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) :
    ∃ v₀ : hK.KolmogorovSpace, ∀ h : CompactlySupportedContinuousMap G ℂ,
      ⟪v₀, gnsFeature (hK := hK) h⟫_ℂ = ∫ x, f (-x) * h x ∂μ := by
  classical
  let canonical := Finsupp.linearCombination ℂ (gnsFeature (hK := hK))
  let target : (CompactlySupportedContinuousMap G ℂ →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ (fun h ↦ ∫ x, f (-x) * h x ∂μ)
  have hdense : DenseRange canonical := by
    change Dense (Set.range canonical)
    have hr : Set.range canonical =
        (Submodule.span ℂ (Set.range (gnsFeature (hK := hK))) : Set hK.KolmogorovSpace) :=
      congrArg SetLike.coe (Finsupp.range_linearCombination ℂ (v := gnsFeature (hK := hK)))
    rw [hr]; exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hK.kolmogorovFeature_dense
  have hbound : ∃ M : ℝ, ∀ ξ : CompactlySupportedContinuousMap G ℂ →₀ ℂ,
      ‖target ξ‖ ≤ M * ‖canonical ξ‖ := by
    refine ⟨Real.sqrt (max C 0), fun ξ ↦ ?_⟩
    let hξ : CompactlySupportedContinuousMap G ℂ := ξ.sum fun h c ↦ c • h
    have hcan_eq : canonical ξ = gnsFeature (hK := hK) hξ := by
      dsimp [canonical, hξ, Finsupp.linearCombination, Finsupp.sum]
      induction ξ.support using Finset.induction_on with
      | empty => simpa using (gnsFeature_smul hK 0 0).symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, gnsFeature_add hf_meas hf_bdd,
          gnsFeature_smul, ih]
    have htar_eq : target ξ = ∫ x, f (-x) * hξ x ∂μ := by
      dsimp [target, hξ, Finsupp.linearCombination, Finsupp.sum]
      induction ξ.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : Integrable (fun x ↦ f (-x) * (ξ a • a) x) μ := by
          rw [show (fun x ↦ f (-x) * (ξ a • a) x) = fun x ↦ ξ a * (f (-x) * a x) by
            ext x; simp [smul_eq_mul]; ring]
          exact (integrable_neg_mul_cc_of_bdd hf_meas hf_bdd a).const_mul _
        have hsplit : (∫ x, f (-x) * (ξ a • a + ∑ y ∈ s, ξ y • y) x ∂μ) =
            (∫ x, f (-x) * (ξ a • a) x ∂μ) + ∫ x, f (-x) * (∑ y ∈ s, ξ y • y) x ∂μ := by
          simp only [CompactlySupportedContinuousMap.add_apply, mul_add]
          exact integral_add h1 (integrable_neg_mul_cc_of_bdd hf_meas hf_bdd _)
        have hsmul : (∫ x, f (-x) * (ξ a • a) x ∂μ) = ξ a * ∫ x, f (-x) * a x ∂μ := by
          simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        rw [hsplit, hsmul, ih]
    rw [hcan_eq, htar_eq]; exact abs_integral_neg_mul_le hf_meas hf_bdd hK hξ
  let Λ : hK.KolmogorovSpace →L[ℂ] ℂ := target.extendOfNorm canonical
  refine ⟨(InnerProductSpace.toDual ℂ hK.KolmogorovSpace).symm Λ, fun h ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have heq : Λ (gnsFeature (hK := hK) h) = Λ (canonical (Finsupp.single h 1)) := by simp [canonical]
  rw [heq, LinearMap.extendOfNorm_eq hdense hbound]; simp [target]

private lemma gnsFeature_eq_integral_smul_gnsUnitary
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (v₀ : hK.KolmogorovSpace)
    (hv₀ : ∀ ψ : CompactlySupportedContinuousMap G ℂ,
      ⟪v₀, gnsFeature (hK := hK) ψ⟫_ℂ = ∫ x, f (-x) * ψ x ∂μ)
    (h : CompactlySupportedContinuousMap G ℂ) :
    gnsFeature (hK := hK) h = ∫ g, h g • gnsUnitary hK g v₀ ∂μ := by
  have hint : Integrable (fun g ↦ h g • gnsUnitary hK g v₀) μ :=
    ((map_continuous h).smul
      (continuous_gnsUnitary_apply hf_meas hf_bdd hK v₀)).integrable_of_hasCompactSupport
      h.hasCompactSupport.smul_right
  apply ext_inner_right ℂ; intro w
  refine congrFun (kolmogorovSpace_eq_on_span
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) fun z hz ↦ ?_) w
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨ψ, rfl⟩ := hx
    dsimp [gnsFeature]; rw [Matrix.PosSemidef.inner_kolmogorovFeature]
    have hdual : ∀ z : hK.KolmogorovSpace,
        InnerProductSpace.toDual ℂ hK.KolmogorovSpace (hK.kolmogorovFeature ψ) z =
          ⟪hK.kolmogorovFeature ψ, z⟫_ℂ := fun _ ↦ rfl
    have hcomm : ⟪∫ g, h g • gnsUnitary hK g v₀ ∂μ, hK.kolmogorovFeature ψ⟫_ℂ =
        starRingEnd ℂ (∫ g, ⟪hK.kolmogorovFeature ψ, h g • gnsUnitary hK g v₀⟫_ℂ ∂μ) := by
      simp_rw [← hdual,
        (InnerProductSpace.toDual ℂ hK.KolmogorovSpace (hK.kolmogorovFeature ψ)).integral_comp_comm
          hint, hdual]
      exact (inner_conj_symm (𝕜 := ℂ) (∫ g, h g • gnsUnitary hK g v₀ ∂μ)
        (hK.kolmogorovFeature ψ)).symm
    rw [hcomm, ← integral_conj]
    dsimp [ipdKernel]; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [inner_smul_right, map_mul,
      inner_conj_symm (𝕜 := ℂ) (gnsUnitary hK g v₀) (hK.kolmogorovFeature ψ)]
    have hunit_adj : ⟪gnsUnitary hK g v₀, hK.kolmogorovFeature ψ⟫_ℂ =
        ⟪v₀, gnsUnitary hK (-g) (gnsFeature (hK := hK) ψ)⟫_ℂ := by
      have hinv : gnsUnitary hK (-g) (gnsUnitary hK g v₀) = v₀ := by
        have hcomp := LinearIsometryEquiv.congr_fun (gnsUnitary_add hK (-g) g) v₀
        rw [neg_add_cancel, gnsUnitary_zero] at hcomp; exact hcomp.symm
      calc ⟪gnsUnitary hK g v₀, hK.kolmogorovFeature ψ⟫_ℂ
          = ⟪gnsUnitary hK (-g) (gnsUnitary hK g v₀),
              gnsUnitary hK (-g) (gnsFeature (hK := hK) ψ)⟫_ℂ :=
            ((gnsUnitary hK (-g)).inner_map_map _ _).symm
        _ = ⟪v₀, gnsUnitary hK (-g) (gnsFeature (hK := hK) ψ)⟫_ℂ := by rw [hinv]
    rw [hunit_adj, gnsUnitary_apply_feature, hv₀,
      ← integral_add_left_eq_self (μ := μ) (fun y ↦ f (-y) * ccLeftTranslate (-g) ψ y) (-g),
      mul_comm (starRingEnd ℂ (h g)), ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ccLeftTranslate_apply, sub_neg_eq_add]
    rw [show -(-g + y) = g - y by abel, show -g + y + g = y by abel]
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    dsimp only [id_eq] at ih1 ih2 ⊢; rw [inner_add_right, inner_add_right, ih1, ih2]
  | smul c _ _ ih =>
    dsimp only [id_eq] at ih ⊢; rw [inner_smul_right, inner_smul_right, ih]

private def ccConj (h : CompactlySupportedContinuousMap G ℂ) :
    CompactlySupportedContinuousMap G ℂ where
  toFun g := starRingEnd ℂ (h g)
  continuous_toFun := (map_continuous h).star
  hasCompactSupport' := h.hasCompactSupport.comp_left (star_zero (R := ℂ))

omit [AddCommGroup G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
@[simp]
private lemma ccConj_apply (h : CompactlySupportedContinuousMap G ℂ) (g : G) :
    ccConj h g = starRingEnd ℂ (h g) := rfl

private def ccConjNeg (h : CompactlySupportedContinuousMap G ℂ) :
    CompactlySupportedContinuousMap G ℂ where
  toFun g := starRingEnd ℂ (h (-g))
  continuous_toFun := ((map_continuous h).comp continuous_neg).star
  hasCompactSupport' :=
    (h.hasCompactSupport.comp_homeomorph (Homeomorph.neg G)).comp_left (star_zero (R := ℂ))

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp]
private lemma ccConjNeg_apply (h : CompactlySupportedContinuousMap G ℂ) (g : G) :
    ccConjNeg h g = starRingEnd ℂ (h (-g)) := rfl

private lemma integral_gnsMatrixCoeff_mul_eq
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hK : Matrix.PosSemidef (ipdKernel μ f)) (v₀ : hK.KolmogorovSpace)
    (hv₀ : ∀ ψ : CompactlySupportedContinuousMap G ℂ,
      ⟪v₀, gnsFeature (hK := hK) ψ⟫_ℂ = ∫ x, f (-x) * ψ x ∂μ)
    (hf_cont_pd : TauCeti.IsPositiveDefiniteSub (fun g ↦ ⟪gnsUnitary hK g v₀, v₀⟫_ℂ))
    (h : CompactlySupportedContinuousMap G ℂ) :
    (∫ g, ⟪gnsUnitary hK g v₀, v₀⟫_ℂ * h g ∂μ) = ∫ g, f g * h g ∂μ := by
  have hint1 : ∀ k : CompactlySupportedContinuousMap G ℂ,
      Integrable (fun g ↦ ccConj k g • gnsUnitary hK g v₀) μ := fun k ↦
    ((map_continuous (ccConj k)).smul
      (continuous_gnsUnitary_apply hf_meas hf_bdd hK v₀)).integrable_of_hasCompactSupport
      (ccConj k).hasCompactSupport.smul_right
  have hstep1 : ∀ k : CompactlySupportedContinuousMap G ℂ,
      (∫ g, ⟪gnsUnitary hK g v₀, v₀⟫_ℂ * k g ∂μ) = ∫ g, starRingEnd ℂ (f (-g)) * k g ∂μ := by
    intro k
    have hconj : (∫ g, ⟪gnsUnitary hK g v₀, v₀⟫_ℂ * k g ∂μ) =
        starRingEnd ℂ (∫ g, InnerProductSpace.toDual ℂ hK.KolmogorovSpace v₀
          (ccConj k g • gnsUnitary hK g v₀) ∂μ) := by
      rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, ccConj_apply, map_mul,
        starRingEnd_self_apply, inner_conj_symm, mul_comm]
    rw [hconj, (InnerProductSpace.toDual ℂ hK.KolmogorovSpace v₀).integral_comp_comm (hint1 k),
      InnerProductSpace.toDual_apply_apply,
      ← gnsFeature_eq_integral_smul_gnsUnitary hf_meas hf_bdd hK v₀ hv₀ (ccConj k), hv₀,
      ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [ccConj_apply, map_mul, starRingEnd_self_apply]
  have h1 : (∫ g, ⟪gnsUnitary hK g v₀, v₀⟫_ℂ * h g ∂μ) =
      starRingEnd ℂ (∫ g, ⟪gnsUnitary hK g v₀, v₀⟫_ℂ * ccConjNeg h g ∂μ) := by
    rw [← integral_conj, ← integral_neg_eq_self _ μ]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [ccConjNeg_apply, map_mul, starRingEnd_self_apply]
    have hsymm : starRingEnd ℂ (⟪gnsUnitary hK (-g) v₀, v₀⟫_ℂ) =
        ⟪gnsUnitary hK g v₀, v₀⟫_ℂ := by simpa using hf_cont_pd.conj_symm g 0
    rw [← hsymm, starRingEnd_self_apply]
  have h2 : (∫ g, f g * h g ∂μ) =
      starRingEnd ℂ (∫ g, starRingEnd ℂ (f (-g)) * ccConjNeg h g ∂μ) := by
    rw [← integral_conj, ← integral_neg_eq_self _ μ]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [ccConjNeg_apply, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
  rw [h1, hstep1 (ccConjNeg h), ← h2]

end GNSConstruction

section MainTheorems

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- **Sasvári's continuous modification theorem (weak form against $C_c(G)$).** Every essentially
bounded measurable integrally positive-definite function `f : G → ℂ` on a locally compact abelian
group agrees against all compactly supported continuous test functions with a unique continuous
positive-definite function `f_cont : G → ℂ`. -/
theorem existsUnique_continuous_isPositiveDefiniteSub_eq_integral_cc
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hf_ipd : IsIntegrallyPositiveDefinite μ f) :
    ∃! f_cont : G → ℂ, Continuous f_cont ∧ TauCeti.IsPositiveDefiniteSub f_cont ∧
      ∀ h : CompactlySupportedContinuousMap G ℂ, ∫ g, f_cont g * h g ∂μ = ∫ g, f g * h g ∂μ := by
  have hK := ipdKernel_posSemidef hf_meas hf_bdd hf_ipd
  obtain ⟨v₀, hv₀⟩ := exists_gnsCyclicVector hf_meas hf_bdd hK
  let f_cont : G → ℂ := fun g ↦ ⟪gnsUnitary hK g v₀, v₀⟫_ℂ
  have hf_cont : Continuous f_cont :=
    (continuous_gnsUnitary_apply hf_meas hf_bdd hK v₀).inner continuous_const
  have hf_cont_pd : TauCeti.IsPositiveDefiniteSub f_cont := by
    refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c a ↦ ?_
    have hinner_eq : (∑ i : Fin n, ∑ j : Fin n, c i * starRingEnd ℂ (c j) * f_cont (a i - a j)) =
        ⟪∑ j : Fin n, c j • gnsUnitary hK (-a j) v₀,
          ∑ i : Fin n, c i • gnsUnitary hK (-a i) v₀⟫_ℂ := by
      rw [Finset.sum_comm, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]; simp_rw [inner_smul_left]
      have hcomm : ∑ i : Fin n, c i * starRingEnd ℂ (c j) * f_cont (a i - a j) =
          starRingEnd ℂ (c j) * ∑ i : Fin n, c i * f_cont (a i - a j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcomm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
      have hterm_eq : f_cont (a i - a j) =
          ⟪gnsUnitary hK (-a j) v₀, gnsUnitary hK (-a i) v₀⟫_ℂ := by
        have h1 : gnsUnitary hK (a i - a j) v₀ =
            gnsUnitary hK (a i) (gnsUnitary hK (-a j) v₀) := by
          rw [sub_eq_add_neg]
          exact LinearIsometryEquiv.congr_fun (gnsUnitary_add hK (a i) (-a j)) v₀
        have h2 : gnsUnitary hK (a i) (gnsUnitary hK (-a i) v₀) = v₀ := by
          have hcomp := LinearIsometryEquiv.congr_fun (gnsUnitary_add hK (a i) (-a i)) v₀
          rw [add_neg_cancel, gnsUnitary_zero] at hcomp; exact hcomp.symm
        calc f_cont (a i - a j)
            = ⟪gnsUnitary hK (a i - a j) v₀, v₀⟫_ℂ := rfl
          _ = ⟪gnsUnitary hK (a i) (gnsUnitary hK (-a j) v₀),
                gnsUnitary hK (a i) (gnsUnitary hK (-a i) v₀)⟫_ℂ := by rw [h1, h2]
          _ = ⟪gnsUnitary hK (-a j) v₀, gnsUnitary hK (-a i) v₀⟫_ℂ :=
                (gnsUnitary hK (a i)).inner_map_map _ _
      rw [hterm_eq]
    rw [hinner_eq]
    have hre : 0 ≤ (⟪∑ j : Fin n, c j • gnsUnitary hK (-a j) v₀,
        ∑ i : Fin n, c i • gnsUnitary hK (-a i) v₀⟫_ℂ).re :=
      inner_self_nonneg (𝕜 := ℂ) (E := hK.KolmogorovSpace)
    have him : 0 = (⟪∑ j : Fin n, c j • gnsUnitary hK (-a j) v₀,
        ∑ i : Fin n, c i • gnsUnitary hK (-a i) v₀⟫_ℂ).im :=
      (inner_self_im (𝕜 := ℂ) (E := hK.KolmogorovSpace) _).symm
    exact Complex.nonneg_iff.mpr ⟨hre, him⟩
  refine ⟨f_cont, ⟨hf_cont, hf_cont_pd,
    integral_gnsMatrixCoeff_mul_eq hf_meas hf_bdd hK v₀ hv₀ hf_cont_pd⟩, ?_⟩
  rintro f' ⟨hf'_cont, _, hf'_eq⟩
  ext g₀; refine eq_of_forall_dist_le fun ε hε ↦ ?_; rw [dist_eq_norm]
  have hdiff_cont : Continuous (fun g ↦ f' g - f_cont g) := hf'_cont.sub hf_cont
  let U : Set G := {g : G | ‖(f' g - f_cont g) - (f' g₀ - f_cont g₀)‖ < ε}
  have hU_open : IsOpen U := isOpen_lt ((hdiff_cont.sub continuous_const).norm) continuous_const
  have hg₀U : g₀ ∈ U := show ‖(f' g₀ - f_cont g₀) - (f' g₀ - f_cont g₀)‖ < ε by simpa using hε
  obtain ⟨h, _, hh_supp, hh_int, hh_norm⟩ :=
    exists_unit_bump_of_mem_nhds (μ := μ) (hU_open.mem_nhds hg₀U)
  have hzero : (∫ g, (f' g - f_cont g) * h g ∂μ) = 0 := by
    have h1 : Integrable (fun g ↦ f' g * h g) μ :=
      (hf'_cont.mul (map_continuous h)).integrable_of_hasCompactSupport h.hasCompactSupport.mul_left
    have h2 : Integrable (fun g ↦ f_cont g * h g) μ :=
      (hf_cont.mul (map_continuous h)).integrable_of_hasCompactSupport h.hasCompactSupport.mul_left
    simp_rw [sub_mul]; rw [integral_sub h1 h2, hf'_eq h,
      integral_gnsMatrixCoeff_mul_eq hf_meas hf_bdd hK v₀ hv₀ hf_cont_pd h, sub_self]
  have hdiff_eq : f' g₀ - f_cont g₀ =
      ∫ g, ((f' g₀ - f_cont g₀) - (f' g - f_cont g)) * h g ∂μ := by
    have h1 : Integrable (fun g ↦ (f' g₀ - f_cont g₀) * h g) μ :=
      ((map_continuous h).integrable_of_hasCompactSupport h.hasCompactSupport).const_mul _
    have h2 : Integrable (fun g ↦ (f' g - f_cont g) * h g) μ :=
      (hdiff_cont.mul (map_continuous h)).integrable_of_hasCompactSupport
        h.hasCompactSupport.mul_left
    rw [show (fun g ↦ ((f' g₀ - f_cont g₀) - (f' g - f_cont g)) * h g) =
        fun g ↦ (f' g₀ - f_cont g₀) * h g - (f' g - f_cont g) * h g by ext g; ring,
      integral_sub h1 h2, integral_const_mul, hh_int, mul_one, hzero, sub_zero]
  rw [hdiff_eq]
  have hpt : ∀ g : G, ‖((f' g₀ - f_cont g₀) - (f' g - f_cont g)) * h g‖ ≤ ε * ‖h g‖ := fun g ↦ by
    by_cases hgU : g ∈ U
    · rw [norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (show g ∈ U from hgU).le (norm_nonneg _)
    · simp [hh_supp g hgU]
  calc ‖∫ g, ((f' g₀ - f_cont g₀) - (f' g - f_cont g)) * h g ∂μ‖
      ≤ ∫ g, ε * ‖h g‖ ∂μ := norm_integral_le_of_norm_le
        (((map_continuous h).integrable_of_hasCompactSupport h.hasCompactSupport).norm.const_mul ε)
        (ae_of_all _ hpt)
    _ = ε := by rw [integral_const_mul, hh_norm, mul_one]

/-- **Sasvári's continuous modification theorem (a.e. form on $\sigma$-compact LCA groups).**
Every essentially bounded measurable integrally positive-definite function `f : G → ℂ` on a
$\sigma$-compact locally compact abelian group is equal almost everywhere to a unique continuous
positive-definite function `f_cont : G → ℂ`. -/
theorem existsUnique_continuous_isPositiveDefiniteSub_ae_eq
    [SigmaCompactSpace G]
    {f : G → ℂ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hf_ipd : IsIntegrallyPositiveDefinite μ f) :
    ∃! f_cont : G → ℂ, Continuous f_cont ∧
      TauCeti.IsPositiveDefiniteSub f_cont ∧ f_cont =ᵐ[μ] f := by
  obtain ⟨f_cont, ⟨hf_cont, hf_cont_pd, hf_cc⟩, _⟩ :=
    existsUnique_continuous_isPositiveDefiniteSub_eq_integral_cc hf_meas hf_bdd hf_ipd
  have hae : f_cont =ᵐ[μ] f := by
    rw [Filter.EventuallyEq, ae_iff]
    have huniv : {g | ¬f_cont g = f g} = ⋃ n, ({g | ¬f_cont g = f g} ∩ compactCovering G n) := by
      rw [← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [huniv, measure_iUnion_null_iff]; intro n
    let K : Set G := compactCovering G n; have hK : IsCompact K := isCompact_compactCovering G n
    obtain ⟨K', hK'_cpt, hK_sub_int⟩ := exists_compact_superset hK
    let U : Set G := interior K'
    obtain ⟨χ, hχK, hχ_compl, _, hχ01⟩ := exists_continuous_one_zero_of_isCompact
      hK (isOpen_interior (s := K')).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hK_sub_int)
    let M₀ : ℝ := max C 0
    let u : G → ℂ := K.indicator (fun g ↦ starRingEnd ℂ (f_cont g - f g))
    have hu_mem : MemLp u 2 μ := by
      obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
      refine (memLp_indicator_const (2 : ℝ≥0∞) hK.isClosed.measurableSet.nullMeasurableSet
        (MK + M₀) (Or.inr hK.measure_lt_top.ne)).mono'
        ((hf_cont.aestronglyMeasurable.sub hf_meas).star.indicator hK.isClosed.measurableSet) ?_
      filter_upwards [hf_bdd] with g hg
      by_cases hgK : g ∈ K
      · simp only [u, Set.indicator_of_mem hgK, RCLike.norm_conj]
        exact (norm_sub_le _ _).trans (add_le_add (hMK g hgK) (hg.trans (le_max_left C 0)))
      · simp only [u, Set.indicator_of_notMem hgK, norm_zero]; positivity
    have hu_star : MemLp (star u) 2 μ := hu_mem.star
    have hint_u : Integrable (fun g ↦ (f_cont g - f g) * u g) μ := by
      have hae_u : star u =ᵐ[μ] K.indicator (fun x ↦ f_cont x - f x) :=
        ae_of_all _ fun g ↦ by by_cases hgK : g ∈ K <;> simp [u, hgK]
      rw [show (fun g ↦ (f_cont g - f g) * u g) =
          fun g ↦ (K.indicator (fun x ↦ f_cont x - f x)) g * u g
        by ext g; by_cases hgK : g ∈ K <;> simp [u, hgK]]
      have hmem_ind : MemLp (K.indicator fun x ↦ f_cont x - f x) 2 μ := hu_star.ae_eq hae_u
      exact hmem_ind.integrable_mul hu_mem
    have hzero_int : (∫ g, (f_cont g - f g) * u g ∂μ) = 0 := by
      refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_; rw [dist_eq_norm, sub_zero]
      obtain ⟨MK', hMK'⟩ := hK'_cpt.exists_bound_of_continuousOn hf_cont.continuousOn
      let B : ℝ := (|MK'| + M₀) * Real.sqrt (μ.real K') + 1
      have hB_pos : 0 < B := by positivity
      let δ : ℝ := ε / B; have hδ_pos : 0 < δ := by positivity
      obtain ⟨ψ, _, hψ_eLp, hψ_cont, _⟩ :=
        hu_mem.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofNat_ne_top
          (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      let φ : CompactlySupportedContinuousMap G ℂ :=
        ⟨⟨fun g ↦ ((χ g : ℝ) : ℂ) * ψ g,
          (Complex.continuous_ofReal.comp (map_continuous χ)).mul hψ_cont⟩,
          HasCompactSupport.of_support_subset_isCompact hK'_cpt fun g hg ↦ by
            by_contra hgK'; simp [hχ_compl (fun hgU ↦ hgK' (interior_subset hgU))] at hg⟩
      have h1_φ : Integrable (fun g ↦ f_cont g * φ g) μ :=
        (hf_cont.mul (map_continuous φ)).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left
      have h2_φ : Integrable (fun g ↦ f g * φ g) μ := integrable_mul_cc_of_bdd hf_meas hf_bdd φ
      have hint_φ : Integrable (fun g ↦ (f_cont g - f g) * φ g) μ :=
        (h1_φ.sub h2_φ).congr (ae_of_all _ fun g ↦ (sub_mul _ _ _).symm)
      have hφ_zero : (∫ g, (f_cont g - f g) * φ g ∂μ) = 0 := by
        simp_rw [sub_mul]; rw [integral_sub h1_φ h2_φ, hf_cc φ, sub_self]
      rw [← sub_zero (∫ g, (f_cont g - f g) * u g ∂μ), ← hφ_zero, ← integral_sub hint_u hint_φ]
      let a : G → ℂ := K'.indicator (fun x ↦ f_cont x - f x)
      have hdiff_eq : (∫ g, (f_cont g - f g) * u g - (f_cont g - f g) * φ g ∂μ) =
          ∫ g, a g * (u g - φ g) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        by_cases hgK' : g ∈ K'
        · simp only [a, Set.indicator_of_mem hgK']; ring
        · have hgK : g ∉ K := fun hgK ↦ hgK' (interior_subset (hK_sub_int hgK))
          have hgU' : g ∉ U := fun hgU ↦ hgK' (interior_subset hgU)
          simp [a, u, φ, Set.indicator_of_notMem hgK, Set.indicator_of_notMem hgK', hχ_compl hgU']
      rw [hdiff_eq]
      have hb_mem : MemLp (fun g ↦ u g - φ g) 2 μ := hu_mem.sub (memLp_cc φ)
      have hb_norm : (eLpNorm (fun g ↦ u g - φ g) 2 μ).toReal ≤ δ := by
        have hmono : eLpNorm (fun g ↦ u g - φ g) 2 μ ≤ eLpNorm (u - ψ) 2 μ := by
          refine eLpNorm_mono_ae hb_mem.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
          simp only [Pi.sub_apply]
          by_cases hgK : g ∈ K
          · simp [u, φ, Set.indicator_of_mem hgK, hχK hgK]
          · simp only [u, φ, Set.indicator_of_notMem hgK, zero_sub, norm_neg,
              CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (hχ01 g).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 g).2
        exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le (hmono.trans hψ_eLp)
      let ind1 : G → ℝ := K'.indicator fun _ ↦ 1
      have hind1_mem : MemLp ind1 2 μ :=
        memLp_indicator_const 2 hK'_cpt.isClosed.measurableSet.nullMeasurableSet (1 : ℝ)
          (Or.inr hK'_cpt.measure_lt_top.ne)
      have hind1_norm : ‖hind1_mem.toLp ind1‖ = Real.sqrt (μ.real K') := by
        rw [Lp.norm_toLp, eLpNorm_indicator_const hK'_cpt.isClosed.measurableSet.nullMeasurableSet
          (by norm_num) ENNReal.ofNat_ne_top]
        simp [Measure.real, ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
      have hbn : MemLp (fun g ↦ ‖u g - φ g‖) 2 μ := hb_mem.norm
      have hcs : ∫ g, ind1 g * ‖u g - φ g‖ ∂μ ≤ Real.sqrt (μ.real K') * δ := by
        have hinner : (∫ g, ind1 g * ‖u g - φ g‖ ∂μ) =
            ⟪hind1_mem.toLp ind1, hbn.toLp (fun g ↦ ‖u g - φ g‖)⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hind1_mem.coeFn_toLp, hbn.coeFn_toLp] with g hg1 hg2
          rw [hg1, hg2, RCLike.inner_apply, mul_comm]; simp
        rw [hinner, ← hind1_norm]
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [Lp.norm_toLp (f := fun g ↦ ‖u g - φ g‖),
          eLpNorm_norm (fun g ↦ u g - φ g) hb_mem.aestronglyMeasurable]
        exact hb_norm
      have hint_dom : Integrable (fun g ↦ (|MK'| + M₀) * (ind1 g * ‖u g - φ g‖)) μ :=
        (hind1_mem.integrable_mul hbn).const_mul _
      calc ‖∫ g, a g * (u g - φ g) ∂μ‖
          ≤ ∫ g, (|MK'| + M₀) * (ind1 g * ‖u g - φ g‖) ∂μ := by
            refine norm_integral_le_of_norm_le hint_dom ?_
            filter_upwards [hf_bdd] with g hg
            by_cases hgK' : g ∈ K'
            · simp only [a, ind1, Set.indicator_of_mem hgK', norm_mul, one_mul]
              exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
                ((hMK' g hgK').trans (le_abs_self _)) (hg.trans (le_max_left C 0)))) (norm_nonneg _)
            · simp [a, ind1, Set.indicator_of_notMem hgK']
        _ = (|MK'| + M₀) * ∫ g, ind1 g * ‖u g - φ g‖ ∂μ := integral_const_mul _ _
        _ ≤ ((|MK'| + M₀) * Real.sqrt (μ.real K')) * δ := by
            calc (|MK'| + M₀) * ∫ g, ind1 g * ‖u g - φ g‖ ∂μ
                ≤ (|MK'| + M₀) * (Real.sqrt (μ.real K') * δ) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = ((|MK'| + M₀) * Real.sqrt (μ.real K')) * δ := by ring
        _ < B * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
        _ = ε := by dsimp [δ]; field_simp [hB_pos.ne']
    have hre_zero : (∫ g in K, ‖f_cont g - f g‖ ^ 2 ∂μ) = 0 := by
      have heq_int : (∫ g, ((f_cont g - f g) * u g).re ∂μ) = ∫ g in K, ‖f_cont g - f g‖ ^ 2 ∂μ := by
        rw [← integral_indicator hK.isClosed.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        by_cases hgK : g ∈ K
        · dsimp only [u]
          rw [Set.indicator_of_mem hgK, Set.indicator_of_mem hgK, Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · simp [u, Set.indicator_of_notMem hgK]
      have hre0 : (∫ g, (f_cont g - f g) * u g ∂μ).re = 0 := congrArg Complex.re hzero_int
      have hre_int := integral_re hint_u
      simp only [RCLike.re_to_complex] at hre_int
      linarith
    have hae_sq : (fun g ↦ ‖f_cont g - f g‖ ^ 2) =ᵐ[μ.restrict K] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) ?_).mp hre_zero
      refine hint_u.re.integrableOn.congr_fun (fun g hgK ↦ ?_) hK.isClosed.measurableSet
      dsimp only [u]
      rw [Set.indicator_of_mem hgK, RCLike.re_to_complex, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hnull : ∀ᵐ g ∂(μ.restrict K), f_cont g = f g := by
      filter_upwards [hae_sq] with g hg; by_contra hne
      have hpos : 0 < ‖f_cont g - f g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have h0 : ‖f_cont g - f g‖ ^ 2 = 0 := hg; linarith
    have hrestrict : μ.restrict K {g | ¬f_cont g = f g} = 0 := ae_iff.mp hnull
    rwa [Measure.restrict_apply' hK.isClosed.measurableSet] at hrestrict
  refine ⟨f_cont, ⟨hf_cont, hf_cont_pd, hae⟩, ?_⟩
  rintro f' ⟨hf'_cont, _, hf'_ae⟩
  exact (hf'_cont.ae_eq_iff_eq (μ := μ) hf_cont).mp (hf'_ae.trans hae.symm)

/-- **Sasvári's continuous modification theorem (real-valued form).** Every essentially bounded
measurable real-valued function `f : G → ℝ` on a $\sigma$-compact locally compact abelian group
whose complexification is integrally positive definite agrees almost everywhere with a unique
continuous real-valued positive-definite function `f_cont : G → ℝ`. -/
theorem existsUnique_continuous_isPositiveDefiniteSub_real_ae_eq
    [SigmaCompactSpace G]
    {f : G → ℝ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bdd : ∀ᵐ g ∂μ, ‖f g‖ ≤ C)
    (hf_ipd : IsIntegrallyPositiveDefinite μ (fun g ↦ (f g : ℂ))) :
    ∃! f_cont : G → ℝ, Continuous f_cont ∧
      TauCeti.IsPositiveDefiniteSub (fun g ↦ (f_cont g : ℂ)) ∧ f_cont =ᵐ[μ] f := by
  have hf_meas_c : AEStronglyMeasurable (fun g ↦ (f g : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas
  have hf_bdd_c : ∀ᵐ g ∂μ, ‖(f g : ℂ)‖ ≤ C := by
    filter_upwards [hf_bdd] with g hg; simpa using hg
  obtain ⟨f_c, ⟨hf_c_cont, hf_c_pd, hf_c_ae⟩, hf_c_uniq⟩ :=
    existsUnique_continuous_isPositiveDefiniteSub_ae_eq hf_meas_c hf_bdd_c hf_ipd
  have him_zero : ∀ g : G, (f_c g).im = 0 := by
    have hae_im : (fun g ↦ (f_c g).im) =ᵐ[μ] 0 := by
      filter_upwards [hf_c_ae] with g hg; simp [hg]
    exact fun g ↦
      congrFun (((Complex.continuous_im.comp hf_c_cont).ae_eq_iff_eq (μ := μ) continuous_zero).mp
        hae_im) g
  let f_cont : G → ℝ := fun g ↦ (f_c g).re
  have hf_coe : (fun g ↦ (f_cont g : ℂ)) = f_c := by
    ext g; apply Complex.ext <;> simp [f_cont, him_zero g]
  refine ⟨f_cont, ⟨Complex.continuous_re.comp hf_c_cont, hf_coe ▸ hf_c_pd, ?_⟩, ?_⟩
  · filter_upwards [hf_c_ae] with g hg; simpa [f_cont] using congrArg Complex.re hg
  · rintro f' ⟨hf'_cont, hf'_pd, hf'_ae⟩
    have h_eq := hf_c_uniq (fun g ↦ (f' g : ℂ))
      ⟨Complex.continuous_ofReal.comp hf'_cont, hf'_pd, hf'_ae.mono fun g hg ↦ by simp [hg]⟩
    ext g; exact congrArg Complex.re (congrFun h_eq g)

end MainTheorems

end PaperLib.MeasureTheory.IsIntegrallyPositiveDefinite
