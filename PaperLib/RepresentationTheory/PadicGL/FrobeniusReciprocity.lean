/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.CompactIndMeasure

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Connected.Clopen

/-!
# Twisted Frobenius Reciprocity on Unimodular Locally Profinite Groups

This module proves (under standard Lean axioms) modular Bruhat cutoffs and general twisted Frobenius
reciprocity for
compact smooth induction $\mathrm{c\text{-}Ind}_K^S(\tau)$ on any closed subgroup $K$ of a
second-countable locally profinite unimodular group $S$:

1. **Modular Bruhat cutoffs and Fubini vanishing** (`PadicGL.exists_modular_bruhat_cutoff`,
   `PadicGL.modular_bruhat_integral_eq_zero`): for any compact subset $C \subseteq S$, there exists
   a continuous compactly supported nonnegative function $\beta : S \to \mathbb{R}$ satisfying
   $\int_K \delta_K(k) \beta(k s)\,d\mu_K(k) = 1$ for all $s \in K \cdot C$, and Fubini's theorem
   implies that $\int_S h(s)\,\lambda(f(s))\,d\mu_S(s)$ depends only on the $\delta_K$-twisted
   fiber integral of $h$ along $\mathrm{supp}\,f$.
2. **General twisted Frobenius reciprocity** (`PadicGL.frobeniusReciprocityCompactSmoothInd`):
   for unimodular $S$ and any closed subgroup $K \le S$ (not necessarily unimodular),
   $\mathrm{Hom}_S(\mathrm{c\text{-}Ind}_K^S(\tau), \mathbf{1}) \simeq_{\mathbb{C}}
   \mathrm{Hom}_K(\tau, \delta_K)$.

## Main declarations

* `PadicGL.exists_modular_bruhat_cutoff`
* `PadicGL.modular_bruhat_integral_eq_zero`
* `PadicGL.continuous_comp_compactSmoothIndSubmodule`
* `PadicGL.frobeniusReciprocityCompactSmoothInd`
-/

@[expose] public section

open MeasureTheory Filter Topology ValuativeRel
open scoped NNReal ENNReal Pointwise CompactlySupported

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 2: Modular Bruhat cutoffs and Fubini vanishing -/

section ModularBruhatCutoff

/-- **Modular Bruhat cutoff existence**: for a locally profinite group $S$, a closed subgroup
$K \le S$, and any compact subset $C \subseteq S$, there exists a continuous compactly supported
nonnegative function $\beta : S \to \mathbb{R}$ such that
$\int_K \delta_K(k) \beta(k s)\,d\mu_K(k) = 1$ for all $s \in K \cdot C$. -/
lemma exists_modular_bruhat_cutoff {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    {K : Subgroup S} (hK : IsClosed (K : Set S)) [MeasurableSpace K] [BorelSpace K]
    {C : Set S} (hC : IsCompact C) :
    let _ : LocallyCompactSpace K := hK.locallyCompactSpace
    ∃ β : S → ℝ, Continuous β ∧ HasCompactSupport β ∧ (∀ s, 0 ≤ β s) ∧
      ∀ s ∈ (K : Set S) * C,
        ∫ k : K, (Measure.modularCharacter k : ℝ) * β ((k : S) * s) ∂(Measure.haar : Measure K) =
          1 := by
  classical
  have _ : LocallyCompactSpace K := hK.locallyCompactSpace
  let μK : Measure K := Measure.haar
  have _ : μK.IsHaarMeasure := inferInstance
  have _ : μK.Regular := inferInstance
  obtain ⟨U₀, hU₀_cs, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := S) Filter.univ_mem
  have hU₀_comp : IsCompact (U₀ : Set S) := isCompact_iff_compactSpace.mpr hU₀_cs
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun x : S ↦ (fun u : S ↦ x * u) '' (U₀ : Set S))
    (fun x ↦ (Homeomorph.mulLeft x).isOpenMap _ U₀.isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, U₀.one_mem, mul_one x⟩
  let E : Set S := ⋃ x ∈ t, (fun u : S ↦ x * u) '' (U₀ : Set S)
  have hE_open : IsOpen E := isOpen_biUnion fun x _ ↦ (Homeomorph.mulLeft x).isOpenMap _ U₀.isOpen
  have hE_comp : IsCompact E :=
    t.isCompact_biUnion fun x _ ↦ hU₀_comp.image (continuous_const_mul x)
  let χE : S → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hχE_cont : Continuous χE :=
    continuous_indicator_const_of_isClopen ⟨hE_comp.isClosed, hE_open⟩ (1 : ℝ)
  let PχE : S → ℝ := fun s ↦ ∫ k : K, (Measure.modularCharacter k : ℝ) * χE ((k : S) * s) ∂μK
  have hPχE_pos : ∀ s ∈ E, 0 < PχE s := fun s hsE ↦ by
    have hopen_s : IsOpen ((fun k : K ↦ (k : S) * s) ⁻¹' E) :=
      hE_open.preimage (continuous_subtype_val.mul continuous_const)
    have hcont_int : Continuous (fun k : K ↦ (Measure.modularCharacter k : ℝ) * χE ((k : S) * s)) :=
      (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).mul
        (hχE_cont.comp (continuous_subtype_val.mul continuous_const))
    have hsupp_int : HasCompactSupport
        (fun k : K ↦ (Measure.modularCharacter k : ℝ) * χE ((k : S) * s)) := by
      have hpre : IsCompact ((Subtype.val : K → S) ⁻¹' ((Homeomorph.mulRight s) ⁻¹' E)) :=
        hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
          ((Homeomorph.mulRight s).isCompact_preimage.mpr hE_comp)
      refine HasCompactSupport.of_support_subset_isCompact hpre fun k hk ↦ ?_
      by_contra hnot
      have hnot' : (k : S) * s ∉ E := hnot
      have h0 : χE ((k : S) * s) = 0 := Set.indicator_of_notMem hnot' _
      exact hk (by simp [h0])
    have hnn : ∀ k : K, 0 ≤ (Measure.modularCharacter k : ℝ) * χE ((k : S) * s) := fun k ↦
      mul_nonneg (NNReal.coe_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    exact (integral_pos_iff_support_of_nonneg hnn
      (hcont_int.integrable_of_hasCompactSupport hsupp_int)).mpr <| by
      have hsub : (fun k : K ↦ (k : S) * s) ⁻¹' E ⊆
          Function.support (fun k : K ↦ (Measure.modularCharacter k : ℝ) * χE ((k : S) * s)) := by
        intro k hk
        rw [Function.mem_support]
        have hk' : (k : S) * s ∈ E := hk
        have h1 : χE ((k : S) * s) = 1 := Set.indicator_of_mem hk' _
        rw [h1, mul_one]
        exact (modularCharacter_pos_real k).ne'
      exact (hopen_s.measure_pos μK ⟨1, by simpa using hsE⟩).trans_le (measure_mono hsub)
  have hPχE_cont : Continuous PχE := by
    rw [continuous_iff_continuousAt]; intro s₀
    have hnhds : (fun u : S ↦ s₀ * u) '' (U₀ : Set S) ∈ 𝓝 s₀ :=
      ((Homeomorph.mulLeft s₀).isOpenMap _ U₀.isOpen).mem_nhds ⟨1, U₀.one_mem, mul_one s₀⟩
    have hE_right : ∀ u ∈ U₀, ∀ g ∈ E, g * u ∈ E := fun u hu g hg ↦ by
      rcases Set.mem_iUnion₂.mp hg with ⟨x, hxt, v, hv, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxt, v * u, U₀.mul_mem hv hu, (mul_assoc _ _ _).symm⟩
    refine (continuousAt_const (y := PχE s₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs ↦ ?_)
    rcases hs with ⟨u, hu, rfl⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only; congr 1
    have hiff : (k : S) * (s₀ * u) ∈ E ↔ (k : S) * s₀ ∈ E := by
      rw [← mul_assoc]
      exact ⟨fun h ↦ by simpa using hE_right u⁻¹ (U₀.inv_mem hu) _ h, hE_right u hu _⟩
    by_cases hm : (k : S) * s₀ ∈ E
    · rw [show χE ((k : S) * (s₀ * u)) = 1 from Set.indicator_of_mem (hiff.mpr hm) _,
        show χE ((k : S) * s₀) = 1 from Set.indicator_of_mem hm _]
    · rw [show χE ((k : S) * (s₀ * u)) = 0 from Set.indicator_of_notMem (mt hiff.mp hm) _,
        show χE ((k : S) * s₀) = 0 from Set.indicator_of_notMem hm _]
  have hPχE_leftK : ∀ (k : K) (s : S), PχE ((k : S) * s) = PχE s := fun k s ↦ by
    change ∫ x : K, (Measure.modularCharacter x : ℝ) * χE ((x : S) * ((k : S) * s)) ∂μK =
      ∫ x : K, (Measure.modularCharacter x : ℝ) * χE ((x : S) * s) ∂μK
    have h1 := TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μK)
      (fun x : K ↦ (Measure.modularCharacter x : ℝ) * χE ((x : S) * s)) k
    have hrew : ∫ x : K, (Measure.modularCharacter (x * k) : ℝ) * χE (((x * k : K) : S) * s) ∂μK =
        (Measure.modularCharacter k : ℝ) *
          ∫ x : K, (Measure.modularCharacter x : ℝ) * χE ((x : S) * ((k : S) * s)) ∂μK := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [map_mul, NNReal.coe_mul, Subgroup.coe_mul, mul_assoc]; ring
    rw [hrew] at h1
    have h1' : (Measure.modularCharacter k : ℝ) *
        ∫ x : K, (Measure.modularCharacter x : ℝ) * χE ((x : S) * ((k : S) * s)) ∂μK =
        (Measure.modularCharacter k : ℝ) *
        ∫ x : K, (Measure.modularCharacter x : ℝ) * χE ((x : S) * s) ∂μK := by
      simpa [NNReal.smul_def, smul_eq_mul] using h1
    exact mul_left_cancel₀ (modularCharacter_pos_real k).ne' h1'
  let β : S → ℝ := fun s ↦ if s ∈ E then (PχE s)⁻¹ else 0
  refine ⟨β, ?_, HasCompactSupport.of_support_subset_isCompact hE_comp fun s hs ↦ by
    by_contra hnot; exact hs (by simp [β, hnot]), fun s ↦ ?_, ?_⟩
  · rw [continuous_iff_continuousAt]; intro s
    by_cases hs : s ∈ E
    · exact (hPχE_cont.continuousAt.inv₀ (hPχE_pos s hs).ne').congr_of_eventuallyEq
        (Filter.eventually_of_mem (hE_open.mem_nhds hs) fun x hx ↦ by simp [β, hx])
    · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hE_comp.isClosed.isOpen_compl.mem_nhds hs) fun x hx ↦ by
          have hx' : x ∉ E := hx
          simp [β, hx'])
  · by_cases hs : s ∈ E
    · simp only [β, hs, ↓reduceIte]; exact inv_nonneg.mpr (hPχE_pos s hs).le
    · simp [β, hs]
  · intro s hs
    rcases Set.mem_mul.mp hs with ⟨k₀, hk₀, c, hcC, rfl⟩
    have hcE : c ∈ E := ht hcC
    have hpos_s : 0 < PχE (k₀ * c) := by
      rw [show PχE (k₀ * c) = PχE c from hPχE_leftK ⟨k₀, hk₀⟩ c]; exact hPχE_pos c hcE
    have hrew : ∀ k : K, (Measure.modularCharacter k : ℝ) * β ((k : S) * (k₀ * c)) =
        (PχE (k₀ * c))⁻¹ *
          ((Measure.modularCharacter k : ℝ) * χE ((k : S) * (k₀ * c))) := fun k ↦ by
      by_cases hk : (k : S) * (k₀ * c) ∈ E
      · have h1 : χE ((k : S) * (k₀ * c)) = 1 := Set.indicator_of_mem hk _
        simp only [β, hk, ↓reduceIte, h1, hPχE_leftK k (k₀ * c)]; ring
      · have h0 : χE ((k : S) * (k₀ * c)) = 0 := Set.indicator_of_notMem hk _
        simp only [β, hk, ↓reduceIte, h0, mul_zero]
    simp_rw [hrew, integral_const_mul]
    exact inv_mul_cancel₀ hpos_s.ne'

/-- **Modular Bruhat Fubini vanishing**: if $\psi : S \to \mathbb{C}$ is continuous and satisfies
$\psi(k s) = \delta_K(k) \psi(s)$ for all $k \in K$ and $s \in S$, and $h : S \to \mathbb{R}$ is
continuous with compact support such that $\int_K \delta_K(k) h(k s)\,d\mu_K(k) = 0$ on
$\mathrm{supp}\,\psi$, then $\int_S h(s)\,\psi(s)\,d\mu_S(s) = 0$. -/
lemma modular_bruhat_integral_eq_zero {S : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] [SecondCountableTopology S]
    [TotallyDisconnectedSpace S] {K : Subgroup S} (hK : IsClosed (K : Set S))
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace K] [BorelSpace K]
    {h : S → ℝ} (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
    {ψ : S → ℂ} (hψ_cont : Continuous ψ)
    (hψ_equiv : let _ : LocallyCompactSpace K := hK.locallyCompactSpace
      ∀ (k : K) (s : S), ψ ((k : S) * s) = ((Measure.modularCharacter k : ℝ) : ℂ) * ψ s)
    (hzero : let _ : LocallyCompactSpace K := hK.locallyCompactSpace
      ∀ s ∈ Function.support ψ,
        ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s)
          ∂(Measure.haar : Measure K) = 0) :
    ∫ s : S, (h s : ℂ) * ψ s ∂(Measure.haar : Measure S) = 0 := by
  have _ : LocallyCompactSpace K := hK.locallyCompactSpace
  have _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μS : Measure S := Measure.haar; let μK : Measure K := Measure.haar
  have _ : μS.IsHaarMeasure := inferInstance; have _ : μS.Regular := inferInstance
  have _ : μK.IsHaarMeasure := inferInstance; have _ : μK.Regular := inferInstance
  have _ : SFinite μS := inferInstance; have _ : SFinite μK := inferInstance
  obtain ⟨β, hβ_cont, hβ_supp, _, hβ_one⟩ := exists_modular_bruhat_cutoff hK hh_supp
  let F : K × S → ℂ := fun p ↦
    (((Measure.modularCharacter p.1 : ℝ) * β ((p.1 : S) * p.2) * h p.2 : ℝ) : ℂ) * ψ p.2
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp
      ((((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).comp continuous_fst).mul
        (hβ_cont.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))).mul
        (hh_cont.comp continuous_snd))).mul (hψ_cont.comp continuous_snd)
  have hF_supp : HasCompactSupport F := by
    let Ck : Set K := (Subtype.val : K → S) ⁻¹' (tsupport β * (tsupport h)⁻¹)
    have hCk_comp : IsCompact Ck :=
      hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (hβ_supp.mul hh_supp.inv)
    refine HasCompactSupport.of_support_subset_isCompact (hCk_comp.prod hh_supp) fun ⟨k, s⟩ hks ↦ ?_
    have hs : s ∈ tsupport h := subset_tsupport h fun h0 ↦ hks (by simp [F, h0])
    have hksβ : (k : S) * s ∈ tsupport β := subset_tsupport β fun h0 ↦ hks (by simp [F, h0])
    exact ⟨Set.mem_mul.mpr ⟨(k : S) * s, hksβ, s⁻¹, Set.inv_mem_inv.mpr hs, by group⟩, hs⟩
  have hF_int : Integrable F (μK.prod μS) := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hLHS : ∫ s : S, (h s : ℂ) * ψ s ∂μS = ∫ s : S, ∫ k : K, F (k, s) ∂μK ∂μS := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    by_cases hs : s ∈ tsupport h
    · have hsKC : s ∈ (K : Set S) * tsupport h :=
        Set.mem_mul.mpr ⟨1, K.one_mem, s, hs, one_mul s⟩
      have hpull : ∫ k : K, F (k, s) ∂μK =
          ((∫ k : K, (Measure.modularCharacter k : ℝ) * β ((k : S) * s) ∂μK : ℝ) : ℂ) *
            ((h s : ℂ) * ψ s) := by
        have hrw : (fun k : K ↦ F (k, s)) = (fun k : K ↦
            (((Measure.modularCharacter k : ℝ) * β ((k : S) * s) : ℝ) : ℂ) * ((h s : ℂ) * ψ s)) :=
          funext fun k ↦ by simp only [F, Complex.ofReal_mul]; ring
        rw [hrw, integral_mul_const, integral_complex_ofReal]
      rw [hpull, hβ_one s hsKC, Complex.ofReal_one, one_mul]
    · simp [F, Function.notMem_support.mp fun hm ↦ hs (subset_tsupport h hm)]
  rw [hLHS, ← integral_prod_symm _ hF_int, integral_prod _ hF_int]
  let G : K × S → ℂ := fun p ↦ ((β p.2 * h ((p.1⁻¹ : K).1 * p.2) : ℝ) : ℂ) * ψ p.2
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp
      ((hβ_cont.comp continuous_snd).mul
        (hh_cont.comp ((continuous_subtype_val.comp continuous_fst.inv).mul continuous_snd)))).mul
      (hψ_cont.comp continuous_snd)
  have hG_supp : HasCompactSupport G := by
    let Ck : Set K := (Subtype.val : K → S) ⁻¹' (tsupport β * (tsupport h)⁻¹)
    have hCk_comp : IsCompact Ck :=
      hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (hβ_supp.mul hh_supp.inv)
    refine HasCompactSupport.of_support_subset_isCompact (hCk_comp.prod hβ_supp) fun ⟨k, s⟩ hks ↦ ?_
    have hsβ : s ∈ tsupport β := subset_tsupport β fun h0 ↦ hks (by simp [G, h0])
    have hksh : (k⁻¹ : K).1 * s ∈ tsupport h := subset_tsupport h fun h0 ↦ hks (by
      change ((β s * h ((k⁻¹ : K).1 * s) : ℝ) : ℂ) * ψ s = 0; rw [h0]; simp)
    exact ⟨Set.mem_mul.mpr ⟨s, hsβ, ((k⁻¹ : K).1 * s)⁻¹, Set.inv_mem_inv.mpr hksh, by
      change s * ((k : S)⁻¹ * s)⁻¹ = (k : S); group⟩, hsβ⟩
  have hG_int : Integrable G (μK.prod μS) := hG_cont.integrable_of_hasCompactSupport hG_supp
  have hstep1 : ∫ k : K, ∫ s : S, F (k, s) ∂μS ∂μK = ∫ k : K, ∫ s : S, G (k, s) ∂μS ∂μK := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_); dsimp only
    rw [← integral_mul_left_eq_self (μ := μS) (fun s : S ↦ F (k, s)) (k⁻¹ : K).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only [F, G]
    have hmul1 : (k : S) * ((k⁻¹ : K).1 * s) = s := by change (k : S) * ((k : S)⁻¹ * s) = s; group
    rw [hmul1, hψ_equiv k⁻¹ s]
    have hcancel : ((Measure.modularCharacter k : ℝ) : ℂ) *
        ((Measure.modularCharacter k⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast TauCeti.modularCharacter_mul_inv k
    simp only [Complex.ofReal_mul]
    calc ((Measure.modularCharacter k : ℝ) : ℂ) * (β s : ℂ) * (h ((k⁻¹ : K).1 * s) : ℂ) *
          (((Measure.modularCharacter k⁻¹ : ℝ) : ℂ) * ψ s)
        = (((Measure.modularCharacter k : ℝ) : ℂ) * ((Measure.modularCharacter k⁻¹ : ℝ) : ℂ)) *
          ((β s : ℂ) * (h ((k⁻¹ : K).1 * s) : ℂ) * ψ s) := by ring
      _ = (β s : ℂ) * (h ((k⁻¹ : K).1 * s) : ℂ) * ψ s := by rw [hcancel, one_mul]
  rw [hstep1, ← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  change ∫ k : K, G (k, s) ∂μK = 0
  by_cases hsf : s ∈ Function.support ψ
  · have hpull : ∫ k : K, G (k, s) ∂μK =
        ((∫ k : K, h ((k⁻¹ : K).1 * s) ∂μK : ℝ) : ℂ) * ((β s : ℂ) * ψ s) := by
      have hrw : (fun k : K ↦ G (k, s)) =
          (fun k : K ↦ ((h ((k⁻¹ : K).1 * s) : ℝ) : ℂ) * ((β s : ℂ) * ψ s)) := funext fun k ↦ by
        simp only [G, Complex.ofReal_mul]; ring
      rw [hrw, integral_mul_const, integral_complex_ofReal]
    have hinv : ∫ k : K, h ((k⁻¹ : K).1 * s) ∂μK =
        ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK :=
      TauCeti.integral_inv_eq_integral_modularCharacter_smul_of_regular (μ := μK)
        (fun k : K ↦ h ((k : S) * s))
    rw [hpull, hinv, hzero s hsf, Complex.ofReal_zero, zero_mul]
  · simp [G, Function.notMem_support.mp hsf]

/-- Continuity of $s \mapsto \ell(f(s))$ for any right-smooth function
$f \in \mathrm{c\text{-}Ind}_K^S(\tau)$
and linear form $\ell : W \to \mathbb{C}$. -/
lemma continuous_comp_compactSmoothIndSubmodule {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [AddCommGroup W] [Module ℂ W] {K : Subgroup S}
    {τ : Representation ℂ K W} (ℓ : W →ₗ[ℂ] ℂ)
    (f : Representation.compactSmoothIndSubmodule K τ) :
    Continuous (fun s : S ↦ ℓ ((f : S → W) s)) := by
  obtain ⟨⟨_, Uf, hRf⟩, _, _, _⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
  rw [continuous_iff_continuousAt]; intro s
  have hnhds : (fun u : S ↦ s * u) '' (Uf : Set S) ∈ 𝓝 s :=
    ((Homeomorph.mulLeft s).isOpenMap _ Uf.isOpen).mem_nhds ⟨1, Uf.one_mem, mul_one s⟩
  refine (continuousAt_const (y := ℓ ((f : S → W) s))).congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun x hx ↦ ?_)
  rcases hx with ⟨u, hu, rfl⟩
  dsimp only
  rw [hRf u hu s]

end ModularBruhatCutoff

/-! ### Section 3: General Frobenius reciprocity on unimodular locally profinite groups -/

section FrobeniusReciprocity

/-- **Frobenius reciprocity for compact smooth induction on unimodular locally profinite groups**:
for a second-countable locally profinite unimodular group $S$, a closed subgroup $K \le S$, and a
smooth representation $\tau$ of $K$, there is a canonical $\mathbb{C}$-linear isomorphism
$\mathrm{Hom}_S(\mathrm{c\text{-}Ind}_K^S(\tau), \mathbf{1}) \simeq_{\mathbb{C}}
\mathrm{Hom}_K(\tau, \delta_K)$. -/
noncomputable def frobeniusReciprocityCompactSmoothInd {S W : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S] [SecondCountableTopology S]
    [TotallyDisconnectedSpace S] [AddCommGroup W] [Module ℂ W]
    (hS_uni : MeasureTheory.IsUnimodularGroup S) {K : Subgroup S} (hK : IsClosed (K : Set S))
    {τ : Representation ℂ K W} (hτ : τ.IsSmooth) :
    let _ : LocallyCompactSpace K := hK.locallyCompactSpace
    Representation.IntertwiningMap (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ))
      ≃ₗ[ℂ] Representation.IntertwiningMap τ (charRep (modularCharComplex K)) := by
  classical
  have _ : LocallyCompactSpace K := hK.locallyCompactSpace
  have _ : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : MeasurableSpace S := borel S; let _ : MeasurableSpace K := borel K
  have _ : BorelSpace S := ⟨rfl⟩; have _ : BorelSpace K := ⟨rfl⟩
  let μS : Measure S := Measure.haar; let μK : Measure K := Measure.haar
  have _ : μS.IsHaarMeasure := inferInstance; have _ : μS.Regular := inferInstance
  have _ : μK.IsHaarMeasure := inferInstance; have _ : μK.Regular := inferInstance
  have _ : SFinite μS := inferInstance; have _ : SFinite μK := inferInstance
  have hμS_right : ∀ (f : S → ℂ) (g : S), ∫ x : S, f (x * g) ∂μS = ∫ x : S, f x ∂μS := fun f g ↦ by
    rw [TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μS) f g, hS_uni g]
    simp
  have hexU := fun w : W ↦ exists_compactOpenSubgroup_fixing_vector (K := K) hτ w
  let ratio (U : OpenSubgroup S) : ℂ :=
    ((μK.real ((Subtype.val : K → S) ⁻¹' (U : Set S)) / μS.real (U : Set S) : ℝ) : ℂ)
  have hL_ratio_eq : ∀ (L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
      (charRep (1 : S →* ℂ))) (w : W) (U₁ U₂ : OpenSubgroup S)
      (hU₁ : IsCompact (U₁ : Set S)) (hU₂ : IsCompact (U₂ : Set S))
      (hw₁ : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U₁ : Set S) → τ k w = w)
      (hw₂ : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U₂ : Set S) → τ k w = w),
      ratio U₁ * L (elemSection K τ 1 U₁ hU₁ w hw₁) =
        ratio U₂ * L (elemSection K τ 1 U₂ hU₂ w hw₂) := by
    intro L w U₁ U₂ hU₁ hU₂ hw₁ hw₂
    have hstep : ∀ {U U' : OpenSubgroup S} (hsub : (U' : Set S) ⊆ (U : Set S))
        (hU : IsCompact (U : Set S)) (hU' : IsCompact (U' : Set S))
        (hwU : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w)
        (hwU' : ∀ k : K,
          (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) → τ k w = w),
        ratio U' * L (elemSection K τ 1 U' hU' w hwU') =
          ratio U * L (elemSection K τ 1 U hU w hwU) := by
      intro U U' hsub hU hU' hwU hwU'
      obtain ⟨m, n, r, hμS_eq, hμK_eq, hsum⟩ := elemSection_refine_sum hK hsub hU hU' w hwU
      have hL_inv : ∀ g : S, ∀ φ, L (Representation.compactSmoothInd K τ g φ) = L φ := fun g φ ↦ by
        have h := Representation.IntertwiningMap.isIntertwining
          (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) L g φ
        simp only [charRep_apply, MonoidHom.one_apply, one_mul] at h
        exact h
      have hLsum : (m : ℂ) * L (elemSection K τ 1 U' hU' w hwU') =
          (n : ℂ) * L (elemSection K τ 1 U hU w hwU) := by
        have h1 := congrArg L hsum
        rw [map_sum, map_smul, smul_eq_mul] at h1
        simp_rw [hL_inv] at h1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        exact h1
      have hU_pos : (0 : ℝ) < μS.real (U : Set S) :=
        ENNReal.toReal_pos (U.isOpen.measure_pos μS ⟨1, U.one_mem⟩).ne' hU.measure_lt_top.ne
      have hU'_pos : (0 : ℝ) < μS.real (U' : Set S) :=
        ENNReal.toReal_pos (U'.isOpen.measure_pos μS ⟨1, U'.one_mem⟩).ne' hU'.measure_lt_top.ne
      have hm_ne : (m : ℂ) ≠ 0 := by
        have : (m : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hμS_eq; linarith
        exact_mod_cast this
      have hU'_ne : (μS.real (U' : Set S) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU'_pos.ne'
      have hμS_c : (μS.real (U : Set S) : ℂ) = (m : ℂ) * (μS.real (U' : Set S) : ℂ) := by
        exact_mod_cast hμS_eq
      have hμK_c : (μK.real ((Subtype.val : K → S) ⁻¹' (U : Set S)) : ℂ) =
          (n : ℂ) * (μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) : ℂ) := by
        exact_mod_cast hμK_eq
      simp only [ratio, Complex.ofReal_div]
      rw [hμS_c, hμK_c]
      have hmul : (m : ℂ) * ((μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) : ℂ) /
            (μS.real (U' : Set S) : ℂ) * L (elemSection K τ 1 U' hU' w hwU')) =
          (m : ℂ) * ((n : ℂ) * (μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) : ℂ) /
            ((m : ℂ) * (μS.real (U' : Set S) : ℂ)) * L (elemSection K τ 1 U hU w hwU)) := by
        field_simp [hm_ne, hU'_ne]
        linear_combination (μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) : ℂ) * hLsum
      exact mul_left_cancel₀ hm_ne hmul
    let U₃ : OpenSubgroup S := U₁ ⊓ U₂
    have hU₃ : IsCompact (U₃ : Set S) := hU₁.of_isClosed_subset U₃.isClosed fun _ h ↦ h.1
    have hw₃ : ∀ k : K,
        (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U₃ : Set S) → τ k w = w :=
      fun k ⟨u, hu, hku⟩ ↦ hw₁ k ⟨u, hu.1, hku⟩
    exact (hstep (U := U₁) (U' := U₃) (fun _ h ↦ h.1) hU₁ hU₃ hw₁ hw₃).symm.trans
      (hstep (U := U₂) (U' := U₃) (fun _ h ↦ h.2) hU₂ hU₃ hw₂ hw₃)
  let Ψ_fun (L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
      (charRep (1 : S →* ℂ))) (w : W) : ℂ :=
    let h := hexU w
    ratio h.choose * L (elemSection K τ 1 h.choose h.choose_spec.1 w h.choose_spec.2)
  have hΨ_eval : ∀ L w (U : OpenSubgroup S) (hU : IsCompact (U : Set S))
      (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) → τ k w = w),
      Ψ_fun L w = ratio U * L (elemSection K τ 1 U hU w hw) := fun L w U hU hw ↦
    hL_ratio_eq L w _ U _ hU _ hw
  let Ψ_inter (L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
      (charRep (1 : S →* ℂ))) :
      Representation.IntertwiningMap τ (charRep (modularCharComplex K)) :=
    { toLinearMap :=
        { toFun := Ψ_fun L
          map_add' w₁ w₂ := by
            obtain ⟨U₁, hU₁, hw₁⟩ := hexU w₁
            obtain ⟨U₂, hU₂, hw₂⟩ := hexU w₂
            let U := U₁ ⊓ U₂
            have hU : IsCompact (U : Set S) := hU₁.of_isClosed_subset U.isClosed fun _ h ↦ h.1
            have hw₁' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                τ k w₁ = w₁ := fun k ⟨u, hu, hku⟩ ↦ hw₁ k ⟨u, hu.1, hku⟩
            have hw₂' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                τ k w₂ = w₂ := fun k ⟨u, hu, hku⟩ ↦ hw₂ k ⟨u, hu.2, hku⟩
            have hw12 : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                τ k (w₁ + w₂) = w₁ + w₂ := fun k hk ↦ by rw [map_add, hw₁' k hk, hw₂' k hk]
            rw [hΨ_eval L (w₁ + w₂) U hU hw12, hΨ_eval L w₁ U hU hw₁', hΨ_eval L w₂ U hU hw₂',
              ← mul_add, ← map_add]
            congr 2; apply Subtype.ext; funext g
            change (elemSection K τ 1 U hU (w₁ + w₂) hw12 : S → W) g =
              (elemSection K τ 1 U hU w₁ hw₁' : S → W) g +
              (elemSection K τ 1 U hU w₂ hw₂' : S → W) g
            by_cases hex : ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g
            · obtain ⟨k, u, rfl⟩ := hex; simp only [elemSection_apply_mul, map_add]
            · simp only [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex, add_zero]
          map_smul' c w := by
            obtain ⟨U, hU, hw⟩ := hexU w
            have hcw : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) →
                τ k (c • w) = c • w := fun k hk ↦ by rw [map_smul, hw k hk]
            rw [hΨ_eval L (c • w) U hU hcw, hΨ_eval L w U hU hw, RingHom.id_apply, smul_eq_mul]
            have hsec : elemSection K τ 1 U hU (c • w) hcw = c • elemSection K τ 1 U hU w hw := by
              apply Subtype.ext; funext g
              change (elemSection K τ 1 U hU (c • w) hcw : S → W) g =
                c • (elemSection K τ 1 U hU w hw : S → W) g
              by_cases hex : ∃ (k : K) (u : U), (k : S) * (1 : S) * (u : S) = g
              · obtain ⟨k, u, rfl⟩ := hex; simp only [elemSection_apply_mul, map_smul]
              · simp only [elemSection_apply_of_notMem _ _ _ _ _ _ _ hex, smul_zero]
            rw [hsec, map_smul, smul_eq_mul]; ring }
      isIntertwining' k₀ := LinearMap.ext fun w ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, charRep_apply,
          modularCharComplex_apply]
        obtain ⟨U, hU, hw⟩ := hexU w
        let U' := ContRepresentation.conjOpenSubgroup (k₀ : S) U
        have hU'_comp : IsCompact (U' : Set S) :=
          ContRepresentation.isCompact_conjOpenSubgroup (k₀ : S) hU
        have hsec := elemSection_one_conj_of_mem_subgroup K τ k₀ U hU w hw
        have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
            τ k (τ k₀ w) = τ k₀ w := by
          rintro k ⟨u, huU', hku⟩
          have hku' : u = (k : S) := by simpa using hku
          have hkU' : (k : S) ∈ U' := hku' ▸ huU'
          have hconj : (k₀ : S)⁻¹ * (k : S) * (k₀ : S) ∈ U :=
            (ContRepresentation.mem_conjOpenSubgroup_iff (k₀ : S) U (k : S)).mp hkU'
          have hfix := hw (k₀⁻¹ * k * k₀) ⟨(k₀ : S)⁻¹ * (k : S) * (k₀ : S), hconj, by simp⟩
          calc τ k (τ k₀ w) = τ (k * k₀) w := by rw [← mul_apply_eq_comp, ← map_mul]
            _ = τ (k₀ * (k₀⁻¹ * k * k₀)) w := by congr 1; group
            _ = τ k₀ (τ (k₀⁻¹ * k * k₀) w) := by rw [map_mul, mul_apply_eq_comp]
            _ = τ k₀ w := by rw [hfix]
        rw [hΨ_eval L (τ k₀ w) U' hU'_comp hw', hΨ_eval L w U hU hw]
        have hL_eq : L (elemSection K τ 1 U' hU'_comp (τ k₀ w) hw') =
            L (elemSection K τ 1 U hU w hw) := by
          rw [hsec]
          have h := Representation.IntertwiningMap.isIntertwining
            (Representation.compactSmoothInd K τ) (charRep (1 : S →* ℂ)) L (k₀ : S)
            (elemSection K τ 1 U hU w hw)
          simp only [charRep_apply, MonoidHom.one_apply, one_mul] at h
          exact h
        have hμS_U' : μS.real (U' : Set S) = μS.real (U : Set S) := by
          have hpre : (U' : Set S) = (fun x : S ↦ x * (k₀ : S)) ⁻¹'
              ((fun x : S ↦ (k₀ : S)⁻¹ * x) ⁻¹' (U : Set S)) := by
            ext x
            simp only [U', SetLike.mem_coe, ContRepresentation.mem_conjOpenSubgroup_iff,
              Set.mem_preimage, mul_assoc]
          rw [Measure.real, Measure.real, hpre,
            ← Measure.map_apply (continuous_mul_const (k₀ : S)).measurable
              (U.isOpen.preimage (continuous_const_mul (k₀ : S)⁻¹)).measurableSet,
            Measure.map_right_mul_eq_modularCharacter_smul_of_regular (μ := μS) (k₀ : S),
            hS_uni (k₀ : S), one_smul, MeasureTheory.measure_preimage_mul]
        have hμK_U' : μK.real ((Subtype.val : K → S) ⁻¹' (U' : Set S)) =
            (Measure.modularCharacter k₀ : ℝ) *
              μK.real ((Subtype.val : K → S) ⁻¹' (U : Set S)) := by
          have hpre : (Subtype.val : K → S) ⁻¹' (U' : Set S) =
              (fun x : K ↦ x * k₀) ⁻¹' ((fun x : K ↦ k₀⁻¹ * x) ⁻¹'
                ((Subtype.val : K → S) ⁻¹' (U : Set S))) := by
            ext x
            simp only [U', Set.mem_preimage, SetLike.mem_coe,
              ContRepresentation.mem_conjOpenSubgroup_iff, Subgroup.coe_mul, Subgroup.coe_inv,
              mul_assoc]
          rw [Measure.real, Measure.real, hpre,
            ← Measure.map_apply (continuous_mul_const k₀).measurable
              ((U.isOpen.preimage continuous_subtype_val).preimage
                (continuous_const_mul k₀⁻¹)).measurableSet,
            Measure.map_right_mul_eq_modularCharacter_smul_of_regular (μ := μK) k₀,
            smul_apply, MeasureTheory.measure_preimage_mul, ENNReal.smul_def, smul_eq_mul,
            ENNReal.toReal_mul, ENNReal.coe_toReal]
        rw [hL_eq]
        simp only [ratio, hμS_U', hμK_U', Complex.ofReal_div, Complex.ofReal_mul]; ring }
  have hPhi_exists : ∀ (lam : Representation.IntertwiningMap τ (charRep (modularCharComplex K))),
      ∃ L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
        (charRep (1 : S →* ℂ)),
        ∀ (s₀ : S) (U : OpenSubgroup S) (hU : IsCompact (U : Set S)) (w : W)
          (hw : ∀ k : K, (k : S) ∈ (fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S) → τ k w = w),
          L (elemSection K τ s₀ U hU w hw) =
            ((μS.real (U : Set S) /
              μK.real ((Subtype.val : K → S) ⁻¹'
                ((fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S))) : ℝ) : ℂ) * lam w := by
    intro lam
    have hψ_equiv : ∀ (f : Representation.compactSmoothIndSubmodule K τ) (k : K) (s : S),
        lam ((f : S → W) ((k : S) * s)) =
          ((Measure.modularCharacter k : ℝ) : ℂ) * lam ((f : S → W) s) := fun f k s ↦ by
      rw [Representation.compactSmoothIndSubmodule_apply_mul_left f k s]
      have h := Representation.IntertwiningMap.isIntertwining
        τ (charRep (modularCharComplex K)) lam k ((f : S → W) s)
      simpa only [charRep_apply, modularCharComplex_apply] using h
    have hex_f : ∀ f : Representation.compactSmoothIndSubmodule K τ,
        ∃ (h : S → ℝ), Continuous h ∧ HasCompactSupport h ∧
          ∀ s ∈ Function.support (f : S → W),
            ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 := fun f ↦ by
      obtain ⟨_, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
      obtain ⟨h, hc, hs, _, hone⟩ := exists_modular_bruhat_cutoff hK hC
      exact ⟨h, hc, hs, fun s hsf ↦ hone s (hsupp hsf)⟩
    let Lfun (f : Representation.compactSmoothIndSubmodule K τ) : ℂ :=
      ∫ s : S, ((hex_f f).choose s : ℂ) * lam ((f : S → W) s) ∂μS
    have hL_eval : ∀ (f : Representation.compactSmoothIndSubmodule K τ) (h : S → ℝ)
        (hh_cont : Continuous h) (hh_supp : HasCompactSupport h),
        (∀ s ∈ Function.support (f : S → W),
          ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1) →
        Lfun f = ∫ s : S, (h s : ℂ) * lam ((f : S → W) s) ∂μS := by
      intro f h hh_cont hh_supp hone
      let h₀ := (hex_f f).choose
      have hh₀_cont := (hex_f f).choose_spec.1
      have hh₀_supp := (hex_f f).choose_spec.2.1
      have hh₀_one := (hex_f f).choose_spec.2.2
      have hlamf_cont := continuous_comp_compactSmoothIndSubmodule lam.toLinearMap f
      have hint0 : Integrable (fun s : S ↦ (h₀ s : ℂ) * lam ((f : S → W) s)) μS :=
        ((Complex.continuous_ofReal.comp hh₀_cont).mul hlamf_cont).integrable_of_hasCompactSupport
          (hh₀_supp.comp_left Complex.ofReal_zero |>.mul_right)
      have hint1 : Integrable (fun s : S ↦ (h s : ℂ) * lam ((f : S → W) s)) μS :=
        ((Complex.continuous_ofReal.comp hh_cont).mul hlamf_cont).integrable_of_hasCompactSupport
          (hh_supp.comp_left Complex.ofReal_zero |>.mul_right)
      have hdiff0 : ∫ s : S, (((h₀ - h) s : ℝ) : ℂ) * lam ((f : S → W) s) ∂μS = 0 := by
        refine modular_bruhat_integral_eq_zero hK (hh₀_cont.sub hh_cont) (hh₀_supp.sub hh_supp)
          hlamf_cont (hψ_equiv f) fun s hsf ↦ ?_
        have hsf' : s ∈ Function.support (f : S → W) := fun h0 ↦
          hsf (by dsimp only; rw [h0, map_zero])
        have hintk : ∀ g : S → ℝ, Continuous g → HasCompactSupport g →
            Integrable (fun k : K ↦ (Measure.modularCharacter k : ℝ) * g ((k : S) * s)) μK :=
          fun g hg_c hg_s ↦
            ((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).mul
              (hg_c.comp
                (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport <|
            HasCompactSupport.of_support_subset_isCompact
              (hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
                ((Homeomorph.mulRight s).isCompact_preimage.mpr hg_s)) fun k hk ↦
              subset_tsupport g fun h0 ↦ hk (by
                change (Measure.modularCharacter k : ℝ) * g ((k : S) * s) = 0
                rw [show (k : S) * s = (Homeomorph.mulRight s) (k : S) from rfl, h0, mul_zero])
        have hsub_eq : (fun k : K ↦ (Measure.modularCharacter k : ℝ) * (h₀ - h) ((k : S) * s)) =
            (fun k : K ↦ (Measure.modularCharacter k : ℝ) * h₀ ((k : S) * s) -
              (Measure.modularCharacter k : ℝ) * h ((k : S) * s)) := funext fun k ↦ by
          simp [Pi.sub_apply, mul_sub]
        rw [hsub_eq, integral_sub (hintk h₀ hh₀_cont hh₀_supp) (hintk h hh_cont hh_supp),
          hh₀_one s hsf', hone s hsf', sub_self]
      have hsub_s : (fun s : S ↦ (((h₀ - h) s : ℝ) : ℂ) * lam ((f : S → W) s)) =
          (fun s : S ↦ (h₀ s : ℂ) * lam ((f : S → W) s) - (h s : ℂ) * lam ((f : S → W) s)) :=
        funext fun s ↦ by simp [Pi.sub_apply, sub_mul]
      rw [hsub_s, integral_sub hint0 hint1] at hdiff0
      exact sub_eq_zero.mp hdiff0
    let L : Representation.IntertwiningMap (Representation.compactSmoothInd K τ)
        (charRep (1 : S →* ℂ)) :=
      { toLinearMap :=
          { toFun := Lfun
            map_add' f₁ f₂ := by
              obtain ⟨_, C₁, hC₁, hsupp₁⟩ :=
                Representation.mem_compactSmoothIndSubmodule_iff.mp f₁.2
              obtain ⟨_, C₂, hC₂, hsupp₂⟩ :=
                Representation.mem_compactSmoothIndSubmodule_iff.mp f₂.2
              obtain ⟨h, hh_cont, hh_supp, _, hone⟩ :=
                exists_modular_bruhat_cutoff hK (hC₁.union hC₂)
              have hone₁ : ∀ s ∈ Function.support (f₁ : S → W),
                  ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
                fun s hs ↦ hone s (by
                  rcases Set.mem_mul.mp (hsupp₁ hs) with ⟨k, hk, c, hc, rfl⟩
                  exact Set.mem_mul.mpr ⟨k, hk, c, Or.inl hc, rfl⟩)
              have hone₂ : ∀ s ∈ Function.support (f₂ : S → W),
                  ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
                fun s hs ↦ hone s (by
                  rcases Set.mem_mul.mp (hsupp₂ hs) with ⟨k, hk, c, hc, rfl⟩
                  exact Set.mem_mul.mpr ⟨k, hk, c, Or.inr hc, rfl⟩)
              have hone12 : ∀ s ∈ Function.support
                  ((f₁ + f₂ : Representation.compactSmoothIndSubmodule K τ) : S → W),
                  ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
                fun s hs ↦ (Function.support_add _ _ hs).elim (hone₁ s) (hone₂ s)
              rw [hL_eval (f₁ + f₂) h hh_cont hh_supp hone12,
                hL_eval f₁ h hh_cont hh_supp hone₁, hL_eval f₂ h hh_cont hh_supp hone₂]
              have hint : ∀ f : Representation.compactSmoothIndSubmodule K τ,
                  Integrable (fun s : S ↦ (h s : ℂ) * lam ((f : S → W) s)) μS := fun f ↦
                ((Complex.continuous_ofReal.comp hh_cont).mul
                  (continuous_comp_compactSmoothIndSubmodule lam.toLinearMap
                    f)).integrable_of_hasCompactSupport
                  (hh_supp.comp_left Complex.ofReal_zero |>.mul_right)
              have hrew : (fun s : S ↦ (h s : ℂ) *
                  lam (((f₁ + f₂ : Representation.compactSmoothIndSubmodule K τ) : S → W) s)) =
                  (fun s : S ↦ (h s : ℂ) * lam ((f₁ : S → W) s) +
                    (h s : ℂ) * lam ((f₂ : S → W) s)) := funext fun s ↦ by
                change (h s : ℂ) * lam ((f₁ : S → W) s + (f₂ : S → W) s) = _
                rw [map_add, mul_add]
              rw [hrew, integral_add (hint f₁) (hint f₂)]
            map_smul' c f := by
              obtain ⟨_, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
              obtain ⟨h, hh_cont, hh_supp, _, hone⟩ := exists_modular_bruhat_cutoff hK hC
              have hone_f : ∀ s ∈ Function.support (f : S → W),
                  ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
                fun s hs ↦ hone s (hsupp hs)
              have hone_cf : ∀ s ∈ Function.support
                  ((c • f : Representation.compactSmoothIndSubmodule K τ) : S → W),
                  ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
                fun s hs ↦ hone_f s fun h0 ↦
                  hs (by change c • (f : S → W) s = 0; rw [h0, smul_zero])
              rw [hL_eval (c • f) h hh_cont hh_supp hone_cf, hL_eval f h hh_cont hh_supp hone_f,
                RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
              refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
              change (h s : ℂ) * lam (c • (f : S → W) s) = c * ((h s : ℂ) * lam ((f : S → W) s))
              rw [map_smul, smul_eq_mul]; ring }
        isIntertwining' g := LinearMap.ext fun f ↦ by
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, charRep_apply,
            MonoidHom.one_apply, one_mul]
          obtain ⟨_, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp f.2
          obtain ⟨h, hh_cont, hh_supp, _, hone⟩ := exists_modular_bruhat_cutoff hK hC
          have hone_f : ∀ s ∈ Function.support (f : S → W),
              ∫ k : K, (Measure.modularCharacter k : ℝ) * h ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ hone s (hsupp hs)
          let hg : S → ℝ := fun s ↦ h (s * g)
          have hhg_cont : Continuous hg := hh_cont.comp (continuous_mul_const g)
          have hhg_supp : HasCompactSupport hg := hh_supp.comp_homeomorph (Homeomorph.mulRight g)
          have hone_fg : ∀ s ∈ Function.support ((Representation.compactSmoothInd K τ g f :
              Representation.compactSmoothIndSubmodule K τ) : S → W),
              ∫ k : K, (Measure.modularCharacter k : ℝ) * hg ((k : S) * s) ∂μK = 1 :=
            fun s hs ↦ by simpa only [hg, mul_assoc] using hone_f (s * g) hs
          rw [hL_eval (Representation.compactSmoothInd K τ g f) hg hhg_cont hhg_supp hone_fg,
            hL_eval f h hh_cont hh_supp hone_f]
          exact hμS_right (fun s : S ↦ (h s : ℂ) * lam ((f : S → W) s)) g }
    refine ⟨L, fun s₀ U hU w hw ↦ ?_⟩
    let E : Set S := (fun u : S ↦ s₀ * u) '' (U : Set S)
    have hE_open : IsOpen E := (Homeomorph.mulLeft s₀).isOpenMap _ U.isOpen
    have hE_comp : IsCompact E := hU.image (continuous_const_mul s₀)
    let S₀ : Set K := (Subtype.val : K → S) ⁻¹' ((fun u : S ↦ s₀ * u * s₀⁻¹) '' (U : Set S))
    have hS₀_open : IsOpen S₀ :=
      (((Homeomorph.mulLeft s₀).trans (Homeomorph.mulRight s₀⁻¹)).isOpenMap _
        U.isOpen).preimage continuous_subtype_val
    have hS₀_comp : IsCompact S₀ :=
      hK.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
        (hU.image ((continuous_const_mul s₀).mul_const s₀⁻¹))
    have hS₀_pos : (0 : ℝ) < μK.real S₀ :=
      ENNReal.toReal_pos (hS₀_open.measure_pos μK ⟨1, 1, U.one_mem, by simp⟩).ne'
        hS₀_comp.measure_lt_top.ne
    let S₀_sg : Subgroup K :=
      { carrier := S₀
        one_mem' := ⟨1, U.one_mem, by simp⟩
        mul_mem' := fun {a b} ⟨u, hu, hau⟩ ⟨v, hv, hbv⟩ ↦ ⟨u * v, U.mul_mem hu hv, by
          change s₀ * (u * v) * s₀⁻¹ = (a : S) * (b : S)
          have hau' : s₀ * u * s₀⁻¹ = (a : S) := hau
          have hbv' : s₀ * v * s₀⁻¹ = (b : S) := hbv
          rw [← hau', ← hbv']; group⟩
        inv_mem' := fun {a} ⟨u, hu, hau⟩ ↦ ⟨u⁻¹, U.inv_mem hu, by
          change s₀ * u⁻¹ * s₀⁻¹ = (a : S)⁻¹
          have hau' : s₀ * u * s₀⁻¹ = (a : S) := hau
          rw [← hau']; group⟩ }
    have hδ_on_S₀ : ∀ k : K, k ∈ S₀ → Measure.modularCharacter k = 1 := fun k hk ↦
      modularCharacter_eq_one_of_mem_compactSubgroup (C := S₀_sg) hS₀_comp hk
    let hE : S → ℝ := E.indicator (fun _ ↦ (μK.real S₀)⁻¹)
    have hhE_cont : Continuous hE :=
      continuous_indicator_const_of_isClopen ⟨hE_comp.isClosed, hE_open⟩ (μK.real S₀)⁻¹
    have hhE_supp : HasCompactSupport hE :=
      HasCompactSupport.of_support_subset_isCompact hE_comp fun x hx ↦ by
        by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)
    have hone_E : ∀ s ∈ Function.support (elemSection K τ s₀ U hU w hw : S → W),
        ∫ k : K, (Measure.modularCharacter k : ℝ) * hE ((k : S) * s) ∂μK = 1 := by
      intro s hs
      have hex : ∃ (k₀ : K) (u₀ : U), (k₀ : S) * s₀ * (u₀ : S) = s := by
        by_contra hnot; exact hs (elemSection_apply_of_notMem _ _ _ _ _ _ _ hnot)
      obtain ⟨k₀, u₀, rfl⟩ := hex
      have h1 := TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μK)
        (fun k : K ↦ (Measure.modularCharacter k : ℝ) * hE ((k : S) * ((k₀ : S) * s₀ * (u₀ : S))))
        k₀⁻¹
      have hrew : ∀ k : K, (Measure.modularCharacter (k * k₀⁻¹) : ℝ) *
          hE (((k * k₀⁻¹ : K) : S) * ((k₀ : S) * s₀ * (u₀ : S))) =
          (Measure.modularCharacter k₀⁻¹ : ℝ) *
            S₀.indicator (fun _ ↦ (μK.real S₀)⁻¹) k := fun k ↦ by
        rw [map_mul, NNReal.coe_mul]
        have hmul :
            ((k * k₀⁻¹ : K) : S) * ((k₀ : S) * s₀ * (u₀ : S)) = (k : S) * s₀ * (u₀ : S) := by
          change ((k : S) * (k₀ : S)⁻¹) * ((k₀ : S) * s₀ * (u₀ : S)) = _; group
        rw [hmul]
        have hiff : (k : S) * s₀ * (u₀ : S) ∈ E ↔ k ∈ S₀ := by
          constructor
          · rintro ⟨v, hv, heq⟩
            have heq' : s₀ * v = (k : S) * s₀ * (u₀ : S) := heq
            refine ⟨v * (u₀ : S)⁻¹, U.mul_mem hv (U.inv_mem u₀.2), ?_⟩
            calc s₀ * (v * (u₀ : S)⁻¹) * s₀⁻¹ = (s₀ * v) * (u₀ : S)⁻¹ * s₀⁻¹ := by group
              _ = ((k : S) * s₀ * (u₀ : S)) * (u₀ : S)⁻¹ * s₀⁻¹ := by rw [heq']
              _ = (k : S) := by group
          · rintro ⟨v, hv, heq⟩
            have heq' : s₀ * v * s₀⁻¹ = (k : S) := heq
            refine ⟨v * (u₀ : S), U.mul_mem hv u₀.2, ?_⟩
            calc s₀ * (v * (u₀ : S)) = (s₀ * v * s₀⁻¹) * s₀ * (u₀ : S) := by group
              _ = (k : S) * s₀ * (u₀ : S) := by rw [heq']
        by_cases hk : k ∈ S₀
        · have hmem : hE ((k : S) * s₀ * (u₀ : S)) = (μK.real S₀)⁻¹ :=
            Set.indicator_of_mem (hiff.mpr hk) _
          rw [hmem, Set.indicator_of_mem hk, hδ_on_S₀ k hk]
          simp
        · have hnmem : hE ((k : S) * s₀ * (u₀ : S)) = 0 :=
            Set.indicator_of_notMem (mt hiff.mp hk) _
          rw [hnmem, Set.indicator_of_notMem hk]; simp
      simp_rw [hrew, integral_const_mul, integral_indicator hS₀_open.measurableSet,
        setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hS₀_pos.ne', mul_one] at h1
      have h1' : (Measure.modularCharacter k₀⁻¹ : ℝ) *
          (∫ x : K, (Measure.modularCharacter x : ℝ) *
            hE ((x : S) * ((k₀ : S) * s₀ * (u₀ : S))) ∂μK) =
          (Measure.modularCharacter k₀⁻¹ : ℝ) * 1 := by
        simpa [NNReal.smul_def, smul_eq_mul] using h1.symm
      exact mul_left_cancel₀ (modularCharacter_pos_real k₀⁻¹).ne' h1'
    change Lfun (elemSection K τ s₀ U hU w hw) = _
    rw [hL_eval _ hE hhE_cont hhE_supp hone_E]
    have hrew : ∀ s : S, (hE s : ℂ) * lam ((elemSection K τ s₀ U hU w hw : S → W) s) =
        E.indicator (fun _ ↦ ((μK.real S₀)⁻¹ : ℂ) * lam w) s := fun s ↦ by
      by_cases hs : s ∈ E
      · rcases hs with ⟨u, hu, rfl⟩
        have hs' : s₀ * u ∈ E := ⟨u, hu, rfl⟩
        have hmem : hE (s₀ * u) = (μK.real S₀)⁻¹ := Set.indicator_of_mem hs' _
        rw [hmem, Set.indicator_of_mem hs']
        have hval := elemSection_apply_mul K τ s₀ U hU w hw 1 ⟨u, hu⟩
        simp only [OneMemClass.coe_one, one_mul, map_one, one_apply_eq_self] at hval
        rw [hval, Complex.ofReal_inv]
      · have hnmem : hE s = 0 := Set.indicator_of_notMem hs _
        rw [hnmem, Set.indicator_of_notMem hs]; simp
    simp_rw [hrew, integral_indicator hE_open.measurableSet, setIntegral_const, Complex.real_smul]
    have hμS_E : μS.real E = μS.real (U : Set S) := by
      have himg : E = (fun x : S ↦ s₀⁻¹ * x) ⁻¹' (U : Set S) := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hx; exact ⟨s₀⁻¹ * x, hx, mul_inv_cancel_left _ _⟩
      rw [Measure.real, Measure.real, himg, MeasureTheory.measure_preimage_mul]
    rw [hμS_E]; push_cast; ring
  choose Φ_fun hΦ_eval using hPhi_exists
  refine LinearEquiv.ofBijective
    { toFun := Ψ_inter
      map_add' L₁ L₂ := Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ by
        obtain ⟨U, hU, hw⟩ := hexU w
        change Ψ_fun (L₁ + L₂) w = Ψ_fun L₁ w + Ψ_fun L₂ w
        rw [hΨ_eval (L₁ + L₂) w U hU hw, hΨ_eval L₁ w U hU hw, hΨ_eval L₂ w U hU hw]
        change ratio U * (L₁ _ + L₂ _) = _; ring)
      map_smul' c L := Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ by
        obtain ⟨U, hU, hw⟩ := hexU w
        change Ψ_fun (c • L) w = c • Ψ_fun L w
        rw [hΨ_eval (c • L) w U hU hw, hΨ_eval L w U hU hw]
        change ratio U * (c * L _) = c * (ratio U * L _); ring) }
    ⟨fun L₁ L₂ hEq ↦ ?_, fun lam ↦ ⟨Φ_fun lam, ?_⟩⟩
  · apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro f
    obtain ⟨U, hU_comp, m, s, w, hw, rfl⟩ := exists_finset_elemSection_sum K f
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change L₁ (elemSection K τ (s i) U hU_comp (w i) (hw i)) =
      L₂ (elemSection K τ (s i) U hU_comp (w i) (hw i))
    rw [intertwiningMap_triv_elemSection_eq_one L₁ (s i) U hU_comp (w i) (hw i),
      intertwiningMap_triv_elemSection_eq_one L₂ (s i) U hU_comp (w i) (hw i)]
    let U' := ContRepresentation.conjOpenSubgroup (s i) U
    have hU'_comp : IsCompact (U' : Set S) :=
      ContRepresentation.isCompact_conjOpenSubgroup (s i) hU_comp
    have hw' : ∀ k : K, (k : S) ∈ (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U' : Set S) →
        τ k (w i) = w i := by
      rintro k ⟨u, huU', hku⟩
      have hku' : u = (k : S) := by simpa using hku
      have hkU' : (k : S) ∈ U' := hku' ▸ huU'
      have hconj : (s i)⁻¹ * (k : S) * s i ∈ U :=
        (ContRepresentation.mem_conjOpenSubgroup_iff (s i) U (k : S)).mp hkU'
      exact hw i k ⟨(s i)⁻¹ * (k : S) * s i, hconj, by group⟩
    have hΨeq := DFunLike.congr_fun hEq (w i)
    change Ψ_fun L₁ (w i) = Ψ_fun L₂ (w i) at hΨeq
    rw [hΨ_eval L₁ (w i) U' hU'_comp hw', hΨ_eval L₂ (w i) U' hU'_comp hw'] at hΨeq
    have hratio_ne : ratio U' ≠ 0 := by
      have hKU'_pos := (subgroup_inter_open_compact_measure hK U' hU'_comp).2.2
      have hU'_pos : (0 : ℝ) < μS.real (U' : Set S) :=
        ENNReal.toReal_pos (U'.isOpen.measure_pos μS ⟨1, U'.one_mem⟩).ne' hU'_comp.measure_lt_top.ne
      exact Complex.ofReal_ne_zero.mpr (div_pos hKU'_pos hU'_pos).ne'
    exact mul_left_cancel₀ hratio_ne hΨeq
  · apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
    obtain ⟨U, hU, hw⟩ := hexU w
    change Ψ_fun (Φ_fun lam) w = lam w
    rw [hΨ_eval (Φ_fun lam) w U hU hw, hΦ_eval lam 1 U hU w hw]
    have hset : (fun u : S ↦ (1 : S) * u * (1 : S)⁻¹) '' (U : Set S) = (U : Set S) := by
      ext x; simp
    have hKU_pos := (subgroup_inter_open_compact_measure hK U hU).2.2
    have hU_pos : (0 : ℝ) < μS.real (U : Set S) :=
      ENNReal.toReal_pos (U.isOpen.measure_pos μS ⟨1, U.one_mem⟩).ne' hU.measure_lt_top.ne
    simp only [ratio, hset, Complex.ofReal_div]
    have h1 : (μK.real ((Subtype.val : K → S) ⁻¹' (U : Set S)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hKU_pos.ne'
    have h2 : (μS.real (U : Set S) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_pos.ne'
    field_simp [h1, h2]

end FrobeniusReciprocity

end PadicGL
