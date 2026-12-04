/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoEmbedding
public import PaperLib.Analysis.Sobolev.GagliardoSpace
public import PaperLib.MeasureTheory.Integral.VitaliLp
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Sobolev Extension and Embeddings on Bounded Lipschitz Domains

This module develops the whole-space fractional Sobolev extension operator and its continuous and
compact Lebesgue embeddings on bounded Lipschitz domains `K ⊆ F` for `1 ≤ p < ∞` and `0 < s < 1`:

  1. **Bounded Lipschitz extension**
     (`MeasureTheory.exists_memWsp_univ_extension_of_isLipschitzDomain`): constructs a bounded
     extension `W^{s,p}(K) → W_0^{s,p}(B_R(0))` agreeing pointwise with `u` on `K` via smooth
     partition-of-unity localization, graph flattening, and even half-space reflection.
  2. **Continuous and compact Sobolev embeddings on bounded Lipschitz domains**
     (`MeasureTheory.exists_eLpNorm_le_wspNorm_of_isLipschitzDomain`,
     `MeasureTheory.exists_eLpNorm_le_wspNorm_of_isLipschitzDomain_of_ge`, and
     `MeasureTheory.exists_subseq_tendsto_lp_of_memWsp_isLipschitzDomain`): deduces critical,
     subcritical, and supercritical continuous `L^r(K)` embeddings together with subcritical
     Rellich–Kondrachov compactness.

All results rely solely on standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_memWsp_univ_extension_of_isLipschitzDomain`
* `MeasureTheory.exists_eLpNorm_le_wspNorm_of_isLipschitzDomain`
* `MeasureTheory.exists_eLpNorm_le_wspNorm_of_isLipschitzDomain_of_ge`
* `MeasureTheory.exists_subseq_tendsto_lp_of_memWsp_isLipschitzDomain`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology

/-! ### Section 1: Whole-space `W^{s,p}` extension on bounded Lipschitz domains -/

section Extension

private lemma enorm_add_rpow_le_two {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have h1 : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans
      ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
  refine (ENNReal.rpow_le_rpow h1 hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
  · rw [max_eq_right h]; gcongr; exact le_add_self
  · rw [max_eq_left h]; gcongr; exact le_self_add

private lemma lintegral_enorm_rpow_ne_top_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {u : α → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖u x‖ₑ ^ p ∂μ ≠ ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hv := hu.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hv
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv
  exact lt_irrefl ⊤ hv

private lemma memLp_of_aestronglyMeasurable_and_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {u : α → ℝ} (hu_m : AEStronglyMeasurable u μ)
    (hu_fin : ∫⁻ x, ‖u x‖ₑ ^ p ∂μ ≠ ⊤) :
    MemLp u (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu_m,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_fin

section NormSpaceHelpers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma wspNorm_le_of_sum_le {p s s' : ℝ} (hp : 0 < p) {Ω₁ : Set X} {Ω₂ : Set Y}
    {u : X → ℝ} {v : Y → ℝ} {K : ℝ} (hK : 0 ≤ K) (hv : MemWsp p s' Ω₂ v)
    (hle : ∫⁻ x in Ω₁, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω₁ u ≤
      ENNReal.ofReal K * (∫⁻ y in Ω₂, ‖v y‖ₑ ^ p ∂volume + gagliardoEnergy p s' Ω₂ v)) :
    wspNorm p s Ω₁ u ≤ K ^ (1 / p) * wspNorm p s' Ω₂ v := by
  have hfin_v : ∫⁻ y in Ω₂, ‖v y‖ₑ ^ p ∂volume + gagliardoEnergy p s' Ω₂ v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨lintegral_enorm_rpow_ne_top_of_memLp hp hv.memLp,
      hv.gagliardoEnergy_ne_top⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_v) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hreal
  rw [wspNorm_def, wspNorm_def, ← Real.mul_rpow hK ENNReal.toReal_nonneg]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)

private lemma wspNorm_mono_set {p s : ℝ} (hp : 0 < p) {Ω₁ Ω₂ : Set X} (hΩ : Ω₁ ⊆ Ω₂)
    {u : X → ℝ} (hu : MemWsp p s Ω₂ u) : wspNorm p s Ω₁ u ≤ wspNorm p s Ω₂ u := by
  have hle : ∫⁻ x in Ω₁, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω₁ u ≤
      ENNReal.ofReal 1 * (∫⁻ x in Ω₂, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω₂ u) := by
    rw [ENNReal.ofReal_one, one_mul]
    exact add_le_add (lintegral_mono_set hΩ) (gagliardoEnergy_mono hΩ u)
  simpa using wspNorm_le_of_sum_le hp zero_le_one hu hle

private lemma wspNorm_add_le_four {p s : ℝ} (hp : 1 ≤ p) (Ω : Set X) {u v : X → ℝ}
    (hu : MemWsp p s Ω u) (hv : MemWsp p s Ω v) :
    wspNorm p s Ω (u + v) ≤ 4 * (wspNorm p s Ω u + wspNorm p s Ω v) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2_fin : (2 : ℝ≥0∞) ^ p ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp)).ne
  have hlp : ∫⁻ x in Ω, ‖(u + v) x‖ₑ ^ p ∂volume ≤
      (2 : ℝ≥0∞) ^ p * (∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume + ∫⁻ x in Ω, ‖v x‖ₑ ^ p ∂volume) := by
    refine (lintegral_mono fun x ↦ enorm_add_rpow_le_two hp0.le (u x) (v x)).trans_eq ?_
    rw [lintegral_const_mul' _ _ h2_fin,
      lintegral_add_left' (hu.memLp.aestronglyMeasurable.eNorm.pow_const p)]
  have hen := gagliardoEnergy_add_le hp s Ω hu.memLp.aestronglyMeasurable.aemeasurable (v := v)
  set A := ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u
  set B := ∫⁻ x in Ω, ‖v x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω v
  have hA_fin : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp, hu.gagliardoEnergy_ne_top⟩
  have hB_fin : B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨lintegral_enorm_rpow_ne_top_of_memLp hp0 hv.memLp, hv.gagliardoEnergy_ne_top⟩
  have htot : ∫⁻ x in Ω, ‖(u + v) x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω (u + v) ≤
      (2 : ℝ≥0∞) ^ p * (A + B) :=
    (add_le_add hlp hen).trans_eq (by simp only [A, B, ← mul_add]; ring_nf)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top h2_fin (ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩)) htot
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hA_fin hB_fin] at hreal
  have h_rpow : (2 ^ p * (A.toReal + B.toReal)) ^ (1 / p) ≤
      4 * (A.toReal ^ (1 / p) + B.toReal ^ (1 / p)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hmax : A.toReal + B.toReal ≤ 2 * max A.toReal B.toReal := by
      linarith [le_max_left A.toReal B.toReal, le_max_right A.toReal B.toReal]
    have h2_le : (2 : ℝ) ^ (1 / p) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ hp (by positivity))).trans_eq (Real.rpow_one 2)
    have h1p : (A.toReal + B.toReal) ^ (1 / p) ≤
        2 * (A.toReal ^ (1 / p) + B.toReal ^ (1 / p)) := by
      refine (Real.rpow_le_rpow (by positivity) hmax (by positivity)).trans ?_
      rw [Real.mul_rpow (by positivity) (ENNReal.toReal_nonneg.trans (le_max_left _ _))]
      refine (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans ?_
      rcases le_total A.toReal B.toReal with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg : 0 ≤ A.toReal) (1 / p)]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (ENNReal.toReal_nonneg : 0 ≤ B.toReal) (1 / p)]
    linarith
  rw [wspNorm_def, wspNorm_def, wspNorm_def]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)).trans h_rpow

private lemma finset_sum_memWsp_and_wspNorm_le {ι : Type*} (t : Finset ι) {p s : ℝ} (hp : 1 ≤ p)
    (Ω : Set X) (f : ι → X → ℝ) (hf : ∀ i ∈ t, MemWsp p s Ω (f i)) :
    MemWsp p s Ω (fun x ↦ ∑ i ∈ t, f i x) ∧
      wspNorm p s Ω (fun x ↦ ∑ i ∈ t, f i x) ≤
        (4 : ℝ) ^ t.card * ∑ i ∈ t, wspNorm p s Ω (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    simp only [Finset.sum_empty, Finset.card_empty, pow_zero, mul_zero]
    exact ⟨memWsp_zero hp0 s Ω, (wspNorm_zero hp0 s Ω).le⟩
  | @insert a t' ha ih =>
    obtain ⟨hmem_t', hnorm_t'⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hmem_a : MemWsp p s Ω (f a) := hf a (Finset.mem_insert_self a t')
    have hfun : (fun x ↦ ∑ i ∈ insert a t', f i x) = f a + fun x ↦ ∑ i ∈ t', f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    refine ⟨hmem_a.add hp hmem_t', ?_⟩
    have h1a : wspNorm p s Ω (f a) ≤ (4 : ℝ) ^ t'.card * wspNorm p s Ω (f a) :=
      le_mul_of_one_le_left (wspNorm_nonneg p s Ω (f a)) (one_le_pow₀ (by norm_num))
    rw [pow_succ']
    linarith [wspNorm_add_le_four hp Ω hmem_a hmem_t']

private lemma inv_rpow_le_mul_inv_rpow {a b M : ℝ≥0∞} {α : ℝ} (hα : 0 < α)
    (ha0 : 0 < a) (ha_top : a ≠ ⊤) (hb0 : 0 < b) (hb_top : b ≠ ⊤) (hle : b ≤ M * a) :
    (a ^ α)⁻¹ ≤ M ^ α * (b ^ α)⁻¹ := by
  have hrpow : b ^ α ≤ M ^ α * a ^ α :=
    (ENNReal.rpow_le_rpow hle hα.le).trans_eq (ENNReal.mul_rpow_of_nonneg M a hα.le)
  have hmul : (a ^ α)⁻¹ * b ^ α ≤ M ^ α := by
    calc (a ^ α)⁻¹ * b ^ α ≤ (a ^ α)⁻¹ * (M ^ α * a ^ α) := by gcongr
      _ = M ^ α * ((a ^ α)⁻¹ * a ^ α) := by ring
      _ = M ^ α := by
          rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos ha0 ha_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg hα.le ha_top), mul_one]
  calc (a ^ α)⁻¹ = ((a ^ α)⁻¹ * b ^ α) * (b ^ α)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos hb0 hb_top).ne'
          (ENNReal.rpow_ne_top_of_nonneg hα.le hb_top), mul_one]
    _ ≤ M ^ α * (b ^ α)⁻¹ := by gcongr

/-- Measure-preserving Lipschitz homeomorphism composition bound for `gagliardoEnergy`. -/
private lemma gagliardoEnergy_comp_homeomorph_le (Ψ : X ≃ₜ Y)
    (hmp : MeasurePreserving Ψ volume volume) (hdim : Module.finrank ℝ X = Module.finrank ℝ Y)
    {M : ℝ≥0} (hLip : LipschitzWith M Ψ) {p s : ℝ} (hp : 0 < p)
    (hα : 0 < (Module.finrank ℝ X : ℝ) + p * s) (U : Set Y) (v : Y → ℝ) :
    gagliardoEnergy p s (Ψ ⁻¹' U) (v ∘ Ψ) ≤
      (M : ℝ≥0∞) ^ ((Module.finrank ℝ X : ℝ) + p * s) * gagliardoEnergy p s U v := by
  set α : ℝ := (Module.finrank ℝ X : ℝ) + p * s
  have hme : MeasurableEmbedding Ψ := Ψ.toMeasurableEquiv.measurableEmbedding
  have hM_fin : (M : ℝ≥0∞) ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα.le ENNReal.coe_ne_top
  have hpt : ∀ x y : X,
      ‖v (Ψ x) - v (Ψ y)‖ₑ ^ p / ‖x - y‖ₑ ^ α ≤
        (M : ℝ≥0∞) ^ α * (‖v (Ψ x) - v (Ψ y)‖ₑ ^ p / ‖Ψ x - Ψ y‖ₑ ^ α) := by
    intro x y
    by_cases hxy : Ψ x = Ψ y
    · simp [hxy, ENNReal.zero_rpow_of_pos hp]
    · have hlip_xy : ‖Ψ x - Ψ y‖ₑ ≤ (M : ℝ≥0∞) * ‖x - y‖ₑ := by
        simpa only [eDist_eq_eNorm_sub] using hLip x y
      have hinv := inv_rpow_le_mul_inv_rpow hα
        (eNorm_pos.mpr (sub_ne_zero.mpr fun h ↦ hxy (congrArg Ψ h)))
        eNorm_ne_top (eNorm_pos.mpr (sub_ne_zero.mpr hxy)) eNorm_ne_top hlip_xy
      calc ‖v (Ψ x) - v (Ψ y)‖ₑ ^ p / ‖x - y‖ₑ ^ α
          = ‖v (Ψ x) - v (Ψ y)‖ₑ ^ p * (‖x - y‖ₑ ^ α)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖v (Ψ x) - v (Ψ y)‖ₑ ^ p * ((M : ℝ≥0∞) ^ α * (‖Ψ x - Ψ y‖ₑ ^ α)⁻¹) := by gcongr
        _ = (M : ℝ≥0∞) ^ α * (‖v (Ψ x) - v (Ψ y)‖ₑ ^ p / ‖Ψ x - Ψ y‖ₑ ^ α) := by
            rw [div_eq_mul_inv]; ring
  rw [gagliardoEnergy_def, gagliardoEnergy_def, ← hdim]
  have h1 : ∀ x : X, ∫⁻ y in Ψ ⁻¹' U, ‖v (Ψ x) - v (Ψ y)‖ₑ ^ p / ‖Ψ x - Ψ y‖ₑ ^ α ∂volume =
      ∫⁻ y in U, ‖v (Ψ x) - v y‖ₑ ^ p / ‖Ψ x - y‖ₑ ^ α ∂volume :=
    fun x ↦ hmp.setLIntegral_comp_preimage_emb hme
      (fun y ↦ ‖v (Ψ x) - v y‖ₑ ^ p / ‖Ψ x - y‖ₑ ^ α) U
  refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y).trans_eq ?_
  simp_rw [lintegral_const_mul' _ _ hM_fin, h1]
  congr 1
  exact hmp.setLIntegral_comp_preimage_emb hme
    (fun x ↦ ∫⁻ y in U, ‖v x - v y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume) U

private lemma memLp_comp_homeomorph (Ψ : X ≃ₜ Y) (hmp : MeasurePreserving Ψ volume volume)
    {q : ℝ≥0∞} {U : Set Y} {v : Y → ℝ} (hv : MemLp v q (volume.restrict U)) :
    MemLp (v ∘ Ψ) q (volume.restrict (Ψ ⁻¹' U)) :=
  hv.comp_measurePreserving (hmp.restrict_preimage_emb Ψ.toMeasurableEquiv.measurableEmbedding U)

private lemma memWsp_and_wspNorm_comp_affineIsometryEquiv (g : X ≃ᵃⁱ[ℝ] Y) {p s : ℝ} (hp : 0 < p)
    (hα : 0 < (Module.finrank ℝ X : ℝ) + p * s) {U : Set Y} {v : Y → ℝ} (hv : MemWsp p s U v) :
    MemWsp p s (g ⁻¹' U) (v ∘ g) ∧ wspNorm p s (g ⁻¹' U) (v ∘ g) = wspNorm p s U v := by
  have hdim : Module.finrank ℝ X = Module.finrank ℝ Y :=
    g.linearIsometryEquiv.toLinearEquiv.finrank_eq
  have hle1 := gagliardoEnergy_comp_homeomorph_le g.toHomeomorph g.measurePreserving hdim
    g.isometry.lipschitzWith hp hα U v
  have hle2 := gagliardoEnergy_comp_homeomorph_le g.symm.toHomeomorph g.symm.measurePreserving
    hdim.symm g.symm.isometry.lipschitzWith hp (hdim ▸ hα) (g ⁻¹' U) (v ∘ g)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle1 hle2
  have hpre : g.symm.toHomeomorph ⁻¹' (g ⁻¹' U) = U := by ext y; simp
  have hcomp : (v ∘ g) ∘ g.symm.toHomeomorph = v := by ext y; simp
  rw [hpre, hcomp] at hle2
  have hen_eq : gagliardoEnergy p s (g ⁻¹' U) (v ∘ g) = gagliardoEnergy p s U v :=
    le_antisymm hle1 hle2
  refine ⟨(memWsp_iff _ _ _ _).mpr ⟨memLp_comp_homeomorph g.toHomeomorph g.measurePreserving
    hv.memLp, hen_eq ▸ hv.gagliardoEnergy_ne_top⟩, ?_⟩
  rw [wspNorm_def, wspNorm_def, hen_eq]
  congr 3
  exact g.measurePreserving.setLIntegral_comp_preimage_emb
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y ↦ ‖v y‖ₑ ^ p) U

private lemma setLIntegral_compl_closedBall_lt_top [Nontrivial X] {r α : ℝ} (hr : 0 < r)
    (hα : 0 < α) :
    ∫⁻ z in (closedBall (0 : X) r)ᶜ,
      ‖z‖ₑ ^ (-((Module.finrank ℝ X : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun z : X ↦ ‖z‖ ^ (-((Module.finrank ℝ X : ℝ) + α)))
      (closedBall (0 : X) r)ᶜ (volume : Measure X) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := X) (mu := volume) hr).mpr (by linarith)
  have hof : ∫⁻ z in (closedBall (0 : X) r)ᶜ,
      ENNReal.ofReal (‖z‖ ^ (-((Module.finrank ℝ X : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hof
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
  have hz0 : 0 < ‖z‖ := hr.trans (by simpa [mem_closedBall_zero_iff] using hz)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]

private lemma setLIntegral_compl_closedBall_sub_eq (x : X) (r β : ℝ) :
    ∫⁻ y in (closedBall x r)ᶜ, ‖x - y‖ₑ ^ β ∂volume =
      ∫⁻ z in (closedBall (0 : X) r)ᶜ, ‖z‖ₑ ^ β ∂volume := by
  let g : X ≃ᵃⁱ[ℝ] X := AffineIsometryEquiv.constVAdd ℝ X (-x)
  have hgx : ∀ y : X, g y = y - x := fun y ↦ by
    change -x + y = y - x; rw [add_comm, ← sub_eq_add_neg]
  have hpre : g ⁻¹' (closedBall (0 : X) r)ᶜ = (closedBall x r)ᶜ := by
    ext y; simp [hgx, mem_closedBall, dist_eq_norm]
  rw [← hpre, ← g.measurePreserving.setLIntegral_comp_preimage_emb
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z ↦ ‖z‖ₑ ^ β) (closedBall (0 : X) r)ᶜ]
  refine lintegral_congr fun y ↦ ?_
  rw [hgx, ← ofReal_norm, ← ofReal_norm, norm_sub_rev]

/-- Smooth compactly supported cutoff multiplication preserves `MemWsp` with a uniform norm
bound. -/
private lemma exists_cutoff_mul_memWsp_and_wspNorm_le [Nontrivial X] {p s : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) (hs1 : s < 1) {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ (U : Set X) {u : X → ℝ}, MemWsp p s U u →
      MemWsp p s U (ψ * u) ∧ wspNorm p s U (ψ * u) ≤ C_ψ * wspNorm p s U u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨K_lip, hHold, hB⟩ :=
    (hψ.of_le (by simp) : ContDiff ℝ 1 ψ).exists_holderWith_and_norm_le_of_hasCompactSupport
      hcpt (le_rfl : (1 : ℝ≥0) ≤ 1)
  have hLip : LipschitzWith K_lip ψ := holderWith_one.mp hHold
  set B : ℝ := (K_lip : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hψ_le : ∀ x, |ψ x| ≤ B := fun x ↦
    (Real.norm_eq_abs _ ▸ hB x).trans (by dsimp only [B]; linarith)
  have hψ_enorm : ∀ x, ‖ψ x‖ₑ ^ p ≤ ENNReal.ofReal (B ^ p) := fun x ↦ by
    rw [← ENNReal.ofReal_rpow_of_pos hB_pos, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hψ_le x)) hp0.le
  set n : ℝ := (Module.finrank ℝ X : ℝ)
  set α : ℝ := n + p * s
  have hexp_near : -n < p - α := by dsimp only [α]; nlinarith
  set I_near : ℝ≥0∞ :=
    ENNReal.ofReal ((Module.finrank ℝ X : ℝ) * (volume : Measure X).real (ball (0 : X) 1) *
      ((1 : ℝ) ^ ((Module.finrank ℝ X : ℝ) + (p - α)) /
        ((Module.finrank ℝ X : ℝ) + (p - α))))
  set I_far : ℝ≥0∞ := ∫⁻ z in (closedBall (0 : X) 1)ᶜ, ‖z‖ₑ ^ (-α) ∂volume
  have hI_far_lt : I_far < ⊤ := setLIntegral_compl_closedBall_lt_top zero_lt_one (mul_pos hp0 hs0)
  set C_ker : ℝ≥0∞ := (K_lip : ℝ≥0∞) ^ p * I_near + ENNReal.ofReal (2 * B) ^ p * I_far
  have hC_ker_fin : C_ker ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top,
     ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      hI_far_lt.ne⟩
  have h_yint : ∀ (U : Set X) (x : X),
      ∫⁻ y in U, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤ C_ker := by
    intro U x
    have hmono : ∫⁻ y in U, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤
        ∫⁻ y in closedBall x 1, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume +
        ∫⁻ y in (closedBall x 1)ᶜ, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume :=
      (lintegral_mono_set (subset_univ U)).trans
        ((union_compl_self (closedBall x 1)) ▸ lintegral_union_le _ _ _)
    have hnear : ∫⁻ y in closedBall x 1, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤
        (K_lip : ℝ≥0∞) ^ p * I_near := by
      have hpt : ∀ y, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ≤
          (K_lip : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) := by
        intro y
        by_cases hxy : x = y
        · simp [hxy, ENNReal.zero_rpow_of_pos hp0]
        · have hd0 : 0 < ‖x - y‖ₑ := eNorm_pos.mpr (sub_ne_zero.mpr hxy)
          have hlip_y : ‖ψ x - ψ y‖ₑ ≤ (K_lip : ℝ≥0∞) * ‖x - y‖ₑ := by
            simpa only [eDist_eq_eNorm_sub] using hLip x y
          calc ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α
              ≤ ((K_lip : ℝ≥0∞) * ‖x - y‖ₑ) ^ p / ‖x - y‖ₑ ^ α := by gcongr
            _ = (K_lip : ℝ≥0∞) ^ p * ‖x - y‖ₑ ^ (p - α) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, mul_assoc,
                  ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hd0.ne' eNorm_ne_top,
                  ← sub_eq_add_neg]
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top),
        setLIntegral_closedBall_enorm_sub_rpow hexp_near zero_le_one x]
    have hfar : ∫⁻ y in (closedBall x 1)ᶜ, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤
        ENNReal.ofReal (2 * B) ^ p * I_far := by
      have hpt : ∀ y, ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α ≤
          ENNReal.ofReal (2 * B) ^ p * ‖x - y‖ₑ ^ (-α) := by
        intro y
        have hbd : ‖ψ x - ψ y‖ₑ ≤ ENNReal.ofReal (2 * B) := by
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by linarith [hψ_le x, hψ_le y]))
        exact (ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hbd hp0.le) _).trans_eq
          (by rw [div_eq_mul_inv, ENNReal.rpow_neg])
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
        setLIntegral_compl_closedBall_sub_eq x 1 (-α)]
    exact hmono.trans (add_le_add hnear hfar)
  set K_tot : ℝ := B ^ p + (2 : ℝ) ^ p * B ^ p + (2 : ℝ) ^ p * C_ker.toReal + 1
  have hK_tot_pos : 0 < K_tot := by positivity
  refine ⟨K_tot ^ (1 / p), by positivity, fun U {u} hu ↦ ?_⟩
  have hlp_u_fin : ∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume ≠ ⊤ :=
    lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp
  have hlp_mul : ∫⁻ x in U, ‖(ψ * u) x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (B ^ p) * ∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume := by
    refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    simp only [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact mul_le_mul_left (hψ_enorm x) _
  have hmemLp_mul : MemLp (ψ * u) (ENNReal.ofReal p) (volume.restrict U) :=
    memLp_of_aestronglyMeasurable_and_lintegral_ne_top hp0
      (hψ.continuous.aestronglyMeasurable.mul hu.memLp.aestronglyMeasurable)
      (hlp_mul.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlp_u_fin.lt_top)).ne
  have hen_mul : gagliardoEnergy p s U (ψ * u) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) * gagliardoEnergy p s U u +
        ENNReal.ofReal ((2 : ℝ) ^ p * C_ker.toReal) * ∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume := by
    have hpt_xy : ∀ x y : X,
        ‖(ψ * u) x - (ψ * u) y‖ₑ ^ p / ‖x - y‖ₑ ^ α ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) * (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α) +
            ((2 : ℝ≥0∞) ^ p * ‖u x‖ₑ ^ p) * (‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α) := by
      intro x y
      have hdecomp : (ψ * u) x - (ψ * u) y = ψ y * (u x - u y) + u x * (ψ x - ψ y) := by
        simp [Pi.mul_apply]; ring
      have h2B : (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (B ^ p) =
          ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      have hnum : ‖(ψ * u) x - (ψ * u) y‖ₑ ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) * ‖u x - u y‖ₑ ^ p +
            ((2 : ℝ≥0∞) ^ p * ‖u x‖ₑ ^ p) * ‖ψ x - ψ y‖ₑ ^ p := by
        rw [hdecomp]
        refine (enorm_add_rpow_le_two hp0.le _ _).trans ?_
        simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (h2B ▸ mul_le_mul_left (mul_le_mul_right (hψ_enorm y) _) _) le_rfl
      simp only [div_eq_mul_inv]
      exact (mul_le_mul_left hnum _).trans_eq (by ring)
    have h_inner : ∀ x : X,
        ∫⁻ y in U, ‖(ψ * u) x - (ψ * u) y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) *
              (∫⁻ y in U, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α ∂volume) +
            ENNReal.ofReal ((2 : ℝ) ^ p * C_ker.toReal) * ‖u x‖ₑ ^ p := by
      intro x
      have h_m2 : Measurable fun y : X ↦ ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α :=
        ((measurable_const.sub hψ.continuous.measurable).eNorm.pow_const p).div
          ((measurable_const.sub measurable_id).eNorm.pow_const α)
      refine (lintegral_mono (hpt_xy x)).trans ?_
      rw [lintegral_add_right _ (h_m2.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ h_m2]
      refine add_le_add le_rfl ((mul_le_mul_right (h_yint U x) _).trans_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hC_ker_fin]
      ring
    rw [gagliardoEnergy_def]
    refine (lintegral_mono h_inner).trans_eq ?_
    rw [lintegral_add_right' _ ((hu.memLp.aestronglyMeasurable.eNorm.pow_const p).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gagliardoEnergy_def]
  have hmemWsp_mul : MemWsp p s U (ψ * u) := (memWsp_iff _ _ _ _).mpr
    ⟨hmemLp_mul, (hen_mul.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.gagliardoEnergy_ne_top.lt_top,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlp_u_fin.lt_top⟩)).ne⟩
  refine ⟨hmemWsp_mul, wspNorm_le_of_sum_le hp0 hK_tot_pos.le hu ?_⟩
  have hle_lp : ENNReal.ofReal (B ^ p) + ENNReal.ofReal ((2 : ℝ) ^ p * C_ker.toReal) ≤
      ENNReal.ofReal K_tot := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (by dsimp only [K_tot]; linarith [show 0 ≤ (2 : ℝ) ^ p * B ^ p by positivity])
  have hle_en : ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) ≤ ENNReal.ofReal K_tot :=
    ENNReal.ofReal_le_ofReal (by
      dsimp only [K_tot]
      linarith [show 0 ≤ B ^ p by positivity, show 0 ≤ (2 : ℝ) ^ p * C_ker.toReal by positivity])
  calc ∫⁻ x in U, ‖(ψ * u) x‖ₑ ^ p ∂volume + gagliardoEnergy p s U (ψ * u)
      ≤ (ENNReal.ofReal (B ^ p) + ENNReal.ofReal ((2 : ℝ) ^ p * C_ker.toReal)) *
            ∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume +
          ENNReal.ofReal ((2 : ℝ) ^ p * B ^ p) * gagliardoEnergy p s U u :=
        (add_le_add hlp_mul hen_mul).trans_eq (by ring)
    _ ≤ ENNReal.ofReal K_tot * ∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume +
          ENNReal.ofReal K_tot * gagliardoEnergy p s U u := by gcongr
    _ = ENNReal.ofReal K_tot *
          (∫⁻ x in U, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s U u) := by rw [mul_add]

/-- Zero-extension from `W` to `U` (`W ⊆ U`) when `S` is separated from `U \ W` by `δ > 0`. -/
private lemma exists_zeroExtend_memWsp_and_wspNorm_le [Nontrivial X] {p s : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) {W U S : Set X} (hW_meas : MeasurableSet W) (hU_meas : MeasurableSet U)
    (hS_meas : MeasurableSet S) (hWU : W ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ U \ W, δ ≤ ‖x - y‖) :
    ∃ C_ext : ℝ, 0 < C_ext ∧ ∀ {w : X → ℝ},
      MemWsp p s W w → (∀ x ∈ U, x ∉ W ∩ S → w x = 0) →
        MemWsp p s U w ∧ wspNorm p s U w ≤ C_ext * wspNorm p s W w := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set α : ℝ := (Module.finrank ℝ X : ℝ) + p * s
  set J_δ : ℝ≥0∞ := ∫⁻ z in (closedBall (0 : X) (δ / 2))ᶜ, ‖z‖ₑ ^ (-α) ∂volume
  have hJ_lt : J_δ < ⊤ := setLIntegral_compl_closedBall_lt_top (half_pos hδ) (mul_pos hp0 hs0)
  set K_tot : ℝ := 1 + 2 * J_δ.toReal
  have hK_pos : 0 < K_tot := by positivity
  refine ⟨K_tot ^ (1 / p), by positivity, fun {w} hw hzero ↦ ?_⟩
  have hUW_meas : MeasurableSet (U \ W) := hU_meas.diff hW_meas
  have hdisj : Disjoint W (U \ W) := disjoint_sdiff_self_right
  have hU_union : W ∪ (U \ W) = U := Set.union_sdiff_cancel hWU
  let w₀ : X → ℝ := (W ∩ S).indicator (hw.memLp.aestronglyMeasurable.mk w)
  have hw₀_sm : StronglyMeasurable w₀ :=
    hw.memLp.aestronglyMeasurable.stronglyMeasurable_mk.indicator (hW_meas.inter hS_meas)
  have hw_ae_W : w =ᵐ[volume.restrict W] w₀ := by
    filter_upwards [hw.memLp.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem hW_meas] with x hx hxW
    dsimp only [w₀]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem (⟨hxW, hxS⟩ : x ∈ W ∩ S), ← hx]
    · have hxWS : x ∉ W ∩ S := fun h ↦ hxS h.2
      rw [hzero x (hWU hxW) hxWS, indicator_of_notMem hxWS]
  have hw_eq_UW : ∀ x ∈ U \ W, w x = 0 ∧ w₀ x = 0 := fun x hx ↦
    ⟨hzero x hx.1 (fun h ↦ hx.2 h.1), by
      dsimp only [w₀]
      exact indicator_of_notMem (fun h : x ∈ W ∩ S ↦ hx.2 h.1) _⟩
  have hw_ae_U : w =ᵐ[volume.restrict U] w₀ := by
    rw [← hU_union, Filter.EventuallyEq, ae_restrict_union_iff]
    refine ⟨hw_ae_W, (ae_restrict_mem hUW_meas).mono fun x hx ↦ ?_⟩
    rw [(hw_eq_UW x hx).1, (hw_eq_UW x hx).2]
  have hlp_eq : ∫⁻ x in U, ‖w x‖ₑ ^ p ∂volume = ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume := by
    rw [← hU_union, lintegral_union hUW_meas hdisj]
    have h0 : ∫⁻ x in U \ W, ‖w x‖ₑ ^ p ∂volume = 0 := by
      rw [setLIntegral_congr_fun hUW_meas (g := fun _ ↦ 0) fun x hx ↦ by
        simp [(hw_eq_UW x hx).1, ENNReal.zero_rpow_of_pos hp0], lintegral_zero]
    rw [h0, add_zero]
  have hmemLp_U : MemLp w (ENNReal.ofReal p) (volume.restrict U) :=
    memLp_of_aestronglyMeasurable_and_lintegral_ne_top hp0
      (hw₀_sm.aestronglyMeasurable.congr hw_ae_U.symm)
      (hlp_eq ▸ lintegral_enorm_rpow_ne_top_of_memLp hp0 hw.memLp)
  set F_ker : X → X → ℝ≥0∞ := fun x y ↦ ‖w₀ x - w₀ y‖ₑ ^ p / ‖x - y‖ₑ ^ α
  have hF_meas : Measurable (Function.uncurry F_ker) :=
    (((hw₀_sm.measurable.comp measurable_fst).sub
      (hw₀_sm.measurable.comp measurable_snd)).eNorm.pow_const p).div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const α)
  have hcross_bound : ∫⁻ x in W, ∫⁻ y in U \ W, F_ker x y ∂volume ∂volume ≤
      J_δ * ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume := by
    have hinner : ∀ x ∈ W, ∫⁻ y in U \ W, F_ker x y ∂volume ≤ ‖w₀ x‖ₑ ^ p * J_δ := by
      intro x hxW
      by_cases hxS : x ∈ S
      · have hsub_ball : U \ W ⊆ (closedBall x (δ / 2))ᶜ := fun y hy hy_cb ↦ by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hy_cb
          linarith [hsep x hxS y hy]
        calc ∫⁻ y in U \ W, F_ker x y ∂volume
            = ∫⁻ y in U \ W, ‖w₀ x‖ₑ ^ p * ‖x - y‖ₑ ^ (-α) ∂volume :=
              setLIntegral_congr_fun hUW_meas fun y hy ↦ by
                simp [F_ker, (hw_eq_UW y hy).2, div_eq_mul_inv, ENNReal.rpow_neg]
          _ ≤ ∫⁻ y in (closedBall x (δ / 2))ᶜ, ‖w₀ x‖ₑ ^ p * ‖x - y‖ₑ ^ (-α) ∂volume :=
              lintegral_mono_set hsub_ball
          _ = ‖w₀ x‖ₑ ^ p * J_δ := by
              rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
                setLIntegral_compl_closedBall_sub_eq x (δ / 2) (-α)]
      · have hx0 : w₀ x = 0 := by
          dsimp only [w₀]
          exact indicator_of_notMem (fun h : x ∈ W ∩ S ↦ hxS h.2) _
        rw [setLIntegral_congr_fun hUW_meas (g := fun _ ↦ 0) fun y hy ↦ by
          simp [F_ker, hx0, (hw_eq_UW y hy).2, ENNReal.zero_rpow_of_pos hp0], lintegral_zero]
        exact bot_le
    refine (setLIntegral_mono' hW_meas hinner).trans_eq ?_
    simp_rw [mul_comm _ J_δ]
    rw [lintegral_const_mul J_δ (hw₀_sm.measurable.eNorm.pow_const p)]
    congr 1; exact lintegral_congr_ae (hw_ae_W.symm.mono fun x hx ↦ by simp [hx])
  have hcross_symm : ∫⁻ x in U \ W, ∫⁻ y in W, F_ker x y ∂volume ∂volume =
      ∫⁻ x in W, ∫⁻ y in U \ W, F_ker x y ∂volume ∂volume := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun hW_meas fun y _ ↦
      setLIntegral_congr_fun hUW_meas fun x _ ↦ ?_
    have h1 : ‖w₀ x - w₀ y‖ₑ = ‖w₀ y - w₀ x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    have h2 : ‖x - y‖ₑ = ‖y - x‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    simp [F_ker, h1, h2]
  have hzero_quad : ∫⁻ x in U \ W, ∫⁻ y in U \ W, F_ker x y ∂volume ∂volume = 0 := by
    rw [setLIntegral_congr_fun hUW_meas (g := fun _ ↦ 0) fun x hx ↦ by
      rw [setLIntegral_congr_fun hUW_meas (g := fun _ ↦ 0) fun y hy ↦ by
        simp [F_ker, (hw_eq_UW x hx).2, (hw_eq_UW y hy).2, ENNReal.zero_rpow_of_pos hp0],
        lintegral_zero], lintegral_zero]
  have hen_U : gagliardoEnergy p s U w ≤
      gagliardoEnergy p s W w + (2 * J_δ) * ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume := by
    rw [gagliardoEnergy_congr_ae hw_ae_U, gagliardoEnergy_congr_ae hw_ae_W,
      gagliardoEnergy_def, ← hU_union, lintegral_union hUW_meas hdisj]
    have hsplit_in : ∀ S_out : Set X,
        ∫⁻ x in S_out, ∫⁻ y in W ∪ (U \ W), F_ker x y ∂volume ∂volume =
          ∫⁻ x in S_out, ∫⁻ y in W, F_ker x y ∂volume ∂volume +
            ∫⁻ x in S_out, ∫⁻ y in U \ W, F_ker x y ∂volume ∂volume := fun S_out ↦ by
      simp_rw [lintegral_union hUW_meas hdisj]
      exact lintegral_add_left hF_meas.lintegral_prod_right' _
    change ∫⁻ x in W, ∫⁻ y in W ∪ (U \ W), F_ker x y ∂volume ∂volume +
        ∫⁻ x in U \ W, ∫⁻ y in W ∪ (U \ W), F_ker x y ∂volume ∂volume ≤ _
    rw [hsplit_in W, hsplit_in (U \ W), hcross_symm, hzero_quad, add_zero, ← gagliardoEnergy_def]
    exact (add_le_add (add_le_add le_rfl hcross_bound) hcross_bound).trans_eq (by ring)
  have hlp_W_fin : ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume ≠ ⊤ :=
    lintegral_enorm_rpow_ne_top_of_memLp hp0 hw.memLp
  have hen_U_fin : gagliardoEnergy p s U w ≠ ⊤ :=
    (hen_U.trans_lt (ENNReal.add_lt_top.mpr
      ⟨hw.gagliardoEnergy_ne_top.lt_top,
       ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hJ_lt) hlp_W_fin.lt_top⟩)).ne
  refine ⟨(memWsp_iff _ _ _ _).mpr ⟨hmemLp_U, hen_U_fin⟩,
    wspNorm_le_of_sum_le hp0 hK_pos.le hw ?_⟩
  have h1_le : (1 : ℝ≥0∞) + 2 * J_δ = ENNReal.ofReal K_tot := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hJ_lt.ne]
  have h1_en : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K_tot := h1_le ▸ le_self_add
  calc ∫⁻ x in U, ‖w x‖ₑ ^ p ∂volume + gagliardoEnergy p s U w
      ≤ (1 + 2 * J_δ) * ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume + 1 * gagliardoEnergy p s W w :=
        (add_le_add hlp_eq.le hen_U).trans_eq (by ring)
    _ ≤ ENNReal.ofReal K_tot * ∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume +
          ENNReal.ofReal K_tot * gagliardoEnergy p s W w := by rw [h1_le]; gcongr
    _ = ENNReal.ofReal K_tot *
          (∫⁻ x in W, ‖w x‖ₑ ^ p ∂volume + gagliardoEnergy p s W w) := by rw [mul_add]

end NormSpaceHelpers

section ModelSpaceReflection

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]

/-- Even reflection across `{z | z.fst = 0}` in `WithLp 2 (ℝ × E₀)`. -/
private def evenReflect (v : WithLp 2 (ℝ × E₀) → ℝ) (z : WithLp 2 (ℝ × E₀)) : ℝ :=
  if 0 < z.fst then v z else if z.fst < 0 then v (normalLinearReflection E₀ z) else 0

omit [MeasurableSpace E₀] [BorelSpace E₀] in
private lemma norm_sub_le_norm_sub_normalLinearReflection {z w : WithLp 2 (ℝ × E₀)}
    (hz : 0 < z.fst) (hw : 0 < w.fst) :
    ‖z - w‖ ≤ ‖z - normalLinearReflection E₀ w‖ := by
  have hsq : ‖z - w‖ ^ 2 ≤ ‖z - normalLinearReflection E₀ w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, normalLinearReflection_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg (z - w), norm_nonneg (z - normalLinearReflection E₀ w)]

private lemma evenReflect_memWsp_and_bounds {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    {v : WithLp 2 (ℝ × E₀) → ℝ}
    (hv : MemWsp p s {z : WithLp 2 (ℝ × E₀) | 0 < z.fst} v) :
    (∀ z : WithLp 2 (ℝ × E₀), 0 < z.fst → evenReflect v z = v z) ∧
      MemWsp p s Set.univ (evenReflect v) ∧
      ∫⁻ z, ‖evenReflect v z‖ₑ ^ p ∂volume =
        2 * ∫⁻ z in {z : WithLp 2 (ℝ × E₀) | 0 < z.fst}, ‖v z‖ₑ ^ p ∂volume ∧
      gagliardoEnergy p s Set.univ (evenReflect v) ≤
        4 * gagliardoEnergy p s {z : WithLp 2 (ℝ × E₀) | 0 < z.fst} v := by
  set H : Set (WithLp 2 (ℝ × E₀)) := {z | 0 < z.fst}
  set Hn : Set (WithLp 2 (ℝ × E₀)) := {z | z.fst < 0}
  set H0 : Set (WithLp 2 (ℝ × E₀)) := {z | z.fst = 0}
  set R : WithLp 2 (ℝ × E₀) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E₀) := normalLinearReflection E₀
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set α : ℝ := (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ) + p * s
  have hα : 0 < α := by positivity
  have hH_meas : MeasurableSet H :=
    (isOpen_lt continuous_const (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst).measurableSet
  have hHn_meas : MeasurableSet Hn :=
    (isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst continuous_const).measurableSet
  have hdisj : Disjoint H Hn := Set.disjoint_left.mpr fun _ (hz1 : 0 < _) (hz2 : _ < 0) ↦
    lt_asymm hz1 hz2
  have huniv_ae : (H ∪ Hn : Set (WithLp 2 (ℝ × E₀))) =ᵐ[volume] Set.univ := by
    have hH0_null : (volume : Measure (WithLp 2 (ℝ × E₀))) H0 = 0 :=
      Measure.addHaar_setOf_fst_eq (volume : Measure (WithLp 2 (ℝ × E₀))) 0
    have huniv_diff : (Set.univ : Set (WithLp 2 (ℝ × E₀))) \ (H ∪ Hn) = H0 := by
      ext z
      simp only [H, Hn, H0, Set.mem_sdiff, mem_univ, true_and, mem_union, Set.mem_ofPred_eq,
        not_or, not_lt]
      exact antisymm_iff
    rw [ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr (subset_univ _), measure_empty],
      by simp [huniv_diff, hH0_null]⟩
  have hR_pre : R ⁻¹' H = Hn := by ext z; simp [R, H, Hn]
  have hR_mp : MeasurePreserving R volume volume := R.measurePreserving
  have hR_emb : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have heq_H : ∀ w_fn : WithLp 2 (ℝ × E₀) → ℝ, ∀ z ∈ H, evenReflect w_fn z = w_fn z :=
    fun w_fn z (hz : 0 < z.fst) ↦ by simp [evenReflect, hz]
  have heq_Hn : ∀ w_fn : WithLp 2 (ℝ × E₀) → ℝ, ∀ z ∈ Hn, evenReflect w_fn z = w_fn (R z) :=
    fun w_fn z (hz : z.fst < 0) ↦ by simp [evenReflect, R, not_lt.mpr hz.le, hz]
  have split_lintegral : ∀ f : WithLp 2 (ℝ × E₀) → ℝ≥0∞,
      ∫⁻ z, f z ∂volume = ∫⁻ z in H, f z ∂volume + ∫⁻ z in Hn, f z ∂volume := fun f ↦ by
    rw [← setLIntegral_univ, ← setLIntegral_congr huniv_ae, lintegral_union hHn_meas hdisj]
  have hlp_eq : ∫⁻ z, ‖evenReflect v z‖ₑ ^ p ∂volume = 2 * ∫⁻ z in H, ‖v z‖ₑ ^ p ∂volume := by
    rw [split_lintegral]
    have h1 : ∫⁻ z in H, ‖evenReflect v z‖ₑ ^ p ∂volume = ∫⁻ z in H, ‖v z‖ₑ ^ p ∂volume :=
      setLIntegral_congr_fun hH_meas fun z hz ↦ by simp [heq_H v z hz]
    have h2 : ∫⁻ z in Hn, ‖evenReflect v z‖ₑ ^ p ∂volume = ∫⁻ z in H, ‖v z‖ₑ ^ p ∂volume := by
      have hc : ∫⁻ z in Hn, ‖evenReflect v z‖ₑ ^ p ∂volume =
          ∫⁻ z in R ⁻¹' H, ‖v (R z)‖ₑ ^ p ∂volume := by
        rw [hR_pre]
        exact setLIntegral_congr_fun hHn_meas fun z hz ↦ by simp [heq_Hn v z hz]
      rw [hc]
      exact hR_mp.setLIntegral_comp_preimage_emb hR_emb (fun z ↦ ‖v z‖ₑ ^ p) H
    rw [h1, h2, two_mul]
  let v₀ : WithLp 2 (ℝ × E₀) → ℝ := hv.memLp.aestronglyMeasurable.mk v
  have hv₀_sm : StronglyMeasurable v₀ := hv.memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hv₀_ae : v =ᵐ[volume.restrict H] v₀ := hv.memLp.aestronglyMeasurable.ae_eq_mk
  have hsm_v₀ : StronglyMeasurable (evenReflect v₀) :=
    StronglyMeasurable.ite hH_meas hv₀_sm
      (StronglyMeasurable.ite hHn_meas (hv₀_sm.comp_measurable R.continuous.measurable)
        stronglyMeasurable_const)
  have hae_eq : evenReflect v =ᵐ[volume] evenReflect v₀ := by
    have hae_H : ∀ᵐ z ∂volume, z ∈ H → evenReflect v z = evenReflect v₀ z := by
      rw [← ae_restrict_iff' hH_meas]
      filter_upwards [hv₀_ae, ae_restrict_mem hH_meas] with z hz hzH
      rw [heq_H v z hzH, heq_H v₀ z hzH, hz]
    have hae_Hn : ∀ᵐ z ∂volume, z ∈ Hn → evenReflect v z = evenReflect v₀ z := by
      rw [← ae_restrict_iff' hHn_meas]
      have hpull : (v ∘ R) =ᵐ[volume.restrict Hn] (v₀ ∘ R) := by
        rw [← hR_pre]
        exact (hR_mp.restrict_preimage_emb hR_emb H).quasiMeasurePreserving.ae_eq_comp hv₀_ae
      filter_upwards [hpull, ae_restrict_mem hHn_meas] with z hz hzHn
      rw [heq_Hn v z hzHn, heq_Hn v₀ z hzHn]; exact hz
    have hae_H0 : ∀ᵐ z ∂volume, z ∉ H0 := by
      rw [ae_iff]
      simpa [H0] using Measure.addHaar_setOf_fst_eq (volume : Measure (WithLp 2 (ℝ × E₀))) 0
    filter_upwards [hae_H, hae_Hn, hae_H0] with z h1 h2 h3
    rcases lt_trichotomy 0 z.fst with hz | hz | hz
    · exact h1 hz
    · exact False.elim (h3 hz.symm)
    · exact h2 hz
  have hmemLp_univ : MemLp (evenReflect v) (ENNReal.ofReal p) (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using memLp_of_aestronglyMeasurable_and_lintegral_ne_top hp0
      (hsm_v₀.aestronglyMeasurable.congr hae_eq.symm)
      (hlp_eq ▸ ENNReal.mul_ne_top (by simp) (lintegral_enorm_rpow_ne_top_of_memLp hp0 hv.memLp))
  set K₀ : WithLp 2 (ℝ × E₀) → WithLp 2 (ℝ × E₀) → ℝ≥0∞ :=
    fun z w ↦ ‖evenReflect v₀ z - evenReflect v₀ w‖ₑ ^ p / ‖z - w‖ₑ ^ α
  have hK₀_meas : Measurable (Function.uncurry K₀) :=
    (((hsm_v₀.measurable.comp measurable_fst).sub
      (hsm_v₀.measurable.comp measurable_snd)).eNorm.pow_const p).div
      ((measurable_fst.sub measurable_snd).eNorm.pow_const α)
  have hen_split : gagliardoEnergy p s Set.univ (evenReflect v₀) =
      (∫⁻ z in H, ∫⁻ w in H, K₀ z w ∂volume ∂volume +
       ∫⁻ z in H, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume) +
      (∫⁻ z in Hn, ∫⁻ w in H, K₀ z w ∂volume ∂volume +
       ∫⁻ z in Hn, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume) := by
    rw [gagliardoEnergy_def, setLIntegral_univ, split_lintegral]
    congr 1 <;>
    · simp_rw [setLIntegral_univ, split_lintegral]
      exact lintegral_add_left hK₀_meas.lintegral_prod_right' _
  have hQ1 : ∫⁻ z in H, ∫⁻ w in H, K₀ z w ∂volume ∂volume = gagliardoEnergy p s H v₀ := by
    rw [gagliardoEnergy_def]
    exact setLIntegral_congr_fun hH_meas fun z hz ↦
      setLIntegral_congr_fun hH_meas fun w hw ↦ by
        dsimp only [K₀, α]; rw [heq_H v₀ z hz, heq_H v₀ w hw]
  have hQ4 : ∫⁻ z in Hn, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume = gagliardoEnergy p s H v₀ := by
    have hcongr : ∫⁻ z in Hn, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume =
        ∫⁻ z in R ⁻¹' H, ∫⁻ w in R ⁻¹' H,
          ‖v₀ (R z) - v₀ (R w)‖ₑ ^ p / ‖R z - R w‖ₑ ^ α ∂volume ∂volume := by
      rw [hR_pre]
      refine setLIntegral_congr_fun hHn_meas fun z hz ↦
        setLIntegral_congr_fun hHn_meas fun w hw ↦ ?_
      have hnorm : ‖z - w‖ₑ = ‖R z - R w‖ₑ := by
        rw [← map_sub, ← ofReal_norm, ← ofReal_norm, R.norm_map]
      dsimp only [K₀]; rw [heq_Hn v₀ z hz, heq_Hn v₀ w hw, hnorm]
    rw [hcongr, gagliardoEnergy_def]
    have hinner : ∀ z : WithLp 2 (ℝ × E₀),
        ∫⁻ w in R ⁻¹' H, ‖v₀ (R z) - v₀ (R w)‖ₑ ^ p / ‖R z - R w‖ₑ ^ α ∂volume =
          ∫⁻ w in H, ‖v₀ (R z) - v₀ w‖ₑ ^ p / ‖R z - w‖ₑ ^ α ∂volume :=
      fun z ↦ hR_mp.setLIntegral_comp_preimage_emb hR_emb
        (fun w ↦ ‖v₀ (R z) - v₀ w‖ₑ ^ p / ‖R z - w‖ₑ ^ α) H
    simp_rw [hinner]
    exact hR_mp.setLIntegral_comp_preimage_emb hR_emb
      (fun z ↦ ∫⁻ w in H, ‖v₀ z - v₀ w‖ₑ ^ p / ‖z - w‖ₑ ^ α ∂volume) H
  have hQ2 : ∫⁻ z in H, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume ≤ gagliardoEnergy p s H v₀ := by
    have hcongr : ∫⁻ z in H, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume =
        ∫⁻ z in H, ∫⁻ w in H, ‖v₀ z - v₀ w‖ₑ ^ p / ‖z - R w‖ₑ ^ α ∂volume ∂volume := by
      refine setLIntegral_congr_fun hH_meas fun z hz ↦ ?_
      have hinner : ∫⁻ w in Hn, K₀ z w ∂volume =
          ∫⁻ w in R ⁻¹' H, ‖v₀ z - v₀ (R w)‖ₑ ^ p / ‖z - R (R w)‖ₑ ^ α ∂volume := by
        rw [hR_pre]
        refine setLIntegral_congr_fun hHn_meas fun w hw ↦ ?_
        dsimp only [K₀]
        rw [heq_H v₀ z hz, heq_Hn v₀ w hw, normalLinearReflection_normalLinearReflection]
      rw [hinner]
      exact hR_mp.setLIntegral_comp_preimage_emb hR_emb
        (fun w ↦ ‖v₀ z - v₀ w‖ₑ ^ p / ‖z - R w‖ₑ ^ α) H
    rw [hcongr, gagliardoEnergy_def]
    refine setLIntegral_mono' hH_meas fun z hz ↦ setLIntegral_mono' hH_meas fun w hw ↦ ?_
    change 0 < z.fst at hz; change 0 < w.fst at hw
    by_cases hvw : v₀ z = v₀ w
    · simp [hvw, ENNReal.zero_rpow_of_pos hp0]
    · have hzw : z ≠ w := fun h ↦ hvw (congrArg v₀ h)
      have hzRw : z ≠ R w := fun h ↦ by
        have hfst : z.fst = (R w).fst := congrArg WithLp.fst h
        simp only [R, normalLinearReflection_apply, WithLp.toLp_fst] at hfst
        linarith
      have hle_norm : ‖z - w‖ₑ ≤ 1 * ‖z - R w‖ₑ := by
        rw [one_mul, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_normalLinearReflection hz hw)
      have hinv := inv_rpow_le_mul_inv_rpow hα (eNorm_pos.mpr (sub_ne_zero.mpr hzRw))
        eNorm_ne_top (eNorm_pos.mpr (sub_ne_zero.mpr hzw)) eNorm_ne_top hle_norm
      rw [ENNReal.one_rpow, one_mul] at hinv
      dsimp only [α]; simp only [div_eq_mul_inv]; gcongr
  have hQ3 : ∫⁻ z in Hn, ∫⁻ w in H, K₀ z w ∂volume ∂volume =
      ∫⁻ z in H, ∫⁻ w in Hn, K₀ z w ∂volume ∂volume := by
    rw [lintegral_lintegral_swap hK₀_meas.aemeasurable]
    refine setLIntegral_congr_fun hH_meas fun w _ ↦ setLIntegral_congr_fun hHn_meas fun z _ ↦ ?_
    have h1 : ‖evenReflect v₀ z - evenReflect v₀ w‖ₑ =
        ‖evenReflect v₀ w - evenReflect v₀ z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    have h2 : ‖z - w‖ₑ = ‖w - z‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    dsimp only [K₀]; rw [h1, h2]
  have hen_le : gagliardoEnergy p s Set.univ (evenReflect v) ≤ 4 * gagliardoEnergy p s H v := by
    rw [gagliardoEnergy_congr_ae (by simpa [Measure.restrict_univ] using hae_eq),
      gagliardoEnergy_congr_ae hv₀_ae, hen_split, hQ3]
    exact (add_le_add (add_le_add hQ1.le hQ2) (add_le_add hQ2 hQ4.le)).trans_eq (by ring)
  have hen_fin : gagliardoEnergy p s Set.univ (evenReflect v) ≠ ⊤ :=
    (hen_le.trans_lt (ENNReal.mul_lt_top (by simp) hv.gagliardoEnergy_ne_top.lt_top)).ne
  exact ⟨fun z hz ↦ heq_H v z hz, (memWsp_iff _ _ _ _).mpr ⟨hmemLp_univ, hen_fin⟩, hlp_eq, hen_le⟩

/-- Reflection across a Lipschitz graph `φ : E₀ → ℝ` via graph flattening and even reflection. -/
private def epigraphReflect (φ : E₀ → ℝ) (hφ : Continuous φ)
    (w : WithLp 2 (ℝ × E₀) → ℝ) : WithLp 2 (ℝ × E₀) → ℝ :=
  evenReflect (w ∘ (graphFlattening φ hφ).symm) ∘ graphFlattening φ hφ

omit [MeasurableSpace E₀] [BorelSpace E₀] in
private lemma epigraphReflect_eq_of_gt {φ : E₀ → ℝ} (hφ : Continuous φ)
    (w : WithLp 2 (ℝ × E₀) → ℝ) {z : WithLp 2 (ℝ × E₀)} (hz : φ z.snd < z.fst) :
    epigraphReflect φ hφ w z = w z := by
  have hpos : 0 < (graphFlattening φ hφ z).fst := by simp [graphFlattening_apply, sub_pos, hz]
  dsimp only [epigraphReflect, Function.comp_apply, evenReflect]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, Homeomorph.symm_apply_apply]

omit [MeasurableSpace E₀] [BorelSpace E₀] in
private lemma epigraphReflect_eq_zero_of_notMem_normalCylinder {L : ℝ≥0} {φ : E₀ → ℝ}
    (h0 : φ 0 = 0) (hLip : LipschitzWith L φ) {a b : ℝ} {w : WithLp 2 (ℝ × E₀) → ℝ}
    (hw_supp : ∀ y, y ∉ normalCylinder (a - 2 * L * b) b → w y = 0)
    {z : WithLp 2 (ℝ × E₀)} (hz : z ∉ normalCylinder a b) (hb : 0 ≤ b) :
    epigraphReflect φ hLip.continuous w z = 0 := by
  have hsub : normalCylinder (E := E₀) (a - 2 * L * b) b ⊆ normalCylinder a b :=
    normalCylinder_mono (by nlinarith [L.coe_nonneg]) le_rfl
  dsimp only [epigraphReflect, Function.comp_apply, evenReflect]
  split_ifs with h1 h2
  · rw [Homeomorph.symm_apply_apply]
    exact hw_supp z fun hz' ↦ hz (hsub hz')
  · set y : WithLp 2 (ℝ × E₀) :=
      (graphFlattening φ hLip.continuous).symm
        (normalLinearReflection E₀ (graphFlattening φ hLip.continuous z))
    have hy_fst : y.fst = 2 * φ z.snd - z.fst := by
      simp [y, graphFlattening_apply, normalLinearReflection_apply, graphFlattening_symm_apply]
      ring
    have hy_snd : y.snd = z.snd := by
      simp [y, graphFlattening_apply, normalLinearReflection_apply, graphFlattening_symm_apply]
    refine hw_supp y fun hy_mem ↦ hz ?_
    rw [mem_normalCylinder] at hy_mem ⊢
    obtain ⟨hy1, hy2, hy3⟩ := hy_mem
    rw [hy_fst] at hy1 hy2; rw [hy_snd] at hy3
    have hheight : |φ z.snd| ≤ L * b := by
      have hd := hLip.dist_le_mul z.snd 0
      rw [h0, Real.dist_eq, sub_zero, dist_zero_right] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hy3.le L.coe_nonneg)
    refine ⟨?_, ?_, hy3⟩ <;> linarith [abs_le.mp hheight]
  · rfl

private lemma epigraphReflect_memWsp_and_wspNorm_le {L : ℝ≥0} {φ : E₀ → ℝ}
    (hLip : LipschitzWith L φ) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) :
    ∃ C_epi : ℝ, 0 < C_epi ∧ ∀ {w : WithLp 2 (ℝ × E₀) → ℝ},
      MemWsp p s {z : WithLp 2 (ℝ × E₀) | φ z.snd < z.fst} w →
        MemWsp p s Set.univ (epigraphReflect φ hLip.continuous w) ∧
          wspNorm p s Set.univ (epigraphReflect φ hLip.continuous w) ≤
            C_epi * wspNorm p s {z : WithLp 2 (ℝ × E₀) | φ z.snd < z.fst} w := by
  set Epi : Set (WithLp 2 (ℝ × E₀)) := {z | φ z.snd < z.fst}
  set H : Set (WithLp 2 (ℝ × E₀)) := {z | 0 < z.fst}
  set Φ : WithLp 2 (ℝ × E₀) ≃ₜ WithLp 2 (ℝ × E₀) := graphFlattening φ hLip.continuous
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set α : ℝ := (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ) + p * s
  have hα : 0 < α := by positivity
  set K_const : ℝ := 4 * (1 + (L : ℝ)) ^ (2 * α) + 2
  have hK_pos : 0 < K_const := by positivity
  refine ⟨K_const ^ (1 / p), by positivity, fun {w} hw ↦ ?_⟩
  have hpre_symm : Φ.symm ⁻¹' Epi = H := by
    ext z
    have hfst : (Φ.symm z).fst = z.fst + φ z.snd := by simp [Φ]
    have hsnd : (Φ.symm z).snd = z.snd := by simp [Φ]
    simp [Epi, H, hfst, hsnd]
  have hmp : MeasurePreserving Φ volume volume :=
    measurePreserving_graphFlattening φ hLip.continuous
  have hmp_symm : MeasurePreserving Φ.symm volume volume :=
    measurePreserving_graphFlattening_symm φ hLip.continuous
  have hv_lp : MemLp (w ∘ Φ.symm) (ENNReal.ofReal p) (volume.restrict H) := by
    rw [← hpre_symm]; exact memLp_comp_homeomorph Φ.symm hmp_symm hw.memLp
  have hv_en : gagliardoEnergy p s H (w ∘ Φ.symm) ≤
      ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * gagliardoEnergy p s Epi w := by
    rw [← hpre_symm]
    exact gagliardoEnergy_comp_homeomorph_le Φ.symm hmp_symm rfl
      (lipschitzWith_graphFlattening_symm hLip) hp0 hα Epi w
  have hv_wsp : MemWsp p s H (w ∘ Φ.symm) := (memWsp_iff _ _ _ _).mpr
    ⟨hv_lp, (hv_en.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hα.le ENNReal.coe_ne_top)
      hw.gagliardoEnergy_ne_top.lt_top)).ne⟩
  obtain ⟨-, hrev_wsp, hrev_lp, hrev_en⟩ := evenReflect_memWsp_and_bounds hp hs0 hv_wsp
  have hres_en : gagliardoEnergy p s Set.univ (epigraphReflect φ hLip.continuous w) ≤
      ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * gagliardoEnergy p s Set.univ (evenReflect (w ∘ Φ.symm)) :=
    gagliardoEnergy_comp_homeomorph_le Φ hmp rfl (lipschitzWith_graphFlattening hLip)
      hp0 hα Set.univ (evenReflect (w ∘ Φ.symm))
  have hres_wsp : MemWsp p s Set.univ (epigraphReflect φ hLip.continuous w) :=
    (memWsp_iff _ _ _ _).mpr ⟨memLp_comp_homeomorph Φ hmp hrev_wsp.memLp,
      (hres_en.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hα.le ENNReal.coe_ne_top)
        hrev_wsp.gagliardoEnergy_ne_top.lt_top)).ne⟩
  refine ⟨hres_wsp, wspNorm_le_of_sum_le hp0 hK_pos.le hw ?_⟩
  have hlp_tot : ∫⁻ z in (Set.univ : Set (WithLp 2 (ℝ × E₀))),
      ‖epigraphReflect φ hLip.continuous w z‖ₑ ^ p ∂volume =
        2 * ∫⁻ z in Epi, ‖w z‖ₑ ^ p ∂volume := by
    rw [setLIntegral_univ]
    have hcomp1 := hmp.lintegral_comp_emb Φ.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ ‖evenReflect (w ∘ Φ.symm) z‖ₑ ^ p)
    dsimp only [epigraphReflect, Function.comp_apply]
    rw [hcomp1, hrev_lp]; congr 1
    change ∫⁻ z in H, ‖(w ∘ Φ.symm) z‖ₑ ^ p ∂volume = ∫⁻ z in Epi, ‖w z‖ₑ ^ p ∂volume
    rw [← hpre_symm]
    exact hmp_symm.setLIntegral_comp_preimage_emb Φ.symm.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ ‖w z‖ₑ ^ p) Epi
  have hcoe : ((1 + L : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + (L : ℝ)) := by
    rw [ENNReal.ofReal_add zero_le_one L.coe_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal]
    simp
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal K_const := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [show 0 ≤ 4 * (1 + (L : ℝ)) ^ (2 * α) by positivity])
  have h4_le : ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * (4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α) ≤
      ENNReal.ofReal K_const := by
    have hpos1 : 0 < 1 + (L : ℝ) := by positivity
    have h1L0 : ((1 + L : ℝ≥0) : ℝ≥0∞) ≠ 0 := hcoe ▸ (ENNReal.ofReal_pos.mpr hpos1).ne'
    have hprod : ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * (4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α) =
        ENNReal.ofReal (4 * (1 + (L : ℝ)) ^ (2 * α)) := by
      calc ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * (4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α)
          = 4 * (((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α) := by ring
        _ = 4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (2 * α) := by
            rw [← ENNReal.rpow_add α α h1L0 ENNReal.coe_ne_top, two_mul]
        _ = ENNReal.ofReal (4 * (1 + (L : ℝ)) ^ (2 * α)) := by
            rw [hcoe, ENNReal.ofReal_rpow_of_pos hpos1, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
    exact hprod ▸ ENNReal.ofReal_le_ofReal (by dsimp only [K_const]; linarith)
  have hen_chain : gagliardoEnergy p s Set.univ (epigraphReflect φ hLip.continuous w) ≤
      (((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * (4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α)) *
        gagliardoEnergy p s Epi w := by
    calc gagliardoEnergy p s Set.univ (epigraphReflect φ hLip.continuous w)
        ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α *
            (4 * (((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * gagliardoEnergy p s Epi w)) := by
          refine hres_en.trans ?_; gcongr; exact hrev_en.trans (by gcongr)
      _ = _ := by ring
  calc ∫⁻ z in (Set.univ : Set (WithLp 2 (ℝ × E₀))),
        ‖epigraphReflect φ hLip.continuous w z‖ₑ ^ p ∂volume +
        gagliardoEnergy p s Set.univ (epigraphReflect φ hLip.continuous w)
      ≤ 2 * ∫⁻ z in Epi, ‖w z‖ₑ ^ p ∂volume +
          (((1 + L : ℝ≥0) : ℝ≥0∞) ^ α * (4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ α)) *
            gagliardoEnergy p s Epi w := add_le_add hlp_tot.le hen_chain
    _ ≤ ENNReal.ofReal K_const * ∫⁻ z in Epi, ‖w z‖ₑ ^ p ∂volume +
          ENNReal.ofReal K_const * gagliardoEnergy p s Epi w := by gcongr
    _ = ENNReal.ofReal K_const *
          (∫⁻ z in Epi, ‖w z‖ₑ ^ p ∂volume + gagliardoEnergy p s Epi w) := by rw [mul_add]

/-- Local `W^{s,p}` extension around any point of `closure Ω` on `WithLp 2 (ℝ × E₀)`. -/
private lemma exists_local_wsp_extension {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    {x : WithLp 2 (ℝ × E₀)} (hx : x ∈ closure Ω) :
    ∃ U : Set (WithLp 2 (ℝ × E₀)), IsOpen U ∧ x ∈ U ∧ Bornology.IsBounded U ∧
      ∀ (ψ : WithLp 2 (ℝ × E₀) → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
        ∃ (C_loc : ℝ) (T_loc : (WithLp 2 (ℝ × E₀) → ℝ) → (WithLp 2 (ℝ × E₀) → ℝ)),
          0 < C_loc ∧ ∀ {u : WithLp 2 (ℝ × E₀) → ℝ}, MemWsp p s Ω u →
            (∀ z ∈ Ω, T_loc u z = ψ z * u z) ∧
              MemWsp p s Set.univ (T_loc u) ∧
              wspNorm p s Set.univ (T_loc u) ≤ C_loc * wspNorm p s Ω u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  have hΩ_fr := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).2
  have hNontriv : Nontrivial (WithLp 2 (ℝ × E₀)) :=
    ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), fun h ↦ by
      have := congrArg WithLp.fst h; norm_num at this⟩
  by_cases hxΩ : x ∈ Ω
  · refine ⟨Ω ∩ ball x 1, hΩ_open.inter isOpen_ball, ⟨hxΩ, mem_ball_self zero_lt_one⟩,
      isBounded_ball.subset inter_subset_right, fun ψ hψ hs ↦ ?_⟩
    have hcpt : HasCompactSupport ψ :=
      isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
        (isBounded_ball.subset (hs.trans inter_subset_right))
    obtain ⟨δ, hδ, hthick⟩ :=
      hcpt.exists_thickening_subset_open hΩ_open (hs.trans inter_subset_left)
    have hsep : ∀ z ∈ tsupport ψ,
        ∀ y ∈ (Set.univ : Set (WithLp 2 (ℝ × E₀))) \ Ω, δ ≤ ‖z - y‖ := by
      intro z hz y hy; by_contra hlt; push Not at hlt
      exact hy.2 (hthick (mem_thickening_iff.mpr ⟨z, hz, by rwa [dist_eq_norm, norm_sub_rev]⟩))
    obtain ⟨C_ψ, hC_ψ, hmul⟩ := exists_cutoff_mul_memWsp_and_wspNorm_le hp hs0 hs1 hψ hcpt
    obtain ⟨C_z, hC_z, hzero_ext⟩ := exists_zeroExtend_memWsp_and_wspNorm_le hp hs0
      hΩ_open.measurableSet MeasurableSet.univ (isClosed_tsupport ψ).measurableSet (subset_univ Ω)
      hδ hsep
    refine ⟨C_z * C_ψ, fun u ↦ Ω.indicator (ψ * u), mul_pos hC_z hC_ψ, fun {u} hu ↦ ?_⟩
    obtain ⟨hmul_wsp, hmul_norm⟩ := hmul Ω hu
    have heq_W : Ω.indicator (ψ * u) =ᵐ[volume.restrict Ω] ψ * u :=
      (ae_restrict_mem hΩ_open.measurableSet).mono fun z hz ↦ indicator_of_mem hz _
    have hind_zero : ∀ z ∈ (Set.univ : Set (WithLp 2 (ℝ × E₀))), z ∉ Ω ∩ tsupport ψ →
        Ω.indicator (ψ * u) z = 0 := fun z _ hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · rw [indicator_of_mem hzΩ]
        have hz_supp : z ∉ Function.support ψ := fun h ↦ hz ⟨hzΩ, subset_tsupport ψ h⟩
        simp [Function.notMem_support.mp hz_supp]
      · exact indicator_of_notMem hzΩ _
    obtain ⟨hu_univ, hnorm_univ⟩ := hzero_ext (hmul_wsp.congr_ae heq_W.symm) hind_zero
    refine ⟨fun z hz ↦ indicator_of_mem hz _, hu_univ, ?_⟩
    rw [wspNorm_congr_ae heq_W] at hnorm_univ
    exact hnorm_univ.trans (by nlinarith [mul_le_mul_of_nonneg_left hmul_norm hC_z.le])
  · have hxf : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hxΩ⟩
    obtain ⟨e, φ, a, b, hex, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 (hΩ_fr x hxf)
    have ha : 0 < a := ((Set.isLipschitzChartWith_iff ..).1 hc).1
    have hb : 0 < b := ((Set.isLipschitzChartWith_iff ..).1 hc).2.1
    let b' : ℝ := min b (a / (4 * ((L : ℝ) + 1)))
    have hb' : 0 < b' := lt_min hb (div_pos ha (by positivity))
    have hmargin : 0 < a - 2 * L * b' := by
      have hden : (0 : ℝ) < 4 * ((L : ℝ) + 1) := by positivity
      have hprod := (le_div_iff₀ hden).1 (min_le_right b (a / (4 * ((L : ℝ) + 1))))
      nlinarith [L.coe_nonneg, ha]
    have hc' : Ω.IsLipschitzChartWith L e φ a b' := hc.mono_radii ha hb' le_rfl (min_le_left _ _)
    refine ⟨(e ⁻¹' normalCylinder (a - 2 * L * b') b') ∩ ball x 1,
      ((isOpen_normalCylinder _ _).preimage e.continuous).inter isOpen_ball,
      ⟨by simpa [hex] using zero_mem_normalCylinder (E := E₀) hmargin hb',
        mem_ball_self zero_lt_one⟩,
      isBounded_ball.subset inter_subset_right, fun ψ hψ hs ↦ ?_⟩
    have hcpt : HasCompactSupport ψ :=
      isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
        (isBounded_ball.subset (hs.trans inter_subset_right))
    have hs_short : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * L * b') b' :=
      hs.trans inter_subset_left
    set S : Set (WithLp 2 (ℝ × E₀)) := e '' tsupport ψ
    have hS_cpt : IsCompact S := hcpt.image e.continuous
    have hS_short : S ⊆ normalCylinder (a - 2 * L * b') b' := image_subset_iff.mpr hs_short
    have hshort_sub : normalCylinder (E := E₀) (a - 2 * L * b') b' ⊆ normalCylinder a b' :=
      normalCylinder_mono (by nlinarith [L.coe_nonneg, hb'.le]) le_rfl
    obtain ⟨δ, hδ, hthick⟩ := hS_cpt.exists_thickening_subset_open
      (isOpen_normalCylinder a b') (hS_short.trans hshort_sub)
    set Epi : Set (WithLp 2 (ℝ × E₀)) := {y | φ y.snd < y.fst}
    have hEpi_open : IsOpen Epi :=
      isOpen_lt (hc'.lipschitzWith.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
        (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
    set W_dom : Set (WithLp 2 (ℝ × E₀)) := Epi ∩ normalCylinder a b'
    have hW_meas : MeasurableSet W_dom :=
      (hEpi_open.inter (isOpen_normalCylinder a b')).measurableSet
    have hsep : ∀ y ∈ S, ∀ y' ∈ Epi \ W_dom, δ ≤ ‖y - y'‖ := fun y hy y' hy' ↦ by
      have hy'_ncyl : y' ∉ normalCylinder a b' := fun h ↦ hy'.2 ⟨hy'.1, h⟩
      by_contra hlt; push Not at hlt
      exact hy'_ncyl
        (hthick (mem_thickening_iff.mpr ⟨y, hy, by rwa [dist_eq_norm, norm_sub_rev]⟩))
    obtain ⟨C_ψ, hC_ψ, hmul⟩ := exists_cutoff_mul_memWsp_and_wspNorm_le hp hs0 hs1 hψ hcpt
    obtain ⟨C_z, hC_z, hzero_ext⟩ := exists_zeroExtend_memWsp_and_wspNorm_le hp hs0
      hW_meas hEpi_open.measurableSet hS_cpt.isClosed.measurableSet inter_subset_left hδ hsep
    obtain ⟨C_epi, hC_epi, hepi_ext⟩ :=
      epigraphReflect_memWsp_and_wspNorm_le hc'.lipschitzWith hp hs0
    have hα : 0 < (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ) + p * s := by positivity
    let T_loc : (WithLp 2 (ℝ × E₀) → ℝ) → (WithLp 2 (ℝ × E₀) → ℝ) := fun u z ↦
      epigraphReflect φ hc'.lipschitzWith.continuous
        ((W_dom ∩ S).indicator ((ψ * u) ∘ e.symm)) (e z)
    refine ⟨C_epi * (C_z * C_ψ), T_loc, by positivity, fun {u} hu ↦ ?_⟩
    obtain ⟨hmul_wsp, hmul_norm⟩ := hmul Ω hu
    have hpre_e : e.symm ⁻¹' Ω = e '' Ω := by
      ext y
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    obtain ⟨hpull_wsp, hpull_norm⟩ :=
      memWsp_and_wspNorm_comp_affineIsometryEquiv e.symm hp0 hα hmul_wsp
    rw [hpre_e] at hpull_wsp hpull_norm
    have hchart_eq : e '' Ω ∩ normalCylinder a b' = W_dom :=
      hc'.toIsLipschitzChart.image_inter_normalCylinder
    have hrest_wsp : MemWsp p s W_dom ((ψ * u) ∘ e.symm) :=
      hchart_eq ▸ hpull_wsp.mono inter_subset_left
    have hrest_norm : wspNorm p s W_dom ((ψ * u) ∘ e.symm) ≤ wspNorm p s Ω (ψ * u) := by
      rw [← hchart_eq, ← hpull_norm]; exact wspNorm_mono_set hp0 inter_subset_left hpull_wsp
    set w_epi : WithLp 2 (ℝ × E₀) → ℝ := (W_dom ∩ S).indicator ((ψ * u) ∘ e.symm)
    have hw_eq_on : Set.EqOn w_epi ((ψ * u) ∘ e.symm) W_dom := fun y hyW ↦ by
      dsimp only [w_epi]
      by_cases hyS : y ∈ S
      · exact indicator_of_mem (⟨hyW, hyS⟩ : y ∈ W_dom ∩ S) _
      · rw [indicator_of_notMem (fun h : y ∈ W_dom ∩ S ↦ hyS h.2)]
        have hy_nsupp : e.symm y ∉ Function.support ψ := fun h ↦
          hyS ⟨e.symm y, subset_tsupport ψ h, e.apply_symm_apply y⟩
        simp [Function.comp_apply, Pi.mul_apply, Function.notMem_support.mp hy_nsupp]
    have hw_ae_W : w_epi =ᵐ[volume.restrict W_dom] ((ψ * u) ∘ e.symm) :=
      (ae_restrict_mem hW_meas).mono fun y hy ↦ hw_eq_on hy
    obtain ⟨hw_wsp_Epi, hw_norm_Epi⟩ := hzero_ext (hrest_wsp.congr_ae hw_ae_W.symm)
      (fun y _ hy ↦ indicator_of_notMem hy _)
    obtain ⟨hrefl_wsp, hrefl_norm⟩ := hepi_ext hw_wsp_Epi
    obtain ⟨hT_wsp, hT_norm⟩ := memWsp_and_wspNorm_comp_affineIsometryEquiv e hp0 hα hrefl_wsp
    have hw_supp_short : ∀ y, y ∉ normalCylinder (a - 2 * L * b') b' → w_epi y = 0 := fun y hy ↦ by
      dsimp only [w_epi]
      exact indicator_of_notMem (fun h : y ∈ W_dom ∩ S ↦ hy (hS_short h.2)) _
    have hT_eq : ∀ z ∈ Ω, T_loc u z = ψ z * u z := fun z hz ↦ by
      by_cases hzcyl : e z ∈ normalCylinder a b'
      · have hzepi : φ (e z).snd < (e z).fst := (hc'.mem_iff hzcyl).mp hz
        dsimp only [T_loc]
        rw [epigraphReflect_eq_of_gt hc'.lipschitzWith.continuous w_epi hzepi,
          hw_eq_on ⟨hzepi, hzcyl⟩]
        simp [Function.comp_apply]
      · dsimp only [T_loc]
        rw [epigraphReflect_eq_zero_of_notMem_normalCylinder hc'.apply_zero hc'.lipschitzWith
          hw_supp_short hzcyl hb'.le]
        have hz_nsupp : z ∉ Function.support ψ := fun h ↦
          hzcyl (hshort_sub (hs_short (subset_tsupport ψ h)))
        simp [Function.notMem_support.mp hz_nsupp]
    refine ⟨hT_eq, hT_wsp, ?_⟩
    rw [wspNorm_congr_ae hw_ae_W] at hw_norm_Epi
    exact (hT_norm ▸ hrefl_norm).trans
      ((mul_le_mul_of_nonneg_left
        (hw_norm_Epi.trans (mul_le_mul_of_nonneg_left (hrest_norm.trans hmul_norm) hC_z.le))
        hC_epi.le).trans_eq (by ring))

end ModelSpaceReflection

/-- **Fractional Sobolev extension theorem on bounded Lipschitz domains.**
For every bounded Lipschitz domain `K : Set F` modelled on `ℝ × E₀`, `1 ≤ p < ∞`, and `0 < s < 1`,
there exist constants `C > 0` and `R > 0` with `K ⊆ ball 0 R` such that every `u ∈ W^{s,p}(K)`
admits a whole-space extension `E_u ∈ W_0^{s,p}(ball 0 R)` agreeing pointwise with `u` on `K` and
satisfying `wspNorm p s Set.univ E_u ≤ C * wspNorm p s K u`. -/
theorem exists_memWsp_univ_extension_of_isLipschitzDomain
    {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (C R : ℝ), 0 < C ∧ 0 < R ∧ K ⊆ Metric.ball (0 : F) R ∧
      ∀ {u : F → ℝ}, MemWsp p s K u →
        ∃ E_u : F → ℝ, Set.EqOn E_u u K ∧
          MemWspZero p s (Metric.ball (0 : F) R) E_u ∧
          wspNorm p s Set.univ E_u ≤ C * wspNorm p s K u := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, empty_subset _, fun {_} _ ↦
      ⟨0, fun _ hx ↦ False.elim hx, memWspZero_zero hp0 s _, ?_⟩⟩
    rw [wspNorm_zero hp0 s Set.univ, one_mul]
    exact wspNorm_nonneg p s ∅ _
  rcases subsingleton_or_nontrivial F with hsub | hNontriv
  · have hK_univ : K = Set.univ := by
      obtain ⟨x₀, hx₀⟩ := hK_ne; ext x; simp [Subsingleton.elim x x₀, hx₀]
    have hball_univ : Metric.ball (0 : F) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    refine ⟨1, 1, zero_lt_one, zero_lt_one, hball_univ ▸ subset_univ K,
      fun {u} hu ↦ ⟨u, eqOn_refl u K, ?_, by rw [hK_univ, one_mul]⟩⟩
    rw [memWspZero_iff, hball_univ, compl_univ, Measure.restrict_empty]
    exact ⟨hK_univ ▸ hu, by simp⟩
  have hfront_ne : (frontier K).Nonempty := by
    by_contra hfr_empty
    rw [not_nonempty_iff_eq_empty] at hfr_empty
    rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr_empty) with rfl | rfl
    · exact not_nonempty_empty hK_ne
    · obtain ⟨v, hv⟩ := exists_ne (0 : F)
      obtain ⟨M_b, hMb⟩ := hb.subset_ball (0 : F)
      have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmem : ((max M_b 1 + 1) / ‖v‖) • v ∈ Metric.ball (0 : F) M_b := hMb (mem_univ _)
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith [le_max_right M_b 1]) hpos_v),
        div_mul_cancel₀ _ hpos_v.ne'] at hmem
      linarith [le_max_left M_b 1]
  obtain ⟨z₀, hz₀⟩ := hfront_ne
  obtain ⟨g₀, -, -, -, -, -, -⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hK z₀ hz₀
  set Ω : Set (WithLp 2 (ℝ × E₀)) := g₀ '' K
  have hΩ_lip : Ω.IsLipschitzDomain E₀ := hK.image g₀
  have hb_Ω : Bornology.IsBounded Ω := g₀.isometry.lipschitzWith.isBounded_image hb
  obtain ⟨L, hΩ_with⟩ := hΩ_lip.exists_isLipschitzDomainWith
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (hb_Ω.closure.subset frontier_subset_closure))
  let K_cl := closure Ω
  have hK_cl : IsCompact K_cl := isCompact_of_isClosed_isBounded isClosed_closure hb_Ω.closure
  choose U_open ho hxU _ hlocal using
    fun x : K_cl ↦ exists_local_wsp_extension hΩ_with hp hs0 hs1 x.property
  obtain ⟨t_fin, hcover⟩ := hK_cl.elim_finite_subcover U_open ho
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let V : t_fin → Set (WithLp 2 (ℝ × E₀)) := fun i ↦ U_open i.val
  have hV : K_cl ⊆ ⋃ i, V i := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, WithLp 2 (ℝ × E₀))) isClosed_closure V (fun i ↦ ho i.val) hV
  have hdiff : ∀ i : t_fin, ContDiff ℝ ∞ (ρ i) :=
    fun i ↦ contMDiff_iff_contDiff.1 (ρ i).contMDiff
  choose C_i T_i hC_i hT_i using fun i : t_fin ↦ hlocal i.val (ρ i) (hdiff i) (hρ i)
  obtain ⟨R₀, hR₀⟩ := hb.closure.subset_ball (0 : F)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 1]
  have hcl_sub_ball : closure K ⊆ Metric.ball (0 : F) R :=
    hR₀.trans (ball_subset_ball (by dsimp only [R]; linarith [le_max_left R₀ 1]))
  obtain ⟨χ, hχ_diff, -, hχ_one, hχ_cpt, hχ_supp⟩ :=
    (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).exists_contDiff_cutoff
      isOpen_ball hcl_sub_ball
  obtain ⟨C_χ, hC_χ, hmul_χ⟩ :=
    exists_cutoff_mul_memWsp_and_wspNorm_le hp hs0 hs1 hχ_diff hχ_cpt
  set C_sum : ℝ := (4 : ℝ) ^ (Finset.univ : Finset t_fin).card * ((∑ i : t_fin, C_i i) + 1)
  have hC_sum_pos : 0 < C_sum := by
    have hsum_nn : 0 ≤ ∑ i : t_fin, C_i i := Finset.sum_nonneg fun i _ ↦ (hC_i i).le
    positivity
  refine ⟨C_χ * C_sum, R, mul_pos hC_χ hC_sum_pos, hR_pos,
    subset_closure.trans hcl_sub_ball, fun {u} hu ↦ ?_⟩
  have hα_F : 0 < (Module.finrank ℝ F : ℝ) + p * s := by positivity
  have hα_Z : 0 < (Module.finrank ℝ (WithLp 2 (ℝ × E₀)) : ℝ) + p * s := by positivity
  have hpre_g₀ : g₀.symm ⁻¹' K = Ω := by
    ext z
    exact ⟨fun hz ↦ ⟨g₀.symm z, hz, g₀.apply_symm_apply z⟩,
      by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  obtain ⟨hu_Z, hu_Z_norm⟩ := memWsp_and_wspNorm_comp_affineIsometryEquiv g₀.symm hp0 hα_Z hu
  rw [hpre_g₀] at hu_Z hu_Z_norm
  let f_piece : t_fin → WithLp 2 (ℝ × E₀) → ℝ := fun i ↦ T_i i (u ∘ g₀.symm)
  obtain ⟨hsum_wsp, hsum_norm⟩ := finset_sum_memWsp_and_wspNorm_le
    (Finset.univ : Finset t_fin) hp Set.univ f_piece (fun i _ ↦ (hT_i i hu_Z).2.1)
  obtain ⟨hV_wsp, hV_eq_norm⟩ := memWsp_and_wspNorm_comp_affineIsometryEquiv g₀ hp0 hα_F hsum_wsp
  rw [preimage_univ] at hV_wsp hV_eq_norm
  let V_ext : F → ℝ := (fun z ↦ ∑ i : t_fin, f_piece i z) ∘ g₀
  have hV_norm : wspNorm p s Set.univ V_ext ≤ C_sum * wspNorm p s K u := by
    dsimp only [V_ext]
    rw [hV_eq_norm]
    calc wspNorm p s Set.univ (fun z ↦ ∑ i : t_fin, f_piece i z)
        ≤ (4 : ℝ) ^ (Finset.univ : Finset t_fin).card *
            ∑ i : t_fin, C_i i * wspNorm p s Ω (u ∘ g₀.symm) := by
          refine hsum_norm.trans ?_; gcongr with i; exact (hT_i i hu_Z).2.2
      _ = (4 : ℝ) ^ (Finset.univ : Finset t_fin).card *
            (∑ i : t_fin, C_i i) * wspNorm p s K u := by
          rw [← Finset.sum_mul, hu_Z_norm, mul_assoc]
      _ ≤ C_sum * wspNorm p s K u := by
          refine mul_le_mul_of_nonneg_right ?_ (wspNorm_nonneg p s K u)
          dsimp only [C_sum]
          nlinarith [show (0 : ℝ) < (4 : ℝ) ^ (Finset.univ : Finset t_fin).card by positivity]
  obtain ⟨hE_wsp, hE_norm⟩ := hmul_χ Set.univ hV_wsp
  refine ⟨χ * V_ext, ?_, ?_, ?_⟩
  · intro x hxK
    have hχx : χ x = 1 := interior_subset (hχ_one (subset_closure hxK))
    have hg₀x : g₀ x ∈ Ω := mem_image_of_mem g₀ hxK
    have hVx : V_ext x = u x := by
      dsimp only [V_ext, Function.comp_apply, f_piece]
      have hpc : ∀ i : t_fin, T_i i (u ∘ g₀.symm) (g₀ x) = ρ i (g₀ x) * u x := fun i ↦ by
        rw [(hT_i i hu_Z).1 (g₀ x) hg₀x]; simp
      simp_rw [hpc, ← Finset.sum_mul]
      have hone := ρ.sum_eq_one (subset_closure hg₀x)
      rw [finsum_eq_sum_of_fintype] at hone
      rw [hone, one_mul]
    simp [Pi.mul_apply, hχx, hVx]
  · rw [memWspZero_iff]
    refine ⟨hE_wsp, (ae_restrict_mem isOpen_ball.measurableSet.compl).mono fun x hx ↦ ?_⟩
    have hx_nsupp : x ∉ Function.support χ := fun h ↦ hx (hχ_supp (subset_tsupport χ h))
    simp [Pi.mul_apply, Function.notMem_support.mp hx_nsupp]
  · exact hE_norm.trans ((mul_le_mul_of_nonneg_left hV_norm hC_χ.le).trans_eq (by ring))

end Extension

/-! ### Section 2: Continuous and compact Sobolev embeddings on bounded Lipschitz domains -/

section Embeddings

variable {F E₀ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]

/-- **Continuous fractional Sobolev embedding on bounded Lipschitz domains (critical and
subcritical regime).**
For bounded `K : Set F` with `K.IsLipschitzDomain E₀`, `1 ≤ p`, `0 < s < 1`,
`s * p < Module.finrank ℝ F`, and `1 ≤ r ≤ fracSobolevConj (Module.finrank ℝ F) s p`, every
`u ∈ W^{s,p}(K)` belongs to `L^r(K)` with `‖u‖_{L^r(K)} ≤ C * wspNorm p s K u`. -/
theorem exists_eLpNorm_le_wspNorm_of_isLipschitzDomain
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {p s r : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ F) (hr1 : 1 ≤ r)
    (hrp : r ≤ fracSobolevConj (Module.finrank ℝ F) s p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : F → ℝ}, MemWsp p s K u →
      MemLp u (ENNReal.ofReal r) (volume.restrict K) ∧
        (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal ≤ C * wspNorm p s K u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C_ext, R, hC_ext, -, hK_sub, hext⟩ :=
    exists_memWsp_univ_extension_of_isLipschitzDomain hK hb hp hs0 hs1
  obtain ⟨C_emb, hC_emb, hemb⟩ :=
    exists_eLpNorm_le_gagliardoSeminorm_of_memWspZero (E := F) hp hs0 hs1 hsp hr1 hrp
  set pstar : ℝ := fracSobolevConj (Module.finrank ℝ F) s p
  set V_fac : ℝ := (volume : Measure F).real (Metric.ball (0 : F) R) ^ (1 / r - 1 / pstar)
  have hV_nn : 0 ≤ V_fac := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set C_tot : ℝ := (C_emb * V_fac + 1) * C_ext
  refine ⟨C_tot, by positivity, fun {u} hu ↦ ?_⟩
  obtain ⟨E_u, heq, hE_zero, hE_norm⟩ := hext hu
  have hfin_meas : IsFiniteMeasure ((volume : Measure F).restrict K) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have hE_pstar : MemLp E_u (ENNReal.ofReal pstar) volume :=
    memLp_fracSobolevConj_of_memWsp hp hs0 hs1 hsp hE_zero.memWsp_univ
  have hae_K : E_u =ᵐ[volume.restrict K] u :=
    (ae_restrict_mem hK.isOpen.measurableSet).mono fun x hx ↦ heq hx
  have hu_r : MemLp u (ENNReal.ofReal r) (volume.restrict K) :=
    ((hE_pstar.mono_measure Measure.restrict_le_self).mono_exponent
      (ENNReal.ofReal_le_ofReal hrp)).ae_eq hae_K
  have hE_ball_r : MemLp E_u (ENNReal.ofReal r) (volume.restrict (Metric.ball (0 : F) R)) := by
    have : IsFiniteMeasure ((volume : Measure F).restrict (Metric.ball (0 : F) R)) :=
      ⟨by simpa using isBounded_ball.measure_lt_top⟩
    exact (hE_pstar.mono_measure Measure.restrict_le_self).mono_exponent
      (ENNReal.ofReal_le_ofReal hrp)
  have hmono_norm : (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal ≤
      (eLpNorm E_u (ENNReal.ofReal r) (volume.restrict (Metric.ball (0 : F) R))).toReal := by
    rw [← eLpNorm_congr_ae hae_K]
    exact ENNReal.toReal_mono hE_ball_r.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure E_u (Measure.restrict_mono hK_sub le_rfl))
  have hsemi_le : gagliardoSeminorm p s Set.univ E_u ≤ wspNorm p s Set.univ E_u :=
    gagliardoSeminorm_le_wspNorm hp0 s Set.univ
      (lintegral_enorm_rpow_ne_top_of_memLp hp0 hE_zero.memWsp_univ.memLp)
      hE_zero.memWsp_univ.gagliardoEnergy_ne_top
  refine ⟨hu_r, ?_⟩
  calc (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal
      ≤ C_emb * V_fac * gagliardoSeminorm p s Set.univ E_u :=
        hmono_norm.trans (hemb isBounded_ball hE_zero)
    _ ≤ (C_emb * V_fac + 1) * wspNorm p s Set.univ E_u := by
        nlinarith [mul_le_mul_of_nonneg_left hsemi_le (by positivity : 0 ≤ C_emb * V_fac),
          wspNorm_nonneg p s Set.univ E_u]
    _ ≤ C_tot * wspNorm p s K u :=
        (mul_le_mul_of_nonneg_left hE_norm (by positivity)).trans_eq (by ring)

/-- **Continuous fractional Sobolev embedding on bounded Lipschitz domains (critical and
supercritical regime `Module.finrank ℝ F ≤ s * p`).**
When `1 ≤ Module.finrank ℝ F` and `Module.finrank ℝ F ≤ s * p`, `W^{s,p}(K)` embeds continuously
into `L^r(K)` for every finite `1 ≤ r`. -/
theorem exists_eLpNorm_le_wspNorm_of_isLipschitzDomain_of_ge
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    (hdim : 1 ≤ Module.finrank ℝ F) {p s r : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : (Module.finrank ℝ F : ℝ) ≤ s * p) (hr1 : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : F → ℝ}, MemWsp p s K u →
      MemLp u (ENNReal.ofReal r) (volume.restrict K) ∧
        (eLpNorm u (ENNReal.ofReal r) (volume.restrict K)).toReal ≤ C * wspNorm p s K u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_nat_pos : 0 < Module.finrank ℝ F := Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  have hNontriv : Nontrivial F := Module.nontrivial_of_finrank_pos hn_nat_pos
  have hn_pos : (0 : ℝ) < Module.finrank ℝ F := Nat.cast_pos.mpr hn_nat_pos
  set r' : ℝ := max r (2 * p)
  have hr'_pos : 0 < r' := lt_of_lt_of_le (by positivity) (le_max_right r (2 * p))
  have hpr' : p / r' ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr'_pos zero_lt_two]
    linarith [le_max_right r (2 * p)]
  set s_tilde : ℝ := ((Module.finrank ℝ F : ℝ) / p) * (1 - p / r')
  have hst_pos : 0 < s_tilde := mul_pos (div_pos hn_pos hp0) (by linarith)
  have hst_mul : s_tilde * p = (Module.finrank ℝ F : ℝ) * (1 - p / r') := by
    dsimp only [s_tilde]; field_simp
  have hst_lt_n : s_tilde * p < Module.finrank ℝ F := by
    rw [hst_mul]
    linarith [mul_pos hn_pos (div_pos hp0 hr'_pos)]
  have hst_le_s : s_tilde ≤ s := by
    have hlt_sp : s_tilde * p < s * p := hst_lt_n.trans_le hsp
    exact (lt_of_mul_lt_mul_right hlt_sp hp0.le).le
  have hr_le_conj : r ≤ fracSobolevConj (Module.finrank ℝ F) s_tilde p := by
    have hconj_eq : fracSobolevConj (Module.finrank ℝ F) s_tilde p = r' := by
      rw [fracSobolevConj_def, hst_mul]
      have hden : (Module.finrank ℝ F : ℝ) - (Module.finrank ℝ F : ℝ) * (1 - p / r') =
          (Module.finrank ℝ F : ℝ) * p / r' := by ring
      rw [hden]
      field_simp [hn_pos.ne', hp0.ne', hr'_pos.ne']
    exact hconj_eq ▸ le_max_left r (2 * p)
  obtain ⟨C_ord, hC_ord, hord⟩ := exists_wspNorm_le_of_le_order (E := F) hp hst_pos
  obtain ⟨C_sub, hC_sub, hsub⟩ :=
    exists_eLpNorm_le_wspNorm_of_isLipschitzDomain hK hb hp hst_pos (hst_le_s.trans_lt hs1)
      hst_lt_n hr1 hr_le_conj
  refine ⟨C_sub * C_ord, mul_pos hC_sub hC_ord, fun {u} hu ↦ ?_⟩
  obtain ⟨hu_r, hnorm_r⟩ :=
    hsub (memWsp_of_le_order hp hst_pos hst_le_s hs1 hK.isOpen.measurableSet hu)
  refine ⟨hu_r, hnorm_r.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hord hst_le_s hs1 hK.isOpen.measurableSet hu)
    hC_sub.le).trans_eq (by ring)

/-- **Compact fractional Sobolev embedding on bounded Lipschitz domains.**
For bounded `K : Set F` with `K.IsLipschitzDomain E₀`, `1 ≤ p`, `0 < s < 1`,
`s * p < Module.finrank ℝ F`, and `1 ≤ r < fracSobolevConj (Module.finrank ℝ F) s p`, every
sequence `u : ℕ → F → ℝ` bounded in `W^{s,p}(K)` admits a strictly increasing subsequence
converging a.e. on `K` and strongly in `L^r(K)` to a limit `v ∈ W^{s,p}(K)`. -/
theorem exists_subseq_tendsto_lp_of_memWsp_isLipschitzDomain
    {K : Set F} (hK : K.IsLipschitzDomain E₀) (hb : Bornology.IsBounded K)
    {p s r M : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    (hsp : s * p < Module.finrank ℝ F) (hr1 : 1 ≤ r)
    (hrp : r < fracSobolevConj (Module.finrank ℝ F) s p)
    {u : ℕ → F → ℝ} (hu : ∀ k, MemWsp p s K (u k))
    (hM : ∀ k, wspNorm p s K (u k) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : F → ℝ), StrictMono φ ∧ MemWsp p s K v ∧
      (∀ᵐ x ∂volume.restrict K, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x))) ∧
      Tendsto (fun k ↦ eLpNorm (u (φ k) - v) (ENNReal.ofReal r) (volume.restrict K))
        atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM_nn : 0 ≤ M := (wspNorm_nonneg p s K (u 0)).trans (hM 0)
  obtain ⟨C_ext, R, hC_ext, -, -, hext⟩ :=
    exists_memWsp_univ_extension_of_isLipschitzDomain hK hb hp hs0 hs1
  choose E_seq hE_eq hE_zero hE_norm using fun k ↦ hext (hu k)
  set M₁ : ℝ := C_ext * M
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hC_ext.le hM_nn
  set M₂ : ℝ := max M₁ (M₁ ^ p)
  have hM₂_nn : 0 ≤ M₂ := hM₁_nn.trans (le_max_left _ _)
  have hE_norm_le : ∀ k, wspNorm p s Set.univ (E_seq k) ≤ M₁ := fun k ↦
    (hE_norm k).trans (mul_le_mul_of_nonneg_left (hM k) hC_ext.le)
  have hE_lp_le : ∀ k, (eLpNorm (E_seq k) (ENNReal.ofReal p) volume).toReal ≤ M₂ := fun k ↦ by
    have h1 := (hE_zero k).memWsp_univ.eLpNorm_toReal_le_wspNorm hp0
    rw [Measure.restrict_univ] at h1
    exact h1.trans ((hE_norm_le k).trans (le_max_left _ _))
  have hE_en_le : ∀ k, gagliardoEnergy p s Set.univ (E_seq k) ≤ ENNReal.ofReal M₂ := fun k ↦ by
    have hwsp_k := (hE_zero k).memWsp_univ
    have hsum_fin : ∫⁻ x in (Set.univ : Set F), ‖E_seq k x‖ₑ ^ p ∂volume +
        gagliardoEnergy p s Set.univ (E_seq k) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨lintegral_enorm_rpow_ne_top_of_memLp hp0 hwsp_k.memLp, hwsp_k.gagliardoEnergy_ne_top⟩
    have hbd := Real.rpow_le_rpow (wspNorm_nonneg p s Set.univ (E_seq k)) (hE_norm_le k) hp0.le
    rw [wspNorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne',
      Real.rpow_one] at hbd
    rw [← ENNReal.ofReal_toReal hwsp_k.gagliardoEnergy_ne_top]
    exact ENNReal.ofReal_le_ofReal
      ((ENNReal.toReal_mono hsum_fin le_add_self).trans (hbd.trans (le_max_right _ _)))
  obtain ⟨φ, v, hφ_mono, hv_zero, -, hφ_ae, -⟩ :=
    exists_subseq_tendsto_lp_of_memWspZero_bdd isBounded_ball hp hs0 hs1 hM₂_nn hE_zero
      hE_en_le hE_lp_le
  have hφ_ae_K : ∀ᵐ x ∂volume.restrict K, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) := by
    filter_upwards [ae_restrict_of_ae hφ_ae, ae_restrict_mem hK.isOpen.measurableSet]
      with x hx_lim hxK
    exact hx_lim.congr fun k ↦ hE_eq (φ k) hxK
  obtain ⟨C_ps, hC_ps, hps_emb⟩ :=
    exists_eLpNorm_le_wspNorm_of_isLipschitzDomain hK hb hp hs0 hs1 hsp (hr1.trans hrp.le) le_rfl
  have hfin_K : IsFiniteMeasure ((volume : Measure F).restrict K) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have h_bdd_pstar : ∀ k,
      eLpNorm (u (φ k)) (ENNReal.ofReal (fracSobolevConj (Module.finrank ℝ F) s p))
        (volume.restrict K) ≤ ENNReal.ofReal (C_ps * M) := fun k ↦ by
    obtain ⟨hu_ps, hnorm_ps⟩ := hps_emb (hu (φ k))
    rw [← ENNReal.ofReal_toReal hu_ps.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal
      (hnorm_ps.trans (mul_le_mul_of_nonneg_left (hM (φ k)) hC_ps.le))
  have h_vit :=
    tendsto_eLpNorm_sub_zero_of_bdd_lp_of_ae_tendsto (μ := (volume : Measure F).restrict K)
      hr1 hrp (fun k ↦ (hu (φ k)).memLp.aestronglyMeasurable) ENNReal.ofReal_ne_top h_bdd_pstar
      hφ_ae_K
  exact ⟨φ, v, hφ_mono, hv_zero.memWsp_univ.mono (subset_univ K), hφ_ae_K, h_vit⟩

end Embeddings

end MeasureTheory
