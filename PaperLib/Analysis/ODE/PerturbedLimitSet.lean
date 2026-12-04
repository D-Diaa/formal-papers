/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Analysis.ODE.PerturbedInclusion
public import PaperLib.Analysis.ODE.QuasiFejer

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limit Sets and Complete Solutions of Perturbed Differential Inclusions

This module develops complete-real-line Carathéodory solution theory, global existence under
linear growth, strict graphical enlargements, and Benaïm–Hofbauer–Sorin internal chain transitivity
and invariance theorems for limit sets of bounded perturbed solutions to autonomous differential
inclusions $\dot{x}(t) \in G(x(t))$ driven by a Marchaud set-valued map `G : E → Set E`:

1. **Interval and complete Carathéodory solutions** (`ODE.IsIntervalDiffInclusionSol`,
   `ODE.IsCompleteDiffInclusionSol`): local Bochner-integral differential inclusion solutions on
   arbitrary intervals `I : Set ℝ` and complete solutions on `ℝ`, together with translation,
   time-reversal, concatenation at `0`, and equivalence with `ODE.IsDiffInclusionSol` on `[0, ∞)`.
2. **Closure under vanishing graphical perturbations & global existence**
   (`ODE.isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement`,
   `ODE.exists_completeDiffInclusionSol_of_linearGrowth`): uniform limit theorem on compact
   intervals under vanishing graphical perturbations and global complete-solution existence through
   every initial state `x₀ : E` for Marchaud maps with linear growth.
3. **Strict graphical enlargements, perturbed solutions, and BHS limit-set invariance**
   (`ODE.strictEnlargement`, `ODE.IsPerturbedInclusionSol`, `ODE.IsInternallyChainTransitive`,
   `ODE.isInternallyChainTransitive_omegaLimitSet_of_isBounded`,
   `ODE.IsInternallyChainTransitive.exists_completeDiffInclusionSol`,
   `ODE.exists_completeDiffInclusionSol_mem_omegaLimitSet`): Benaïm–Hofbauer–Sorin (2005)
   Theorem 3.6 (internal chain transitivity of limit sets of bounded perturbed solutions) and
   Lemma 3.5 (existence of complete trajectories inside compact ICT sets and limit sets).

## Main declarations

- `ODE.IsIntervalDiffInclusionSol`, `ODE.IsCompleteDiffInclusionSol`,
  `ODE.IsCompleteDiffInclusionSol.shift`, `ODE.isIntervalDiffInclusionSol_Ici_iff`:
  interval and complete Carathéodory solutions of $\dot{x} \in G(x)$.
- `ODE.isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement`,
  `ODE.exists_completeDiffInclusionSol_of_linearGrowth`: uniform limit closure and global complete
  solution existence under linear growth.
- `ODE.strictEnlargement`, `ODE.mem_strictEnlargement_iff_sInf`,
  `ODE.strictEnlargement_subset_setValuedEnlargement`, `ODE.IsPerturbedInclusionSol`,
  `ODE.IsInternallyChainTransitive`: strict graphical $\delta$-enlargements, perturbed solutions,
  and internal chain transitivity.
- `ODE.isInternallyChainTransitive_omegaLimitSet_of_isBounded`,
  `ODE.IsInternallyChainTransitive.exists_completeDiffInclusionSol`,
  `ODE.exists_completeDiffInclusionSol_mem_omegaLimitSet`: Benaïm–Hofbauer–Sorin ICT and
  invariance theorems for limit sets of bounded perturbed differential inclusion solutions.
-/

@[expose] public section

open Filter Finset Function intervalIntegral MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Pointwise Topology

namespace ODE

/-! ## Interval and Complete Carathéodory Solutions -/

section CompleteSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Carathéodory solution of the differential inclusion `x'(t) ∈ G (x t)` on an interval
`I : Set ℝ`: on every compact subinterval `[a, b] ⊆ I` (`a ≤ b`), `x` is the Bochner indefinite
integral of an interval-integrable velocity `v` satisfying `v t ∈ G (x t)` almost everywhere on
`Set.Icc a b`. -/
def IsIntervalDiffInclusionSol (G : E → Set E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ I →
    ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
      (∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, v s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ G (x t)

/-- Characterization of `ODE.IsIntervalDiffInclusionSol`. -/
@[simp, grind =]
theorem isIntervalDiffInclusionSol_iff {G : E → Set E} {I : Set ℝ} {x : ℝ → E} :
    IsIntervalDiffInclusionSol G I x ↔
      ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ I →
        ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
          (∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ G (x t) :=
  Iff.rfl

/-- Complete Carathéodory solution of `x'(t) ∈ G (x t)` on the entire real line `ℝ`. -/
def IsCompleteDiffInclusionSol (G : E → Set E) (x : ℝ → E) : Prop :=
  IsIntervalDiffInclusionSol G Set.univ x

/-- Characterization of `ODE.IsCompleteDiffInclusionSol`. -/
@[simp, grind =]
theorem isCompleteDiffInclusionSol_iff {G : E → Set E} {x : ℝ → E} :
    IsCompleteDiffInclusionSol G x ↔
      ∀ a b : ℝ, a ≤ b →
        ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
          (∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ G (x t) := by
  simp [IsCompleteDiffInclusionSol, IsIntervalDiffInclusionSol]

/-- Restricting an interval differential inclusion solution to a smaller interval. -/
theorem IsIntervalDiffInclusionSol.mono {G : E → Set E} {I J : Set ℝ} {x : ℝ → E}
    (hx : IsIntervalDiffInclusionSol G I x) (hJI : J ⊆ I) :
    IsIntervalDiffInclusionSol G J x :=
  fun a b hab hsub ↦ hx a b hab (hsub.trans hJI)

/-- A complete differential inclusion solution restricts to a solution on any interval `I`. -/
theorem IsCompleteDiffInclusionSol.isIntervalDiffInclusionSol {G : E → Set E} {x : ℝ → E}
    (hx : IsCompleteDiffInclusionSol G x) (I : Set ℝ) :
    IsIntervalDiffInclusionSol G I x :=
  hx.mono (Set.subset_univ I)

/-- Time-translation invariance for complete differential inclusion solutions. -/
theorem IsCompleteDiffInclusionSol.shift {G : E → Set E} {x : ℝ → E}
    (hx : IsCompleteDiffInclusionSol G x) (τ : ℝ) :
    IsCompleteDiffInclusionSol G (fun t ↦ x (t + τ)) := by
  intro a b hab _
  obtain ⟨v, hv, hrep, hae⟩ := hx (a + τ) (b + τ) (by linarith) (Set.subset_univ _)
  have hv_shift : IntervalIntegrable (fun u ↦ v (u + τ)) volume a b := by
    simpa only [add_sub_cancel_right] using hv.comp_add_right τ
  refine ⟨fun u ↦ v (u + τ), hv_shift, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    have ht0 : t + τ ∈ Set.Icc (a + τ) (b + τ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ha0 : a + τ ∈ Set.Icc (a + τ) (b + τ) := ⟨le_rfl, by linarith⟩
    have hshift := intervalIntegral.integral_comp_add_right v τ (a := a) (b := t)
    rw [hshift, hrep (t + τ) ht0, hrep (a + τ) ha0, add_assoc]
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hcomp :=
      (measurePreserving_add_right (volume : Measure ℝ) τ).quasiMeasurePreserving.ae hae
    filter_upwards [hcomp] with t ht htmem
    exact ht ⟨by linarith [htmem.1], by linarith [htmem.2]⟩

/-- Equivalence between `ODE.IsIntervalDiffInclusionSol G (Set.Ici 0) x` and
`ODE.IsDiffInclusionSol (fun z ↦ -G z) x`. -/
theorem isIntervalDiffInclusionSol_Ici_iff {G : E → Set E} {x : ℝ → E} :
    IsIntervalDiffInclusionSol G (Set.Ici 0) x ↔ IsDiffInclusionSol (fun z ↦ -G z) x := by
  constructor
  · intro hx
    have hcont : ContinuousOn x (Set.Ici 0) := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      obtain ⟨v, hv, hrep, _⟩ := hx 0 (t + 1) (by linarith) (fun _ h ↦ h.1)
      have hcont_Icc : ContinuousOn x (Set.Icc 0 (t + 1)) :=
        IsAbsolutelyContinuousOn.continuousOn (by linarith) ⟨v, hv, hrep⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · exact (hcont_Icc.continuousWithinAt ⟨le_rfl, by positivity⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by positivity))
      · have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht_pos (by linarith)
        exact (hcont_Icc.continuousAt hnhds).continuousWithinAt
    refine ⟨hcont, fun T hT ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := hx 0 T hT.le (fun _ h ↦ h.1)
    refine ⟨v, hv, hrep, hae.mono fun t ht ↦ ?_⟩
    simpa only [Set.mem_neg, neg_neg] using ht
  · rintro ⟨_, hsol⟩ a b hab hsub
    have ha0 : 0 ≤ a := hsub ⟨le_rfl, hab⟩
    have hb_pos : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨v, hv, hrep, hae⟩ := hsol (max b 1) hb_pos
    have hsub_T : Set.Icc a b ⊆ Set.Icc 0 (max b 1) :=
      Set.Icc_subset_Icc ha0 (le_max_left _ _)
    have hsub_u : Set.uIcc a b ⊆ Set.uIcc 0 (max b 1) := by
      rw [uIcc_of_le hab, uIcc_of_le hb_pos.le]; exact hsub_T
    refine ⟨v, hv.mono_set hsub_u, fun t ht ↦ ?_, ?_⟩
    · rw [hrep t (hsub_T ht), hrep a (hsub_T ⟨le_rfl, hab⟩), add_assoc]
      congr 1
      have h1 : IntervalIntegrable v volume 0 a := hv.mono_set (by
        rw [uIcc_of_le ha0, uIcc_of_le hb_pos.le]
        exact Set.Icc_subset_Icc_right (hab.trans (le_max_left _ _)))
      have h2 : IntervalIntegrable v volume a t := (hv.mono_set hsub_u).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    · exact (ae_restrict_of_ae_restrict_of_subset hsub_T hae).mono fun t ht ↦ by
        simpa only [Set.mem_neg, neg_neg] using ht

/-- Every `IsDiffInclusionSolOn (fun z ↦ -G z) T γ` gives an interval solution on `[0, T]`. -/
theorem isIntervalDiffInclusionSol_Icc_of_isDiffInclusionSolOn {G : E → Set E} {T : ℝ}
    (hT : 0 ≤ T) {γ : ℝ → E} (hγ : IsDiffInclusionSolOn (fun z ↦ -G z) T γ) :
    IsIntervalDiffInclusionSol G (Set.Icc 0 T) γ := by
  obtain ⟨v, hv, hrep, hae⟩ := hγ
  intro a b hab hsub
  have hsub_u : Set.uIcc a b ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le hab, uIcc_of_le hT]; exact hsub
  refine ⟨v, hv.mono_set hsub_u, fun t ht ↦ ?_, ?_⟩
  · rw [hrep t (hsub ht), hrep a (hsub ⟨le_rfl, hab⟩), add_assoc]
    congr 1
    have ha0 : 0 ≤ a := (hsub ⟨le_rfl, hab⟩).1
    have h1 : IntervalIntegrable v volume 0 a := hv.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right (hab.trans (hsub ⟨hab, le_rfl⟩).2))
    have h2 : IntervalIntegrable v volume a t := (hv.mono_set hsub_u).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  · exact (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun t ht ↦ by
      simpa only [Set.mem_neg, neg_neg] using ht

/-- On any compact subinterval `[a, b] ⊆ I` in a complete space, a Carathéodory solution `x` of
`x' ∈ G x` is continuous on `[a, b]` and satisfies `HasDerivAt x (deriv x t) t` and
`deriv x t ∈ G (x t)` almost everywhere on `[a, b]`. -/
theorem IsIntervalDiffInclusionSol.ae_hasDerivAt_mem [CompleteSpace E]
    {G : E → Set E} {I : Set ℝ} {x : ℝ → E} (hx : IsIntervalDiffInclusionSol G I x)
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ I) :
    ContinuousOn x (Set.Icc a b) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), HasDerivAt x (deriv x t) t ∧ deriv x t ∈ G (x t) := by
  obtain ⟨v, hv, hrep, hae⟩ := hx a b hab hsub
  refine ⟨IsAbsolutelyContinuousOn.continuousOn hab ⟨v, hv, hrep⟩, ?_⟩
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep, hae] with t hdt hmem
  exact ⟨hdt.deriv ▸ hdt, hdt.deriv ▸ hmem⟩

private lemma isIntervalDiffInclusionSol_Icc_of_rep_ae {G : E → Set E} {a b : ℝ} (hab : a ≤ b)
    {x v : ℝ → E} (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, v s)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ G (x t)) :
    IsIntervalDiffInclusionSol G (Set.Icc a b) x := by
  intro c d hcd hsub
  have hsub_u : Set.uIcc c d ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le hab]; exact hsub
  refine ⟨v, hv.mono_set hsub_u, fun t ht ↦ ?_, ae_restrict_of_ae_restrict_of_subset hsub hae⟩
  rw [hrep t (hsub ht), hrep c (hsub ⟨le_rfl, hcd⟩), add_assoc]
  congr 1
  have h1 : IntervalIntegrable v volume a c := hv.mono_set (by
    rw [uIcc_of_le (hsub ⟨le_rfl, hcd⟩).1, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right (hsub ⟨le_rfl, hcd⟩).2)
  have h2 : IntervalIntegrable v volume c t := (hv.mono_set hsub_u).mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hcd]; exact Set.Icc_subset_Icc_right ht.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma measurePreserving_neg_volume : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
  ⟨measurable_neg, by simpa using Real.smul_map_volume_mul_right (by norm_num : (-1 : ℝ) ≠ 0)⟩

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_comp_sub_left {v : ℝ → E} {T a b : ℝ} (hab : a ≤ b)
    (hv : IntervalIntegrable v volume (T - b) (T - a)) :
    IntervalIntegrable (fun s ↦ v (T - s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hIoc : IntegrableOn v (Set.Ioc (T - b) (T - a)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_sub_left hab T)).mp hv
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.addRight (-T)).trans (MeasurableEquiv.neg ℝ)
  have he_apply : ∀ s : ℝ, e s = T - s := fun s ↦ by
    simp only [e, MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_addRight,
      MeasurableEquiv.neg_apply]
    ring
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_neg_volume.comp (measurePreserving_add_right (volume : Measure ℝ) (-T))
  have hpre : e ⁻¹' Set.Ioc (T - b) (T - a) = Set.Ico a b := by
    ext s; simp only [Set.mem_preimage, he_apply, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hIco : IntegrableOn (fun s ↦ v (T - s)) (Set.Ico a b) volume := by
    have hcomp : IntegrableOn (fun s ↦ v (e s)) (e ⁻¹' Set.Ioc (T - b) (T - a)) volume :=
      (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hIoc
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun s _ ↦ congrArg v (he_apply s)) measurableSet_Ico
  exact hIco.congr_set_ae Ico_ae_eq_Ioc.symm

private lemma isIntervalDiffInclusionSol_Iic_of_neg {G : E → Set E} {y : ℝ → E}
    (hy : IsIntervalDiffInclusionSol (fun z ↦ -G z) (Set.Ici 0) y) :
    IsIntervalDiffInclusionSol G (Set.Iic 0) (fun t ↦ y (-t)) := by
  intro a b hab hsub
  have hb0 : b ≤ 0 := hsub ⟨hab, le_rfl⟩
  have hneg_le : -b ≤ -a := neg_le_neg hab
  have hsub_neg : Set.Icc (-b) (-a) ⊆ Set.Ici 0 := fun s hs ↦ by
    have hs1 : -b ≤ s := hs.1
    change 0 ≤ s; linarith
  obtain ⟨v, hv, hrep, hae⟩ := hy (-b) (-a) hneg_le hsub_neg
  let w : ℝ → E := fun s ↦ -v (-s)
  have hw_int : IntervalIntegrable w volume a b :=
    (intervalIntegrable_comp_sub_left (T := 0) hab (by simpa using hv)).neg.congr_ae
      (Eventually.of_forall fun s ↦ by simp [w])
  refine ⟨w, hw_int, fun t ht ↦ ?_, ?_⟩
  · dsimp only
    have hnt_mem : -t ∈ Set.Icc (-b) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    have hna_mem : -a ∈ Set.Icc (-b) (-a) := ⟨hneg_le, le_rfl⟩
    have h1 : ∫ s in a..t, w s = - ∫ s in -t..-a, v s := by
      rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_comp_neg]
    have hv_split : ∫ s in -b..-a, v s = (∫ s in -b..-t, v s) + ∫ s in -t..-a, v s := by
      have hsub1 : Set.uIcc (-b) (-t) ⊆ Set.uIcc (-b) (-a) := by
        rw [uIcc_of_le (neg_le_neg ht.2), uIcc_of_le hneg_le]
        exact Set.Icc_subset_Icc_right (neg_le_neg ht.1)
      have hsub2 : Set.uIcc (-t) (-a) ⊆ Set.uIcc (-b) (-a) := by
        rw [uIcc_of_le (neg_le_neg ht.1), uIcc_of_le hneg_le]
        exact Set.Icc_subset_Icc_left (neg_le_neg ht.2)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set hsub1) (hv.mono_set hsub2)).symm
    rw [h1, hrep (-t) hnt_mem, hrep (-a) hna_mem, hv_split]
    abel
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hcomp := measurePreserving_neg_volume.quasiMeasurePreserving.ae hae
    filter_upwards [hcomp] with t ht htmem
    have hmem : v (-t) ∈ -G (y (-t)) := ht ⟨neg_le_neg htmem.2, neg_le_neg htmem.1⟩
    simpa only [w, Set.mem_neg] using hmem

private lemma isCompleteDiffInclusionSol_glue_zero {G : E → Set E} {x₁ x₂ : ℝ → E}
    (hx₁ : IsIntervalDiffInclusionSol G (Set.Iic 0) x₁)
    (hx₂ : IsIntervalDiffInclusionSol G (Set.Ici 0) x₂) (h0 : x₁ 0 = x₂ 0) :
    IsCompleteDiffInclusionSol G (fun t ↦ if 0 ≤ t then x₂ t else x₁ t) := by
  have hx_ge : ∀ t ≥ (0 : ℝ), (if 0 ≤ t then x₂ t else x₁ t) = x₂ t := fun _ ht ↦ ite_eq_left ht
  have hx_le : ∀ t ≤ (0 : ℝ), (if 0 ≤ t then x₂ t else x₁ t) = x₁ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [h0]
    · exact ite_eq_right (not_le_of_gt hlt)
  intro a b hab _
  rcases le_or_gt 0 a with ha0 | ha0
  · obtain ⟨v, hv, hrep, hae⟩ := hx₂ a b hab (fun _ hs ↦ ha0.trans hs.1)
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · dsimp only; rw [hx_ge t (ha0.trans ht.1), hx_ge a ha0]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hx_ge t (ha0.trans htmem.1)]
  · rcases le_or_gt b 0 with hb0 | hb0
    · obtain ⟨v, hv, hrep, hae⟩ := hx₁ a b hab (fun _ hs ↦ hs.2.trans hb0)
      refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
      · dsimp only; rw [hx_le t (ht.2.trans hb0), hx_le a (hab.trans hb0)]; exact hrep t ht
      · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
        rwa [hx_le t (htmem.2.trans hb0)]
    · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := hx₁ a 0 ha0.le (fun _ hs ↦ hs.2)
      obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := hx₂ 0 b hb0.le (fun _ hs ↦ hs.1)
      let v : ℝ → E := fun s ↦ if 0 ≤ s then v₂ s else v₁ s
      have hv_a0 : IntervalIntegrable v volume a 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le]
        have hIoo : Set.Ioo a 0 =ᵐ[volume] Set.Ioc a 0 := Ioo_ae_eq_Ioc
        have hv₁_Ioo : IntegrableOn v₁ (Set.Ioo a 0) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mp hv₁).congr_set_ae hIoo
        exact (hv₁_Ioo.congr_fun
          (fun s hs ↦ (ite_eq_right (not_le_of_gt hs.2)).symm) measurableSet_Ioo).congr_set_ae
          hIoo.symm
      have hv_0b : IntervalIntegrable v volume 0 b :=
        hv₂.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
          Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le hb0.le] at hs; exact (ite_eq_left hs.1.le).symm
      refine ⟨v, hv_a0.trans hv_0b, fun t ht ↦ ?_, ?_⟩
      · dsimp only; rw [hx_le a ha0.le]
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [hx_ge t ht0, hrep₂ t ⟨ht0, ht.2⟩, ← h0, hrep₁ 0 ⟨ha0.le, le_rfl⟩, add_assoc]
          congr 1
          have h1 : ∫ s in a..0, v₁ s = ∫ s in a..0, v s := by
            rw [intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_of_le ha0.le,
              setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
              setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
            exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
              (ite_eq_right (not_le_of_gt hs.2)).symm
          have h2 : ∫ s in 0..t, v₂ s = ∫ s in 0..t, v s :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le ht0] at hs; exact (ite_eq_left hs.1.le).symm)
          have hv_0t : IntervalIntegrable v volume 0 t :=
            hv_0b.mono_set (by
              rw [uIcc_of_le ht0, uIcc_of_le hb0.le]; exact Set.Icc_subset_Icc_right ht.2)
          rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals hv_a0 hv_0t]
        · rw [hx_le t ht0.le, hrep₁ t ⟨ht.1, ht0.le⟩]; congr 1
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le ht.1] at hs; exact (ite_eq_right (not_le_of_gt (hs.2.trans_lt ht0))).symm
      · rw [ae_restrict_iff' measurableSet_Icc] at hae₁ hae₂ ⊢
        filter_upwards [hae₁, hae₂] with t ht₁ ht₂ htmem
        rcases le_or_gt 0 t with ht0 | ht0
        · simpa [v, ht0] using ht₂ ⟨ht0, htmem.2⟩
        · simpa [v, not_le_of_gt ht0] using ht₁ ⟨htmem.1, ht0.le⟩

end CompleteSolutions

/-! ## Compact Perturbed-Limit Extraction and Global Solution Existence -/

section PerturbedExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isMarchaudMap_neg {G : E → Set E} (hG : IsMarchaudMap G) :
    IsMarchaudMap (fun z ↦ -G z) := by
  refine ⟨fun z ↦ (hG.nonempty z).neg, fun z ↦ (hG.convex z).neg, ?_, ?_⟩
  · have hcont : Continuous (fun p : E × E ↦ (p.1, -p.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    have heq : {p : E × E | p.2 ∈ -G p.1} =
        (fun p : E × E ↦ (p.1, -p.2)) ⁻¹' {q : E × E | q.2 ∈ G q.1} := by
      ext ⟨x, v⟩; simp only [mem_ofPred_eq, Set.mem_neg, Set.mem_preimage]
    rw [hasClosedGraphSetValued_iff, heq]; exact hG.hasClosedGraph.preimage hcont
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hG.isLocallyBounded x
    refine ⟨U, hU, M, fun y hy w hw ↦ ?_⟩
    rw [← norm_neg w]; exact hM y hy (-w) (Set.mem_neg.mp hw)

/-- **Uniform limit theorem on `[a, b]` under vanishing graphical perturbations**: if `G` is a
Marchaud map and `γs n` are `M`-Lipschitz curves on `[a, b]` (`a < b`) in a compact set `K`
converging uniformly on `[a, b]` to `γ_lim`, with densities `vs n` satisfying
`vs n t ∈ setValuedEnlargement G (δs n) (γs n t)` a.e. and `δs n → 0`, then `γ_lim` is an
`M`-Lipschitz Carathéodory solution of `γ_lim' ∈ G γ_lim` on `[a, b]` taking values in `K`. -/
theorem isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement
    {G : E → Set E} (hG : IsMarchaudMap G) {K : Set E} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) {M : ℝ≥0} {γs vs : ℕ → ℝ → E} {δs : ℕ → ℝ} {γ_lim : ℝ → E}
    (hv_int : ∀ n, IntervalIntegrable (vs n) volume a b)
    (hrep : ∀ n, ∀ t ∈ Set.Icc a b, γs n t = γs n a + ∫ s in a..t, vs n s)
    (hpert : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      vs n t ∈ setValuedEnlargement G (δs n) (γs n t))
    (hδ_lim : Tendsto δs atTop (𝓝 0))
    (hlip : ∀ n, LipschitzOnWith M (γs n) (Set.Icc a b))
    (hmem : ∀ n, ∀ t ∈ Set.Icc a b, γs n t ∈ K)
    (hunif : TendstoUniformlyOn γs γ_lim atTop (Set.Icc a b)) :
    IsIntervalDiffInclusionSol G (Set.Icc a b) γ_lim ∧
      LipschitzOnWith M γ_lim (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, γ_lim t ∈ K := by
  have hlim_mem : ∀ t ∈ Set.Icc a b, γ_lim t ∈ K := fun t ht ↦
    hK.isClosed.mem_of_tendsto (hunif.tendsto_at ht) (Eventually.of_forall fun n ↦ hmem n t ht)
  have hlim_lip : LipschitzOnWith M γ_lim (Set.Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    refine le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun n ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip n)) s hs t ht)
  obtain ⟨v, hv_lim, hrep_lim, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hab.le hlim_lip
  have hne_b : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
  have hae_sol : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ G (γ_lim t) := by
    filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, hne_b] with t ⟨hdt, _⟩ htmem htb
    rw [(hG.isClosed_apply (γ_lim t)).mem_iff_infDist_zero (hG.nonempty (γ_lim t))]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨ρ, hρ, hsub_enl⟩ := hG.exists_enlargement_subset_thickening (γ_lim t) (half_pos hε)
    have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < b - t :=
      Ioo_mem_nhdsGT (sub_pos.mpr (htmem.2.lt_of_ne htb))
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < (ρ / 3) / ((M : ℝ) + 1) :=
      Ioo_mem_nhdsGT (by positivity)
    have ht_tend : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) := by
      rw [tendsto_nhdsWithin_iff]
      have hlim : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      refine ⟨by simpa only [add_zero] using hlim, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact (lt_add_of_pos_right t hh).ne'
    have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (v t) < ε / 2 := by
      have h4 := ((hasDerivAt_iff_tendsto_slope.mp hdt).comp ht_tend).eventually
        (Metric.ball_mem_nhds (v t) (half_pos hε))
      filter_upwards [h4] with h hh
      simpa [slope_def_module, vsub_eq_sub, add_sub_cancel_left] using Metric.mem_ball.mp hh
    obtain ⟨h, ⟨hh_pos, _⟩, ⟨_, hhρ⟩, hh_slope⟩ := (h1.and (h2.and h3)).exists
    have hth_mem : t + h ∈ Set.Icc a b := ⟨htmem.1.trans (by linarith), by linarith⟩
    have havg_mem :
        h⁻¹ • (γ_lim (t + h) - γ_lim t) ∈ closure (Metric.thickening (ε / 2) (G (γ_lim t))) := by
      have hlim_q := ((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).const_smul h⁻¹
      refine isClosed_closure.mem_of_tendsto hlim_q ?_
      have hev_unif : ∀ᶠ n in atTop, ∀ s ∈ Set.Icc a b, dist (γ_lim s) (γs n s) < ρ / 3 :=
        Metric.tendstoUniformlyOn_iff.mp hunif (ρ / 3) (by positivity)
      have hev_δ : ∀ᶠ n in atTop, δs n < ρ / 3 :=
        hδ_lim.eventually (gt_mem_nhds (show 0 < ρ / 3 by positivity))
      filter_upwards [hev_unif, hev_δ] with n hn_unif hn_δ
      have hsub_int : Set.Ioc t (t + h) ⊆ Set.Icc a b := fun s hs ↦
        ⟨htmem.1.trans hs.1.le, hs.2.trans hth_mem.2⟩
      have hvn_Ioc : IntegrableOn (vs n) (Set.Ioc t (t + h)) volume :=
        ((hv_int n).mono_set (by
          rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
          exact Set.Icc_subset_Icc htmem.1 hth_mem.2)).1
      have hvn_thick : ∀ᵐ s ∂(volume.restrict (Set.Ioc t (t + h))),
          vs n s ∈ Metric.thickening (ε / 2) (G (γ_lim t)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_int (hpert n),
          ae_restrict_mem measurableSet_Ioc] with s hs_pert hs_mem
        have hsI : s ∈ Set.Icc a b := hsub_int hs_mem
        obtain ⟨y, hy, w, hw, hvw⟩ := hs_pert
        have hst : dist s t ≤ h := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_mem.1.le)]; linarith [hs_mem.2]
        have hdist_lim : dist (γ_lim s) (γ_lim t) < ρ / 3 := by
          have hle := (lipschitzOnWith_iff_dist_le_mul.mp hlim_lip) s hsI t htmem
          have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
          have hmul : (M : ℝ) * dist s t ≤ ((M : ℝ) + 1) * dist s t :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          have hlt : ((M : ℝ) + 1) * dist s t < ρ / 3 := by
            calc ((M : ℝ) + 1) * dist s t ≤ ((M : ℝ) + 1) * h :=
                  mul_le_mul_of_nonneg_left hst hpos.le
              _ < ((M : ℝ) + 1) * ((ρ / 3) / ((M : ℝ) + 1)) :=
                  mul_lt_mul_of_pos_left hhρ hpos
              _ = ρ / 3 := by field_simp [hpos.ne']
          linarith
        have hns : dist (γs n s) (γ_lim s) < ρ / 3 := by rw [dist_comm]; exact hn_unif s hsI
        have hy_lt : dist y (γ_lim t) ≤ ρ := by
          linarith [dist_triangle y (γs n s) (γ_lim t),
            dist_triangle (γs n s) (γ_lim s) (γ_lim t)]
        exact hsub_enl ⟨y, hy_lt, w, hw, hvw.trans (by linarith)⟩
      have hvol_ne0 : volume (Set.Ioc t (t + h)) ≠ 0 := by
        rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
      have hvol_top : volume (Set.Ioc t (t + h)) ≠ ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have havg := ((hG.convex (γ_lim t)).thickening (ε / 2)).set_average_mem_closure
        hvol_ne0 hvol_top hvn_thick hvn_Ioc
      have havg_eq : ⨍ s in Set.Ioc t (t + h), vs n s ∂volume =
          h⁻¹ • (γs n (t + h) - γs n t) := by
        rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
          add_sub_cancel_left]
        congr 1
        rw [hrep n (t + h) hth_mem, hrep n t htmem, add_sub_add_left_eq_sub]
        have h1 : IntervalIntegrable (vs n) volume a t := (hv_int n).mono_set (by
          rw [uIcc_of_le htmem.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right htmem.2)
        have h2 : IntervalIntegrable (vs n) volume t (t + h) := (hv_int n).mono_set (by
          rw [uIcc_of_le (by linarith : t ≤ t + h), uIcc_of_le hab.le]
          exact Set.Icc_subset_Icc htmem.1 hth_mem.2)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left,
          intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
      rwa [← havg_eq]
    have hinf1 :=
      Metric.infDist_le_infDist_add_dist (x := v t) (y := h⁻¹ • (γ_lim (t + h) - γ_lim t))
        (s := G (γ_lim t))
    have hinf2 : Metric.infDist (h⁻¹ • (γ_lim (t + h) - γ_lim t)) (G (γ_lim t)) ≤ ε / 2 := by
      have hsub : closure (Metric.thickening (ε / 2) (G (γ_lim t))) ⊆
          Metric.cthickening (ε / 2) (G (γ_lim t)) :=
        closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
      rw [Metric.infDist]
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
        (Metric.mem_cthickening_iff.mp (hsub havg_mem))
    rw [dist_comm] at hinf1
    linarith
  exact ⟨isIntervalDiffInclusionSol_Icc_of_rep_ae hab.le hv_lim hrep_lim hae_sol,
    hlim_lip, hlim_mem⟩

private lemma exists_subseq_tendstoUniformlyOn_Icc_bdd {F : Type*} [PseudoMetricSpace F]
    {γ : ℕ → ℝ → F} {K : Set F} {M : ℝ≥0} {T : ℝ} (hT : 0 ≤ T) (hK : IsCompact K)
    (hmem : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, γ n t ∈ K)
    (hlip : ∀ n : ℕ, LipschitzOnWith M (γ n) (Set.Icc 0 T)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → F), StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ γ (φ k)) γ_lim atTop (Set.Icc 0 T) := by
  let γext : ℕ → ℝ → F := fun n t ↦ γ n (min t T)
  have hmem_ext : ∀ n, ∀ t ≥ (0 : ℝ), γext n t ∈ K := fun n t ht ↦
    hmem n (min t T) ⟨le_min ht hT, min_le_right _ _⟩
  have hlip_ext : ∀ n, LipschitzOnWith M (γext n) (Set.Ici 0) := fun n ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip n))
      (min a T) ⟨le_min ha hT, min_le_right _ _⟩ (min b T) ⟨le_min hb hT, min_le_right _ _⟩
    have h2 : dist (min a T) (min b T) ≤ dist a b := by
      rw [Real.dist_eq, Real.dist_eq, abs_le]
      rcases le_total a T with haT | hTa <;> rcases le_total b T with hbT | hTb
      · rw [min_eq_left haT, min_eq_left hbT]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
      · rw [min_eq_left haT, min_eq_right hTb]
        have h1 : |a - b| = b - a :=
          (abs_of_nonpos (sub_nonpos.mpr (haT.trans hTb))).trans (neg_sub a b)
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hTa, min_eq_left hbT]
        have h1 : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr (hbT.trans hTa))
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hTa, min_eq_right hTb, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 M.coe_nonneg)
  obtain ⟨φ, γ_lim, hφ, _, _, hlim_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hmem_ext hlip_ext
  exact ⟨φ, γ_lim, hφ, (hlim_unif T hT).congr
    (Eventually.of_forall fun k t ht ↦ by simp [γext, min_eq_left ht.2])⟩

private def diagSeq (step : ℕ → (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | N + 1 => fun m ↦ diagSeq step N (step N (diagSeq step N) m + N)

private lemma exists_subseq_diag_Icc {F : Type*} [PseudoMetricSpace F]
    {Γ : ℕ → ℝ → F} {K : ℕ → Set F} {M : ℕ → ℝ≥0}
    (hK : ∀ N : ℕ, IsCompact (K N))
    (hmem : ∀ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) (N + 1), Γ n t ∈ K N)
    (hlip : ∀ N : ℕ, ∀ n ≥ N, LipschitzOnWith (M N) (Γ n) (Set.Icc (0 : ℝ) (N + 1))) :
    ∃ (φ : ℕ → ℕ) (Γ_lim : ℝ → F), StrictMono φ ∧
      ∀ N : ℕ, TendstoUniformlyOn (fun m ↦ Γ (φ m)) Γ_lim atTop (Set.Icc (0 : ℝ) (N + 1)) := by
  classical
  have hstep : ∀ (N : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℝ → F,
        TendstoUniformlyOn (fun m ↦ Γ (ψ (σ m + N))) g atTop (Set.Icc (0 : ℝ) (N + 1)) := by
    intro N ψ hψ
    obtain ⟨σ, g, hσ, hg⟩ := exists_subseq_tendstoUniformlyOn_Icc_bdd
      (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (hK N)
      (fun m t ht ↦ hmem N (ψ (m + N)) ((Nat.le_add_left N m).trans (hψ.id_le (m + N))) t ht)
      (fun m ↦ hlip N (ψ (m + N)) ((Nat.le_add_left N m).trans (hψ.id_le (m + N))))
    exact ⟨σ, hσ, g, hg⟩
  let step : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun N ψ ↦
    if h : StrictMono ψ then (hstep N ψ h).choose else id
  let seq : ℕ → ℕ → ℕ := diagSeq step
  have hseq_mono : ∀ N, StrictMono (seq N) := fun N ↦ by
    induction N with
    | zero => exact strictMono_id
    | succ N ih =>
      change StrictMono (fun m ↦ seq N (step N (seq N) m + N))
      have hσ : StrictMono (step N (seq N)) := by
        simp only [step, dite_eq_left ih]; exact (hstep N (seq N) ih).choose_spec.1
      exact ih.comp (hσ.add_const N)
  have hstep_mono : ∀ N, StrictMono (step N (seq N)) := fun N ↦ by
    simp only [step, dite_eq_left (hseq_mono N)]
    exact (hstep N (seq N) (hseq_mono N)).choose_spec.1
  let g : ℕ → ℝ → F := fun N ↦ (hstep N (seq N) (hseq_mono N)).choose_spec.2.choose
  have hg_unif : ∀ N,
      TendstoUniformlyOn (fun m ↦ Γ (seq (N + 1) m)) (g N) atTop (Set.Icc (0 : ℝ) (N + 1)) :=
    fun N ↦ by
      have hspec := (hstep N (seq N) (hseq_mono N)).choose_spec.2.choose_spec
      refine hspec.congr (Eventually.of_forall fun m t _ ↦ ?_)
      change Γ (seq N ((hstep N (seq N) (hseq_mono N)).choose m + N)) t =
        Γ (seq N (step N (seq N) m + N)) t
      simp only [step, dite_eq_left (hseq_mono N)]
  have hseq_add : ∀ d N : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq (N + d) = seq N ∘ τ := by
    intro d
    induction d with
    | zero => intro N; exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      intro N
      obtain ⟨τ, hτ, heq⟩ := ih N
      refine ⟨fun m ↦ τ (step (N + d) (seq (N + d)) m + (N + d)),
        hτ.comp ((hstep_mono (N + d)).add_const (N + d)), funext fun m ↦ ?_⟩
      change diagSeq step ((N + d) + 1) m = seq N (τ (step (N + d) (seq (N + d)) m + (N + d)))
      rw [diagSeq]
      change seq (N + d) (step (N + d) (seq (N + d)) m + (N + d)) = _
      rw [heq]; rfl
  have hseq_sub : ∀ N k : ℕ, N ≤ k → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq k = seq N ∘ τ := by
    intro N k hNk
    obtain ⟨τ, hτ, heq⟩ := hseq_add (k - N) N
    rw [Nat.add_sub_cancel' hNk] at heq
    exact ⟨τ, hτ, heq⟩
  let φ : ℕ → ℕ := fun k ↦ seq k k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hle : k + 1 ≤ step k (seq k) (k + 1) := (hstep_mono k).id_le (k + 1)
    have hlt : k < step k (seq k) (k + 1) + k := by omega
    exact hseq_mono k hlt
  have hconv_g : ∀ N : ℕ,
      TendstoUniformlyOn (fun m ↦ Γ (φ m)) (g N) atTop (Set.Icc (0 : ℝ) (N + 1)) := by
    intro N
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hg_unif N) ε hε)
    refine eventually_atTop.mpr ⟨M₀ + (N + 1), fun m hm t ht ↦ ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hseq_sub (N + 1) m (by omega)
    have hφ_eq : φ m = seq (N + 1) (τ m) := by dsimp only [φ]; rw [heq]; rfl
    rw [hφ_eq]
    exact hM₀ (τ m) ((Nat.le_add_right M₀ (N + 1)).trans (hm.trans (hτ.id_le m))) t ht
  let Γ_lim : ℝ → F := fun t ↦ g (Nat.floor (max t 0)) t
  refine ⟨φ, Γ_lim, hφ_mono, fun N ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hconv_g N) (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨M₁, fun m hm t ht ↦ ?_⟩
  set M := Nat.floor (max t 0)
  have htM : t ∈ Set.Icc (0 : ℝ) (M + 1) := by
    refine ⟨ht.1, ?_⟩
    have hmax : max t 0 = t := max_eq_left ht.1
    have hlt : max t 0 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have h1 : dist (Γ (φ m) t) (g N t) < ε / 2 := by rw [dist_comm]; exact hM₁ m hm t ht
  have h2 : dist (g N t) (g M t) < ε / 2 := by
    obtain ⟨K₁, hK₁⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hconv_g N) (ε / 4) (by positivity))
    obtain ⟨K₂, hK₂⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hconv_g M) (ε / 4) (by positivity))
    set k := max K₁ K₂
    have hk1 := hK₁ k (le_max_left _ _) t ht
    have hk2 : dist (Γ (φ k) t) (g M t) < ε / 4 := by
      rw [dist_comm]; exact hK₂ k (le_max_right _ _) t htM
    linarith [dist_triangle (g N t) (Γ (φ k) t) (g M t)]
  have h3 : dist (Γ_lim t) (Γ (φ m) t) ≤ dist (Γ (φ m) t) (g N t) + dist (g N t) (g M t) := by
    rw [dist_comm]; exact dist_triangle (Γ (φ m) t) (g N t) (g M t)
  linarith

private lemma tendstoUniformlyOn_comp_atTop {α β F : Type*} [UniformSpace F]
    {G : α → β → F} {f : β → F} {p q : Filter α} {s : Set β} {g : α → α}
    (hG : TendstoUniformlyOn G f p s) (hg : Tendsto g q p) :
    TendstoUniformlyOn (fun k x ↦ G (g k) x) f q s :=
  fun u hu ↦ hg.eventually (hG u hu)

end PerturbedExtraction

private lemma dist_interpolatedPath_cell_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℕ → ℝ} {z d : ℕ → E} {k : ℕ} {t : ℝ}
    (hη : ∀ j, 0 < η j) (hstep : ∀ j, z (j + 1) = z j - η j • d j)
    (hcell : t ∈ Set.Icc (stepClock η k) (stepClock η (k + 1))) :
    dist (interpolatedPath η z t) (z k) ≤ η k * ‖d k‖ := by
  rw [dist_eq_norm]
  calc ‖interpolatedPath η z t - z k‖
      ≤ ‖z (k + 1) - z k‖ := norm_interpolatedPath_sub_le hη z hcell
    _ = η k * ‖d k‖ := by
        rw [hstep k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]

private lemma exists_forward_sol_of_linearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : E → Set E} (hG : IsMarchaudMap G)
    {c : ℝ} (hc : 0 < c) (hgrowth : ∀ x : E, ∀ v ∈ G x, ‖v‖ ≤ c * (1 + ‖x‖)) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntervalDiffInclusionSol G (Set.Ici 0) γ := by
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη_pos : ∀ n, 0 < η n := fun _ ↦ by positivity
  let sel : E → E := fun z ↦ (hG.nonempty z).some
  have hsel_mem : ∀ z, sel z ∈ G z := fun z ↦ (hG.nonempty z).some_mem
  let z : ℕ → ℕ → E := fun n k ↦ Nat.rec x₀ (fun _ prev ↦ prev + η n • sel prev) k
  have hz_zero : ∀ n, z n 0 = x₀ := fun _ ↦ rfl
  have hz_succ : ∀ n k, z n (k + 1) = z n k + η n • sel (z n k) := fun _ _ ↦ rfl
  have hz_bound : ∀ n k, 1 + ‖z n k‖ ≤ Real.exp (c * ((k : ℝ) * η n)) * (1 + ‖x₀‖) := by
    intro n k; induction k with
    | zero => simp [hz_zero]
    | succ k ih =>
      have h1 : 1 + ‖z n (k + 1)‖ ≤ (1 + c * η n) * (1 + ‖z n k‖) := by
        have hstep := norm_add_le (z n k) (η n • sel (z n k))
        rw [norm_smul, Real.norm_of_nonneg (hη_pos n).le] at hstep
        have hg := hgrowth (z n k) (sel (z n k)) (hsel_mem (z n k))
        have hmul : η n * ‖sel (z n k)‖ ≤ η n * (c * (1 + ‖z n k‖)) :=
          mul_le_mul_of_nonneg_left hg (hη_pos n).le
        rw [hz_succ]; nlinarith
      have hexp : 1 + c * η n ≤ Real.exp (c * η n) := by linarith [Real.add_one_le_exp (c * η n)]
      have hmul2 := mul_le_mul hexp ih (by positivity) (Real.exp_pos (c * η n)).le
      have hrew : Real.exp (c * η n) * (Real.exp (c * ((k : ℝ) * η n)) * (1 + ‖x₀‖)) =
          Real.exp (c * (((k + 1 : ℕ) : ℝ) * η n)) * (1 + ‖x₀‖) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      exact h1.trans (hmul2.trans_eq hrew)
  let R : ℕ → ℝ := fun N ↦ Real.exp (c * ((N : ℝ) + 1)) * (1 + ‖x₀‖)
  let M : ℕ → ℝ≥0 := fun N ↦ ⟨c * (1 + R N), by positivity⟩
  let ηseq : ℕ → ℕ → ℝ := fun n _ ↦ η n
  have hηseq_pos : ∀ n k, 0 < ηseq n k := fun n _ ↦ hη_pos n
  have hηseq_div : ∀ n, ¬ Summable (ηseq n) := fun n hsum ↦ (hη_pos n).ne'
    (tendsto_nhds_unique (tendsto_const_nhds (x := η n)) hsum.tendsto_atTop_zero)
  have hstepClk : ∀ n k, stepClock (ηseq n) k = (k : ℝ) * η n := fun n k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [stepClock_succ, ih]; push_cast; ring
  have hz_mem_K : ∀ (N : ℕ) (n k : ℕ), stepClock (ηseq n) k ≤ (N : ℝ) + 1 →
      z n k ∈ Metric.closedBall (0 : E) (R N) := fun N n k hclk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; rw [hstepClk] at hclk
    have h1 := hz_bound n k
    have h2 : Real.exp (c * ((k : ℝ) * η n)) ≤ Real.exp (c * ((N : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hclk hc.le)
    have h3 : Real.exp (c * ((k : ℝ) * η n)) * (1 + ‖x₀‖) ≤ R N :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [norm_nonneg (z n k)]
  have hd_bdd : ∀ (N : ℕ) (n k : ℕ), stepClock (ηseq n) k ≤ (N : ℝ) + 1 →
      ‖-sel (z n k)‖ ≤ (M N : ℝ) := fun N n k hclk ↦ by
    rw [norm_neg]; have hzk := hz_mem_K N n k hclk
    rw [Metric.mem_closedBall, dist_zero_right] at hzk
    exact (hgrowth (z n k) (sel (z n k)) (hsel_mem (z n k))).trans
      (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  let w : ℕ → ℝ → E := fun n ↦ interpolatedPath (ηseq n) (z n)
  have hw_lip : ∀ N : ℕ, ∀ n ≥ N, LipschitzOnWith (M N) (w n) (Set.Icc (0 : ℝ) (N + 1)) :=
    fun N n _ ↦ lipschitzOnWith_interpolatedPath_Icc (hηseq_pos n) (hηseq_div n)
      (fun k ↦ by rw [hz_succ, smul_neg, sub_neg_eq_add]) (hd_bdd N n)
  have hw_mem : ∀ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) (N + 1),
      w n t ∈ Metric.closedBall (0 : E) (‖x₀‖ + (M N : ℝ) * ((N : ℝ) + 1)) := by
    intro N n hn t ht; rw [Metric.mem_closedBall, dist_zero_right]
    have hdist :=
      (lipschitzOnWith_iff_dist_le_mul.mp (hw_lip N n hn)) t ht 0 ⟨le_rfl, by positivity⟩
    rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
    have hw0 : w n 0 = x₀ := interpolatedPath_zero (ηseq n) (z n); rw [hw0] at hdist
    have hmul : (M N : ℝ) * t ≤ (M N : ℝ) * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left ht.2 (M N).coe_nonneg
    linarith [norm_sub_norm_le (w n t) x₀]
  obtain ⟨φ, γ, hφ_mono, hunif⟩ := exists_subseq_diag_Icc
    (fun N ↦ isCompact_closedBall (0 : E) (‖x₀‖ + (M N : ℝ) * ((N : ℝ) + 1))) hw_mem hw_lip
  refine ⟨γ, ?_, ?_⟩
  · have hlim0 : Tendsto (fun m ↦ w (φ m) 0) atTop (𝓝 (γ 0)) :=
      (hunif 0).tendsto_at ⟨le_rfl, by norm_num⟩
    have hconst0 : (fun m ↦ w (φ m) 0) = fun _ ↦ x₀ :=
      funext fun m ↦ interpolatedPath_zero (ηseq (φ m)) (z (φ m))
    rw [hconst0] at hlim0
    exact (tendsto_nhds_unique (tendsto_const_nhds (x := x₀)) hlim0).symm
  · rw [isIntervalDiffInclusionSol_Ici_iff]
    have hcont : ContinuousOn γ (Set.Ici 0) := by
      intro t ht; obtain ⟨N, hN⟩ := exists_nat_gt t
      have hsub_lip : LipschitzOnWith (M N) γ (Set.Icc (0 : ℝ) (N + 1)) := by
        rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
        refine le_of_tendsto (((hunif N).tendsto_at ha).dist ((hunif N).tendsto_at hb)) ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        exact (lipschitzOnWith_iff_dist_le_mul.mp
          (hw_lip N (φ m) (hm.trans (hφ_mono.id_le m)))) a ha b hb
      have hcont_Icc : ContinuousOn γ (Set.Icc (0 : ℝ) (N + 1)) := hsub_lip.continuousOn
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact (hcont_Icc.continuousWithinAt ⟨le_rfl, by positivity⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by positivity))
      · exact (hcont_Icc.continuousAt (Icc_mem_nhds ht_pos (by linarith))).continuousWithinAt
    refine ⟨hcont, fun T hT ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt T; have hT_le : T ≤ (N : ℝ) + 1 := by linarith
    have hlip_m : ∀ m, LipschitzOnWith (M N) (w (φ (m + N))) (Set.Icc (0 : ℝ) (N + 1)) :=
      fun m ↦ hw_lip N (φ (m + N)) ((Nat.le_add_left N m).trans (hφ_mono.id_le _))
    have hac_m : ∀ m, ∃ v : ℝ → E, IntervalIntegrable v volume 0 ((N : ℝ) + 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (N + 1),
          w (φ (m + N)) s = w (φ (m + N)) 0 + ∫ τ in (0 : ℝ)..s, v τ) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (N + 1))),
          HasDerivAt (w (φ (m + N))) (v s) s ∧ ‖v s‖ ≤ M N :=
      fun m ↦ lipschitzOnWith_isAbsolutelyContinuousOn (by positivity) (hlip_m m)
    choose vs hvs_int hvs_rep hvs_ae using hac_m
    have hvs_pert : ∀ m, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (N + 1))),
        vs m s ∈ setValuedEnlargement G (η (φ (m + N)) * (M N : ℝ)) (w (φ (m + N)) s) := by
      intro m
      have hcnt : ∀ᵐ s : ℝ, s ∉ Set.range (stepClock (ηseq (φ (m + N)))) := by
        rw [ae_iff]; simp only [not_not]
        exact (Set.countable_range (stepClock (ηseq (φ (m + N))))).measure_zero volume
      filter_upwards [hvs_ae m, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hcnt] with s ⟨hds, _⟩ hsmem hsnot
      have hs_pos : 0 < s := lt_of_le_of_ne hsmem.1 fun h0 ↦
        hsnot ⟨0, by rw [← h0, stepClock_zero]⟩
      obtain ⟨hle, hlt⟩ :=
        stepClockIndex_spec (hηseq_pos (φ (m + N))) (hηseq_div (φ (m + N))) hs_pos
      set k := stepClockIndex (ηseq (φ (m + N))) s
      have hd_within := hasDerivWithinAt_interpolatedPath_Ici (hηseq_pos (φ (m + N)))
        (z (φ (m + N))) (⟨hle, hlt⟩ : s ∈ Set.Ico _ _)
      have hvel_eq :
          (ηseq (φ (m + N)) k)⁻¹ • (z (φ (m + N)) (k + 1) - z (φ (m + N)) k) =
            sel (z (φ (m + N)) k) := by
        dsimp only [ηseq]
        rw [hz_succ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hη_pos (φ (m + N))).ne',
          one_smul]
      rw [hvel_eq] at hd_within
      have hveq : vs m s = sel (z (φ (m + N)) k) :=
        (uniqueDiffWithinAt_Ici s).eq_deriv _ hds.hasDerivWithinAt hd_within
      have hclk : stepClock (ηseq (φ (m + N))) k ≤ (N : ℝ) + 1 := hle.trans hsmem.2
      have hdist : dist (z (φ (m + N)) k) (w (φ (m + N)) s) ≤ η (φ (m + N)) * (M N : ℝ) := by
        rw [dist_comm]
        have h1 := dist_interpolatedPath_cell_le (z := z (φ (m + N)))
          (d := fun j ↦ -sel (z (φ (m + N)) j)) (hηseq_pos (φ (m + N)))
          (fun j ↦ by rw [hz_succ (φ (m + N)) j, smul_neg, sub_neg_eq_add]) ⟨hle, hlt.le⟩
        exact h1.trans
          (mul_le_mul_of_nonneg_left (hd_bdd N (φ (m + N)) k hclk) (hη_pos (φ (m + N))).le)
      refine ⟨z (φ (m + N)) k, hdist, sel (z (φ (m + N)) k), hsel_mem _, ?_⟩
      rw [hveq, dist_self]; exact mul_nonneg (hη_pos (φ (m + N))).le (M N).coe_nonneg
    have hδ_lim : Tendsto (fun m ↦ η (φ (m + N)) * (M N : ℝ)) atTop (𝓝 0) := by
      have hη_lim : Tendsto (fun m ↦ η (φ (m + N))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N))
      simpa only [zero_mul] using hη_lim.mul_const (M N : ℝ)
    have hsol_N := (isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement hG
      (isCompact_closedBall (0 : E) (‖x₀‖ + (M N : ℝ) * ((N : ℝ) + 1))) (by positivity)
      hvs_int hvs_rep hvs_pert hδ_lim hlip_m
      (fun m s hs ↦ hw_mem N (φ (m + N)) ((Nat.le_add_left N m).trans (hφ_mono.id_le _)) s hs)
      (tendstoUniformlyOn_comp_atTop (hunif N) (tendsto_add_atTop_nat N))).1
    obtain ⟨v, hv, hrep, hae⟩ := hsol_N 0 T hT.le (Set.Icc_subset_Icc_right hT_le)
    refine ⟨v, hv, hrep, hae.mono fun s hs ↦ ?_⟩
    simpa only [Set.mem_neg, neg_neg] using hs

section GlobalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global complete-solution existence under linear growth**: if `G : E → Set E` is a Marchaud
map on a finite-dimensional real normed space `E` satisfying linear growth
`∀ x, ∀ v ∈ G x, ‖v‖ ≤ c * (1 + ‖x‖)` for some `c > 0`, then through every `x₀ : E` there exists
a complete Carathéodory solution `x : ℝ → E` of `x'(t) ∈ G (x t)` with `x 0 = x₀`. -/
theorem exists_completeDiffInclusionSol_of_linearGrowth {G : E → Set E} (hG : IsMarchaudMap G)
    {c : ℝ} (hc : 0 < c) (hgrowth : ∀ x : E, ∀ v ∈ G x, ‖v‖ ≤ c * (1 + ‖x‖)) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ IsCompleteDiffInclusionSol G x := by
  obtain ⟨γ_pos, hpos0, hpos_sol⟩ := exists_forward_sol_of_linearGrowth hG hc hgrowth x₀
  have hG_neg : IsMarchaudMap (fun z ↦ -G z) := isMarchaudMap_neg hG
  have hgrowth_neg : ∀ x : E, ∀ v ∈ -G x, ‖v‖ ≤ c * (1 + ‖x‖) := by
    intro x v hv; rw [← norm_neg v]; exact hgrowth x (-v) (Set.mem_neg.mp hv)
  obtain ⟨γ_neg, hneg0, hneg_sol⟩ := exists_forward_sol_of_linearGrowth hG_neg hc hgrowth_neg x₀
  refine ⟨fun t ↦ if 0 ≤ t then γ_pos t else γ_neg (-t), ?_, ?_⟩
  · simp [hpos0]
  · exact isCompleteDiffInclusionSol_glue_zero
      (isIntervalDiffInclusionSol_Iic_of_neg hneg_sol) hpos_sol (by simp [hneg0, hpos0])

end GlobalExistence

/-! ## Strict Graphical Enlargements, Perturbed Solutions, and ICT Limit Sets -/

section PerturbedAndICT

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Strict graphical `δ`-enlargement `G^δ(x)` (Benaïm–Hofbauer–Sorin 2005): all `y : E` for which
there exist `z : E` and `c ∈ G z` with `‖z - x‖ < δ` and `‖y - c‖ < δ`. -/
def strictEnlargement (G : E → Set E) (δ : ℝ) (x : E) : Set E :=
  {y : E | ∃ z : E, ‖z - x‖ < δ ∧ ∃ c ∈ G z, ‖y - c‖ < δ}

/-- Definitional unfolding of `ODE.strictEnlargement`. -/
theorem strictEnlargement_def (G : E → Set E) (δ : ℝ) (x : E) :
    strictEnlargement G δ x = {y : E | ∃ z : E, ‖z - x‖ < δ ∧ ∃ c ∈ G z, ‖y - c‖ < δ} :=
  rfl

/-- Membership characterization for `ODE.strictEnlargement`. -/
@[simp, grind =]
theorem mem_strictEnlargement_iff {G : E → Set E} {δ : ℝ} {x y : E} :
    y ∈ strictEnlargement G δ x ↔ ∃ z : E, ‖z - x‖ < δ ∧ ∃ c ∈ G z, ‖y - c‖ < δ :=
  Iff.rfl

/-- Equivalence between `ODE.strictEnlargement` and the Benaïm–Hofbauer–Sorin infimum formula
`∃ z, ‖z - x‖ < δ ∧ sInf ((fun c ↦ ‖y - c‖) '' G z) < δ` when `G` has nonempty values. -/
theorem mem_strictEnlargement_iff_sInf {G : E → Set E} (hne : ∀ z : E, (G z).Nonempty)
    {δ : ℝ} {x y : E} :
    y ∈ strictEnlargement G δ x ↔
      ∃ z : E, ‖z - x‖ < δ ∧ sInf ((fun c ↦ ‖y - c‖) '' G z) < δ := by
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, hlt⟩
    have hbdd : BddBelow ((fun c ↦ ‖y - c‖) '' G z) :=
      ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd (Set.mem_image_of_mem _ hc)).trans_lt hlt
  · intro hinf
    obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((hne z).image _) hinf
    exact ⟨c, hc, hlt⟩

/-- Every strict graphical `δ`-enlargement is contained in `ODE.setValuedEnlargement G δ x`. -/
theorem strictEnlargement_subset_setValuedEnlargement (G : E → Set E) (δ : ℝ) (x : E) :
    strictEnlargement G δ x ⊆ setValuedEnlargement G δ x := by
  rintro y ⟨z, hz, c, hc, hyc⟩
  rw [← dist_eq_norm] at hz hyc
  exact ⟨z, hz.le, c, hc, hyc.le⟩

variable [NormedSpace ℝ E]

/-- Continuous-time perturbed solution of `w'(t) ∈ G (w t)` on `[0, ∞)` (Benaïm–Hofbauer–Sorin
2005, Definition II): `w` is continuous on `[0, ∞)`, locally absolutely continuous on every
`[a, b] ⊆ [0, ∞)`, and admits a gauge `δ : ℝ → ℝ` with `δ t → 0` as `t → ∞` such that
`deriv w t ∈ strictEnlargement G (δ t) (w t)` for almost every `t ≥ 0`. -/
def IsPerturbedInclusionSol (G : E → Set E) (w : ℝ → E) : Prop :=
  ContinuousOn w (Set.Ici 0) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → IsAbsolutelyContinuousOn w a b) ∧
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), deriv w t ∈ strictEnlargement G (δ t) (w t)

/-- Characterization of `ODE.IsPerturbedInclusionSol`. -/
@[simp, grind =]
theorem isPerturbedInclusionSol_iff {G : E → Set E} {w : ℝ → E} :
    IsPerturbedInclusionSol G w ↔
      ContinuousOn w (Set.Ici 0) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → IsAbsolutelyContinuousOn w a b) ∧
        ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), deriv w t ∈ strictEnlargement G (δ t) (w t) :=
  Iff.rfl

/-- Internal chain transitivity (ICT) of a compact set `Λ : Set E` for `G : E → Set E`
(Benaïm–Hofbauer–Sorin 2005, Definition 3.1): `Λ` is compact and every pair `a, b ∈ Λ` can be
joined by a finite sequence of exact Carathéodory solutions `φ_i` of length `t_i ≥ T` remaining
within `Metric.thickening ε Λ` with `ε`-jumps at endpoints. -/
def IsInternallyChainTransitive (G : E → Set E) (Λ : Set E) : Prop :=
  IsCompact Λ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ ε > (0 : ℝ), ∀ T > (0 : ℝ),
    ∃ (m : ℕ) (y : Fin (m + 1) → E) (t : Fin m → ℝ) (φ : Fin m → ℝ → E),
      0 < m ∧ (∀ i, y i ∈ Λ) ∧ y 0 = a ∧ y ⟨m, Nat.lt_succ_self m⟩ = b ∧
      (∀ i, T ≤ t i) ∧
      (∀ i, IsIntervalDiffInclusionSol G (Set.Icc 0 (t i)) (φ i)) ∧
      (∀ i, ∀ s ∈ Set.Icc 0 (t i), φ i s ∈ Metric.thickening ε Λ) ∧
      (∀ i : Fin m, dist (φ i 0) (y ⟨i.1, Nat.lt_succ_of_lt i.2⟩) < ε) ∧
      (∀ i : Fin m, dist (φ i (t i)) (y ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) < ε)

/-- Characterization of `ODE.IsInternallyChainTransitive`. -/
@[simp, grind =]
theorem isInternallyChainTransitive_iff {G : E → Set E} {Λ : Set E} :
    IsInternallyChainTransitive G Λ ↔
      IsCompact Λ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ ε > (0 : ℝ), ∀ T > (0 : ℝ),
        ∃ (m : ℕ) (y : Fin (m + 1) → E) (t : Fin m → ℝ) (φ : Fin m → ℝ → E),
          0 < m ∧ (∀ i, y i ∈ Λ) ∧ y 0 = a ∧ y ⟨m, Nat.lt_succ_self m⟩ = b ∧
          (∀ i, T ≤ t i) ∧
          (∀ i, IsIntervalDiffInclusionSol G (Set.Icc 0 (t i)) (φ i)) ∧
          (∀ i, ∀ s ∈ Set.Icc 0 (t i), φ i s ∈ Metric.thickening ε Λ) ∧
          (∀ i : Fin m, dist (φ i 0) (y ⟨i.1, Nat.lt_succ_of_lt i.2⟩) < ε) ∧
          (∀ i : Fin m, dist (φ i (t i)) (y ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) < ε) :=
  Iff.rfl

end Definitions

section BHSTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma exists_enlargement_bound_on_isCompact {G : E → Set E} (hG : IsMarchaudMap G)
    {K : Set E} (hK : IsCompact K) :
    ∃ (ρ₀ : ℝ) (M : ℝ≥0), 0 < ρ₀ ∧
      ∀ x ∈ K, ∀ δ ≤ ρ₀, ∀ d ∈ setValuedEnlargement G δ x, ‖d‖ ≤ M := by
  obtain ⟨ρ₀, hρ₀, M₀, _, hM_nhds⟩ := hG.isLocallyBounded.exists_nhds_bound_on_isCompact hK
  refine ⟨ρ₀, ⟨M₀ + ρ₀, by positivity⟩, hρ₀, fun x hx δ hδ d ⟨y, hy, w, hw, hdw⟩ ↦ ?_⟩
  have hwM : ‖w‖ ≤ M₀ := hM_nhds x hx y (hy.trans hδ) w hw
  have hd_sub : ‖d - w‖ ≤ ρ₀ := by rw [← dist_eq_norm]; exact hdw.trans hδ
  change ‖d‖ ≤ M₀ + ρ₀
  linarith [norm_sub_norm_le d w]

private lemma exists_shift_lipschitz_of_isPerturbedInclusionSol
    {G : E → Set E} (hG : IsMarchaudMap G) {w : ℝ → E}
    (hbdd : Bornology.IsBounded (w '' Set.Ici 0)) (hw : IsPerturbedInclusionSol G w) :
    ∃ (R : ℝ) (M : ℝ≥0) (T₁ : ℝ), 0 ≤ T₁ ∧
      (∀ t ≥ (0 : ℝ), w t ∈ Metric.closedBall (0 : E) R) ∧
      (∀ u ≥ T₁, LipschitzOnWith M (fun s ↦ w (u + s)) (Set.Ici 0)) ∧
      (∀ u ≥ T₁, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
          (∀ s ∈ Set.Icc a b, w (u + s) = w (u + a) + ∫ τ in a..s, v τ) ∧
          ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
            v s ∈ setValuedEnlargement G (hw.2.2.choose (u + s)) (w (u + s))) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hw_mem : ∀ t ≥ (0 : ℝ), w t ∈ Metric.closedBall (0 : E) R := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ ⟨t, ht, rfl⟩)
  obtain ⟨ρ₀, M, hρ₀, hM_en⟩ :=
    exists_enlargement_bound_on_isCompact hG (isCompact_closedBall (0 : E) R)
  let δ : ℝ → ℝ := hw.2.2.choose
  have hδ_lim : Tendsto δ atTop (𝓝 0) := hw.2.2.choose_spec.1
  have hδ_ae : ∀ᵐ t ∂(volume.restrict (Set.Ici 0)),
      deriv w t ∈ strictEnlargement G (δ t) (w t) := hw.2.2.choose_spec.2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hδ_lim.eventually (Metric.ball_mem_nhds 0 hρ₀))
  refine ⟨R, M, max T₁ 0, le_max_right _ _, hw_mem, ?_, ?_⟩
  · intro u hu
    have hu_nn : 0 ≤ u := (le_max_right T₁ 0).trans hu
    have hu_T₁ : T₁ ≤ u := (le_max_left T₁ 0).trans hu
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ (hs₁ : 0 ≤ s₁) s₂ (hs₂ : 0 ≤ s₂)
    wlog h12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge h12)
    obtain ⟨v, hv, hrep⟩ := hw.2.1 (u + s₁) (u + s₂) (add_nonneg hu_nn hs₁) (by linarith)
    have hnorm_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc (u + s₁) (u + s₂))), ‖v τ‖ ≤ M := by
      have hsub_Ici : Set.Icc (u + s₁) (u + s₂) ⊆ Set.Ici 0 :=
        fun _ h ↦ (add_nonneg hu_nn hs₁).trans h.1
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt (by linarith) hv hrep,
        ae_restrict_of_ae_restrict_of_subset hsub_Ici hδ_ae,
        ae_restrict_mem measurableSet_Icc] with τ hdt hpert hτ
      rw [← hdt.deriv]
      have hδτ : δ τ ≤ ρ₀ := by
        have hlt := Metric.mem_ball.mp (hT₁ τ (by linarith [hτ.1]))
        rw [Real.dist_eq, sub_zero] at hlt
        exact (le_abs_self _).trans hlt.le
      exact hM_en (w τ) (hw_mem τ (hsub_Ici hτ)) (δ τ) hδτ (deriv w τ)
        (strictEnlargement_subset_setValuedEnlargement G (δ τ) (w τ) hpert)
    have hlip := IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep hnorm_ae
    have hle := (lipschitzOnWith_iff_dist_le_mul.mp hlip) (u + s₁) ⟨le_rfl, by linarith⟩
      (u + s₂) ⟨by linarith, le_rfl⟩
    simpa [Real.dist_eq, add_sub_add_left_eq_sub] using hle
  · intro u hu a b ha hab
    have hu_nn : 0 ≤ u := (le_max_right T₁ 0).trans hu
    obtain ⟨v, hv, hrep⟩ := hw.2.1 (u + a) (u + b) (by linarith) (by linarith)
    have hv_shift : IntervalIntegrable (fun τ ↦ v (u + τ)) volume a b := by
      have hv1 : IntervalIntegrable (fun τ ↦ v (τ + u)) volume a b := by
        simpa only [add_sub_cancel_left] using hv.comp_add_right u
      exact hv1.congr_ae (Eventually.of_forall fun τ ↦ congrArg v (add_comm τ u))
    refine ⟨fun τ ↦ v (u + τ), hv_shift, fun s hs ↦ ?_, ?_⟩
    · dsimp only
      have hs0 : u + s ∈ Set.Icc (u + a) (u + b) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hint_eq : ∫ τ in a..s, v (u + τ) = ∫ τ in (u + a)..(u + s), v τ := by
        simpa only [add_comm _ u] using
          intervalIntegral.integral_comp_add_right v u (a := a) (b := s)
      rw [hint_eq, hrep (u + s) hs0]
    · have hae_d := IsAbsolutelyContinuousOn.ae_hasDerivAt (by linarith) hv hrep
      have hsub_Ici : Set.Icc (u + a) (u + b) ⊆ Set.Ici 0 :=
        fun _ h ↦ (by linarith : 0 ≤ u + a).trans h.1
      have hae_en : ∀ᵐ τ ∂(volume.restrict (Set.Icc (u + a) (u + b))),
          v τ ∈ setValuedEnlargement G (δ τ) (w τ) := by
        filter_upwards [hae_d, ae_restrict_of_ae_restrict_of_subset hsub_Ici hδ_ae] with τ hdt hpert
        rw [← hdt.deriv]
        exact strictEnlargement_subset_setValuedEnlargement G (δ τ) (w τ) hpert
      rw [ae_restrict_iff' measurableSet_Icc] at hae_en ⊢
      have hcomp :=
        (measurePreserving_add_left (volume : Measure ℝ) u).quasiMeasurePreserving.ae hae_en
      filter_upwards [hcomp] with s hs hsmem
      exact hs ⟨by linarith [hsmem.1], by linarith [hsmem.2]⟩

private lemma exists_time_approx_intervalDiffInclusionSol_of_isPerturbedInclusionSol
    {G : E → Set E} (hG : IsMarchaudMap G) {w : ℝ → E}
    (hbdd : Bornology.IsBounded (w '' Set.Ici 0)) (hw : IsPerturbedInclusionSol G w)
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    ∃ T₀ ≥ (0 : ℝ), ∀ u ≥ T₀, ∀ τ ∈ Set.Icc T (2 * T),
      ∃ φ : ℝ → E, IsIntervalDiffInclusionSol G (Set.Icc 0 τ) φ ∧
        ∀ s ∈ Set.Icc 0 τ, dist (w (u + s)) (φ s) < r := by
  obtain ⟨R, M, T₁, hT₁, hw_mem, hw_lip, hw_rep⟩ :=
    exists_shift_lipschitz_of_isPerturbedInclusionSol hG hbdd hw
  by_contra hnot; push Not at hnot
  have hstep_bad : ∀ n : ℕ, ∃ u : ℝ, max T₁ (n : ℝ) ≤ u ∧ ∃ τ : ℝ, τ ∈ Set.Icc T (2 * T) ∧
      ∀ φ : ℝ → E, IsIntervalDiffInclusionSol G (Set.Icc 0 τ) φ →
        ∃ s ∈ Set.Icc 0 τ, r ≤ dist (w (u + s)) (φ s) :=
    fun n ↦ hnot (max T₁ (n : ℝ)) (le_max_of_le_left hT₁)
  choose u hu_ge τ hτ_mem hno_approx using hstep_bad
  have hu_T₁ : ∀ n, T₁ ≤ u n := fun n ↦ (le_max_left T₁ (n : ℝ)).trans (hu_ge n)
  have hu_lim : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right T₁ (n : ℝ)).trans (hu_ge n))
      tendsto_natCast_atTop_atTop
  obtain ⟨τ_lim, hτ_lim_mem, ψ, hψ_mono, hτ_unif⟩ :=
    (isCompact_Icc (a := T) (b := 2 * T)).tendsto_subseq hτ_mem
  let γs : ℕ → ℝ → E := fun k s ↦ w (u (ψ k) + s)
  have hγs_mem : ∀ k, ∀ s ∈ Set.Icc 0 (2 * T), γs k s ∈ Metric.closedBall (0 : E) R :=
    fun k s hs ↦ hw_mem _ (by linarith [hT₁, hu_T₁ (ψ k), hs.1])
  have hγs_lip : ∀ k, LipschitzOnWith M (γs k) (Set.Icc 0 (2 * T)) := fun k ↦
    (hw_lip (u (ψ k)) (hu_T₁ (ψ k))).mono Set.Icc_subset_Ici_self
  obtain ⟨σ, φ_lim, hσ_mono, hunif_φ⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_bdd (by positivity)
      (isCompact_closedBall (0 : E) R) hγs_mem hγs_lip
  let idx : ℕ → ℕ := ψ ∘ σ
  have hidx_mono : StrictMono idx := hψ_mono.comp hσ_mono
  have hu_idx_lim : Tendsto (u ∘ idx) atTop atTop := hu_lim.comp hidx_mono.tendsto_atTop
  have hrep_idx : ∀ m, ∃ v : ℝ → E, IntervalIntegrable v volume 0 (2 * T) ∧
      (∀ s ∈ Set.Icc 0 (2 * T), w (u (idx m) + s) = w (u (idx m) + 0) + ∫ q in 0..s, v q) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (2 * T))),
        v s ∈ setValuedEnlargement G (hw.2.2.choose (u (idx m) + s)) (w (u (idx m) + s)) :=
    fun m ↦ hw_rep (u (idx m)) (hu_T₁ (idx m)) 0 (2 * T) le_rfl (by positivity)
  choose vs hvs_int hvs_rep hvs_pert using hrep_idx
  let δ : ℝ → ℝ := hw.2.2.choose
  have hδ_lim : Tendsto δ atTop (𝓝 0) := hw.2.2.choose_spec.1
  let δs : ℕ → ℝ := fun m ↦ sSup ((fun t ↦ min (max (δ t) 0) 1) '' Set.Ici (u (idx m)))
  have hS_ne : ∀ m, ((fun t ↦ min (max (δ t) 0) 1) '' Set.Ici (u (idx m))).Nonempty := fun m ↦
    ⟨_, u (idx m), le_rfl, rfl⟩
  have hS_bdd : ∀ m, BddAbove ((fun t ↦ min (max (δ t) 0) 1) '' Set.Ici (u (idx m))) := fun m ↦
    ⟨1, by rintro _ ⟨t, _, rfl⟩; exact min_le_right _ _⟩
  have hδs_lim : Tendsto δs atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Tε, hTε⟩ := eventually_atTop.mp (hδ_lim.eventually (Iio_mem_nhds (half_pos hε)))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hu_idx_lim.eventually (eventually_ge_atTop Tε))
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hnn : 0 ≤ δs m := le_csSup_of_le (hS_bdd m) ⟨u (idx m), le_rfl, rfl⟩
      (le_min (le_max_right _ _) zero_le_one)
    have hle : δs m ≤ ε / 2 := csSup_le (hS_ne m) <| by
      rintro _ ⟨t, ht, rfl⟩
      exact (min_le_left _ _).trans (max_le (hTε t ((hM₀ m hm).trans ht)).le (half_pos hε).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hδ_lim.eventually (Iic_mem_nhds zero_lt_one))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hu_idx_lim.eventually (eventually_ge_atTop T₂))
  have hpert_shift : ∀ k, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (2 * T))),
      vs (k + M₁) s ∈ setValuedEnlargement G (δs (k + M₁)) (w (u (idx (k + M₁)) + s)) := by
    intro k
    filter_upwards [hvs_pert (k + M₁), ae_restrict_mem measurableSet_Icc] with s hs_pert hs_mem
    obtain ⟨y, hy, c, hc, hvc⟩ := hs_pert
    have hu_M₁ : T₂ ≤ u (idx (k + M₁)) := hM₁ (k + M₁) (Nat.le_add_left M₁ k)
    have ht_ge : T₂ ≤ u (idx (k + M₁)) + s := hu_M₁.trans (le_add_of_nonneg_right hs_mem.1)
    have hδ_le1 : δ (u (idx (k + M₁)) + s) ≤ 1 := hT₂ _ ht_ge
    have hδ_le_δs : δ (u (idx (k + M₁)) + s) ≤ δs (k + M₁) :=
      (le_min (le_max_left _ _) hδ_le1).trans
        (le_csSup (hS_bdd (k + M₁)) ⟨u (idx (k + M₁)) + s, le_add_of_nonneg_right hs_mem.1, rfl⟩)
    exact ⟨y, hy.trans hδ_le_δs, c, hc, hvc.trans hδ_le_δs⟩
  have hunif_shift :
      TendstoUniformlyOn (fun k s ↦ w (u (idx (k + M₁)) + s)) φ_lim atTop (Set.Icc 0 (2 * T)) :=
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_φ ε hε)
      exact eventually_atTop.mpr ⟨N₀, fun k hk s hs ↦
        hN₀ (k + M₁) (hk.trans (Nat.le_add_right k M₁)) s hs⟩)
  have hφ_sol := (isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement hG
    (isCompact_closedBall (0 : E) R) (by positivity : (0 : ℝ) < 2 * T)
    (fun k ↦ hvs_int (k + M₁)) (fun k ↦ hvs_rep (k + M₁)) hpert_shift
    (hδs_lim.comp (tendsto_add_atTop_nat M₁))
    (fun k ↦ hγs_lip (σ (k + M₁))) (fun k ↦ hγs_mem (σ (k + M₁))) hunif_shift).1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_φ r hr)
  let m := idx K₀
  have hφ_sub : IsIntervalDiffInclusionSol G (Set.Icc 0 (τ m)) φ_lim :=
    hφ_sol.mono (Set.Icc_subset_Icc_right (hτ_mem m).2)
  obtain ⟨s, hs, hdist_ge⟩ := hno_approx m φ_lim hφ_sub
  have hs2T : s ∈ Set.Icc 0 (2 * T) := ⟨hs.1, hs.2.trans (hτ_mem m).2⟩
  have hlt := hK₀ K₀ le_rfl s hs2T
  rw [dist_comm] at hlt
  exact not_lt_of_ge hdist_ge hlt

/-- **Benaïm–Hofbauer–Sorin Theorem 3.6 (Internal chain transitivity of limit sets)**: if
`G : E → Set E` is a Marchaud map on a finite-dimensional real normed space `E` and `w : ℝ → E`
is a bounded perturbed solution of `w'(t) ∈ G (w t)` on `[0, ∞)`, then `ODE.omegaLimitSet w` is
internally chain transitive for `G`. -/
theorem isInternallyChainTransitive_omegaLimitSet_of_isBounded
    {G : E → Set E} (hG : IsMarchaudMap G) {w : ℝ → E}
    (hbdd : Bornology.IsBounded (w '' Set.Ici 0)) (hw : IsPerturbedInclusionSol G w) :
    IsInternallyChainTransitive G (omegaLimitSet w) := by
  classical
  have hcomp_cl : IsCompact (closure (w '' Set.Ici 0)) := hbdd.isCompact_closure
  refine ⟨isCompact_omegaLimitSet_of_isCompact_closure hcomp_cl,
    fun a ha b hb ε hε T hT ↦ ?_⟩
  have hev_U : ∀ᶠ t in atTop, w t ∈ Metric.thickening (ε / 4) (omegaLimitSet w) :=
    eventually_mem_of_isOpen_of_isCompact_closure hcomp_cl isOpen_thickening
      (Metric.self_subset_thickening (by positivity : (0 : ℝ) < ε / 4) (omegaLimitSet w))
  obtain ⟨T_U, hT_U⟩ := eventually_atTop.mp hev_U
  obtain ⟨T₀, _, happrox⟩ := exists_time_approx_intervalDiffInclusionSol_of_isPerturbedInclusionSol
    hG hbdd hw hT (by positivity : 0 < ε / 4)
  set Tstar : ℝ := max T_U T₀
  obtain ⟨sa, hsa_ge, hsa_lim, hwa_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge Tstar).mp ha
  obtain ⟨ka, hka⟩ := eventually_atTop.mp
    (hwa_lim.eventually (Metric.ball_mem_nhds a (by positivity : 0 < ε / 4)))
  let t_a : ℝ := sa ka
  have hta_star : Tstar ≤ t_a := hsa_ge ka
  have hwa_dist : dist (w t_a) a < ε / 4 := Metric.mem_ball.mp (hka ka le_rfl)
  obtain ⟨sb, hsb_ge, hsb_lim, hwb_lim⟩ :=
    (mem_omegaLimitSet_iff_exists_seq_ge (t_a + T)).mp hb
  obtain ⟨kb, hkb⟩ := eventually_atTop.mp
    (hwb_lim.eventually (Metric.ball_mem_nhds b (by positivity : 0 < ε / 4)))
  let t_b : ℝ := sb kb
  have htb_ge : t_a + T ≤ t_b := hsb_ge kb
  have hwb_dist : dist (w t_b) b < ε / 4 := Metric.mem_ball.mp (hkb kb le_rfl)
  let m : ℕ := Nat.floor ((t_b - t_a) / T)
  have hsub : T ≤ t_b - t_a := by dsimp only [t_b, t_a] at htb_ge; linarith
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div hT).mpr hsub)
  have hm_pos : 0 < m := hm_ge1
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let τ : ℝ := (t_b - t_a) / (m : ℝ)
  have hτ_mem : τ ∈ Set.Icc T (2 * T) := by
    refine ⟨(le_div_iff₀ hm_real_pos).mpr ?_, (div_le_iff₀ hm_real_pos).mpr ?_⟩
    · have hfl : (m : ℝ) ≤ (t_b - t_a) / T :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr (by linarith)) hT.le)
      calc T * (m : ℝ) ≤ T * ((t_b - t_a) / T) := mul_le_mul_of_nonneg_left hfl hT.le
        _ = t_b - t_a := mul_div_cancel₀ _ hT.ne'
    · have hlt : (t_b - t_a) / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
        linarith
      calc t_b - t_a = ((t_b - t_a) / T) * T := (div_mul_cancel₀ _ hT.ne').symm
        _ ≤ (2 * (m : ℝ)) * T := mul_le_mul_of_nonneg_right (hlt.le.trans hm1) hT.le
        _ = 2 * T * (m : ℝ) := by ring
  have hseg : ∀ i : Fin m, ∃ φ : ℝ → E, IsIntervalDiffInclusionSol G (Set.Icc 0 τ) φ ∧
      ∀ s ∈ Set.Icc 0 τ, dist (w (t_a + (i.1 : ℝ) * τ + s)) (φ s) < ε / 4 := fun i ↦
    happrox (t_a + (i.1 : ℝ) * τ) (by
      have h1 : T₀ ≤ Tstar := le_max_right _ _
      have h2 : 0 ≤ (i.1 : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hτ_mem.1)
      linarith) τ hτ_mem
  choose φ hφ_sol hφ_close using hseg
  let grid : ℕ → ℝ := fun j ↦ t_a + (j : ℝ) * τ
  have hgrid_ge : ∀ j : ℕ, T_U ≤ grid j := fun j ↦ by
    have h1 : T_U ≤ Tstar := le_max_left _ _
    have h2 : 0 ≤ (j : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hτ_mem.1)
    dsimp [grid]; linarith
  have hgrid_m : grid m = t_b := by dsimp only [grid, τ]; field_simp [hm_real_pos.ne']; ring
  have hy_ex : ∀ j : Fin (m + 1), ∃ z ∈ omegaLimitSet w, dist (w (grid j.1)) z < ε / 4 := by
    intro j
    by_cases hj0 : j.1 = 0
    · exact ⟨a, ha, by simpa [grid, hj0] using hwa_dist⟩
    · by_cases hjm : j.1 = m
      · exact ⟨b, hb, by simpa [hjm, hgrid_m] using hwb_dist⟩
      · exact Metric.mem_thickening_iff.mp (hT_U (grid j.1) (hgrid_ge j.1))
  choose y_raw hy_raw_mem hy_raw_dist using hy_ex
  let y : Fin (m + 1) → E := fun j ↦
    if hj0 : j.1 = 0 then a else if hjm : j.1 = m then b else y_raw j
  have hy_mem : ∀ j, y j ∈ omegaLimitSet w := fun j ↦ by
    dsimp [y]; split_ifs <;> simp_all
  have hy_dist : ∀ j : Fin (m + 1), dist (w (grid j.1)) (y j) < ε / 4 := fun j ↦ by
    dsimp [y]; split_ifs with hj0 hjm
    · simpa [grid, hj0] using hwa_dist
    · simpa [hjm, hgrid_m] using hwb_dist
    · exact hy_raw_dist j
  refine ⟨m, y, fun _ ↦ τ, φ, hm_pos, hy_mem, ?_, ?_, fun _ ↦ hτ_mem.1, hφ_sol, ?_, ?_, ?_⟩
  · simp [y]
  · simp [y, Nat.pos_iff_ne_zero.mp hm_pos]
  · intro i s hs
    have htu : T_U ≤ t_a + (i.1 : ℝ) * τ + s := by
      have h1 : T_U ≤ Tstar := le_max_left _ _
      have h2 : 0 ≤ (i.1 : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) (hT.le.trans hτ_mem.1)
      linarith [hs.1]
    obtain ⟨p, hpΛ, hwp⟩ := Metric.mem_thickening_iff.mp (hT_U _ htu)
    refine Metric.mem_thickening_iff.mpr ⟨p, hpΛ, ?_⟩
    have htri := dist_triangle (φ i s) (w (t_a + (i.1 : ℝ) * τ + s)) p
    have h1 : dist (φ i s) (w (t_a + (i.1 : ℝ) * τ + s)) < ε / 4 := by
      rw [dist_comm]; exact hφ_close i s hs
    linarith
  · intro i
    have h1 : dist (φ i 0) (w (grid i.1)) < ε / 4 := by
      rw [dist_comm]; simpa [grid] using hφ_close i 0 ⟨le_rfl, hT.le.trans hτ_mem.1⟩
    linarith [dist_triangle (φ i 0) (w (grid i.1)) (y ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
      hy_dist ⟨i.1, Nat.lt_succ_of_lt i.2⟩]
  · intro i
    have hgrid_succ : t_a + (i.1 : ℝ) * τ + τ = grid (i.1 + 1) := by dsimp [grid]; push_cast; ring
    have h1 : dist (φ i τ) (w (grid (i.1 + 1))) < ε / 4 := by
      rw [dist_comm, ← hgrid_succ]; exact hφ_close i τ ⟨hT.le.trans hτ_mem.1, le_rfl⟩
    linarith [dist_triangle (φ i τ) (w (grid (i.1 + 1))) (y ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
      hy_dist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩]

omit [FiniteDimensional ℝ E] in
private lemma isIntervalDiffInclusionSol_rev_Icc {G : E → Set E} {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ → E} (hφ : IsIntervalDiffInclusionSol G (Set.Icc 0 T) φ) :
    IsIntervalDiffInclusionSol (fun w ↦ -G w) (Set.Icc 0 T) (fun s ↦ φ (T - s)) := by
  obtain ⟨v, hv, hrep, hae⟩ := hφ 0 T hT Subset.rfl
  let w : ℝ → E := fun s ↦ -v (T - s)
  have hw_int : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_comp_sub_left (T := T) hT (by simpa using hv)).neg.congr_ae
      (Eventually.of_forall fun s ↦ by simp [w])
  refine isIntervalDiffInclusionSol_Icc_of_rep_ae hT hw_int (fun s hs ↦ ?_) ?_
  · have hTs : T - s ∈ Set.Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hint : ∫ q in 0..s, w q = - ∫ q in (T - s)..T, v q := by
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left v T (a := 0) (b := s)
    have hsplit : ∫ q in 0..T, v q = (∫ q in 0..(T - s), v q) + ∫ q in (T - s)..T, v q := by
      have hsub1 : Set.uIcc 0 (T - s) ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le hTs.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hTs.2
      have hsub2 : Set.uIcc (T - s) T ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le hTs.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left hTs.1
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set hsub1) (hv.mono_set hsub2)).symm
    have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
    have h0 : T - 0 = T := sub_zero T
    rw [hint, hrep (T - s) hTs, h0, hrep T hTmem, hsplit]
    abel
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.addRight (-T)).trans (MeasurableEquiv.neg ℝ)
    have he : (fun s : ℝ ↦ T - s) = e := by
      ext s
      simp only [e, MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_addRight,
        MeasurableEquiv.neg_apply]
      ring
    have hmp : MeasurePreserving (fun s : ℝ ↦ T - s) volume volume := by
      rw [he]
      exact measurePreserving_neg_volume.comp
        (measurePreserving_add_right (volume : Measure ℝ) (-T))
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with s hs hsmem
    have hmem : v (T - s) ∈ G (φ (T - s)) := hs ⟨by linarith [hsmem.2], by linarith [hsmem.1]⟩
    simpa only [w, Set.mem_neg, neg_neg] using hmem

omit [FiniteDimensional ℝ E] in
private lemma isIntervalDiffInclusionSol_Ici_of_Icc_nat {G : E → Set E} {x : ℝ → E}
    (hx : ∀ N : ℕ, IsIntervalDiffInclusionSol G (Set.Icc 0 ((N : ℝ) + 1)) x) :
    IsIntervalDiffInclusionSol G (Set.Ici 0) x := by
  intro a b hab hsub
  obtain ⟨N, hN⟩ := exists_nat_gt b
  exact hx N a b hab fun s hs ↦ ⟨(hsub hs : 0 ≤ s), hs.2.trans (by linarith)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_of_tendstoUniformlyOn_thickening {Λ : Set E} (hΛ : IsClosed Λ) (hne : Λ.Nonempty)
    {γs : ℕ → ℝ → E} {γ : ℝ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hunif : ∀ N : ℕ, TendstoUniformlyOn γs γ atTop (Set.Icc (0 : ℝ) (N + 1)))
    (htube : ∀ N : ℕ, ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (N + 1),
      γs (k + N) s ∈ Metric.thickening (r (k + N)) Λ) :
    ∀ s ≥ (0 : ℝ), γ s ∈ Λ := by
  intro s hs; obtain ⟨N, hN⟩ := exists_nat_gt s
  have hs_N : s ∈ Set.Icc (0 : ℝ) (N + 1) := ⟨hs, hN.le.trans (by linarith)⟩
  have hinf_lim := (Metric.continuous_infDist_pt Λ).continuousAt.tendsto.comp
    (((hunif N).tendsto_at hs_N).comp (tendsto_add_atTop_nat N))
  refine (hΛ.mem_iff_infDist_zero hne).mpr (le_antisymm (le_of_tendsto_of_tendsto' hinf_lim
    (hr.comp (tendsto_add_atTop_nat N)) fun k ↦ ?_) Metric.infDist_nonneg)
  obtain ⟨p, hpΛ, hdist⟩ := Metric.mem_thickening_iff.mp (htube N k s hs_N)
  exact (Metric.infDist_le_dist_of_mem hpΛ).trans hdist.le

/-- **Benaïm–Hofbauer–Sorin Lemma 3.5 (Existence of complete trajectories in compact ICT sets)**:
if `G : E → Set E` is a Marchaud map on a finite-dimensional real normed space `E` and `Λ : Set E`
is internally chain transitive for `G`, then through every point `z ∈ Λ` there exists a complete
Carathéodory solution `x : ℝ → E` of `x'(t) ∈ G (x t)` on `ℝ` with `x 0 = z` and `x t ∈ Λ` for
all `t ∈ ℝ`. -/
theorem IsInternallyChainTransitive.exists_completeDiffInclusionSol
    {G : E → Set E} (hG : IsMarchaudMap G) {Λ : Set E}
    (hΛ : IsInternallyChainTransitive G Λ) {z : E} (hz : z ∈ Λ) :
    ∃ x : ℝ → E, x 0 = z ∧ IsCompleteDiffInclusionSol G x ∧ ∀ t : ℝ, x t ∈ Λ := by
  classical
  have hΛ_comp : IsCompact Λ := hΛ.1
  have hchain : ∀ n : ℕ, ∃ (m : ℕ) (y : Fin (m + 1) → E) (t : Fin m → ℝ) (φ : Fin m → ℝ → E),
      0 < m ∧ (∀ i, y i ∈ Λ) ∧ y 0 = z ∧ y ⟨m, Nat.lt_succ_self m⟩ = z ∧
      (∀ i, (n : ℝ) + 1 ≤ t i) ∧ (∀ i, IsIntervalDiffInclusionSol G (Set.Icc 0 (t i)) (φ i)) ∧
      (∀ i, ∀ s ∈ Set.Icc 0 (t i), φ i s ∈ Metric.thickening (1 / ((n : ℝ) + 1)) Λ) ∧
      (∀ i : Fin m, dist (φ i 0) (y ⟨i.1, Nat.lt_succ_of_lt i.2⟩) < 1 / ((n : ℝ) + 1)) ∧
      (∀ i : Fin m, dist (φ i (t i)) (y ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) < 1 / ((n : ℝ) + 1)) :=
    fun n ↦ hΛ.2 z hz z hz (1 / ((n : ℝ) + 1)) (by positivity) ((n : ℝ) + 1) (by positivity)
  choose m y t φ hm_pos _ hy0 hym ht_ge hsol htube hjump0 hjump1 using hchain
  let i₀ : ∀ n, Fin (m n) := fun n ↦ ⟨0, hm_pos n⟩
  let i₁ : ∀ n, Fin (m n) := fun n ↦ ⟨m n - 1, Nat.sub_lt (hm_pos n) zero_lt_one⟩
  let φ_pos : ℕ → ℝ → E := fun n ↦ φ n (i₀ n)
  let ψ_neg : ℕ → ℝ → E := fun n s ↦ φ n (i₁ n) (t n (i₁ n) - s)
  obtain ⟨R₀, hR₀⟩ := hΛ_comp.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0 + 1
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_comp : IsCompact K := isCompact_closedBall (0 : E) R
  have hthick_sub : ∀ n : ℕ, Metric.thickening (1 / ((n : ℝ) + 1)) Λ ⊆ K := by
    intro n x hx; obtain ⟨p, hpΛ, hxp⟩ := Metric.mem_thickening_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp_le : ‖p‖ ≤ max R₀ 0 := by
      have hp1 := Metric.mem_closedBall.mp (hR₀ hpΛ); rw [dist_zero_right] at hp1
      exact hp1.trans (le_max_left _ _)
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [norm_sub_norm_le x p, dist_eq_norm x p ▸ hxp]
  obtain ⟨_, M, _, hM_bdd⟩ := exists_enlargement_bound_on_isCompact hG hK_comp
  have hM_exact : ∀ x ∈ K, ∀ v ∈ G x, ‖v‖ ≤ M := fun x hx v hv ↦
    hM_bdd x hx 0 (by positivity) v ⟨x, by simp, v, hv, by simp⟩
  have hφ_pos_sol : ∀ n, IsIntervalDiffInclusionSol G (Set.Icc 0 (t n (i₀ n))) (φ_pos n) :=
    fun n ↦ hsol n (i₀ n)
  have hψ_neg_sol : ∀ n, IsIntervalDiffInclusionSol (fun w ↦ -G w)
      (Set.Icc 0 (t n (i₁ n))) (ψ_neg n) :=
    fun n ↦ isIntervalDiffInclusionSol_rev_Icc (by linarith [ht_ge n (i₁ n)]) (hsol n (i₁ n))
  have hφ_pos_mem : ∀ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (0 : ℝ) (N + 1), φ_pos n s ∈ K :=
    fun N n hn s hs ↦ hthick_sub n (htube n (i₀ n) s
      ⟨hs.1, hs.2.trans ((by gcongr : (N : ℝ) + 1 ≤ (n : ℝ) + 1).trans (ht_ge n (i₀ n)))⟩)
  have hψ_neg_mem : ∀ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (0 : ℝ) (N + 1), ψ_neg n s ∈ K :=
    fun N n hn s hs ↦ hthick_sub n (htube n (i₁ n) (t n (i₁ n) - s) ⟨by
      have hle_t : (N : ℝ) + 1 ≤ t n (i₁ n) :=
        (by gcongr : (N : ℝ) + 1 ≤ (n : ℝ) + 1).trans (ht_ge n (i₁ n))
      linarith [hs.2], by linarith [hs.1]⟩)
  have hφ_pos_lip : ∀ N : ℕ, ∀ n ≥ N, LipschitzOnWith M (φ_pos n) (Set.Icc (0 : ℝ) (N + 1)) := by
    intro N n hn
    have hsub : Set.Icc (0 : ℝ) (N + 1) ⊆ Set.Icc 0 (t n (i₀ n)) :=
      Set.Icc_subset_Icc_right ((by gcongr : (N : ℝ) + 1 ≤ (n : ℝ) + 1).trans (ht_ge n (i₀ n)))
    obtain ⟨v, hv, hrep, hae⟩ := (hφ_pos_sol n) 0 ((N : ℝ) + 1) (by positivity) hsub
    refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hvs hsmem
    exact hM_exact (φ_pos n s) (hφ_pos_mem N n hn s hsmem) (v s) hvs
  have hψ_neg_lip : ∀ N : ℕ, ∀ n ≥ N, LipschitzOnWith M (ψ_neg n) (Set.Icc (0 : ℝ) (N + 1)) := by
    intro N n hn
    have hsub : Set.Icc (0 : ℝ) (N + 1) ⊆ Set.Icc 0 (t n (i₁ n)) :=
      Set.Icc_subset_Icc_right ((by gcongr : (N : ℝ) + 1 ≤ (n : ℝ) + 1).trans (ht_ge n (i₁ n)))
    obtain ⟨v, hv, hrep, hae⟩ := (hψ_neg_sol n) 0 ((N : ℝ) + 1) (by positivity) hsub
    refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hvs hsmem
    rw [← norm_neg (v s)]
    exact hM_exact (ψ_neg n s) (hψ_neg_mem N n hn s hsmem) (-v s) (Set.mem_neg.mp hvs)
  obtain ⟨α, x_pos, hα_mono, hunif_pos⟩ :=
    exists_subseq_diag_Icc (fun _ ↦ hK_comp) hφ_pos_mem hφ_pos_lip
  obtain ⟨β, x_neg_rev, hβ_mono, hunif_neg_sub⟩ := exists_subseq_diag_Icc (fun _ ↦ hK_comp)
    (fun N m hm s hs ↦ hψ_neg_mem N (α m) (hm.trans (hα_mono.id_le m)) s hs)
    (fun N m hm ↦ hψ_neg_lip N (α m) (hm.trans (hα_mono.id_le m)))
  let idx : ℕ → ℕ := α ∘ β
  have hidx_mono : StrictMono idx := hα_mono.comp hβ_mono
  have hunif_pos' : ∀ N : ℕ,
      TendstoUniformlyOn (fun k ↦ φ_pos (idx k)) x_pos atTop (Set.Icc (0 : ℝ) (N + 1)) :=
    fun N ↦ tendstoUniformlyOn_comp_atTop (hunif_pos N) hβ_mono.tendsto_atTop
  have hunif_neg' : ∀ N : ℕ,
      TendstoUniformlyOn (fun k ↦ ψ_neg (idx k)) x_neg_rev atTop (Set.Icc (0 : ℝ) (N + 1)) :=
    hunif_neg_sub
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((idx k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_mono.tendsto_atTop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((0 : ℕ) + 1) := ⟨le_rfl, by norm_num⟩
  have hx_pos_0 : x_pos 0 = z := by
    have hlim1 : Tendsto (fun k ↦ dist (φ_pos (idx k) 0) z) atTop (𝓝 (dist (x_pos 0) z)) :=
      ((hunif_pos' 0).tendsto_at h0_mem).dist tendsto_const_nhds
    exact dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' hlim1 hinv_lim fun k ↦ by
      simpa [φ_pos, i₀, hy0] using (hjump0 (idx k) (i₀ (idx k))).le) dist_nonneg)
  have hx_neg_0 : x_neg_rev 0 = z := by
    have hlim1 : Tendsto (fun k ↦ dist (ψ_neg (idx k) 0) z) atTop (𝓝 (dist (x_neg_rev 0) z)) :=
      ((hunif_neg' 0).tendsto_at h0_mem).dist tendsto_const_nhds
    refine dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' hlim1 hinv_lim fun k ↦ ?_)
      dist_nonneg)
    have h1 : dist (ψ_neg (idx k) 0)
        (y (idx k) ⟨(i₁ (idx k)).1 + 1, Nat.succ_lt_succ (i₁ (idx k)).2⟩) <
        1 / ((idx k : ℝ) + 1) := by simpa [ψ_neg, sub_zero] using hjump1 (idx k) (i₁ (idx k))
    have hi1_eq : (⟨(i₁ (idx k)).1 + 1, Nat.succ_lt_succ (i₁ (idx k)).2⟩ :
        Fin (m (idx k) + 1)) = ⟨m (idx k), Nat.lt_succ_self (m (idx k))⟩ := by
      ext; dsimp [i₁]; exact Nat.sub_add_cancel (hm_pos (idx k))
    rw [hi1_eq, hym (idx k)] at h1; exact h1.le
  have hx_pos_sol : IsIntervalDiffInclusionSol G (Set.Ici 0) x_pos := by
    refine isIntervalDiffInclusionSol_Ici_of_Icc_nat fun N ↦ ?_
    have hsub : ∀ k, Set.Icc (0 : ℝ) (N + 1) ⊆ Set.Icc 0 (t (idx (k + N)) (i₀ (idx (k + N)))) :=
      fun k ↦ Set.Icc_subset_Icc_right ((by
        exact_mod_cast Nat.succ_le_succ ((Nat.le_add_left N k).trans (hidx_mono.id_le (k + N))) :
        (N : ℝ) + 1 ≤ (idx (k + N) : ℝ) + 1).trans (ht_ge _ _))
    have hac : ∀ k, ∃ v : ℝ → E, IntervalIntegrable v volume 0 ((N : ℝ) + 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (N + 1),
          φ_pos (idx (k + N)) s = φ_pos (idx (k + N)) 0 + ∫ q in (0 : ℝ)..s, v q) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (N + 1))), v s ∈ G (φ_pos (idx (k + N)) s) :=
      fun k ↦ (hφ_pos_sol (idx (k + N))) 0 ((N : ℝ) + 1) (by positivity) (hsub k)
    choose vs hvs_int hvs_rep hvs_ae using hac
    exact (isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement hG hK_comp
      (by positivity : (0 : ℝ) < (N : ℝ) + 1) hvs_int hvs_rep
      (fun k ↦ (hvs_ae k).mono fun s hs ↦ ⟨φ_pos (idx (k + N)) s, by simp, vs k s, hs, by simp⟩)
      tendsto_const_nhds
      (fun k ↦ hφ_pos_lip N (idx (k + N)) ((Nat.le_add_left N k).trans (hidx_mono.id_le _)))
      (fun k ↦ hφ_pos_mem N (idx (k + N)) ((Nat.le_add_left N k).trans (hidx_mono.id_le _)))
      (tendstoUniformlyOn_comp_atTop (hunif_pos' N) (tendsto_add_atTop_nat N))).1
  have hx_neg_rev_sol : IsIntervalDiffInclusionSol (fun w ↦ -G w) (Set.Ici 0) x_neg_rev := by
    refine isIntervalDiffInclusionSol_Ici_of_Icc_nat fun N ↦ ?_
    have hsub : ∀ k, Set.Icc (0 : ℝ) (N + 1) ⊆ Set.Icc 0 (t (idx (k + N)) (i₁ (idx (k + N)))) :=
      fun k ↦ Set.Icc_subset_Icc_right ((by
        exact_mod_cast Nat.succ_le_succ ((Nat.le_add_left N k).trans (hidx_mono.id_le (k + N))) :
        (N : ℝ) + 1 ≤ (idx (k + N) : ℝ) + 1).trans (ht_ge _ _))
    have hac : ∀ k, ∃ v : ℝ → E, IntervalIntegrable v volume 0 ((N : ℝ) + 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (N + 1),
          ψ_neg (idx (k + N)) s = ψ_neg (idx (k + N)) 0 + ∫ q in (0 : ℝ)..s, v q) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (N + 1))), v s ∈ -G (ψ_neg (idx (k + N)) s) :=
      fun k ↦ (hψ_neg_sol (idx (k + N))) 0 ((N : ℝ) + 1) (by positivity) (hsub k)
    choose vs hvs_int hvs_rep hvs_ae using hac
    exact (isIntervalDiffInclusionSol_Icc_of_tendstoUniformlyOn_enlargement
      (isMarchaudMap_neg hG) hK_comp (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      hvs_int hvs_rep
      (fun k ↦ (hvs_ae k).mono fun s hs ↦ ⟨ψ_neg (idx (k + N)) s, by simp, vs k s, hs, by simp⟩)
      tendsto_const_nhds
      (fun k ↦ hψ_neg_lip N (idx (k + N)) ((Nat.le_add_left N k).trans (hidx_mono.id_le _)))
      (fun k ↦ hψ_neg_mem N (idx (k + N)) ((Nat.le_add_left N k).trans (hidx_mono.id_le _)))
      (tendstoUniformlyOn_comp_atTop (hunif_neg' N) (tendsto_add_atTop_nat N))).1
  have hx_pos_mem : ∀ s ≥ (0 : ℝ), x_pos s ∈ Λ :=
    mem_of_tendstoUniformlyOn_thickening hΛ_comp.isClosed ⟨z, hz⟩ hinv_lim hunif_pos'
      fun N k s hs ↦ htube (idx (k + N)) (i₀ (idx (k + N))) s ⟨hs.1, hs.2.trans ((by
        exact_mod_cast Nat.succ_le_succ ((Nat.le_add_left N k).trans (hidx_mono.id_le (k + N))) :
        (N : ℝ) + 1 ≤ (idx (k + N) : ℝ) + 1).trans (ht_ge _ _))⟩
  have hx_neg_mem : ∀ s ≥ (0 : ℝ), x_neg_rev s ∈ Λ :=
    mem_of_tendstoUniformlyOn_thickening hΛ_comp.isClosed ⟨z, hz⟩ hinv_lim hunif_neg'
      fun N k s hs ↦ htube (idx (k + N)) (i₁ (idx (k + N)))
        (t (idx (k + N)) (i₁ (idx (k + N))) - s) ⟨by
          have hle_t : s ≤ t (idx (k + N)) (i₁ (idx (k + N))) := hs.2.trans ((by
            exact_mod_cast Nat.succ_le_succ
              ((Nat.le_add_left N k).trans (hidx_mono.id_le (k + N))) :
            (N : ℝ) + 1 ≤ (idx (k + N) : ℝ) + 1).trans (ht_ge _ _))
          linarith, by linarith [hs.1]⟩
  refine ⟨fun u ↦ if 0 ≤ u then x_pos u else x_neg_rev (-u), ?_, ?_, ?_⟩
  · simp [hx_pos_0]
  · exact isCompleteDiffInclusionSol_glue_zero
      (isIntervalDiffInclusionSol_Iic_of_neg hx_neg_rev_sol) hx_pos_sol
      (by simp [hx_neg_0, hx_pos_0])
  · intro u; dsimp only; split_ifs with hu
    · exact hx_pos_mem u hu
    · exact hx_neg_mem (-u) (by linarith)

/-- **Benaïm–Hofbauer–Sorin limit-set invariance theorem**: if `G : E → Set E` is a Marchaud map
on a finite-dimensional real normed space `E`, `w : ℝ → E` is a bounded perturbed solution of
`w'(t) ∈ G (w t)` on `[0, ∞)`, and `z ∈ ODE.omegaLimitSet w`, then there exists a complete
Carathéodory solution `x : ℝ → E` of `x'(t) ∈ G (x t)` on `ℝ` with `x 0 = z` and
`x t ∈ ODE.omegaLimitSet w` for all `t ∈ ℝ`. -/
theorem exists_completeDiffInclusionSol_mem_omegaLimitSet
    {G : E → Set E} (hG : IsMarchaudMap G) {w : ℝ → E}
    (hbdd : Bornology.IsBounded (w '' Set.Ici 0)) (hw : IsPerturbedInclusionSol G w)
    {z : E} (hz : z ∈ omegaLimitSet w) :
    ∃ x : ℝ → E, x 0 = z ∧ IsCompleteDiffInclusionSol G x ∧ ∀ t : ℝ, x t ∈ omegaLimitSet w :=
  have hict := isInternallyChainTransitive_omegaLimitSet_of_isBounded hG hbdd hw
  hict.exists_completeDiffInclusionSol hG hz

end BHSTheorems

end PerturbedAndICT

end ODE
