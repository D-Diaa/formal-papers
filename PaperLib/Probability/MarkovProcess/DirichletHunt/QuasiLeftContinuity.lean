/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagFiltration
public import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagRegularization
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalTransition
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet

import PaperLib.Probability.MarkovProcess.DirichletHunt.HuntMarkovProperties
import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Quasi-Left-Continuity of Dirichlet Hunt Processes

Proves quasi-left-continuity of the canonical càdlàg path measures `huntProb rts x` associated
with a rational transition semigroup `rts : RationalTransitionSemigroup ℰ` of a symmetric
Dirichlet form `ℰ` under standard Lean axioms: for every monotone sequence `τ` of stopping times
with respect to the right-continuous canonical filtration `cadlagRightContFilt E`, almost surely
on `{(⨆ n, τ n) < ⊤}` the stopped positions `cadlagEval ((τ n γ).untopD 0) γ` converge to
`cadlagEval (((⨆ n, τ n) γ).untopD 0) γ`.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Topology CompactlySupported

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, his⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, his]⟩

private lemma option_elim_infty {E : Type u} {α : Type*} (b : α) (f : E → α) :
    Option.elim (OnePoint.infty : OnePoint E) b f = b := rfl

private lemma option_elim_some {E : Type u} {α : Type*} (a : E) (b : α) (f : E → α) :
    Option.elim (OnePoint.some a) b f = f a := rfl

private lemma onePoint_some_inj {E : Type u} {a b : E}
    (h : OnePoint.some a = OnePoint.some b) : a = b :=
  Option.some_injective E h

section Helpers

variable {E : Type u} [TopologicalSpace E]

private lemma exists_bound_continuous (h : C(OnePoint E, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : OnePoint E, |h y| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun y ↦ (hC y (mem_univ y)).trans (le_max_left _ _)⟩

private lemma exists_bound_cc (f : C_c(E, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : OnePoint E, |Option.elim y 0 (f : E → ℝ)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous (onePointExtendCc f)
  exact ⟨M, hM0, fun y ↦ by rw [← onePointExtendCc_eq_option_elim]; exact hM y⟩

private lemma measurable_option_elim_cc (f : C_c(E, ℝ)) :
    @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _
      (fun y ↦ Option.elim y 0 (f : E → ℝ)) := by
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  rw [show (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) = onePointExtendCc f from
    funext fun y ↦ (onePointExtendCc_eq_option_elim f y).symm]
  exact (onePointExtendCc f).continuous.measurable

private lemma measurable_option_elim_real [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Measurable g) :
    @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _ (fun y ↦ Option.elim y 0 g) := by
  classical
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  intro S hS
  rw [show (fun y : OnePoint E ↦ Option.elim y 0 g) ⁻¹' S =
      (OnePoint.some '' (g ⁻¹' S)) ∪ (if (0 : ℝ) ∈ S then {OnePoint.infty} else ∅) from by
    ext y
    cases y with
    | infty =>
      simp only [mem_preimage, mem_union, mem_image, OnePoint.coe_ne_infty, and_false,
        exists_false, false_or, option_elim_infty]
      by_cases h0 : (0 : ℝ) ∈ S
      · simp [h0]
      · simp [h0]
    | coe a =>
      simp only [mem_preimage, mem_union, mem_image, option_elim_some]
      refine ⟨fun ha ↦ Or.inl ⟨a, ha, rfl⟩, fun h ↦ h.elim (fun ⟨_, hc, hca⟩ ↦
        onePoint_some_inj hca ▸ hc) fun hinf ↦ ?_⟩
      by_cases h0 : (0 : ℝ) ∈ S
      · simp [h0, OnePoint.coe_ne_infty] at hinf
      · simp [h0] at hinf]
  refine ((measurableSet_onePoint_some_image_iff (E := E)).mpr (hg hS)).union ?_
  by_cases h0 : (0 : ℝ) ∈ S
  · simp [h0, isClosed_singleton.measurableSet]
  · simp [h0]

private lemma isRightContinuous_cadlagEval_add_cc (γ : CadlagAbsorbedPath E) (s : ℝ≥0)
    (f : C_c(E, ℝ)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ Option.elim (cadlagEval (s + t) γ) 0 (f : E → ℝ)) := by
  intro t₀
  change Tendsto _ _ _
  have hadd : Tendsto (fun t : ℝ≥0 ↦ s + t) (𝓝[Set.Ioi t₀] t₀) (𝓝[Set.Ioi (s + t₀)] (s + t₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousWithinAt,
      eventually_nhdsWithin_of_forall fun _ ht ↦ add_lt_add_right ht s⟩
  simpa only [Function.comp_def, onePointExtendCc_eq_option_elim] using
    ((onePointExtendCc f).continuous.tendsto _).comp
      (((isCadlag_cadlagEval γ).isRightContinuous (s + t₀)).tendsto.comp hadd)

private lemma measurable_of_isRightContinuous {ψ : ℝ≥0 → ℝ} (hψ : IsRightContinuous ψ) :
    Measurable (fun t : ℝ ↦ ψ t.toNNReal) := by
  let step : ℕ → ℝ → ℕ := fun n t ↦ Nat.floor (max t 0 * (2 : ℝ) ^ n) + 1
  refine measurable_of_tendsto_metrizable
    (f := fun n (t : ℝ) ↦ ψ (((step n t : ℝ) / (2 : ℝ) ^ n).toNNReal))
    (fun n ↦ (measurable_of_countable
      (fun k : ℕ ↦ ψ (((k : ℝ) / (2 : ℝ) ^ n).toNNReal))).comp
      ((Nat.measurable_floor.comp ((measurable_id.max measurable_const).mul_const _)).add
        measurable_const))
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have hmax_eq : (max t 0).toNNReal = t.toNNReal := by ext; simp [Real.coe_toNNReal']
  have hgt : ∀ n, max t 0 < (step n t : ℝ) / (2 : ℝ) ^ n := fun n ↦
    (lt_div_iff₀ (by positivity)).mpr (by push_cast [step]; exact Nat.lt_floor_add_one _)
  have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hreal := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := max t 0)).add hpow)
    (fun n ↦ (hgt n).le) fun n ↦ (div_le_iff₀ (by positivity)).mpr (by
      rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
      push_cast [step]
      linarith [Nat.floor_le (by positivity : 0 ≤ max t 0 * (2 : ℝ) ^ n)])
  refine (hψ t.toNNReal).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hmax_eq ▸ (continuous_real_toNNReal.tendsto (max t 0)).comp hreal,
      Eventually.of_forall fun n ↦ by
        change t.toNNReal < ((step n t : ℝ) / (2 : ℝ) ^ n).toNNReal
        rw [← hmax_eq]
        exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt (le_max_right _ _) (hgt n))).mpr
          (hgt n)⟩)

private noncomputable def laplaceShift (α : ℝ) (f : C_c(E, ℝ)) (t : ℝ≥0)
    (γ : CadlagAbsorbedPath E) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ),
    Real.exp (-α * s) * Option.elim (cadlagEval (t + s.toNNReal) γ) 0 (f : E → ℝ)

private lemma abs_laplaceShift_le {α M : ℝ} (hα : 0 < α) {f : C_c(E, ℝ)}
    (hM : ∀ y : OnePoint E, |Option.elim y 0 (f : E → ℝ)| ≤ M)
    (t : ℝ≥0) (γ : CadlagAbsorbedPath E) :
    |laplaceShift α f t γ| ≤ M / α := by
  have hint_exp : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-α * s) = α⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
    simp [div_eq_mul_inv]
  rw [laplaceShift, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
    (Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le)).trans_eq ?_
  rw [integral_mul_const, hint_exp, div_eq_mul_inv, mul_comm]

private lemma laplaceShift_eq_exp_mul_integral (α : ℝ) (f : C_c(E, ℝ)) (t : ℝ≥0)
    (γ : CadlagAbsorbedPath E) :
    laplaceShift α f t γ =
      Real.exp (α * (t : ℝ)) *
        ∫ u in Set.Ioi (t : ℝ),
          Real.exp (-α * u) * Option.elim (cadlagEval u.toNNReal γ) 0 (f : E → ℝ) := by
  let φ : ℝ → ℝ := fun u ↦
    Real.exp (-α * u) * Option.elim (cadlagEval u.toNNReal γ) 0 (f : E → ℝ)
  have hpre : (fun s : ℝ ↦ (t : ℝ) + s) ⁻¹' Set.Ioi (t : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s
    simp
  have htrans : ∫ s in Set.Ioi (0 : ℝ), φ ((t : ℝ) + s) = ∫ u in Set.Ioi (t : ℝ), φ u := by
    rw [← hpre]
    exact (measurePreserving_add_left volume (t : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addLeft (t : ℝ)) φ (Set.Ioi (t : ℝ))
  rw [← htrans, ← integral_const_mul, laplaceShift]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hnn : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
    ext
    simp [hs.le]
  dsimp only [φ]
  rw [hnn, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma tendsto_laplaceShift_of_monotone {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ))
    (γ : CadlagAbsorbedPath E) {t : ℕ → ℝ≥0} {tInf : ℝ≥0}
    (hmono : Monotone t) (ht : Tendsto t atTop (𝓝 tInf)) :
    Tendsto (fun n ↦ laplaceShift α f (t n) γ) atTop (𝓝 (laplaceShift α f tInf γ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f
  let φ : ℝ → ℝ := fun u ↦
    Real.exp (-α * u) * Option.elim (cadlagEval u.toNNReal γ) 0 (f : E → ℝ)
  have hφ_meas : Measurable φ :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_of_isRightContinuous
        (by simpa only [zero_add] using isRightContinuous_cadlagEval_add_cc γ 0 f))
  have hIoi_eq : ∀ r : ℝ≥0,
      ∫ u in Set.Ioi (r : ℝ), φ u = ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (r : ℝ)).indicator φ u :=
    fun r ↦ by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (NNReal.coe_nonneg r))]
  have hle : ∀ n, t n ≤ tInf := fun n ↦
    ge_of_tendsto ht ((Filter.eventually_ge_atTop n).mono fun _ hnm ↦ hmono hnm)
  have hreal_t : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝 (tInf : ℝ)) := NNReal.tendsto_coe.mpr ht
  have hint_tend : Tendsto (fun n ↦ ∫ u in Set.Ioi (t n : ℝ), φ u) atTop
      (𝓝 (∫ u in Set.Ioi (tInf : ℝ), φ u)) := by
    simp_rw [hIoi_eq]
    refine tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-α * u) * M)
      (fun n ↦ (hφ_meas.indicator measurableSet_Ioi).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_) ?_
    · by_cases hu : u ∈ Set.Ioi (t n : ℝ)
      · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le hM0
    · have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), u ≠ (tInf : ℝ) := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        simp
      filter_upwards [hne] with u hu
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hev : ∀ᶠ n in atTop, u < (t n : ℝ) := hreal_t.eventually (Ioi_mem_nhds hlt)
        rw [Set.indicator_of_notMem (not_lt.mpr hlt.le)]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
          (Set.indicator_of_notMem (s := Set.Ioi (t n : ℝ)) (not_lt.mpr hn.le) φ).symm)
      · rw [Set.indicator_of_mem hgt]
        exact tendsto_const_nhds.congr fun n ↦
          (Set.indicator_of_mem (s := Set.Ioi (t n : ℝ))
            (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hle n)) hgt) φ).symm
  simp_rw [laplaceShift_eq_exp_mul_integral]
  exact ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hreal_t)).mul hint_tend

private noncomputable def dyadicLaplaceSum (α : ℝ) (f : C_c(E, ℝ))
    (τ : CadlagAbsorbedPath E → WithTop ℝ≥0) (N : ℕ) (γ : CadlagAbsorbedPath E) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
    ((2 : ℝ)⁻¹ ^ N * Real.exp (-(α * ((j : ℝ) / (2 : ℝ) ^ N)))) *
      Option.elim (cadlagEval ((τ γ).untopD 0 + ((j : ℝ) / (2 : ℝ) ^ N).toNNReal) γ) 0 (f : E → ℝ)

private lemma tendsto_dyadicLaplaceSum {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ))
    (τ : CadlagAbsorbedPath E → WithTop ℝ≥0) (γ : CadlagAbsorbedPath E) :
    Tendsto (fun N ↦ dyadicLaplaceSum α f τ N γ) atTop
      (𝓝 (laplaceShift α f ((τ γ).untopD 0) γ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f
  let ψ : ℝ≥0 → ℝ := fun s ↦ Option.elim (cadlagEval ((τ γ).untopD 0 + s) γ) 0 (f : E → ℝ)
  let IocN : ℕ → ℕ → Set ℝ := fun N j ↦
    Set.Ioc (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ((j : ℝ) / (2 : ℝ) ^ N)
  let c : ℕ → ℕ → ℝ := fun N j ↦
    Real.exp (-(α * ((j : ℝ) / (2 : ℝ) ^ N))) * ψ (((j : ℝ) / (2 : ℝ) ^ N).toNNReal)
  let g : ℕ → ℝ → ℝ := fun N s ↦
    ∑ j ∈ Finset.Icc 1 (N * 2 ^ N), (IocN N j).indicator (fun _ ↦ c N j) s
  have hdisj : ∀ {N j₁ j₂ : ℕ} {s : ℝ}, s ∈ IocN N j₁ → s ∈ IocN N j₂ → j₁ = j₂ := by
    intro N j₁ j₂ s h1 h2
    by_contra hne
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [div_le_div_of_nonneg_right (show (j₁ : ℝ) ≤ ((j₂ - 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.le_sub_one_of_lt hlt) h2pos.le, h1.2, h2.1]
    · linarith [div_le_div_of_nonneg_right (show (j₂ : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) by
        exact_mod_cast Nat.le_sub_one_of_lt hgt) h2pos.le, h2.2, h1.1]
  have hsingle : ∀ {N j : ℕ} {s : ℝ}, j ∈ Finset.Icc 1 (N * 2 ^ N) → s ∈ IocN N j →
      g N s = c N j := by
    intro N j s hj hsj
    dsimp only [g]
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ Set.indicator_of_notMem
        (fun hsj' ↦ hne (hdisj hsj' hsj)) _) (fun hn ↦ absurd hj hn),
      Set.indicator_of_mem hsj]
  have hint_eq : ∀ N, ∫ s in Set.Ioi (0 : ℝ), g N s = dyadicLaplaceSum α f τ N γ := fun N ↦ by
    have hsub : ∀ j ∈ Finset.Icc 1 (N * 2 ^ N), IocN N j ⊆ Set.Ioi (0 : ℝ) :=
      fun _ _ _ hs ↦ lt_of_le_of_lt (by positivity) hs.1
    rw [integral_finset_sum']
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (hsub j hj), setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le j 1)) (by positivity))),
        Nat.cast_sub (Finset.mem_Icc.mp hj).1, Nat.cast_one, ← sub_div, sub_sub_cancel, one_div,
        inv_pow, mul_assoc]
    · intro j hj
      refine (integrable_indicator_iff measurableSet_Ioc).mpr ?_
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (hsub j hj)]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp_rw [← hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ Real.exp (-α * s) * M)
    (fun _ ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
    (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ ?_)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
  · by_cases hex : ∃ j ∈ Finset.Icc 1 (N * 2 ^ N), s ∈ IocN N j
    · obtain ⟨j, hj, hsj⟩ := hex
      rw [hsingle hj hsj, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsj.2 hα.le)))
        (hM _) (abs_nonneg _) (Real.exp_pos _).le
    · push Not at hex
      rw [show g N s = 0 from Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _,
        norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hM0
  · let u : ℕ → ℝ := fun N ↦ ((Nat.ceil (s * (2 : ℝ) ^ N) : ℕ) : ℝ) / (2 : ℝ) ^ N
    have hu_ge : ∀ N, s ≤ u N := fun N ↦ (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hu_tend : Tendsto u atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hpow)
      hu_ge fun N ↦ ((div_lt_iff₀ (by positivity)).mpr (by
        rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
        exact Nat.ceil_lt_add_one (by positivity))).le
    have hψ_tend : Tendsto (fun N ↦ ψ (u N).toNNReal) atTop (𝓝 (ψ s.toNNReal)) :=
      (continuousWithinAt_Ioi_iff_Ici.mp
        (isRightContinuous_cadlagEval_add_cc γ ((τ γ).untopD 0) f s.toNNReal)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto s).comp hu_tend,
          Eventually.of_forall fun N ↦ Real.toNNReal_le_toNNReal (hu_ge N)⟩)
    refine (((Real.continuous_exp.tendsto _).comp
      (by simpa only [neg_mul] using (tendsto_const_nhds.mul hu_tend).neg)).mul hψ_tend).congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge s
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    let j := Nat.ceil (s * (2 : ℝ) ^ N)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hj_le : j ≤ N * 2 ^ N := Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_right (hN₀.trans (Nat.cast_le.mpr hN)) h2pos.le)
    have hj_mem : j ∈ Finset.Icc 1 (N * 2 ^ N) := Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hs h2pos)).ne', hj_le⟩
    have hsj : s ∈ IocN N j := ⟨(div_lt_iff₀ h2pos).mpr (lt_of_not_ge fun hle ↦ not_le_of_gt
      (Nat.sub_lt (Nat.ceil_pos.mpr (mul_pos hs h2pos)) Nat.zero_lt_one) (Nat.ceil_le.mpr hle)),
      hu_ge N⟩
    exact (hsingle hj_mem hsj).symm

private lemma measurable_laplaceShift_stoppingTime
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ))
    {τ : CadlagAbsorbedPath E → WithTop ℝ≥0} (hτ : IsStoppingTime (cadlagRightContFilt E) τ) :
    @Measurable (CadlagAbsorbedPath E) ℝ (cadlagMeasurableSpace E) _
      (fun γ ↦ laplaceShift α f ((τ γ).untopD 0) γ) := by
  let _ := cadlagMeasurableSpace E
  exact measurable_of_tendsto_metrizable (f := dyadicLaplaceSum α f τ)
    (fun N ↦ Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      ((measurable_option_elim_cc f).comp (measurable_cadlagEval_stoppingTime_add hτ _)))
    (tendsto_pi_nhds.mpr fun γ ↦ tendsto_dyadicLaplaceSum hα f τ γ)

end Helpers

section BoundedLift

private lemma integral_mul_eq_of_setIntegral_eq_nonneg
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} (hm : m₀ ≤ mΩ)
    {μ : @Measure Ω mΩ} [@IsFiniteMeasure Ω mΩ μ]
    {g Φ₁ Φ₂ : Ω → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hg_m : @Measurable Ω ℝ m₀ _ g) (hg0 : ∀ ω, 0 ≤ g ω) (hgC : ∀ ω, g ω ≤ C)
    (hΦ₁_m : @Measurable Ω ℝ mΩ _ Φ₁) (hΦ₂_m : @Measurable Ω ℝ mΩ _ Φ₂)
    (hΦ₁_b : ∀ ω, |Φ₁ ω| ≤ M) (hΦ₂_b : ∀ ω, |Φ₂ ω| ≤ M)
    (hset : ∀ B : Set Ω, MeasurableSet[m₀] B → ∫ ω in B, Φ₁ ω ∂μ = ∫ ω in B, Φ₂ ω ∂μ) :
    ∫ ω, g ω * Φ₁ ω ∂μ = ∫ ω, g ω * Φ₂ ω ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let u : ℕ → Ω → ℝ := fun k ω ↦ ((Nat.floor (g ω * (2 : ℝ) ^ k) : ℕ) : ℝ) / (2 : ℝ) ^ k
  have hu_le : ∀ k ω, u k ω ≤ g ω := fun k ω ↦
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr
      (Nat.floor_le (mul_nonneg (hg0 ω) (by positivity)))
  have hu_nonneg : ∀ k ω, 0 ≤ u k ω := fun k ω ↦ by dsimp only [u]; positivity
  have hu_tend : ∀ ω, Tendsto (fun k ↦ u k ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := g ω)).sub hpow)
      tendsto_const_nhds (fun k ↦ ?_) (hu_le · ω)
    have hlt : g ω * (2 : ℝ) ^ k < (Nat.floor (g ω * (2 : ℝ) ^ k) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiv : g ω - (2 : ℝ)⁻¹ ^ k < u k ω := by
      dsimp only [u]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), sub_mul, inv_pow,
        inv_mul_cancel₀ (by positivity)]
      linarith
    exact hdiv.le
  have hu_meas : ∀ k, @Measurable Ω ℝ m₀ _ (u k) := fun k ↦
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (Nat.measurable_floor.comp (hg_m.mul_const _))).div_const _
  have hu_eq : ∀ k, ∫ ω, u k ω * Φ₁ ω ∂μ = ∫ ω, u k ω * Φ₂ ω ∂μ := fun k ↦ by
    let K := Nat.floor (C * (2 : ℝ) ^ k) + 1
    let B : ℕ → Set Ω := fun j ↦ {ω | Nat.floor (g ω * (2 : ℝ) ^ k) = j}
    have hBm : ∀ j, MeasurableSet[m₀] (B j) := fun j ↦
      (Nat.measurable_floor.comp (hg_m.mul_const _)) (MeasurableSet.singleton j)
    have hdecomp : ∀ (Φ : Ω → ℝ) (ω : Ω),
        u k ω * Φ ω =
          ∑ j ∈ Finset.range K, (B j).indicator (fun ω' ↦ ((j : ℝ) / (2 : ℝ) ^ k) * Φ ω') ω := by
      intro Φ ω
      let j₀ := Nat.floor (g ω * (2 : ℝ) ^ k)
      have hj₀_mem : j₀ ∈ Finset.range K := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right (hgC ω) (by positivity))))
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ Set.indicator_of_notMem
          (fun (h : j₀ = j) ↦ hne h.symm) _)
        (fun hn ↦ absurd hj₀_mem hn), Set.indicator_of_mem (rfl : j₀ = j₀)]
    have hint_term : ∀ (Φ : Ω → ℝ), Measurable Φ → (∀ ω, |Φ ω| ≤ M) →
        ∀ j ∈ Finset.range K,
          Integrable ((B j).indicator (fun ω ↦ ((j : ℝ) / (2 : ℝ) ^ k) * Φ ω)) μ := by
      intro Φ hΦm hΦb j _
      refine (Integrable.of_bound (measurable_const.mul hΦm).aestronglyMeasurable
        (((j : ℝ) / (2 : ℝ) ^ k) * M) (Eventually.of_forall fun ω ↦ by
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦb ω) (by positivity))).indicator (hm _ (hBm j))
    simp_rw [hdecomp Φ₁, hdecomp Φ₂]
    rw [integral_finset_sum' _ (hint_term Φ₁ hΦ₁_m hΦ₁_b),
      integral_finset_sum' _ (hint_term Φ₂ hΦ₂_m hΦ₂_b)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator (hm _ (hBm j)), integral_indicator (hm _ (hBm j)),
      integral_const_mul, integral_const_mul, hset (B j) (hBm j)]
  have hlim : ∀ (Φ : Ω → ℝ), Measurable Φ → (∀ ω, |Φ ω| ≤ M) →
      Tendsto (fun k ↦ ∫ ω, u k ω * Φ ω ∂μ) atTop (𝓝 (∫ ω, g ω * Φ ω ∂μ)) := by
    intro Φ hΦm hΦb
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * M)
      (fun k ↦ (((hu_meas k).mono hm le_rfl).mul hΦm).aestronglyMeasurable)
      (integrable_const (C * M)) (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ (hu_tend ω).mul tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nonneg k ω)]
    exact mul_le_mul ((hu_le k ω).trans (hgC ω)) (hΦb ω) (abs_nonneg _) hC
  exact tendsto_nhds_unique ((hlim Φ₁ hΦ₁_m hΦ₁_b).congr hu_eq) (hlim Φ₂ hΦ₂_m hΦ₂_b)

private lemma integral_mul_eq_of_setIntegral_eq
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} (hm : m₀ ≤ mΩ)
    {μ : @Measure Ω mΩ} [@IsFiniteMeasure Ω mΩ μ]
    {g Φ₁ Φ₂ : Ω → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hg_m : @Measurable Ω ℝ m₀ _ g) (hgC : ∀ ω, |g ω| ≤ C)
    (hΦ₁_m : @Measurable Ω ℝ mΩ _ Φ₁) (hΦ₂_m : @Measurable Ω ℝ mΩ _ Φ₂)
    (hΦ₁_b : ∀ ω, |Φ₁ ω| ≤ M) (hΦ₂_b : ∀ ω, |Φ₂ ω| ≤ M)
    (hset : ∀ B : Set Ω, MeasurableSet[m₀] B → ∫ ω in B, Φ₁ ω ∂μ = ∫ ω in B, Φ₂ ω ∂μ) :
    ∫ ω, g ω * Φ₁ ω ∂μ = ∫ ω, g ω * Φ₂ ω ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  let gPos : Ω → ℝ := fun ω ↦ max (g ω) 0
  let gNeg : Ω → ℝ := fun ω ↦ max ((-g) ω) 0
  have hg_sub : ∀ ω, g ω = gPos ω - gNeg ω := fun ω ↦ by
    dsimp only [gPos, gNeg, Pi.neg_apply]
    rcases le_total 0 (g ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hpos_eq : ∫ ω, gPos ω * Φ₁ ω ∂μ = ∫ ω, gPos ω * Φ₂ ω ∂μ :=
    integral_mul_eq_of_setIntegral_eq_nonneg hm hC (hg_m.max measurable_const)
      (fun _ ↦ le_max_right _ _) (fun ω ↦ max_le ((le_abs_self _).trans (hgC ω)) hC)
      hΦ₁_m hΦ₂_m hΦ₁_b hΦ₂_b hset
  have hneg_eq : ∫ ω, gNeg ω * Φ₁ ω ∂μ = ∫ ω, gNeg ω * Φ₂ ω ∂μ :=
    integral_mul_eq_of_setIntegral_eq_nonneg hm hC (hg_m.neg.max measurable_const)
      (fun _ ↦ le_max_right _ _) (fun ω ↦ max_le ((neg_le_abs _).trans (hgC ω)) hC)
      hΦ₁_m hΦ₂_m hΦ₁_b hΦ₂_b hset
  have hint : ∀ (u Φ : Ω → ℝ), @Measurable Ω ℝ m₀ _ u → (∀ ω, 0 ≤ u ω) → (∀ ω, u ω ≤ C) →
      Measurable Φ → (∀ ω, |Φ ω| ≤ M) → Integrable (fun ω ↦ u ω * Φ ω) μ := by
    intro u Φ hum hu0 huC hΦm hΦb
    exact Integrable.of_bound ((hum.mono hm le_rfl).mul hΦm).aestronglyMeasurable (C * M)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 ω)]
        exact mul_le_mul (huC ω) (hΦb ω) (abs_nonneg _) hC)
  have hrew : ∀ (Φ : Ω → ℝ), (fun ω ↦ g ω * Φ ω) = fun ω ↦ gPos ω * Φ ω - gNeg ω * Φ ω :=
    fun Φ ↦ funext fun ω ↦ by rw [hg_sub ω, sub_mul]
  rw [hrew Φ₁, hrew Φ₂,
    integral_sub
      (hint gPos Φ₁ (hg_m.max measurable_const) (fun _ ↦ le_max_right _ _)
        (fun ω ↦ max_le ((le_abs_self _).trans (hgC ω)) hC) hΦ₁_m hΦ₁_b)
      (hint gNeg Φ₁ (hg_m.neg.max measurable_const) (fun _ ↦ le_max_right _ _)
        (fun ω ↦ max_le ((neg_le_abs _).trans (hgC ω)) hC) hΦ₁_m hΦ₁_b),
    integral_sub
      (hint gPos Φ₂ (hg_m.max measurable_const) (fun _ ↦ le_max_right _ _)
        (fun ω ↦ max_le ((le_abs_self _).trans (hgC ω)) hC) hΦ₂_m hΦ₂_b)
      (hint gNeg Φ₂ (hg_m.neg.max measurable_const) (fun _ ↦ le_max_right _ _)
        (fun ω ↦ max_le ((neg_le_abs _).trans (hgC ω)) hC) hΦ₂_m hΦ₂_b),
    hpos_eq, hneg_eq]

end BoundedLift

section StoppingTrunc

variable {E : Type u} [TopologicalSpace E]

private def truncStop (τ : CadlagAbsorbedPath E → WithTop ℝ≥0) (T : ℕ) :
    CadlagAbsorbedPath E → WithTop ℝ≥0 :=
  fun γ ↦ min (τ γ) ((T : ℝ≥0) : WithTop ℝ≥0)

private lemma truncStop_le_coe (τ : CadlagAbsorbedPath E → WithTop ℝ≥0) (T : ℕ)
    (γ : CadlagAbsorbedPath E) : truncStop τ T γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0) :=
  min_le_right _ _

private lemma isStoppingTime_truncStop {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (cadlagRightContFilt E) τ) (T : ℕ) :
    IsStoppingTime (cadlagRightContFilt E) (truncStop τ T) := by
  intro t
  by_cases hTt : (T : ℝ≥0) ≤ t
  · rw [show {γ | truncStop τ T γ ≤ (t : WithTop ℝ≥0)} = Set.univ from
      eq_univ_of_forall fun γ ↦ (truncStop_le_coe τ T γ).trans (WithTop.coe_le_coe.mpr hTt)]
    exact @MeasurableSet.univ _ (cadlagRightContFilt E t)
  · rw [show {γ | truncStop τ T γ ≤ (t : WithTop ℝ≥0)} = {γ | τ γ ≤ (t : WithTop ℝ≥0)} from by
      ext γ
      simp only [mem_ofPred_eq, truncStop, min_le_iff, WithTop.coe_le_coe, hTt, or_false]]
    exact hτ t

private lemma isStoppingTime_iSup_nat {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hσ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (σ n)) :
    IsStoppingTime (cadlagRightContFilt E) (⨆ n, σ n) := by
  intro t
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagRightContFilt E t
  rw [show {γ | (⨆ n, σ n) γ ≤ (t : WithTop ℝ≥0)} =
      ⋂ n, {γ | σ n γ ≤ (t : WithTop ℝ≥0)} from by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter, iSup_apply, iSup_le_iff]]
  exact MeasurableSet.iInter fun n ↦ hσ n t

private lemma stoppedSigma_mono {σ₁ σ₂ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hσ₁ : IsStoppingTime (cadlagRightContFilt E) σ₁)
    (hσ₂ : IsStoppingTime (cadlagRightContFilt E) σ₂) (hle : σ₁ ≤ σ₂) :
    hσ₁.measurableSpace ≤ hσ₂.measurableSpace := by
  intro B hB
  rw [IsStoppingTime.measurableSet] at hB ⊢
  refine ⟨hB.1, fun t ↦ ?_⟩
  have heq : B ∩ {γ | σ₂ γ ≤ (t : WithTop ℝ≥0)} =
      (B ∩ {γ | σ₁ γ ≤ (t : WithTop ℝ≥0)}) ∩ {γ | σ₂ γ ≤ (t : WithTop ℝ≥0)} := by
    ext γ
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (hle γ).trans h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  let _ : MeasurableSpace (CadlagAbsorbedPath E) := cadlagRightContFilt E t
  rw [heq]
  exact (hB.2 t).inter (hσ₂ t)

private lemma coe_untopD_of_lt_top {x : WithTop ℝ≥0} (hx : x < ⊤) :
    ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd hx (lt_irrefl _)
  | coe a => rw [WithTop.untopD_coe]

private lemma untopD_le_untopD_of_le {x y : WithTop ℝ≥0} (hxy : x ≤ y) (hy : y < ⊤) :
    x.untopD 0 ≤ y.untopD 0 := by
  have hx : x < ⊤ := hxy.trans_lt hy
  exact WithTop.coe_le_coe.mp (by rw [coe_untopD_of_lt_top hx, coe_untopD_of_lt_top hy]; exact hxy)

private lemma tendsto_untopD_iSup {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hmono : Monotone σ) {T : ℕ} (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0))
    (γ : CadlagAbsorbedPath E) :
    Monotone (fun n ↦ (σ n γ).untopD 0) ∧
      Tendsto (fun n ↦ (σ n γ).untopD 0) atTop (𝓝 (((⨆ n, σ n) γ).untopD 0)) := by
  have htop_inf : (⨆ n, σ n) γ < ⊤ :=
    (iSup_apply (f := σ) ▸ iSup_le fun n ↦ hbd n γ).trans_lt (WithTop.coe_lt_top _)
  have htop_n : ∀ n, σ n γ < ⊤ := fun n ↦ (hbd n γ).trans_lt (WithTop.coe_lt_top _)
  have hmon : Monotone (fun n ↦ (σ n γ).untopD 0) := fun _ _ hij ↦
    untopD_le_untopD_of_le (hmono hij γ) (htop_n _)
  refine ⟨hmon, tendsto_atTop_isLUB hmon ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact untopD_le_untopD_of_le (le_iSup (fun k ↦ σ k γ) n |>.trans_eq iSup_apply.symm) htop_inf
  · intro b hb
    refine WithTop.coe_le_coe.mp ?_
    rw [coe_untopD_of_lt_top htop_inf, iSup_apply]
    refine iSup_le fun n ↦ ?_
    rw [← coe_untopD_of_lt_top (htop_n n), WithTop.coe_le_coe]
    exact hb ⟨n, rfl⟩

private lemma exists_tendsto_cadlagEval_monotone {t : ℕ → ℝ≥0} {tInf : ℝ≥0}
    (hmono : Monotone t) (ht : Tendsto t atTop (𝓝 tInf)) (γ : CadlagAbsorbedPath E) :
    ∃ y : OnePoint E, Tendsto (fun n ↦ cadlagEval (t n) γ) atTop (𝓝 y) := by
  have hle : ∀ n, t n ≤ tInf := fun n ↦
    ge_of_tendsto ht ((Filter.eventually_ge_atTop n).mono fun _ hnm ↦ hmono hnm)
  by_cases heq : ∃ N, t N = tInf
  · obtain ⟨N, hN⟩ := heq
    refine ⟨cadlagEval tInf γ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have htn : t n = tInf := le_antisymm (hle n) (hN ▸ hmono hn)
    rw [htn]
  · push Not at heq
    have hlt : ∀ n, t n < tInf := fun n ↦ lt_of_le_of_ne (hle n) (heq n)
    obtain ⟨y, hy⟩ := (isCadlag_cadlagEval γ).tendsto_nhdsLT tInf
    exact ⟨y, hy.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hlt⟩)⟩

end StoppingTrunc

section MainProof

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m] {ℰ : SymmetricDirichletForm m}

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
private lemma option_elim_resBorel_eq_resMod (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : rts.core) {y : OnePoint E}
    (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    Option.elim y 0 (rts.resBorel α f) = Option.elim y 0 (rts.rcn.resMod α f) := by
  cases y with
  | infty => rfl
  | coe a => exact rts.resBorel_eq_on_compl α f a fun ha ↦ hy (mem_image_of_mem _ ha)

private lemma abs_alpha_mul_resBorel_le (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : rts.core) {M : ℝ}
    (hM : ∀ y : OnePoint E, |Option.elim y 0 (f.1 : E → ℝ)| ≤ M)
    {y : OnePoint E} (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    |((α.1 : ℝ) * Option.elim y 0 (rts.resBorel α f))| ≤ M := by
  let _ := borel (OnePoint E)
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  rw [← huntTransition_laplace_core rts α f hy, abs_mul, abs_of_pos hα]
  have hint_exp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) = (α.1 : ℝ)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
    simp [div_eq_mul_inv]
  have hinner : ∀ t : ℝ,
      |∫ z : OnePoint E, Option.elim z 0 (f.1 : E → ℝ)
          ∂(huntTransition rts t.toNNReal y)| ≤ M := fun t ↦ by
    have _ : IsProbabilityMeasure (huntTransition rts t.toNNReal y) :=
      (isMarkovKernel_huntTransition rts t.toNNReal).isProbabilityMeasure y
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const M) (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Real.norm_eq_abs]; exact hM z)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hlap :
      |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
        ∫ z : OnePoint E, Option.elim z 0 (f.1 : E → ℝ)
          ∂(huntTransition rts t.toNNReal y)| ≤ M * (α.1 : ℝ)⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
      (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hinner t) (Real.exp_pos _).le)).trans_eq ?_
    rw [integral_mul_const, hint_exp, mul_comm]
  calc (α.1 : ℝ) * |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
        ∫ z : OnePoint E, Option.elim z 0 (f.1 : E → ℝ)
          ∂(huntTransition rts t.toNNReal y)|
      ≤ (α.1 : ℝ) * (M * (α.1 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hlap hα.le
    _ = M := by field_simp

private lemma huntProb_integral_mul_resBorel_eq_laplace (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {τ : CadlagAbsorbedPath E → WithTop ℝ≥0} (hτ : IsStoppingTime (cadlagRightContFilt E) τ)
    (hτ_lt : ∀ γ, τ γ < ⊤) {g : CadlagAbsorbedPath E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_m : @Measurable (CadlagAbsorbedPath E) ℝ hτ.measurableSpace _ g)
    (hg_b : ∀ γ, |g γ| ≤ C) (α : {q : ℚ // 0 < q}) (f : rts.core) :
    ∫ γ, g γ * Option.elim (cadlagEval ((τ γ).untopD 0) γ) 0 (rts.resBorel α f)
        ∂(huntProb rts x) =
      ∫ γ, g γ * laplaceShift (α.1 : ℝ) f.1 ((τ γ).untopD 0) γ ∂(huntProb rts x) := by
  let _ := borel (OnePoint E)
  let _ := cadlagMeasurableSpace E
  have _ := isProbabilityMeasure_huntProb rts x
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  obtain ⟨M, _, hM⟩ := exists_bound_cc f.1
  obtain ⟨Mres, hMres0, hMres⟩ := rts.resBorel_bdd α f
  have htop : {γ | τ γ < ⊤} = Set.univ := eq_univ_of_forall hτ_lt
  have hle : hτ.measurableSpace ≤ cadlagMeasurableSpace E := by
    intro B hB
    rw [IsStoppingTime.measurableSet, iSup_cadlagRightContFilt_eq] at hB
    exact hB.1
  refine integral_mul_eq_of_setIntegral_eq (M := max Mres (M / (α.1 : ℝ))) hle hC hg_m hg_b
    ((measurable_option_elim_real (rts.resBorel_measurable α f)).comp
      (measurable_cadlagEval_stoppingTime hτ))
    (measurable_laplaceShift_stoppingTime hα f.1 hτ)
    (fun γ ↦ by
      refine le_trans ?_ (le_max_left _ _)
      cases cadlagEval ((τ γ).untopD 0) γ with
      | infty => simpa [option_elim_infty] using hMres0
      | coe a => exact hMres a)
    (fun γ ↦ (abs_laplaceShift_le hα hM _ γ).trans (le_max_right _ _))
    fun B hB ↦ ?_
  have hsm := huntProb_strong_markov_laplace_core rts x hτ hB α f
  rw [htop, Set.inter_univ] at hsm
  have hae :
      (fun γ ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
        ∫ y : OnePoint E, Option.elim y 0 (f.1 : E → ℝ)
          ∂(huntTransition rts t.toNNReal (cadlagEval ((τ γ).untopD 0) γ))) =ᵐ[
        (huntProb rts x).restrict B]
      (fun γ ↦ Option.elim (cadlagEval ((τ γ).untopD 0) γ) 0 (rts.resBorel α f)) :=
    ae_restrict_of_ae ((huntProb_ae_avoid_exc rts hx).mono fun γ hγ ↦
      huntTransition_laplace_core rts α f (hγ.1 _))
  rw [integral_congr_ae hae] at hsm
  exact hsm.symm

private lemma huntProb_ae_truncStop_nest_avoid (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0} (hmono : Monotone σ) {T : ℕ}
    (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0)) :
    ∀ᵐ γ ∂(huntProb rts x),
      let Zγ := limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ)
      ∃ k : ℕ,
        (∀ n, cadlagEval ((σ n γ).untopD 0) γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧
          cadlagEval ((σ n γ).untopD 0) γ ∈ (OnePoint.some '' rts.exc)ᶜ) ∧
        cadlagEval (((⨆ n, σ n) γ).untopD 0) γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧
        cadlagEval (((⨆ n, σ n) γ).untopD 0) γ ∈ (OnePoint.some '' rts.exc)ᶜ ∧
        Zγ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧
        Zγ ∈ (OnePoint.some '' rts.exc)ᶜ := by
  let _ := cadlagMeasurableSpace E
  filter_upwards [huntProb_ae_stay_in_nest rts hx, huntProb_ae_avoid_exc rts hx] with γ hnest hexc
  obtain ⟨k, hk_right, hk_left⟩ := hnest (T + 1)
  obtain ⟨ht_mono, ht_tend⟩ := tendsto_untopD_iSup hmono hbd γ
  have htop_inf : (⨆ n, σ n) γ < ⊤ :=
    (iSup_apply (f := σ) ▸ iSup_le fun n ↦ hbd n γ).trans_lt (WithTop.coe_lt_top _)
  have hle_T : ((⨆ n, σ n) γ).untopD 0 ≤ (T : ℝ≥0) :=
    untopD_le_untopD_of_le (iSup_apply (f := σ) ▸ iSup_le fun n ↦ hbd n γ) (WithTop.coe_lt_top _)
    |>.trans_eq (WithTop.untopD_coe 0 _)
  have hlt_T1 : ((⨆ n, σ n) γ).untopD 0 < ((T + 1 : ℕ) : ℝ≥0) :=
    hle_T.trans_lt (by exact_mod_cast Nat.lt_succ_self T)
  have hle_inf : ∀ n, (σ n γ).untopD 0 ≤ ((⨆ n, σ n) γ).untopD 0 := fun n ↦
    untopD_le_untopD_of_le (le_iSup (fun k ↦ σ k γ) n |>.trans_eq iSup_apply.symm) htop_inf
  have hZ_tend : Tendsto (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) atTop
      (𝓝 (limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ))) :=
    tendsto_nhds_limUnder (exists_tendsto_cadlagEval_monotone ht_mono ht_tend γ)
  have hZ_mem :
      limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) ∈
        (OnePoint.some '' rts.rcn.nest k)ᶜ ∧
      limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) ∈
        (OnePoint.some '' rts.exc)ᶜ := by
    by_cases hreach : ∃ N, (σ N γ).untopD 0 = ((⨆ n, σ n) γ).untopD 0
    · obtain ⟨N, hN⟩ := hreach
      have hconst : Tendsto (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) atTop
          (𝓝 (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ)) :=
        tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop N).mono fun n hn ↦ by
          dsimp only
          rw [le_antisymm (hle_inf n) (hN ▸ ht_mono hn)])
      rw [tendsto_nhds_unique hZ_tend hconst]
      exact ⟨hk_right _ hlt_T1, hexc.1 _⟩
    · push Not at hreach
      have hlt : ∀ n, (σ n γ).untopD 0 < ((⨆ n, σ n) γ).untopD 0 :=
        fun n ↦ lt_of_le_of_ne (hle_inf n) (hreach n)
      have hpos : 0 < ((⨆ n, σ n) γ).untopD 0 := lt_of_le_of_lt bot_le (hlt 0)
      obtain ⟨y, hy⟩ := (isCadlag_cadlagEval γ).tendsto_nhdsLT (((⨆ n, σ n) γ).untopD 0)
      have hcomp : Tendsto (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) atTop (𝓝 y) :=
        hy.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_tend, Eventually.of_forall hlt⟩)
      rw [tendsto_nhds_unique hZ_tend hcomp]
      exact ⟨hk_left _ hpos hlt_T1.le y hy, hexc.2 _ hpos y hy⟩
  exact ⟨k, fun n ↦ ⟨hk_right _ ((hle_inf n).trans_lt hlt_T1), hexc.1 _⟩,
    hk_right _ hlt_T1, hexc.1 _, hZ_mem.1, hZ_mem.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma measurable_limUnder_truncStop
    {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0} (hmono : Monotone σ)
    (hσ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (σ n)) {T : ℕ}
    (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0)) :
    @Measurable (CadlagAbsorbedPath E) (OnePoint E)
      (cadlagMeasurableSpace E) (borel (OnePoint E))
      (fun γ ↦ limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ)) := by
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E
  have _ : TopologicalSpace.MetrizableSpace (OnePoint E) := onePoint_metrizableSpace
  exact measurable_of_tendsto_metrizable (fun n ↦ measurable_cadlagEval_stoppingTime (hσ n))
    (tendsto_pi_nhds.mpr fun γ ↦ let ⟨hm, ht⟩ := tendsto_untopD_iSup hmono hbd γ
      tendsto_nhds_limUnder (exists_tendsto_cadlagEval_monotone hm ht γ))

private lemma huntProb_integral_mul_resBorel_limUnder_eq (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0} (hmono : Monotone σ)
    (hσ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (σ n)) {T : ℕ}
    (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0))
    (h : C(OnePoint E, ℝ)) (α : {q : ℚ // 0 < q}) (f : rts.core) :
    let Z : CadlagAbsorbedPath E → OnePoint E :=
      fun γ ↦ limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ)
    ∫ γ, h (Z γ) * Option.elim (Z γ) 0 (rts.resBorel α f) ∂(huntProb rts x) =
      ∫ γ, h (Z γ) * Option.elim (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ) 0 (rts.resBorel α f)
        ∂(huntProb rts x) := by
  intro Z
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E
  have _ := isProbabilityMeasure_huntProb rts x
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  obtain ⟨Ch, hCh0, hCh⟩ := exists_bound_continuous h
  obtain ⟨Mf, _, hMf⟩ := exists_bound_cc f.1
  obtain ⟨Mres, hMres0, hMres⟩ := rts.resBorel_bdd α f
  have hσ_inf : IsStoppingTime (cadlagRightContFilt E) (⨆ n, σ n) := isStoppingTime_iSup_nat hσ
  have hσ_lt : ∀ n γ, σ n γ < ⊤ := fun n γ ↦ (hbd n γ).trans_lt (WithTop.coe_lt_top _)
  have hσ_inf_lt : ∀ γ, (⨆ n, σ n) γ < ⊤ := fun γ ↦
    (iSup_apply (f := σ) ▸ iSup_le fun n ↦ hbd n γ).trans_lt (WithTop.coe_lt_top _)
  have hZ_tend : ∀ γ, Tendsto (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) atTop (𝓝 (Z γ)) :=
    fun γ ↦ let ⟨hm, ht⟩ := tendsto_untopD_iSup hmono hbd γ
      tendsto_nhds_limUnder (exists_tendsto_cadlagEval_monotone hm ht γ)
  have hZ_meas : Measurable Z := measurable_limUnder_truncStop hmono hσ hbd
  have hres_m : Measurable (fun y : OnePoint E ↦ Option.elim y 0 (rts.resBorel α f)) :=
    measurable_option_elim_real (rts.resBorel_measurable α f)
  have hres_b : ∀ y : OnePoint E, |Option.elim y 0 (rts.resBorel α f)| ≤ Mres := fun y ↦ by
    cases y with
    | infty => simpa [option_elim_infty] using hMres0
    | coe a => exact hMres a
  have hstep_m : ∀ m : ℕ,
      ∫ γ, h (cadlagEval ((σ m γ).untopD 0) γ) * Option.elim (Z γ) 0 (rts.resBorel α f)
          ∂(huntProb rts x) =
        ∫ γ, h (cadlagEval ((σ m γ).untopD 0) γ) *
            Option.elim (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ) 0 (rts.resBorel α f)
          ∂(huntProb rts x) := by
    intro m
    let gm : CadlagAbsorbedPath E → ℝ := fun γ ↦ h (cadlagEval ((σ m γ).untopD 0) γ)
    have hgm_m : @Measurable (CadlagAbsorbedPath E) ℝ (hσ m).measurableSpace _ gm :=
      h.continuous.measurable.comp (measurable_cadlagEval_stoppingTime_stoppedSigma (hσ m))
    have hgm_meas : Measurable gm :=
      h.continuous.measurable.comp (measurable_cadlagEval_stoppingTime (hσ m))
    have hLHS :
        Tendsto (fun k ↦ ∫ γ, gm γ *
            Option.elim (cadlagEval ((σ (k + m) γ).untopD 0) γ) 0 (rts.resBorel α f)
            ∂(huntProb rts x)) atTop
          (𝓝 (∫ γ, gm γ * Option.elim (Z γ) 0 (rts.resBorel α f) ∂(huntProb rts x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ch * Mres)
        (fun k ↦ (hgm_meas.mul (hres_m.comp
          (measurable_cadlagEval_stoppingTime (hσ (k + m))))).aestronglyMeasurable)
        (integrable_const (Ch * Mres)) (fun k ↦ Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCh _) (hres_b _) (abs_nonneg _) hCh0) ?_
      filter_upwards [huntProb_ae_truncStop_nest_avoid rts hx hmono hbd] with γ ⟨k, hkn, _, _, hZk,
        hZe⟩
      have hshift : Tendsto (fun j ↦ cadlagEval ((σ (j + m) γ).untopD 0) γ) atTop (𝓝 (Z γ)) :=
        (hZ_tend γ).comp (tendsto_add_atTop_nat m)
      have hres_tend : Tendsto
          (fun j ↦ Option.elim (cadlagEval ((σ (j + m) γ).untopD 0) γ) 0 (rts.rcn.resMod α f))
          atTop (𝓝 (Option.elim (Z γ) 0 (rts.rcn.resMod α f))) :=
        (rts.rcn.continuousOn_resMod k α f (Z γ) hZk).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hshift, Eventually.of_forall fun j ↦ (hkn (j + m)).1⟩)
      rw [option_elim_resBorel_eq_resMod rts α f hZe]
      refine tendsto_const_nhds.mul (hres_tend.congr fun j ↦ ?_)
      exact (option_elim_resBorel_eq_resMod rts α f (hkn (j + m)).2).symm
    have hRHS :
        Tendsto (fun k ↦ ∫ γ, gm γ *
            laplaceShift (α.1 : ℝ) f.1 ((σ (k + m) γ).untopD 0) γ ∂(huntProb rts x)) atTop
          (𝓝 (∫ γ, gm γ *
            laplaceShift (α.1 : ℝ) f.1 (((⨆ n, σ n) γ).untopD 0) γ ∂(huntProb rts x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ch * (Mf / (α.1 : ℝ)))
        (fun k ↦ (hgm_meas.mul
          (measurable_laplaceShift_stoppingTime hα f.1 (hσ (k + m)))).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCh _) (abs_laplaceShift_le hα hMf _ γ) (abs_nonneg _) hCh0)
        (Eventually.of_forall fun γ ↦ by
          obtain ⟨hm_t, ht_t⟩ := tendsto_untopD_iSup hmono hbd γ
          exact tendsto_const_nhds.mul
            ((tendsto_laplaceShift_of_monotone hα f.1 γ hm_t ht_t).comp
              (tendsto_add_atTop_nat m)))
    have hEq_k : ∀ k : ℕ,
        ∫ γ, gm γ * Option.elim (cadlagEval ((σ (k + m) γ).untopD 0) γ) 0 (rts.resBorel α f)
            ∂(huntProb rts x) =
          ∫ γ, gm γ * laplaceShift (α.1 : ℝ) f.1 ((σ (k + m) γ).untopD 0) γ
            ∂(huntProb rts x) := fun k ↦
      huntProb_integral_mul_resBorel_eq_laplace rts hx (hσ (k + m)) (hσ_lt (k + m)) hCh0
        (hgm_m.mono (stoppedSigma_mono (hσ m) (hσ (k + m)) (hmono (Nat.le_add_left m k))) le_rfl)
        (fun γ ↦ hCh _) α f
    have hEq_inf :
        ∫ γ, gm γ * Option.elim (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ) 0 (rts.resBorel α f)
            ∂(huntProb rts x) =
          ∫ γ, gm γ * laplaceShift (α.1 : ℝ) f.1 (((⨆ n, σ n) γ).untopD 0) γ
            ∂(huntProb rts x) :=
      huntProb_integral_mul_resBorel_eq_laplace rts hx hσ_inf hσ_inf_lt hCh0
        (hgm_m.mono (stoppedSigma_mono (hσ m) hσ_inf (fun γ ↦
          (le_iSup (fun n ↦ σ n γ) m).trans_eq iSup_apply.symm)) le_rfl)
        (fun γ ↦ hCh _) α f
    rw [hEq_inf]
    exact tendsto_nhds_unique (hLHS.congr hEq_k) hRHS
  have hlim_side : ∀ (Y : CadlagAbsorbedPath E → OnePoint E), Measurable Y →
      Tendsto (fun m ↦ ∫ γ, h (cadlagEval ((σ m γ).untopD 0) γ) *
          Option.elim (Y γ) 0 (rts.resBorel α f) ∂(huntProb rts x)) atTop
        (𝓝 (∫ γ, h (Z γ) * Option.elim (Y γ) 0 (rts.resBorel α f) ∂(huntProb rts x))) := by
    intro Y hYm
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ch * Mres)
      (fun m ↦ ((h.continuous.measurable.comp
        (measurable_cadlagEval_stoppingTime (hσ m))).mul (hres_m.comp hYm)).aestronglyMeasurable)
      (integrable_const (Ch * Mres)) (fun m ↦ Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCh _) (hres_b _) (abs_nonneg _) hCh0)
      (Eventually.of_forall fun γ ↦
        ((h.continuous.tendsto (Z γ)).comp (hZ_tend γ)).mul tendsto_const_nhds)
  exact tendsto_nhds_unique ((hlim_side Z hZ_meas).congr hstep_m)
    (hlim_side _ (measurable_cadlagEval_stoppingTime hσ_inf))

private lemma huntProb_integral_mul_cc_limUnder_eq (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0} (hmono : Monotone σ)
    (hσ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (σ n)) {T : ℕ}
    (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0))
    (h : C(OnePoint E, ℝ)) (f : rts.core) :
    let Z : CadlagAbsorbedPath E → OnePoint E :=
      fun γ ↦ limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ)
    ∫ γ, h (Z γ) * onePointExtendCc f.1 (Z γ) ∂(huntProb rts x) =
      ∫ γ, h (Z γ) * onePointExtendCc f.1 (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ)
        ∂(huntProb rts x) := by
  intro Z
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E
  have _ := isProbabilityMeasure_huntProb rts x
  obtain ⟨Ch, hCh0, hCh⟩ := exists_bound_continuous h
  obtain ⟨Mf, _, hMf⟩ := exists_bound_cc f.1
  have hσ_inf : IsStoppingTime (cadlagRightContFilt E) (⨆ n, σ n) := isStoppingTime_iSup_nat hσ
  have hZ_meas : Measurable Z := measurable_limUnder_truncStop hmono hσ hbd
  have hlim_r : ∀ (Y : CadlagAbsorbedPath E → OnePoint E), Measurable Y →
      (∀ᵐ γ ∂(huntProb rts x), ∃ k : ℕ,
        Y γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧ Y γ ∈ (OnePoint.some '' rts.exc)ᶜ) →
      Tendsto (fun r ↦ ∫ γ, h (Z γ) *
          (((rts.rcn.alphaSeq r).1 : ℝ) *
            Option.elim (Y γ) 0 (rts.resBorel (rts.rcn.alphaSeq r) f)) ∂(huntProb rts x))
        atTop (𝓝 (∫ γ, h (Z γ) * onePointExtendCc f.1 (Y γ) ∂(huntProb rts x))) := by
    intro Y hYm hYae
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ch * Mf)
      (fun r ↦ ((h.continuous.measurable.comp hZ_meas).mul (measurable_const.mul
        ((measurable_option_elim_real
          (rts.resBorel_measurable _ f)).comp hYm))).aestronglyMeasurable)
      (integrable_const (Ch * Mf))
      (fun r ↦ hYae.mono fun γ ⟨_, _, hYe⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCh _) (abs_alpha_mul_resBorel_le rts _ f hMf hYe) (abs_nonneg _) hCh0)
      (hYae.mono fun γ ⟨k, hYk, hYe⟩ ↦ by
        refine tendsto_const_nhds.mul
          (((rts.rcn.tendstoUniformlyOn_resMod k f).tendsto_at hYk).congr fun r ↦ ?_)
        rw [option_elim_resBorel_eq_resMod rts _ f hYe])
  have hZ_ae : ∀ᵐ γ ∂(huntProb rts x), ∃ k : ℕ,
      Z γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧ Z γ ∈ (OnePoint.some '' rts.exc)ᶜ :=
    (huntProb_ae_truncStop_nest_avoid rts hx hmono hbd).mono fun _ ⟨k, _, _, _, hZk, hZe⟩ ↦
      ⟨k, hZk, hZe⟩
  have hY_ae : ∀ᵐ γ ∂(huntProb rts x), ∃ k : ℕ,
      cadlagEval (((⨆ n, σ n) γ).untopD 0) γ ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ ∧
      cadlagEval (((⨆ n, σ n) γ).untopD 0) γ ∈ (OnePoint.some '' rts.exc)ᶜ :=
    (huntProb_ae_truncStop_nest_avoid rts hx hmono hbd).mono fun _ ⟨k, _, hYk, hYe, _, _⟩ ↦
      ⟨k, hYk, hYe⟩
  have heq_r : ∀ r : ℕ,
      ∫ γ, h (Z γ) * (((rts.rcn.alphaSeq r).1 : ℝ) *
          Option.elim (Z γ) 0 (rts.resBorel (rts.rcn.alphaSeq r) f)) ∂(huntProb rts x) =
        ∫ γ, h (Z γ) * (((rts.rcn.alphaSeq r).1 : ℝ) *
          Option.elim (cadlagEval (((⨆ n, σ n) γ).untopD 0) γ) 0
            (rts.resBorel (rts.rcn.alphaSeq r) f)) ∂(huntProb rts x) := fun r ↦ by
    have hmul := congr_arg (((rts.rcn.alphaSeq r).1 : ℝ) * ·)
      (huntProb_integral_mul_resBorel_limUnder_eq rts hx hmono hσ hbd h (rts.rcn.alphaSeq r) f)
    rw [← integral_const_mul, ← integral_const_mul] at hmul
    simpa only [mul_left_comm] using hmul
  exact tendsto_nhds_unique ((hlim_r Z hZ_meas hZ_ae).congr heq_r)
    (hlim_r _ (measurable_cadlagEval_stoppingTime hσ_inf) hY_ae)

private lemma huntProb_ae_eval_iSup_truncStop_eq_limUnder (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0} (hmono : Monotone σ)
    (hσ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (σ n)) {T : ℕ}
    (hbd : ∀ n γ, σ n γ ≤ ((T : ℝ≥0) : WithTop ℝ≥0)) :
    ∀ᵐ γ ∂(huntProb rts x),
      cadlagEval (((⨆ n, σ n) γ).untopD 0) γ =
        limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) := by
  let _ := cadlagMeasurableSpace E
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ := isProbabilityMeasure_huntProb rts x
  have hCoreCount : Countable rts.core := rts.core_countable.to_subtype
  let Z : CadlagAbsorbedPath E → OnePoint E :=
    fun γ ↦ limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ)
  let Y : CadlagAbsorbedPath E → OnePoint E := fun γ ↦ cadlagEval (((⨆ n, σ n) γ).untopD 0) γ
  have hσ_inf : IsStoppingTime (cadlagRightContFilt E) (⨆ n, σ n) := isStoppingTime_iSup_nat hσ
  have hZ_meas : Measurable Z := measurable_limUnder_truncStop hmono hσ hbd
  have hY_meas : Measurable Y := measurable_cadlagEval_stoppingTime hσ_inf
  have hcore_ae : ∀ f : rts.core,
      ∀ᵐ γ ∂(huntProb rts x), onePointExtendCc f.1 (Y γ) = onePointExtendCc f.1 (Z γ) := by
    intro f
    obtain ⟨M, hM0, hM⟩ := exists_bound_continuous (onePointExtendCc f.1)
    have hcross := huntProb_integral_mul_cc_limUnder_eq rts hx hmono hσ hbd
      (onePointExtendCc f.1) f
    have hsq := huntProb_integral_mul_cc_limUnder_eq rts hx hmono hσ hbd
      (ContinuousMap.const (OnePoint E) (1 : ℝ))
      ⟨f.1 * f.1, (rts.core_closed_ops f.1 f.2 f.1 f.2).2.2.1⟩
    simp only [ContinuousMap.const_apply, one_mul, onePointExtendCc_mul,
      ContinuousMap.mul_apply] at hsq
    have hint_prod : ∀ (U V : CadlagAbsorbedPath E → OnePoint E), Measurable U → Measurable V →
        Integrable (fun γ ↦ onePointExtendCc f.1 (U γ) * onePointExtendCc f.1 (V γ))
          (huntProb rts x) := fun U V hUm hVm ↦
      Integrable.of_bound
        (((onePointExtendCc f.1).continuous.measurable.comp hUm).mul
          ((onePointExtendCc f.1).continuous.measurable.comp hVm)).aestronglyMeasurable
        (M * M) (Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0)
    have hYY := hint_prod Y Y hY_meas hY_meas
    have hZY := hint_prod Z Y hZ_meas hY_meas
    have hZZ := hint_prod Z Z hZ_meas hZ_meas
    have h2ZY : Integrable
        (fun γ ↦ (2 : ℝ) * (onePointExtendCc f.1 (Z γ) * onePointExtendCc f.1 (Y γ)))
        (huntProb rts x) := hZY.const_mul 2
    have hsub_int : Integrable
        (fun γ ↦ onePointExtendCc f.1 (Y γ) * onePointExtendCc f.1 (Y γ) -
          (2 : ℝ) * (onePointExtendCc f.1 (Z γ) * onePointExtendCc f.1 (Y γ)))
        (huntProb rts x) := hYY.sub h2ZY
    have hexp :
        (fun γ ↦ (onePointExtendCc f.1 (Y γ) - onePointExtendCc f.1 (Z γ)) ^ 2) =
          fun γ ↦ (onePointExtendCc f.1 (Y γ) * onePointExtendCc f.1 (Y γ) -
            (2 : ℝ) * (onePointExtendCc f.1 (Z γ) * onePointExtendCc f.1 (Y γ))) +
            onePointExtendCc f.1 (Z γ) * onePointExtendCc f.1 (Z γ) :=
      funext fun γ ↦ by ring
    have hsq_zero :
        ∫ γ, (onePointExtendCc f.1 (Y γ) - onePointExtendCc f.1 (Z γ)) ^ 2
          ∂(huntProb rts x) = 0 := by
      rw [hexp, integral_add hsub_int hZZ, integral_sub hYY h2ZY, integral_const_mul,
        ← hsq, ← hcross]
      ring
    have hint_diff : Integrable
        (fun γ ↦ (onePointExtendCc f.1 (Y γ) - onePointExtendCc f.1 (Z γ)) ^ 2)
        (huntProb rts x) := hexp ▸ hsub_int.add hZZ
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun γ ↦ sq_nonneg _) hint_diff).mp hsq_zero
    filter_upwards [hae0] with γ hγ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hγ)
  filter_upwards [ae_all_iff.mpr hcore_ae] with γ hγ
  exact eq_of_forall_onePointExtendCc_eq (fun g _ hε ↦ rts.core_dense g _ hε)
    fun g hg ↦ hγ ⟨g, hg⟩

/-- Quasi-left-continuity of the Hunt process path measures `huntProb rts x`: for every monotone
sequence `τ` of stopping times with respect to the right-continuous canonical filtration
`cadlagRightContFilt E`, almost surely on `{(⨆ n, τ n) γ < ⊤}` the stopped states
`cadlagEval ((τ n γ).untopD 0) γ` converge to `cadlagEval (((⨆ n, τ n) γ).untopD 0) γ`. -/
theorem huntProb_quasi_left_continuous
    (rts : RationalTransitionSemigroup ℰ) (x : OnePoint E)
    (τ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0)
    (hmono : Monotone τ) (hτ : ∀ n, IsStoppingTime (cadlagRightContFilt E) (τ n)) :
    ∀ᵐ γ ∂(huntProb rts x), (⨆ n, τ n) γ < ⊤ →
      Tendsto (fun n ↦ cadlagEval ((τ n γ).untopD 0) γ) atTop
        (𝓝 (cadlagEval (((⨆ n, τ n) γ).untopD 0) γ)) := by
  let _ := borel (OnePoint E)
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [huntProb_trap_of_mem_exc rts hx₀]
    have hCountRat : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
    let S : Set (CadlagAbsorbedPath E) :=
      ⋂ q : ℚ≥0, cadlagEval (q : ℝ≥0) ⁻¹' {OnePoint.some x₀}
    have hSm : MeasurableSet S := MeasurableSet.iInter fun q ↦
      cadlagEval_measurable (q : ℝ≥0) isClosed_singleton.measurableSet
    have hSae : ∀ᵐ γ ∂(Measure.dirac (cadlagConst (OnePoint.some x₀))), γ ∈ S := by
      rw [ae_iff]
      have hSc : {γ | ¬ γ ∈ S} = Sᶜ := rfl
      rw [hSc, Measure.dirac_apply' _ hSm.compl]
      have hmem : cadlagConst (OnePoint.some x₀) ∈ S :=
        mem_iInter.mpr fun q ↦ cadlagEval_cadlagConst (q : ℝ≥0) (OnePoint.some x₀)
      simp [hmem]
    filter_upwards [hSae] with γ hγ _
    have hconst : ∀ t : ℝ≥0, cadlagEval t γ = OnePoint.some x₀ := fun t ↦ by
      have _ : (ratRightFilter t).NeBot := ratRightFilter_neBot t
      have h1 : Tendsto (fun q : ℚ≥0 ↦ cadlagEval (q : ℝ≥0) γ) (ratRightFilter t)
          (𝓝 (cadlagEval t γ)) :=
        ratRightFilter_def t ▸ ((isCadlag_cadlagEval γ).isRightContinuous t).tendsto.comp
          tendsto_comap
      have h2 : Tendsto (fun q : ℚ≥0 ↦ cadlagEval (q : ℝ≥0) γ) (ratRightFilter t)
          (𝓝 (OnePoint.some x₀)) :=
        tendsto_const_nhds.congr fun q ↦ (mem_iInter.mp hγ q).symm
      exact tendsto_nhds_unique h1 h2
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hT : ∀ T : ℕ, ∀ᵐ γ ∂(huntProb rts x),
        cadlagEval (((⨆ n, truncStop (τ n) T) γ).untopD 0) γ =
          limUnder atTop (fun n ↦ cadlagEval ((truncStop (τ n) T γ).untopD 0) γ) := fun T ↦
      huntProb_ae_eval_iSup_truncStop_eq_limUnder rts hx
        (fun _ _ hij γ ↦ min_le_min_right _ (hmono hij γ))
        (fun n ↦ isStoppingTime_truncStop (hτ n) T)
        (fun n γ ↦ truncStop_le_coe (τ n) T γ)
    filter_upwards [ae_all_iff.mpr hT] with γ hγ hlt_top
    obtain ⟨T, hTgt⟩ := exists_nat_gt ((((⨆ n, τ n) γ).untopD 0 : ℝ≥0) : ℝ)
    let σ : ℕ → CadlagAbsorbedPath E → WithTop ℝ≥0 := fun n ↦ truncStop (τ n) T
    have hlt_T : (⨆ n, τ n) γ < ((T : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← coe_untopD_of_lt_top hlt_top, WithTop.coe_lt_coe]
      exact_mod_cast hTgt
    have htrunc_eq : ∀ n, σ n γ = τ n γ := fun n ↦
      min_eq_left (((le_iSup (fun k ↦ τ k γ) n).trans_eq iSup_apply.symm).trans hlt_T.le)
    have hsup_eq : (⨆ n, σ n) γ = (⨆ n, τ n) γ := by
      simp only [iSup_apply, htrunc_eq]
    obtain ⟨hm_t, ht_t⟩ := tendsto_untopD_iSup (σ := σ)
      (fun _ _ hij γ' ↦ min_le_min_right _ (hmono hij γ'))
      (fun n γ' ↦ truncStop_le_coe (τ n) T γ') γ
    have htend := tendsto_nhds_limUnder (exists_tendsto_cadlagEval_monotone hm_t ht_t γ)
    have hγT : cadlagEval (((⨆ n, σ n) γ).untopD 0) γ =
        limUnder atTop (fun n ↦ cadlagEval ((σ n γ).untopD 0) γ) := hγ T
    rw [← hγT, hsup_eq] at htend
    simpa only [htrunc_eq] using htend

end MainProof

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
