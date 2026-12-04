/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuity and Support Extension of Set Integrals

This module develops, under standard Lean axioms, two textbook-general results for Bochner set
integrals:

1. **Parametric continuity over compact sets**
   (`PaperLib.MeasureTheory.continuousOn_setIntegral_compact`): if $f : \alpha \to E \to F$ is
   jointly continuous on $S \times K$, where $\alpha$ is any topological space, $E$ is Hausdorff
   with measurable open sets, $\mu$ is finite on compact sets, $K \subseteq E$ is compact, and
   $F$ is a real normed space, then $s \mapsto \int_K f(s, y)\,d\mu(y)$ is continuous on $S$.
2. **Zero-complement extension of integrability and set integrals**
   (`PaperLib.MeasureTheory.integrableOn_of_zero_compl` and
   `PaperLib.MeasureTheory.setIntegral_eq_of_zero_compl`): if $K \subseteq B$ are measurable sets
   and $f$ vanishes on $B \setminus K$, then integrability on $K$ extends to $B$ and the set
   integrals of $f$ over $B$ and $K$ coincide.

## Main results

- `PaperLib.MeasureTheory.continuousOn_setIntegral_compact`
- `PaperLib.MeasureTheory.integrableOn_of_zero_compl`
- `PaperLib.MeasureTheory.setIntegral_eq_of_zero_compl`

## References

- D. L. Cohn, *Measure Theory*, 2nd ed., Springer, New York, 2013,
  `doi:10.1007/978-1-4614-6956-8`, ISBN 978-1-4614-6955-1.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  John Wiley & Sons, New York, 1999, ISBN 0-471-31716-0.
- V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN 978-3-540-34513-8.

## Tags

Bochner integral, set integral, compact set, parameter continuity, support
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-- Parametric continuity of Bochner set integrals over a compact set `K`: if `f` is jointly
continuous on `S ×ˢ K` with respect to an arbitrary topological parameter `α` and a Hausdorff
measurable space `E` whose measure `μ` is finite on compacts, then `s ↦ ∫ y in K, f s y ∂μ` is
continuous on `S`. -/
theorem continuousOn_setIntegral_compact
    {α : Type*} {E : Type*} {F : Type*}
    [TopologicalSpace α] [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set α} {K : Set E} (hK : IsCompact K) {f : α → E → F}
    (hf : ContinuousOn (fun p : α × E ↦ f p.fst p.snd) (S ×ˢ K)) :
    ContinuousOn (fun s ↦ ∫ y in K, f s y ∂μ) S := by
  have hf_int : ∀ s ∈ S, IntegrableOn (f s) K μ := by
    intro s hs
    have hcont_slice : ContinuousOn (f s) K :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hs, hy⟩
    exact hcont_slice.integrableOn_compact hK
  intro s₀ hs₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * (μ.real K + 1))
  have hM_nonneg : 0 ≤ μ.real K := ENNReal.toReal_nonneg
  have hM_pos : 0 < μ.real K + 1 := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hcover : ∀ y : E, ∃ W ∈ 𝓝 y, ∃ U ∈ 𝓝[S] s₀,
      ∀ (_ : y ∈ K), ∀ s ∈ U, ∀ z ∈ W ∩ K, dist (f s z) (f s₀ y) < δ / 2 := by
    intro y
    by_cases hy : y ∈ K
    · have hcont_pt : ContinuousWithinAt (fun p : α × E ↦ f p.fst p.snd) (S ×ˢ K) (s₀, y) :=
        hf (s₀, y) ⟨hs₀, hy⟩
      have hmem : {p : α × E | dist (f p.fst p.snd) (f s₀ y) < δ / 2} ∈ 𝓝[S ×ˢ K] (s₀, y) :=
        (Metric.tendsto_nhds.mp hcont_pt.tendsto) (δ / 2) (half_pos hδ_pos)
      rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U, hU, V, hV, hUV⟩ := hmem
      obtain ⟨W, hW, hWK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
      refine ⟨W, hW, U, hU, fun _ s hs z hz ↦ ?_⟩
      exact hUV (Set.mk_mem_prod hs (hWK hz))
    · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun hy' ↦ absurd hy' hy⟩
  choose W hW U hU hdist using hcover
  obtain ⟨t, htK, ht_cov⟩ := hK.elim_nhds_subcover W (fun y _ ↦ hW y)
  have hU₀ : (S ∩ ⋂ y ∈ t, U y) ∈ 𝓝[S] s₀ :=
    Filter.inter_mem self_mem_nhdsWithin ((Filter.biInter_finset_mem t).mpr fun y _ ↦ hU y)
  refine Filter.mem_of_superset hU₀ ?_
  intro s ⟨hs, hs_inter⟩
  have hs_bound : ∀ z ∈ K, ‖f s z - f s₀ z‖ ≤ δ := by
    intro z hzK
    obtain ⟨y, hy_t, hzW⟩ := Set.mem_iUnion₂.mp (ht_cov hzK)
    have hyK : y ∈ K := htK y hy_t
    have hs_Uy : s ∈ U y := Set.mem_iInter₂.mp hs_inter y hy_t
    have hs₀_Uy : s₀ ∈ U y := mem_of_mem_nhdsWithin hs₀ (hU y)
    have h1 : dist (f s z) (f s₀ y) < δ / 2 := hdist y hyK s hs_Uy z ⟨hzW, hzK⟩
    have h2 : dist (f s₀ z) (f s₀ y) < δ / 2 := hdist y hyK s₀ hs₀_Uy z ⟨hzW, hzK⟩
    rw [← dist_eq_norm]
    exact le_of_lt ((dist_triangle_right (f s z) (f s₀ z) (f s₀ y)).trans_lt (by linarith))
  have hint_bound : ‖∫ y in K, f s y ∂μ - ∫ y in K, f s₀ y ∂μ‖ ≤ δ * μ.real K := by
    rw [← integral_sub (hf_int s hs) (hf_int s₀ hs₀)]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hs_bound
  have hδM_lt : δ * μ.real K < ε := by
    have hmul : δ * μ.real K = (ε / 2) * (μ.real K / (μ.real K + 1)) := by
      dsimp [δ]
      field_simp
    have hfrac : μ.real K / (μ.real K + 1) < 1 := (div_lt_one hM_pos).mpr (by linarith)
    nlinarith
  change dist (∫ y in K, f s y ∂μ) (∫ y in K, f s₀ y ∂μ) < ε
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hint_bound hδM_lt

private lemma indicator_eq_of_zero_compl
    {E : Type*} {F : Type*} [Zero F] {f : E → F} {K B : Set E}
    (hKB : K ⊆ B) (hf0 : ∀ y ∈ B, y ∉ K → f y = 0) :
    B.indicator f = K.indicator f := by
  ext y
  by_cases hyK : y ∈ K
  · simp only [Set.indicator_of_mem hyK, Set.indicator_of_mem (hKB hyK)]
  · by_cases hyB : y ∈ B
    · simp only [Set.indicator_of_mem hyB, Set.indicator_of_notMem hyK, hf0 y hyB hyK]
    · simp only [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyK]

/-- Extending Bochner integrability from a measurable subset `K` to a measurable superset `B`
when the integrand vanishes on `B \ K`. -/
theorem integrableOn_of_zero_compl
    {E : Type*} {F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {f : E → F} {K B : Set E}
    (hBm : MeasurableSet B) (hKm : MeasurableSet K) (hKB : K ⊆ B)
    (hf : IntegrableOn f K μ) (hf0 : ∀ y ∈ B, y ∉ K → f y = 0) :
    IntegrableOn f B μ := by
  rw [← integrable_indicator_iff hBm, indicator_eq_of_zero_compl hKB hf0,
    integrable_indicator_iff hKm]
  exact hf

/-- Equality of Bochner set integrals over measurable sets `K ⊆ B` when the integrand vanishes
on `B \ K`. -/
theorem setIntegral_eq_of_zero_compl
    {E : Type*} {F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f : E → F} {K B : Set E}
    (hBm : MeasurableSet B) (hKm : MeasurableSet K) (hKB : K ⊆ B)
    (hf0 : ∀ y ∈ B, y ∉ K → f y = 0) :
    ∫ y in B, f y ∂μ = ∫ y in K, f y ∂μ := by
  rw [← integral_indicator hBm, indicator_eq_of_zero_compl hKB hf0, integral_indicator hKm]

end PaperLib.MeasureTheory

end

end

section

open MeasureTheory Set

example : ContinuousOn (fun s : ℝ ↦ ∫ y in Icc (0 : ℝ) 1, (s * y)) (Icc 0 1) :=
  PaperLib.MeasureTheory.continuousOn_setIntegral_compact isCompact_Icc
    (continuous_fst.mul continuous_snd).continuousOn

example :
    let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator id
    IntegrableOn f (Icc (-1 : ℝ) 2) volume ∧
      ∫ y in Icc (-1 : ℝ) 2, f y = ∫ y in Icc (0 : ℝ) 1, f y := by
  intro f
  have hKB : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hfK : IntegrableOn f (Icc (0 : ℝ) 1) volume :=
    (continuousOn_id.integrableOn_Icc).congr_fun
      (fun _ hy ↦ (Set.indicator_of_mem hy id).symm) measurableSet_Icc
  have hf0 : ∀ y ∈ Icc (-1 : ℝ) 2, y ∉ Icc (0 : ℝ) 1 → f y = 0 :=
    fun _ _ hy ↦ Set.indicator_of_notMem hy id
  exact ⟨PaperLib.MeasureTheory.integrableOn_of_zero_compl
      measurableSet_Icc measurableSet_Icc hKB hfK hf0,
    PaperLib.MeasureTheory.setIntegral_eq_of_zero_compl
      measurableSet_Icc measurableSet_Icc hKB hf0⟩

end
