module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicLattice.Sparseness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Localized Dyadic Tree Maximal Operator and Discrete Measure Carleson Embedding

This module defines localized `μ`-averages (`dyadicAvg`) and the localized dyadic tree maximal
operator (`dyadicTreeMaximal`) on a root cube `R` of a Lerner–Nazarov dyadic lattice `𝒟` on
`ι → ℝ`, and proves three foundational inequalities for arbitrary Borel measures `μ` (`μ R < ∞`):
1. **Doob's `L^q(μ)` dyadic tree maximal inequality** (`eLpNorm_dyadicTreeMaximal_le`,
   `MemLp.dyadicTreeMaximal`) for `1 < q < ∞`.
2. **`L^1(μ)` superlevel Carleson inequality** (`tsum_mul_measure_le_lintegral_iSup`,
   `tsum_mul_measure_le_lintegral_iSup_subset`).
3. **Discrete `L^p(μ)` dyadic Carleson embedding inequality**
   (`eLpNorm_tsum_indicator_le_iSup`, `eLpNorm_tsum_indicator_ofReal_le_iSup`,
   `eLpNorm_tsum_indicator_subset_le_iSup`, `eLpNorm_tsum_indicator_ofReal_subset_le_iSup`)
   for `1 ≤ p < ∞`.

## Main declarations

* `MeasureTheory.dyadicAvg`, `MeasureTheory.dyadicAvg_mul_measure_eq`,
  `MeasureTheory.dyadicTreeMaximal`, `MeasureTheory.measurable_dyadicTreeMaximal`:
  localized `μ`-averages on cubes and the localized dyadic tree maximal operator.
* `MeasureTheory.eLpNorm_dyadicTreeMaximal_le`, `MeasureTheory.MemLp.dyadicTreeMaximal`:
  Doob's `L^q(μ)` dyadic tree maximal inequality (`1 < q < ∞`).
* `MeasureTheory.tsum_mul_measure_le_lintegral_iSup`,
  `MeasureTheory.tsum_mul_measure_le_lintegral_iSup_subset`:
  `L^1(μ)` superlevel Carleson inequality.
* `MeasureTheory.eLpNorm_tsum_indicator_le_iSup`,
  `MeasureTheory.eLpNorm_tsum_indicator_ofReal_le_iSup`,
  `MeasureTheory.eLpNorm_tsum_indicator_subset_le_iSup`,
  `MeasureTheory.eLpNorm_tsum_indicator_ofReal_subset_le_iSup`:
  discrete `L^p(μ)` dyadic Carleson embedding inequalities (`1 ≤ p < ∞`).
* `MeasureTheory.carlesonEmbedding_singleton_altRootCube_zero`:
  concrete non-vacuity witness on `altDyadicLattice (Fin 1)`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Localized Dyadic Averages and Tree Maximal Operator -/

section DyadicMaximal

variable {ι : Type*}

/-- Localized `μ`-average of `h : (ι → ℝ) → ℝ≥0∞` on `Q ⊆ (ι → ℝ)`: `(∫⁻ x in Q, h x ∂μ) / μ Q`
when `μ Q ≠ 0`, and `0` when `μ Q = 0`. -/
noncomputable def dyadicAvg (μ : Measure (ι → ℝ)) (Q : Set (ι → ℝ))
    (h : (ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  if μ Q = 0 then 0 else (∫⁻ x in Q, h x ∂μ) / μ Q

lemma dyadicAvg_def (μ : Measure (ι → ℝ)) (Q : Set (ι → ℝ)) (h : (ι → ℝ) → ℝ≥0∞) :
    dyadicAvg μ Q h = if μ Q = 0 then 0 else (∫⁻ x in Q, h x ∂μ) / μ Q := rfl

@[simp, grind =] theorem dyadicAvg_of_measure_eq_zero {μ : Measure (ι → ℝ)} {Q : Set (ι → ℝ)}
    (hμ : μ Q = 0) (h : (ι → ℝ) → ℝ≥0∞) : dyadicAvg μ Q h = 0 := by
  rw [dyadicAvg_def, ite_eq_left hμ]

/-- Unfolding of `dyadicAvg μ Q h` when `μ Q ≠ 0`. -/
theorem dyadicAvg_of_measure_ne_zero {μ : Measure (ι → ℝ)} {Q : Set (ι → ℝ)}
    (hμ : μ Q ≠ 0) (h : (ι → ℝ) → ℝ≥0∞) : dyadicAvg μ Q h = (∫⁻ x in Q, h x ∂μ) / μ Q := by
  rw [dyadicAvg_def, ite_eq_right hμ]

/-- Vanishing of `dyadicAvg` with respect to the zero measure. -/
theorem dyadicAvg_zero_measure (Q : Set (ι → ℝ)) (h : (ι → ℝ) → ℝ≥0∞) :
    dyadicAvg 0 Q h = 0 := by simp

@[simp] theorem dyadicAvg_zero (μ : Measure (ι → ℝ)) (Q : Set (ι → ℝ)) :
    dyadicAvg μ Q 0 = 0 := by simp [dyadicAvg_def]

/-- Monotonicity of `dyadicAvg` in the integrand `h`. -/
theorem dyadicAvg_mono {μ : Measure (ι → ℝ)} {Q : Set (ι → ℝ)}
    {h₁ h₂ : (ι → ℝ) → ℝ≥0∞} (hle : h₁ ≤ h₂) : dyadicAvg μ Q h₁ ≤ dyadicAvg μ Q h₂ := by
  by_cases h0 : μ Q = 0
  · simp [h0]
  · rw [dyadicAvg_of_measure_ne_zero h0, dyadicAvg_of_measure_ne_zero h0]
    exact ENNReal.div_le_div_right (lintegral_mono hle) _

/-- `dyadicAvg` is invariant under `μ`-almost-everywhere equality of integrands. -/
theorem dyadicAvg_congr_ae {μ : Measure (ι → ℝ)} {Q : Set (ι → ℝ)}
    {h₁ h₂ : (ι → ℝ) → ℝ≥0∞} (heq : h₁ =ᵐ[μ] h₂) : dyadicAvg μ Q h₁ = dyadicAvg μ Q h₂ := by
  by_cases h0 : μ Q = 0
  · simp [h0]
  · rw [dyadicAvg_of_measure_ne_zero h0, dyadicAvg_of_measure_ne_zero h0,
      lintegral_congr_ae (ae_restrict_of_ae heq)]

/-- Exact mass recovery: whenever `μ Q ≠ ∞`, `dyadicAvg μ Q h * μ Q = ∫⁻ x in Q, h x ∂μ`. -/
theorem dyadicAvg_mul_measure_eq (μ : Measure (ι → ℝ)) {Q : Set (ι → ℝ)} (hQ : μ Q ≠ ∞)
    (h : (ι → ℝ) → ℝ≥0∞) : dyadicAvg μ Q h * μ Q = ∫⁻ x in Q, h x ∂μ := by
  by_cases h0 : μ Q = 0
  · rw [dyadicAvg_of_measure_eq_zero h0, zero_mul, Measure.restrict_eq_zero.2 h0,
      lintegral_zero_measure]
  · rw [dyadicAvg_of_measure_ne_zero h0, ENNReal.div_mul_cancel h0 hQ]

/-- Upper bound `dyadicAvg μ Q h ≤ K` whenever `h ≤ K` on `Q`. -/
theorem dyadicAvg_le_of_forall_le {μ : Measure (ι → ℝ)} {Q : Set (ι → ℝ)}
    (hQ : MeasurableSet Q) {h : (ι → ℝ) → ℝ≥0∞} {K : ℝ≥0∞} (hle : ∀ x ∈ Q, h x ≤ K) :
    dyadicAvg μ Q h ≤ K := by
  by_cases h0 : μ Q = 0
  · simp [h0]
  · rw [dyadicAvg_of_measure_ne_zero h0]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∫⁻ x in Q, h x ∂μ
        ≤ ∫⁻ _ in Q, K ∂μ := setLIntegral_mono' hQ hle
      _ = K * μ Q := setLIntegral_const Q K

/-- Localized dyadic tree maximal operator on a root cube `R ⊆ (ι → ℝ)`:
`dyadicTreeMaximal μ R h x = ⨆ Q ∈ dyadicSubtree R, Q.indicator (fun _ ↦ dyadicAvg μ Q h) x`. -/
noncomputable def dyadicTreeMaximal (μ : Measure (ι → ℝ)) (R : Set (ι → ℝ))
    (h : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ⨆ Q ∈ dyadicSubtree R, Set.indicator Q (fun _ ↦ dyadicAvg μ Q h) x

lemma dyadicTreeMaximal_def (μ : Measure (ι → ℝ)) (R : Set (ι → ℝ)) (h : (ι → ℝ) → ℝ≥0∞) :
    dyadicTreeMaximal μ R h =
      fun x ↦ ⨆ Q ∈ dyadicSubtree R, Set.indicator Q (fun _ ↦ dyadicAvg μ Q h) x := rfl

@[simp, grind =] theorem dyadicTreeMaximal_apply (μ : Measure (ι → ℝ)) (R : Set (ι → ℝ))
    (h : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : dyadicTreeMaximal μ R h x =
      ⨆ Q ∈ dyadicSubtree R, Set.indicator Q (fun _ ↦ dyadicAvg μ Q h) x := rfl

/-- `dyadicTreeMaximal μ R h` vanishes outside the root cube `R`. -/
theorem dyadicTreeMaximal_eq_zero_of_notMem {μ : Measure (ι → ℝ)} {R : Set (ι → ℝ)}
    {h : (ι → ℝ) → ℝ≥0∞} {x : ι → ℝ} (hx : x ∉ R) :
    dyadicTreeMaximal μ R h x = 0 := by
  rw [dyadicTreeMaximal_apply]
  refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) zero_le
  rw [Set.indicator_of_notMem (fun hxQ ↦ hx (subset_of_mem_dyadicSubtree hQ hxQ))]

/-- Pointwise monotonicity of `dyadicTreeMaximal` in `h`. -/
theorem dyadicTreeMaximal_mono {μ : Measure (ι → ℝ)} {R : Set (ι → ℝ)}
    {h₁ h₂ : (ι → ℝ) → ℝ≥0∞} (hle : h₁ ≤ h₂) :
    dyadicTreeMaximal μ R h₁ ≤ dyadicTreeMaximal μ R h₂ := fun x ↦
  iSup₂_mono fun Q _ ↦ by
    by_cases hx : x ∈ Q <;> simp [hx, dyadicAvg_mono hle]

/-- `dyadicTreeMaximal` is invariant everywhere under `μ`-almost-everywhere equality of `h`. -/
theorem dyadicTreeMaximal_congr_ae {μ : Measure (ι → ℝ)} {R : Set (ι → ℝ)}
    {h₁ h₂ : (ι → ℝ) → ℝ≥0∞} (heq : h₁ =ᵐ[μ] h₂) :
    dyadicTreeMaximal μ R h₁ = dyadicTreeMaximal μ R h₂ := by
  ext x
  simp only [dyadicTreeMaximal_apply, dyadicAvg_congr_ae heq]

/-- Pointwise domination of `dyadicAvg μ Q h` by `dyadicTreeMaximal μ R h x` for
`Q ∈ dyadicSubtree R` and `x ∈ Q`. -/
theorem le_dyadicTreeMaximal_of_mem {μ : Measure (ι → ℝ)} {Q R : Set (ι → ℝ)}
    (hQ : Q ∈ dyadicSubtree R) {h : (ι → ℝ) → ℝ≥0∞} {x : ι → ℝ} (hx : x ∈ Q) :
    dyadicAvg μ Q h ≤ dyadicTreeMaximal μ R h x := by
  rw [dyadicTreeMaximal_apply]
  exact le_iSup₂_of_le Q hQ (by simp [hx])

/-- Borel measurability of `dyadicTreeMaximal μ R h` when `ι` is finite. -/
theorem measurable_dyadicTreeMaximal [Finite ι] (μ : Measure (ι → ℝ)) (R : Set (ι → ℝ))
    (h : (ι → ℝ) → ℝ≥0∞) : Measurable (dyadicTreeMaximal μ R h) := by
  have : Countable ↑(dyadicSubtree R) := (countable_dyadicSubtree R).to_subtype
  have heq : dyadicTreeMaximal μ R h =
      fun x ↦ ⨆ Q : ↑(dyadicSubtree R), Set.indicator Q.1 (fun _ ↦ dyadicAvg μ Q.1 h) x := by
    ext x; rw [dyadicTreeMaximal_apply, iSup_subtype]
  rw [heq]
  exact Measurable.iSup fun Q ↦
    measurable_const.indicator (IsAxisCube.of_mem_dyadicSubtree Q.2).measurableSet

end DyadicMaximal

/-! ### Section 2: Maximal Dyadic Subcubes and Analytic Helpers -/

section Helpers

/-- Maximal cubes under inclusion inside a subfamily `𝒢` of cubes. -/
private def maximalSubcubes {ι : Type*} (𝒢 : Set (Set (ι → ℝ))) : Set (Set (ι → ℝ)) :=
  {P ∈ 𝒢 | ∀ ⦃Q⦄, Q ∈ 𝒢 → P ⊆ Q → P = Q}

private lemma maximalSubcubes_subset {ι : Type*} (𝒢 : Set (Set (ι → ℝ))) :
    maximalSubcubes 𝒢 ⊆ 𝒢 := sep_subset _ _

private lemma pairwiseDisjoint_maximalSubcubes {ι : Type*} {R : Set (ι → ℝ)}
    {𝒢 : Set (Set (ι → ℝ))} (h𝒢 : 𝒢 ⊆ dyadicSubtree R) :
    (maximalSubcubes 𝒢).PairwiseDisjoint id := by
  intro P₁ hP₁ P₂ hP₂ hne
  rcases subset_or_subset_or_disjoint_of_mem_dyadicSubtree (h𝒢 hP₁.1) (h𝒢 hP₂.1) with
    h12 | h21 | hd
  · exact False.elim (hne (hP₁.2 hP₂.1 h12))
  · exact False.elim (hne (hP₂.2 hP₁.1 h21).symm)
  · exact hd

private lemma exists_mem_maximalSubcubes_of_mem {ι : Type*} [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {𝒢 : Set (Set (ι → ℝ))} (h𝒢 : 𝒢 ⊆ dyadicSubtree R) {Q : Set (ι → ℝ)} (hQ : Q ∈ 𝒢) :
    ∃ P ∈ maximalSubcubes 𝒢, Q ⊆ P := by
  classical
  obtain ⟨j, hj⟩ := mem_dyadicSubtree.1 (h𝒢 hQ)
  have hQ𝒟 : Q ∈ 𝒟 := h𝒟.dl1 hR (h𝒢 hQ)
  let I : Finset ℕ := (Finset.range (j + 1)).filter fun m ↦ (parentCube 𝒟)^[m] Q ∈ 𝒢
  have h0 : 0 ∈ I := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos j), hQ⟩
  let m₀ := I.max' ⟨0, h0⟩
  have hm₀_mem : m₀ ∈ I := Finset.max'_mem I ⟨0, h0⟩
  let P := (parentCube 𝒟)^[m₀] Q
  have hP𝒢 : P ∈ 𝒢 := (Finset.mem_filter.1 hm₀_mem).2
  have hQP_gen : Q ∈ dyadicGen m₀ P := h𝒟.mem_dyadicGen_iterate_parentCube hQ𝒟 m₀
  refine ⟨P, ⟨hP𝒢, fun P' hP'𝒢 hPP' ↦ ?_⟩, subset_of_mem_dyadicGen hQP_gen⟩
  have hP𝒟 : P ∈ 𝒟 := h𝒟.dl1 hR (h𝒢 hP𝒢)
  have hP'𝒟 : P' ∈ 𝒟 := h𝒟.dl1 hR (h𝒢 hP'𝒢)
  obtain ⟨d, hd⟩ := (h𝒟.subset_iff_exists_iterate_parentCube hP𝒟 hP'𝒟).1 hPP'
  have hP'_iter : (parentCube 𝒟)^[d + m₀] Q = P' := by
    rw [Function.iterate_add_apply]; exact hd
  obtain ⟨k, hk⟩ := mem_dyadicSubtree.1 (h𝒢 hP'𝒢)
  have hQ_dm₀ : Q ∈ dyadicGen (d + m₀) P' :=
    hP'_iter ▸ h𝒟.mem_dyadicGen_iterate_parentCube hQ𝒟 (d + m₀)
  have hQ_sum : Q ∈ dyadicGen (d + m₀ + k) R := mem_dyadicGen_add_of_mem_dyadicGen hQ_dm₀ hk
  have hle_j : d + m₀ + k ≤ j := (mem_dyadicGen_sub_of_subset hj hQ_sum Subset.rfl).1
  have hdm₀_I : d + m₀ ∈ I :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hP'_iter ▸ hP'𝒢⟩
  have hle_m₀ : d + m₀ ≤ m₀ := Finset.le_max' I (d + m₀) hdm₀_I
  have hd0 : d = 0 := by omega
  rw [← hd, hd0, Function.iterate_zero_apply]

private lemma sUnion_maximalSubcubes_eq {ι : Type*} [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {𝒢 : Set (Set (ι → ℝ))} (h𝒢 : 𝒢 ⊆ dyadicSubtree R) :
    ⋃₀ maximalSubcubes 𝒢 = ⋃₀ 𝒢 := by
  refine Subset.antisymm (sUnion_mono (maximalSubcubes_subset 𝒢)) fun x ⟨Q, hQ, hxQ⟩ ↦ ?_
  obtain ⟨P, hP, hQP⟩ := exists_mem_maximalSubcubes_of_mem h𝒟 hR h𝒢 hQ
  exact ⟨P, hP, hQP hxQ⟩

private lemma ennreal_iSup_rpow {α : Sort*} (u : α → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, u i) ^ p = ⨆ i, (u i) ^ p := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup u i) hp.le)
  have hle : ∀ i, u i ≤ (⨆ j, (u j) ^ p) ^ (1 / p) := fun i ↦ by
    calc u i = ((u i) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ (⨆ j, (u j) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (u j) ^ p) i) (by positivity)
  calc (⨆ i, u i) ^ p
      ≤ ((⨆ j, (u j) ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow (iSup_le hle) hp.le
    _ = ⨆ j, (u j) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma rpow_inv_le_of_le_mul_rpow {I B : ℝ≥0∞} {p p' : ℝ}
    (hpq : p.HolderConjugate p') (hI_top : I ≠ ∞) (hbound : I ≤ B * I ^ (1 / p')) :
    I ^ (1 / p) ≤ B := by
  have hp : 0 < p := hpq.pos
  have hp' : 0 < p' := hpq.symm.pos
  rcases eq_or_ne I 0 with rfl | hI0
  · rw [one_div, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]
    exact zero_le
  · have hsum : 1 / p + 1 / p' = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    have hsplit : I = I ^ (1 / p) * I ^ (1 / p') := by
      conv_lhs => rw [← ENNReal.rpow_one I, ← hsum, ENNReal.rpow_add _ _ hI0 hI_top]
    have hpow0 : I ^ (1 / p') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI_top).ne'
    have hpow_top : I ^ (1 / p') ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top
    conv at hbound => lhs; rw [hsplit]
    have hmul := mul_le_mul_left hbound (I ^ (1 / p'))⁻¹
    rwa [mul_assoc, ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one] at hmul

private lemma lintegral_rpow_ne_top_of_le_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {R : Set α} (hR_meas : MeasurableSet R) (hμR : μ R ≠ ∞)
    {M : ℝ≥0∞} (hM_top : M ≠ ∞) {p : ℝ} (hp : 0 < p) {u : α → ℝ≥0∞}
    (hu : ∀ x, u x ≤ R.indicator (fun _ ↦ M) x) :
    ∫⁻ x, (u x) ^ p ∂μ ≠ ∞ := by
  have hbd : ∫⁻ x, (u x) ^ p ∂μ ≤ M ^ p * μ R := calc
    ∫⁻ x, (u x) ^ p ∂μ
        ≤ ∫⁻ x, (R.indicator (fun _ ↦ M) x) ^ p ∂μ :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hu x) hp.le
    _ = ∫⁻ x, R.indicator (fun _ ↦ M ^ p) x ∂μ := by
        congr with x
        by_cases hx : x ∈ R <;> simp [hx, ENNReal.zero_rpow_of_pos hp]
    _ = M ^ p * μ R := lintegral_indicator_const hR_meas _
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hM_top) hμR) hbd

private lemma lintegral_ofReal_rpow_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂ν =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), ν {a | t < f a} * ENNReal.ofReal (t ^ (p - 1)) := by
  have hp1 : -1 < p - 1 := by linarith
  have hobs : ∀ y : ℝ, ∫ t : ℝ in 0..y, t ^ (p - 1) = y ^ p / p := fun y ↦ by
    rw [integral_rpow (Or.inl hp1)]
    have hexp : p - 1 + 1 = p := by ring
    rw [hexp, Real.zero_rpow hp.ne', sub_zero]
  have hg_int : ∀ t > 0, IntervalIntegrable (fun s : ℝ ↦ s ^ (p - 1)) volume 0 t :=
    fun _ _ ↦ intervalIntegral.intervalIntegrable_rpow' hp1
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t ^ (p - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (mem_Ioi.1 ht).le _
  have hkey := lintegral_comp_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hf_nn)
    hf_meas.aemeasurable hg_int hg_nn
  simp_rw [hobs] at hkey
  rw [← hkey, ← lintegral_const_mul _
    ((hf_meas.pow_const p).div_const p).ennreal_ofReal]
  congr with x
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

end Helpers

/-! ### Section 3: Doob's `L^q(μ)` Dyadic Tree Maximal Inequality -/

section DoobMaximal

private lemma superlevel_dyadicTreeMaximal_le {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) (h : (ι → ℝ) → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    let E_t := {x : ι → ℝ | ENNReal.ofReal t < dyadicTreeMaximal μ R h x}
    ENNReal.ofReal t * μ E_t ≤ ∫⁻ x in E_t, h x ∂μ := by
  intro E_t
  let 𝒢_t : Set (Set (ι → ℝ)) := {Q ∈ dyadicSubtree R | ENNReal.ofReal t < dyadicAvg μ Q h}
  have h𝒢_sub : 𝒢_t ⊆ dyadicSubtree R := sep_subset _ _
  have hEt_eq : E_t = ⋃₀ 𝒢_t := by
    ext x
    simp only [E_t, 𝒢_t, mem_ofPred_eq, dyadicTreeMaximal_apply, lt_biSup_iff, mem_sUnion]
    have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht
    constructor
    · rintro ⟨Q, hQR, hlt⟩
      by_cases hxQ : x ∈ Q
      · rw [Set.indicator_of_mem hxQ] at hlt
        exact ⟨Q, ⟨hQR, hlt⟩, hxQ⟩
      · rw [Set.indicator_of_notMem hxQ] at hlt
        exact False.elim ((not_lt_of_ge zero_le) hlt)
    · rintro ⟨Q, ⟨hQR, hlt⟩, hxQ⟩
      exact ⟨Q, hQR, by rwa [Set.indicator_of_mem hxQ]⟩
  let M_t := maximalSubcubes 𝒢_t
  have hMt_sub : M_t ⊆ dyadicSubtree R := (maximalSubcubes_subset 𝒢_t).trans h𝒢_sub
  have : Countable ↑M_t := ((countable_dyadicSubtree R).mono hMt_sub).to_subtype
  have hMt_disj : Pairwise (Disjoint on fun P : ↑M_t ↦ P.1) := fun P₁ P₂ hne ↦
    pairwiseDisjoint_maximalSubcubes h𝒢_sub P₁.2 P₂.2 (Subtype.val_injective.ne hne)
  have hMt_meas : ∀ P : ↑M_t, MeasurableSet P.1 := fun P ↦
    (IsAxisCube.of_mem_dyadicSubtree (hMt_sub P.2)).measurableSet
  have hEt_iUnion : E_t = ⋃ P : ↑M_t, P.1 := by
    rw [hEt_eq, ← sUnion_maximalSubcubes_eq h𝒟 hR h𝒢_sub, sUnion_eq_iUnion]
  rw [hEt_iUnion, measure_iUnion hMt_disj hMt_meas, ← ENNReal.tsum_mul_left,
    lintegral_iUnion hMt_meas hMt_disj]
  refine tsum_le_tsum fun P ↦ ?_
  have hμP_top : μ P.1 ≠ ∞ :=
    ne_top_of_le_ne_top hμR (measure_mono (subset_of_mem_dyadicSubtree (hMt_sub P.2)))
  calc ENNReal.ofReal t * μ P.1
      ≤ dyadicAvg μ P.1 h * μ P.1 := by gcongr; exact (maximalSubcubes_subset 𝒢_t P.2).2.le
    _ = ∫⁻ x in P.1, h x ∂μ := dyadicAvg_mul_measure_eq μ hμP_top h

private lemma lintegral_rpow_dyadicTreeMaximal_bounded_le {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {q : ℝ} (hq : 1 < q)
    {h : (ι → ℝ) → ℝ≥0∞} (hh : Measurable h) (K : ℕ) :
    let hK := fun x ↦ min (h x) (K : ℝ≥0∞)
    (∫⁻ x, (dyadicTreeMaximal μ R hK x) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (q / (q - 1)) * (∫⁻ x, (h x) ^ q ∂μ) ^ (1 / q) := by
  intro hK
  let gK := dyadicTreeMaximal μ R hK
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hK_meas : Measurable hK := hh.min measurable_const
  have hgK_meas : Measurable gK := measurable_dyadicTreeMaximal μ R hK
  have hgK_le : ∀ x, gK x ≤ R.indicator (fun _ ↦ (K : ℝ≥0∞)) x := by
    intro x; by_cases hxR : x ∈ R
    · rw [Set.indicator_of_mem hxR]; dsimp only [gK]; rw [dyadicTreeMaximal_apply]
      refine iSup₂_le fun Q hQ ↦ ?_
      by_cases hxQ : x ∈ Q
      · rw [Set.indicator_of_mem hxQ]
        exact dyadicAvg_le_of_forall_le (IsAxisCube.of_mem_dyadicSubtree hQ).measurableSet
          fun y _ ↦ min_le_right _ _
      · simp [hxQ]
    · rw [Set.indicator_of_notMem hxR]; exact (dyadicTreeMaximal_eq_zero_of_notMem hxR).le
  have hgK_ne_top : ∀ x, gK x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top (by by_cases hx : x ∈ R <;> simp [hx]) (hgK_le x)
  let f : (ι → ℝ) → ℝ := fun x ↦ (gK x).toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_meas : Measurable f := hgK_meas.ennreal_toReal
  have hofReal_f : ∀ {p : ℝ}, 0 ≤ p → ∀ x, ENNReal.ofReal (f x ^ p) = (gK x) ^ p := fun hp x ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp,
      ENNReal.ofReal_toReal (hgK_ne_top x)]
  have hlt_iff : ∀ {t : ℝ}, 0 < t → {x | t < f x} = {x | ENNReal.ofReal t < gK x} := fun ht ↦ by
    ext x; simp only [f, mem_ofPred_eq]; rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.le (hgK_ne_top x)]
  have hIg_fin : ∫⁻ x, (gK x) ^ q ∂μ ≠ ∞ :=
    lintegral_rpow_ne_top_of_le_indicator (h𝒟.isAxisCube hR).measurableSet hμR
      (ENNReal.natCast_ne_top K) hq_pos hgK_le
  let ν := μ.withDensity hK
  have hlc_q := lintegral_ofReal_rpow_eq μ hf_nn hf_meas hq_pos
  simp_rw [hofReal_f hq_pos.le] at hlc_q
  have hlc_q1 := lintegral_ofReal_rpow_eq ν hf_nn hf_meas hq1_pos
  simp_rw [hofReal_f hq1_pos.le] at hlc_q1
  rw [lintegral_withDensity_eq_lintegral_mul μ hK_meas (hgK_meas.pow_const (q - 1))] at hlc_q1
  have ht_step : ∀ t ∈ Ioi (0 : ℝ), μ {x | t < f x} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ν {x | t < f x} * ENNReal.ofReal (t ^ (q - 1 - 1)) := by
    intro t ht; have ht_pos : 0 < t := mem_Ioi.1 ht
    have hsplit_t : ENNReal.ofReal (t ^ (q - 1)) =
        ENNReal.ofReal t * ENNReal.ofReal (t ^ (q - 1 - 1)) := by
      rw [← ENNReal.ofReal_mul ht_pos.le, ← Real.rpow_one_add' ht_pos.le (by linarith)]
      congr 2; ring
    rw [hlt_iff ht_pos, hsplit_t, ← mul_assoc, mul_comm (μ _),
      withDensity_apply hK (measurableSet_lt measurable_const hgK_meas)]
    gcongr; exact superlevel_dyadicTreeMaximal_le h𝒟 hR hμR hK ht_pos
  let q' := q / (q - 1)
  have hqq' : q.HolderConjugate q' :=
    Real.holderConjugate_iff.2 ⟨hq, by dsimp [q']; field_simp; ring⟩
  have hq_fac : ENNReal.ofReal q = ENNReal.ofReal q' * ENNReal.ofReal (q - 1) := by
    dsimp [q']; rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq1_pos.ne']
  have hstep1 : ∫⁻ x, (gK x) ^ q ∂μ ≤
      ENNReal.ofReal q' * ∫⁻ x, (hK * fun x ↦ (gK x) ^ (q - 1)) x ∂μ := by
    calc ∫⁻ x, (gK x) ^ q ∂μ
        = (ENNReal.ofReal q' * ENNReal.ofReal (q - 1)) *
            ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} * ENNReal.ofReal (t ^ (q - 1)) := by
          rw [hlc_q, hq_fac]
      _ ≤ (ENNReal.ofReal q' * ENNReal.ofReal (q - 1)) *
            ∫⁻ t in Ioi (0 : ℝ), ν {x | t < f x} * ENNReal.ofReal (t ^ (q - 1 - 1)) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi ht_step) _
      _ = ENNReal.ofReal q' * ∫⁻ x, (hK * fun x ↦ (gK x) ^ (q - 1)) x ∂μ := by
          rw [mul_assoc, ← hlc_q1]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqq' hK_meas.aemeasurable
    (hgK_meas.pow_const (q - 1)).aemeasurable
  have hgK_q' : (∫⁻ x, ((gK x) ^ (q - 1)) ^ q' ∂μ) = ∫⁻ x, (gK x) ^ q ∂μ := by
    congr with x; rw [← ENNReal.rpow_mul]; congr 1
    dsimp [q']; exact mul_div_cancel₀ _ hq1_pos.ne'
  rw [hgK_q'] at hholder
  have hhK_le : (∫⁻ x, (hK x) ^ q ∂μ) ^ (1 / q) ≤ (∫⁻ x, (h x) ^ q ∂μ) ^ (1 / q) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hq_pos.le) (by positivity)
  have hcomb : ∫⁻ x, (gK x) ^ q ∂μ ≤
      (ENNReal.ofReal q' * (∫⁻ x, (h x) ^ q ∂μ) ^ (1 / q)) *
        (∫⁻ x, (gK x) ^ q ∂μ) ^ (1 / q') := by
    calc ∫⁻ x, (gK x) ^ q ∂μ
        ≤ ENNReal.ofReal q' * ((∫⁻ x, (hK x) ^ q ∂μ) ^ (1 / q) *
            (∫⁻ x, (gK x) ^ q ∂μ) ^ (1 / q')) :=
          hstep1.trans (mul_le_mul_right hholder _)
      _ ≤ ENNReal.ofReal q' * ((∫⁻ x, (h x) ^ q ∂μ) ^ (1 / q) *
            (∫⁻ x, (gK x) ^ q ∂μ) ^ (1 / q')) := by gcongr
      _ = (ENNReal.ofReal q' * (∫⁻ x, (h x) ^ q ∂μ) ^ (1 / q)) *
            (∫⁻ x, (gK x) ^ q ∂μ) ^ (1 / q') := (mul_assoc _ _ _).symm
  exact rpow_inv_le_of_le_mul_rpow hqq' hIg_fin hcomb

/-- Doob's `L^q(μ)` dyadic tree maximal inequality (`1 < q < ∞`): on any root cube `R ∈ 𝒟` of a
Lerner–Nazarov dyadic lattice with `μ R ≠ ∞`,
`eLpNorm (dyadicTreeMaximal μ R h) (ENNReal.ofReal q) μ ≤
  ENNReal.ofReal (q / (q - 1)) * eLpNorm h (ENNReal.ofReal q) μ`. -/
theorem eLpNorm_dyadicTreeMaximal_le {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {q : ℝ} (hq : 1 < q)
    (h : (ι → ℝ) → ℝ≥0∞) :
    eLpNorm (dyadicTreeMaximal μ R h) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (q / (q - 1)) * eLpNorm h (ENNReal.ofReal q) μ := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hc0 : ENNReal.ofReal (q / (q - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos hq_pos (by linarith))).ne'
  by_cases hh_aesm : AEStronglyMeasurable h μ
  · have hh_ae : AEMeasurable h μ := hh_aesm.aemeasurable
    let hm := hh_ae.mk h
    have hhm_meas : Measurable hm := hh_ae.measurable_mk
    have hhm_eq : h =ᵐ[μ] hm := hh_ae.ae_eq_mk
    rw [dyadicTreeMaximal_congr_ae hhm_eq, eLpNorm_congr_ae hhm_eq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (measurable_dyadicTreeMaximal μ R hm).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hhm_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le]
    simp only [eNorm_eq_self]
    let h_n : ℕ → (ι → ℝ) → ℝ≥0∞ := fun n x ↦ min (hm x) (n : ℝ≥0∞)
    have hh_n_mono : Monotone h_n := fun n₁ n₂ hle x ↦
      min_le_min_left (hm x) (Nat.cast_le.2 hle)
    have hh_n_sup : ∀ x, (⨆ n : ℕ, h_n n x) = hm x := fun x ↦ by
      refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
      rcases eq_or_ne (hm x) ∞ with htop | hfin
      · have h_eq_nat : ∀ n : ℕ, h_n n x = (n : ℝ≥0∞) := fun n ↦ by simp [h_n, htop]
        simp_rw [h_eq_nat, htop]; exact ENNReal.iSup_natCast.ge
      · obtain ⟨N, hN⟩ := exists_nat_ge (hm x).toReal
        have hleN : hm x ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hN
        exact le_iSup_of_le N (by simp [h_n, min_eq_left hleN])
    have havg_sup : ∀ Q, dyadicAvg μ Q hm = ⨆ n : ℕ, dyadicAvg μ Q (h_n n) := fun Q ↦ by
      by_cases h0 : μ Q = 0
      · simp [h0]
      · simp only [dyadicAvg_of_measure_ne_zero h0, div_eq_mul_inv, ← ENNReal.iSup_mul]; congr 1
        have hmeas_n : ∀ n, AEMeasurable (h_n n) (μ.restrict Q) :=
          fun n ↦ (hhm_meas.min measurable_const).aemeasurable
        have hsup_fn : (fun x ↦ hm x) = fun x ↦ ⨆ n, h_n n x := funext fun x ↦ (hh_n_sup x).symm
        rw [hsup_fn, lintegral_iSup' hmeas_n (ae_of_all _ fun x n₁ n₂ hle ↦ hh_n_mono hle x)]
    have hmax_sup : ∀ x, dyadicTreeMaximal μ R hm x =
        ⨆ n : ℕ, dyadicTreeMaximal μ R (h_n n) x := fun x ↦ by
      simp only [dyadicTreeMaximal_apply]
      have hind : ∀ Q, Set.indicator Q (fun _ ↦ dyadicAvg μ Q hm) x =
          ⨆ n : ℕ, Set.indicator Q (fun _ ↦ dyadicAvg μ Q (h_n n)) x := fun Q ↦ by
        by_cases hxQ : x ∈ Q <;> simp [hxQ, havg_sup Q]
      simp_rw [hind]; rw [iSup_comm]; congr with n; rw [iSup_comm]
    have hlint_sup : ∫⁻ x, (dyadicTreeMaximal μ R hm x) ^ q ∂μ =
        ⨆ n : ℕ, ∫⁻ x, (dyadicTreeMaximal μ R (h_n n) x) ^ q ∂μ := by
      have hfn : (fun x ↦ (dyadicTreeMaximal μ R hm x) ^ q) =
          fun x ↦ ⨆ n : ℕ, (dyadicTreeMaximal μ R (h_n n) x) ^ q := by
        ext x; rw [hmax_sup x, ennreal_iSup_rpow _ hq_pos]
      rw [hfn]
      exact lintegral_iSup
        (fun n ↦ (measurable_dyadicTreeMaximal μ R (h_n n)).pow_const q)
        (fun n₁ n₂ hle x ↦ ENNReal.rpow_le_rpow
          (dyadicTreeMaximal_mono (hh_n_mono hle) x) hq_pos.le)
    let B := ENNReal.ofReal (q / (q - 1)) * (∫⁻ x, (hm x) ^ q ∂μ) ^ (1 / q)
    have hn_le : ∀ n : ℕ, ∫⁻ x, (dyadicTreeMaximal μ R (h_n n) x) ^ q ∂μ ≤ B ^ q := fun n ↦ by
      have hbd := lintegral_rpow_dyadicTreeMaximal_bounded_le h𝒟 hR hμR hq hhm_meas n
      calc ∫⁻ x, (dyadicTreeMaximal μ R (h_n n) x) ^ q ∂μ
          = ((∫⁻ x, (dyadicTreeMaximal μ R (h_n n) x) ^ q ∂μ) ^ (1 / q)) ^ q := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        _ ≤ B ^ q := ENNReal.rpow_le_rpow hbd hq_pos.le
    rw [hlint_sup]
    calc (⨆ n : ℕ, ∫⁻ x, (dyadicTreeMaximal μ R (h_n n) x) ^ q ∂μ) ^ (1 / q)
        ≤ (B ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow (iSup_le hn_le) (by positivity)
      _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  · rw [eLpNorm_of_not_aestronglyMeasurable hh_aesm, ENNReal.mul_top hc0]
    exact le_top

/-- Doob's `L^q(μ)` membership preservation (`1 < q < ∞`): if `MemLp h (ENNReal.ofReal q) μ`,
then `MemLp (dyadicTreeMaximal μ R h) (ENNReal.ofReal q) μ`. -/
theorem MemLp.dyadicTreeMaximal {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {q : ℝ} (hq : 1 < q)
    {h : (ι → ℝ) → ℝ≥0∞} (hh : MemLp h (ENNReal.ofReal q) μ) :
    MemLp (MeasureTheory.dyadicTreeMaximal μ R h) (ENNReal.ofReal q) μ :=
  memLp_iff.2 <| (eLpNorm_dyadicTreeMaximal_le h𝒟 hR hμR hq h).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top

end DoobMaximal

/-! ### Section 4: `L^1(μ)` Superlevel Carleson Inequality -/

section SuperlevelCarleson

/-- `L^1(μ)` superlevel Carleson inequality: for any `μ`-weighted `ξ`-Carleson family
`S ⊆ dyadicSubtree R` (`R ∈ 𝒟`) and nonnegative scalars `a : Set (ι → ℝ) → ℝ≥0`,
`∑' Q : ↑S, a Q * μ Q ≤ ENNReal.ofReal ξ * ∫⁻ x in R, (⨆ Q : ↑S, Q.indicator (a Q) x) ∂μ`. -/
theorem tsum_mul_measure_le_lintegral_iSup {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {S : Set (Set (ι → ℝ))} (hS_sub : S ⊆ dyadicSubtree R)
    {μ : Measure (ι → ℝ)} {ξ : ℝ} (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ)
    (a : Set (ι → ℝ) → ℝ≥0) :
    (∑' Q : ↑S, (a Q.1 : ℝ≥0∞) * μ Q.1) ≤
      ENNReal.ofReal ξ *
        ∫⁻ x in R, (⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x) ∂μ := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun J ↦ ?_
  let J_set : Finset (Set (ι → ℝ)) := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ_sum : ∑ q ∈ J, (a q.1 : ℝ≥0∞) * μ q.1 = ∑ Q ∈ J_set, (a Q : ℝ≥0∞) * μ Q := by
    simp [J_set]
  let f_nn : (ι → ℝ) → ℝ≥0 := fun x ↦ J_set.sup fun Q ↦ if x ∈ Q then a Q else 0
  let f : (ι → ℝ) → ℝ := fun x ↦ (f_nn x : ℝ)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (f_nn x).coe_nonneg
  have hf_meas : Measurable f := by
    refine measurable_coe_nnreal_real.comp ?_
    have hfin_meas : ∀ s : Finset (Set (ι → ℝ)), (∀ Q ∈ s, MeasurableSet Q) →
        Measurable (fun x : ι → ℝ ↦ s.sup fun Q ↦ if x ∈ Q then a Q else 0) := by
      intro s
      refine Finset.induction_on s (fun _ ↦ by simp [measurable_const]) fun Q s _ ih hm ↦ ?_
      simp_rw [Finset.sup_insert]
      exact (measurable_const.ite (hm Q (Finset.mem_insert_self Q s)) measurable_const).sup
        (ih fun P hP ↦ hm P (Finset.mem_insert_of_mem hP))
    exact hfin_meas J_set fun Q hQ ↦
      (IsAxisCube.of_mem_dyadicSubtree
        (hS_sub (by obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hQ; exact q.2))).measurableSet
  have hsingle_int : ∀ Q : Set (ι → ℝ),
      (a Q : ℝ≥0∞) * μ Q =
        ∫⁻ t in Ioi (0 : ℝ), Set.indicator (Ioo 0 (a Q : ℝ)) (fun _ ↦ μ Q) t := by
    intro Q
    rw [setLIntegral_indicator measurableSet_Ioo, setLIntegral_const,
      Ioo_inter_Ioi, left_eq_sup.2 (a Q).coe_nonneg, Real.volume_Ioo]
    simp [mul_comm]
  have hlhs : ∑ Q ∈ J_set, (a Q : ℝ≥0∞) * μ Q =
      ∫⁻ t in Ioi (0 : ℝ), ∑ Q ∈ J_set with t < (a Q : ℝ), μ Q := by
    simp_rw [hsingle_int]
    rw [← lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.1 ht
    by_cases hlt : t < (a Q : ℝ)
    · have hmem : t ∈ Ioo (0 : ℝ) (a Q : ℝ) := ⟨ht_pos, hlt⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hlt]
    · rw [Set.indicator_of_notMem (fun h : t ∈ Ioo 0 (a Q : ℝ) ↦ hlt h.2), ite_eq_right hlt]
  have hstep_t : ∀ t ∈ Ioi (0 : ℝ),
      ∑ Q ∈ J_set with t < (a Q : ℝ), μ Q ≤
        ENNReal.ofReal ξ * (μ.restrict R) {x | t < f x} := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.1 ht
    let G_fin := J_set.filter fun Q ↦ t < (a Q : ℝ)
    have hG_sub_S : (G_fin : Set (Set (ι → ℝ))) ⊆ S := by
      intro Q hQ
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_of_mem_filter Q hQ)
      exact q.2
    have hG_sub : (G_fin : Set (Set (ι → ℝ))) ⊆ dyadicSubtree R := hG_sub_S.trans hS_sub
    let M_fin := G_fin.filter fun P ↦ P ∈ maximalSubcubes (G_fin : Set (Set (ι → ℝ)))
    have hM_coe : (M_fin : Set (Set (ι → ℝ))) = maximalSubcubes (G_fin : Set (Set (ι → ℝ))) := by
      ext P; simp only [M_fin, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨maximalSubcubes_subset _ h, h⟩⟩
    have hcover : ∀ Q ∈ G_fin, ∃ P ∈ M_fin, Q ⊆ P := by
      intro Q hQ
      obtain ⟨P, hP, hQP⟩ := exists_mem_maximalSubcubes_of_mem h𝒟 hR hG_sub hQ
      exact ⟨P, Finset.mem_coe.1 (hM_coe.symm ▸ hP), hQP⟩
    have hM_disj : (M_fin : Set (Set (ι → ℝ))).PairwiseDisjoint id :=
      hM_coe.symm ▸ pairwiseDisjoint_maximalSubcubes hG_sub
    have hM_meas : ∀ P ∈ M_fin, MeasurableSet P := fun P hP ↦
      (IsAxisCube.of_mem_dyadicSubtree (hG_sub (Finset.mem_of_mem_filter P hP))).measurableSet
    have hunion_eq : (⋃ P ∈ M_fin, P) = {x ∈ R | t < f x} := by
      have h1 : (⋃ P ∈ M_fin, P) = ⋃₀ (G_fin : Set (Set (ι → ℝ))) := by
        rw [← Finset.set_biUnion_coe, hM_coe, ← Set.sUnion_eq_biUnion,
          sUnion_maximalSubcubes_eq h𝒟 hR hG_sub]
      rw [h1]; ext x
      simp only [G_fin, Finset.mem_coe, Finset.mem_filter, mem_sUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨Q, ⟨hQJ, hlt⟩, hxQ⟩
        have hxR : x ∈ R := subset_of_mem_dyadicSubtree
          (hS_sub (by obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hQJ; exact q.2)) hxQ
        refine ⟨hxR, lt_of_lt_of_le hlt ?_⟩
        exact NNReal.coe_le_coe.2
          (Finset.le_sup (f := fun P ↦ if x ∈ P then a P else 0) hQJ |>.trans' (by simp [hxQ]))
      · rintro ⟨_, hlt⟩
        have hlt_nn : Real.toNNReal t < f_nn x := (Real.toNNReal_lt_iff_lt_coe ht_pos.le).2 hlt
        obtain ⟨Q, hQJ, hQgt⟩ := Finset.lt_sup_iff.1 hlt_nn
        by_cases hxQ : x ∈ Q
        · rw [ite_eq_left hxQ] at hQgt
          exact ⟨Q, ⟨hQJ, (Real.toNNReal_lt_iff_lt_coe ht_pos.le).1 hQgt⟩, hxQ⟩
        · rw [ite_eq_right hxQ] at hQgt
          exact False.elim (not_lt_zero hQgt)
    have hbiUnion_G : G_fin ⊆ M_fin.biUnion fun P ↦ G_fin.filter (· ⊆ P) := by
      intro Q hQ
      obtain ⟨P, hPM, hQP⟩ := hcover Q hQ
      exact Finset.mem_biUnion.2 ⟨P, hPM, Finset.mem_filter.2 ⟨hQ, hQP⟩⟩
    have hdisj_G : (M_fin : Set (Set (ι → ℝ))).PairwiseDisjoint
        fun P ↦ G_fin.filter (· ⊆ P) := by
      intro P₁ hP₁ P₂ hP₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q h₁ h₂
      obtain ⟨x, hx⟩ :=
        (IsAxisCube.of_mem_dyadicSubtree (hG_sub (Finset.mem_of_mem_filter Q h₁))).nonempty
      exact Set.disjoint_left.1 (hM_disj hP₁ hP₂ hne)
        ((Finset.mem_filter.1 h₁).2 hx) ((Finset.mem_filter.1 h₂).2 hx)
    calc ∑ Q ∈ G_fin, μ Q
        ≤ ∑ Q ∈ M_fin.biUnion (fun P ↦ G_fin.filter (· ⊆ P)), μ Q :=
          Finset.sum_le_sum_of_subset hbiUnion_G
      _ = ∑ P ∈ M_fin, ∑ Q ∈ G_fin.filter (· ⊆ P), μ Q := Finset.sum_biUnion hdisj_G
      _ ≤ ∑ P ∈ M_fin, ENNReal.ofReal ξ * μ P := by
          refine Finset.sum_le_sum fun P hPM ↦ ?_
          have hPS : P ∈ S := hG_sub_S (Finset.mem_of_mem_filter P hPM)
          have hsub_P : ((G_fin.filter (· ⊆ P) : Finset (Set (ι → ℝ))) : Set (Set (ι → ℝ))) ⊆
              {Q ∈ S | Q ⊆ P} := fun Q hQ ↦
            ⟨hG_sub_S (Finset.mem_of_mem_filter Q hQ), (Finset.mem_filter.1 hQ).2⟩
          calc ∑ Q ∈ G_fin.filter (· ⊆ P), μ Q
              = ∑' Q : ↑((G_fin.filter (· ⊆ P) : Finset (Set (ι → ℝ))) : Set (Set (ι → ℝ))),
                  μ Q.1 := (Finset.tsum_subtype' _ μ).symm
            _ ≤ ∑' Q : ↑{Q ∈ S | Q ⊆ P}, μ Q.1 := by
                rw [tsum_subtype, tsum_subtype]
                exact tsum_le_tsum fun Q ↦
                  Set.indicator_le_indicator_of_subset hsub_P (fun _ ↦ zero_le) Q
            _ ≤ ENNReal.ofReal ξ * μ P := hS.tsum_le (hS.subset hPS)
      _ = ENNReal.ofReal ξ * ∑ P ∈ M_fin, μ P := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal ξ * μ (⋃ P ∈ M_fin, P) := by
          congr 1
          simpa only [id_eq] using (measure_biUnion_finset (μ := μ) hM_disj hM_meas).symm
      _ = ENNReal.ofReal ξ * (μ.restrict R) {x | t < f x} := by
          rw [hunion_eq, Measure.restrict_apply
            (measurableSet_lt measurable_const hf_meas)]
          congr 2; ext x; simp [and_comm]
  have hf_le_sup : ∀ x, ENNReal.ofReal (f x) ≤
      ⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x := by
    intro x
    rw [ENNReal.ofReal_coe_nnreal]
    rcases J_set.eq_empty_or_nonempty with hJ0 | hJne
    · simp [f_nn, hJ0]
    · obtain ⟨Q, hQJ, hsup⟩ :=
        Finset.exists_mem_eq_sup J_set hJne fun P ↦ if x ∈ P then a P else 0
      dsimp only [f_nn]
      rw [hsup]
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hQJ
      by_cases hx : x ∈ q.1
      · simpa [hx] using le_iSup (fun r : ↑S ↦ Set.indicator r.1 (fun _ ↦ (a r.1 : ℝ≥0∞)) x) q
      · simp [hx]
  rw [hJ_sum, hlhs]
  calc ∫⁻ t in Ioi (0 : ℝ), ∑ Q ∈ J_set with t < (a Q : ℝ), μ Q
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ξ * (μ.restrict R) {x | t < f x} :=
        setLIntegral_mono' measurableSet_Ioi hstep_t
    _ = ENNReal.ofReal ξ * ∫⁻ t in Ioi (0 : ℝ), (μ.restrict R) {x | t < f x} := by
        rw [lintegral_const_mul _ (Antitone.measurable fun _ _ hst ↦
          measure_mono fun _ h ↦ lt_of_le_of_lt hst h)]
    _ = ENNReal.ofReal ξ * ∫⁻ x in R, ENNReal.ofReal (f x) ∂μ := by
        rw [lintegral_eq_lintegral_meas_lt (μ.restrict R) (Eventually.of_forall hf_nn)
          hf_meas.aemeasurable]
    _ ≤ ENNReal.ofReal ξ *
          ∫⁻ x in R, (⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x) ∂μ := by
        gcongr with x
        exact hf_le_sup x

/-- Global-Carleson form of the `L^1(μ)` superlevel inequality over `{Q ∈ S | Q ⊆ R}`. -/
theorem tsum_mul_measure_le_lintegral_iSup_subset {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {S : Set (Set (ι → ℝ))} {μ : Measure (ι → ℝ)} {ξ : ℝ}
    (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) (a : Set (ι → ℝ) → ℝ≥0) :
    (∑' Q : ↑{Q ∈ S | Q ⊆ R}, (a Q.1 : ℝ≥0∞) * μ Q.1) ≤
      ENNReal.ofReal ξ *
        ∫⁻ x in R,
          (⨆ Q : ↑{Q ∈ S | Q ⊆ R}, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x) ∂μ :=
  tsum_mul_measure_le_lintegral_iSup (S := {Q ∈ S | Q ⊆ R}) h𝒟 hR
    (fun _ hQ ↦ (h𝒟.subset_iff_mem_dyadicSubtree (hS.subset hQ.1) hR).1 hQ.2)
    (hS.mono_subset (sep_subset S _)) a

end SuperlevelCarleson

/-! ### Section 5: Discrete `L^p(μ)` Dyadic Carleson Embedding Inequality -/

section CarlesonEmbedding

/-- Discrete `L^p(μ)` dyadic Carleson embedding inequality (`1 ≤ p < ∞`, `ℝ≥0` scalars): for any
`μ`-weighted `ξ`-Carleson family `S ⊆ dyadicSubtree R` (`R ∈ 𝒟`, `μ R ≠ ∞`),
`eLpNorm (∑' Q : ↑S, a Q • 1_Q) p μ ≤
  ENNReal.ofReal (ξ * p) * eLpNorm (⨆ Q : ↑S, a Q • 1_Q) p μ`. -/
theorem eLpNorm_tsum_indicator_le_iSup {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {S : Set (Set (ι → ℝ))} (hS_sub : S ⊆ dyadicSubtree R)
    {ξ : ℝ} (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) {p : ℝ} (hp : 1 ≤ p)
    (a : Set (ι → ℝ) → ℝ≥0) :
    eLpNorm (fun x ↦ ∑' Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (ξ * p) *
        eLpNorm (fun x ↦ ⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x)
          (ENNReal.ofReal p) μ := by
  classical
  have : Countable ↑S := ((countable_dyadicSubtree R).mono hS_sub).to_subtype
  let G : (ι → ℝ) → ℝ≥0∞ := fun x ↦ ∑' Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x
  let F : (ι → ℝ) → ℝ≥0∞ := fun x ↦ ⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x
  have hQ_meas : ∀ Q : ↑S, MeasurableSet Q.1 := fun Q ↦
    (IsAxisCube.of_mem_dyadicSubtree (hS_sub Q.2)).measurableSet
  have hG_meas : Measurable G := Measurable.tsum fun Q ↦ measurable_const.indicator (hQ_meas Q)
  have hF_meas : Measurable F := Measurable.iSup fun Q ↦ measurable_const.indicator (hQ_meas Q)
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [ENNReal.ofReal_one, mul_one,
      eLpNorm_one_eq_lintegral_eNorm hG_meas.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hF_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have hG_int : ∫⁻ x, G x ∂μ = ∑' Q : ↑S, (a Q.1 : ℝ≥0∞) * μ Q.1 := by
      rw [lintegral_tsum fun Q ↦ (measurable_const.indicator (hQ_meas Q)).aemeasurable]
      congr with Q; exact lintegral_indicator_const (hQ_meas Q) _
    rw [hG_int]
    exact (tsum_mul_measure_le_lintegral_iSup h𝒟 hR hS_sub hS a).trans
      (by gcongr; exact Measure.restrict_le_self)
  · have hp_pos : 0 < p := by linarith
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
    have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
    let p' := p / (p - 1)
    have hp'1 : 1 < p' := by dsimp [p']; rw [one_lt_div (by linarith)]; linarith
    have hp'_pos : 0 < p' := by linarith
    have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 hp'_pos).ne'
    have hp'_top : ENNReal.ofReal p' ≠ ∞ := ENNReal.ofReal_ne_top
    have hpq : p.HolderConjugate p' :=
      Real.holderConjugate_iff.2 ⟨hp_gt, by dsimp [p']; field_simp; ring⟩
    have hp'_conj : p' / (p' - 1) = p := by
      have : p - 1 ≠ 0 := by linarith
      dsimp [p']; field_simp; ring
    let G_fin : Finset ↑S → (ι → ℝ) → ℝ≥0∞ :=
      fun J x ↦ ∑ Q ∈ J, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x
    have hGJ_meas : ∀ J : Finset ↑S, Measurable (G_fin J) := fun J ↦
      Finset.measurable_sum J fun Q _ ↦ measurable_const.indicator (hQ_meas Q)
    let B := ENNReal.ofReal (ξ * p) * (∫⁻ x, (F x) ^ p ∂μ) ^ (1 / p)
    have hJ_bound : ∀ J : Finset ↑S, ∫⁻ x, (G_fin J x) ^ p ∂μ ≤ B ^ p := fun J ↦ by
      let S_J : Finset (Set (ι → ℝ)) := J.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSJ_sub_S : (S_J : Set (Set (ι → ℝ))) ⊆ S := by
        intro Q hQ; obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hQ; exact q.2
      have hSJ_sub : (S_J : Set (Set (ι → ℝ))) ⊆ dyadicSubtree R := hSJ_sub_S.trans hS_sub
      have hSJ_carl : IsMeasureDyadicCarlesonWith 𝒟 (S_J : Set (Set (ι → ℝ))) μ ξ :=
        hS.mono_subset hSJ_sub_S
      let M_J : ℝ≥0∞ := ∑ Q ∈ S_J, (a Q : ℝ≥0∞)
      have hMJ_top : M_J ≠ ∞ := ne_of_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.coe_lt_top)
      have hGJ_eq : ∀ x, G_fin J x = ∑ Q ∈ S_J, Set.indicator Q (fun _ ↦ (a Q : ℝ≥0∞)) x :=
        fun x ↦ by simp [G_fin, S_J]
      have hGJ_le : ∀ x, G_fin J x ≤ R.indicator (fun _ ↦ M_J) x := by
        intro x; rw [hGJ_eq x]; by_cases hxR : x ∈ R
        · rw [Set.indicator_of_mem hxR]
          exact Finset.sum_le_sum fun Q _ ↦ Set.indicator_le_self _ _ x
        · have h0 : ∑ Q ∈ S_J, Set.indicator Q (fun _ ↦ (a Q : ℝ≥0∞)) x = 0 :=
            Finset.sum_eq_zero fun Q hQ ↦ Set.indicator_of_notMem
              (fun hxQ ↦ hxR (subset_of_mem_dyadicSubtree (hSJ_sub hQ) hxQ)) _
          rw [Set.indicator_of_notMem hxR, h0]
      have hIJ_fin : ∫⁻ x, (G_fin J x) ^ p ∂μ ≠ ∞ :=
        lintegral_rpow_ne_top_of_le_indicator (h𝒟.isAxisCube hR).measurableSet hμR
          hMJ_top hp_pos hGJ_le
      let h : (ι → ℝ) → ℝ≥0∞ := fun x ↦ (G_fin J x) ^ (p - 1)
      have hh_meas : Measurable h := (hGJ_meas J).pow_const (p - 1)
      have hh_le : ∀ x, h x ≤ M_J ^ (p - 1) := fun x ↦
        ENNReal.rpow_le_rpow ((hGJ_le x).trans (Set.indicator_le_self _ _ x)) (by linarith)
      have havg_top : ∀ Q ∈ dyadicSubtree R, dyadicAvg μ Q h ≠ ∞ := fun Q hQ ↦
        ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hMJ_top)
          (dyadicAvg_le_of_forall_le (IsAxisCube.of_mem_dyadicSubtree hQ).measurableSet
            fun y _ ↦ hh_le y)
      let c : Set (ι → ℝ) → ℝ≥0 := fun Q ↦ ((a Q : ℝ≥0∞) * dyadicAvg μ Q h).toNNReal
      have hc_coe : ∀ {Q}, Q ∈ S_J → (c Q : ℝ≥0∞) = (a Q : ℝ≥0∞) * dyadicAvg μ Q h := fun hQ ↦
        ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top (havg_top _ (hSJ_sub hQ)))
      have hmul_p : ∀ x, G_fin J x * h x = (G_fin J x) ^ p := fun x ↦ by
        dsimp [h]
        rcases eq_or_ne (G_fin J x) 0 with h0 | h0
        · simp [h0, ENNReal.zero_rpow_of_pos hp_pos]
        · have htop : G_fin J x ≠ ∞ :=
            ne_top_of_le_ne_top hMJ_top ((hGJ_le x).trans (Set.indicator_le_self _ _ x))
          calc G_fin J x * (G_fin J x) ^ (p - 1)
              = (G_fin J x) ^ (1 : ℝ) * (G_fin J x) ^ (p - 1) := by rw [ENNReal.rpow_one]
            _ = (G_fin J x) ^ ((1 : ℝ) + (p - 1)) := (ENNReal.rpow_add _ _ h0 htop).symm
            _ = (G_fin J x) ^ p := by ring_nf
      have hpair_eq : ∫⁻ x, (G_fin J x) ^ p ∂μ =
          ∑' Q : ↑(S_J : Set (Set (ι → ℝ))), (c Q.1 : ℝ≥0∞) * μ Q.1 := by
        simp_rw [← hmul_p, hGJ_eq, Finset.sum_mul]
        rw [lintegral_finsetSum S_J
          (f := fun Q x ↦ Set.indicator Q (fun _ ↦ (a Q : ℝ≥0∞)) x * h x)
          fun Q hQ ↦ (measurable_const.indicator
            (IsAxisCube.of_mem_dyadicSubtree (hSJ_sub hQ)).measurableSet).mul hh_meas]
        rw [Finset.tsum_subtype' S_J fun Q ↦ (c Q : ℝ≥0∞) * μ Q]
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        have hQm : MeasurableSet Q :=
          (IsAxisCube.of_mem_dyadicSubtree (hSJ_sub hQ)).measurableSet
        have hμQ_top : μ Q ≠ ∞ :=
          ne_top_of_le_ne_top hμR (measure_mono (subset_of_mem_dyadicSubtree (hSJ_sub hQ)))
        have hind_mul : (fun x ↦ Set.indicator Q (fun _ ↦ (a Q : ℝ≥0∞)) x * h x) =
            Set.indicator Q (fun x ↦ (a Q : ℝ≥0∞) * h x) := by
          ext x; by_cases hx : x ∈ Q <;> simp [hx]
        rw [hind_mul, lintegral_indicator hQm, lintegral_const_mul _ hh_meas,
          ← dyadicAvg_mul_measure_eq μ hμQ_top h, ← mul_assoc, ← hc_coe hQ]
      have hsup_pt : ∀ x,
          (⨆ Q : ↑(S_J : Set (Set (ι → ℝ))), Set.indicator Q.1 (fun _ ↦ (c Q.1 : ℝ≥0∞)) x) ≤
            F x * dyadicTreeMaximal μ R h x := fun x ↦ by
        refine iSup_le fun Q ↦ ?_
        by_cases hxQ : x ∈ Q.1
        · rw [Set.indicator_of_mem hxQ, hc_coe Q.2]
          have ha_le : (a Q.1 : ℝ≥0∞) ≤ F x := by
            let qS : ↑S := ⟨Q.1, hSJ_sub_S Q.2⟩
            simpa [qS, hxQ] using
              le_iSup (fun r : ↑S ↦ Set.indicator r.1 (fun _ ↦ (a r.1 : ℝ≥0∞)) x) qS
          exact mul_le_mul ha_le (le_dyadicTreeMaximal_of_mem (hSJ_sub Q.2) hxQ) zero_le zero_le
        · simp [hxQ]
      have hcarl_step : ∫⁻ x, (G_fin J x) ^ p ∂μ ≤
          ENNReal.ofReal ξ * ∫⁻ x, (F * dyadicTreeMaximal μ R h) x ∂μ := by
        calc ∫⁻ x, (G_fin J x) ^ p ∂μ
            = ∑' Q : ↑(S_J : Set (Set (ι → ℝ))), (c Q.1 : ℝ≥0∞) * μ Q.1 := hpair_eq
          _ ≤ ENNReal.ofReal ξ *
                ∫⁻ x in R, (⨆ Q : ↑(S_J : Set (Set (ι → ℝ))),
                  Set.indicator Q.1 (fun _ ↦ (c Q.1 : ℝ≥0∞)) x) ∂μ :=
              tsum_mul_measure_le_lintegral_iSup h𝒟 hR hSJ_sub hSJ_carl c
          _ ≤ ENNReal.ofReal ξ * ∫⁻ x in R, (F x * dyadicTreeMaximal μ R h x) ∂μ := by
              gcongr with x; exact hsup_pt x
          _ ≤ ENNReal.ofReal ξ * ∫⁻ x, (F * dyadicTreeMaximal μ R h) x ∂μ :=
              mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas.aemeasurable
        (measurable_dyadicTreeMaximal μ R h).aemeasurable
      have hdoob := eLpNorm_dyadicTreeMaximal_le h𝒟 hR hμR hp'1 h
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
        (measurable_dyadicTreeMaximal μ R h).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hh_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp'_pos.le, hp'_conj] at hdoob
      simp only [eNorm_eq_self] at hdoob
      have hh_p' : (∫⁻ x, (h x) ^ p' ∂μ) = ∫⁻ x, (G_fin J x) ^ p ∂μ := by
        congr with x
        dsimp [h, p']
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (by linarith)]
      rw [hh_p'] at hdoob
      have hξp : ENNReal.ofReal ξ * ENNReal.ofReal p = ENNReal.ofReal (ξ * p) :=
        (ENNReal.ofReal_mul hS.nonneg).symm
      have hcomb : ∫⁻ x, (G_fin J x) ^ p ∂μ ≤
          B * (∫⁻ x, (G_fin J x) ^ p ∂μ) ^ (1 / p') := by
        calc ∫⁻ x, (G_fin J x) ^ p ∂μ
            ≤ ENNReal.ofReal ξ * ((∫⁻ x, (F x) ^ p ∂μ) ^ (1 / p) *
                (∫⁻ x, (dyadicTreeMaximal μ R h x) ^ p' ∂μ) ^ (1 / p')) :=
              hcarl_step.trans (mul_le_mul_right hholder _)
          _ ≤ ENNReal.ofReal ξ * ((∫⁻ x, (F x) ^ p ∂μ) ^ (1 / p) *
                (ENNReal.ofReal p * (∫⁻ x, (G_fin J x) ^ p ∂μ) ^ (1 / p'))) := by gcongr
          _ = B * (∫⁻ x, (G_fin J x) ^ p ∂μ) ^ (1 / p') := by
              dsimp [B]
              rw [← hξp, mul_assoc, mul_left_comm _ (ENNReal.ofReal p), ← mul_assoc, ← mul_assoc]
      have hrpow := rpow_inv_le_of_le_mul_rpow hpq hIJ_fin hcomb
      calc ∫⁻ x, (G_fin J x) ^ p ∂μ
          = ((∫⁻ x, (G_fin J x) ^ p ∂μ) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ B ^ p := ENNReal.rpow_le_rpow hrpow hp_pos.le
    have hG_sup : (fun x ↦ (G x) ^ p) = fun x ↦ ⨆ J : Finset ↑S, (G_fin J x) ^ p := by
      ext x
      have hsum : G x = ⨆ J : Finset ↑S, G_fin J x := tsum_eq_iSup_sum
      rw [hsum, ennreal_iSup_rpow _ hp_pos]
    have hdir : Directed (· ≤ ·) fun J : Finset ↑S ↦ fun x ↦ (G_fin J x) ^ p := by
      intro J₁ J₂
      refine ⟨J₁ ∪ J₂, fun x ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset Finset.subset_union_left) hp_pos.le,
        fun x ↦ ENNReal.rpow_le_rpow
          (Finset.sum_le_sum_of_subset Finset.subset_union_right) hp_pos.le⟩
    have hlint_G : ∫⁻ x, (G x) ^ p ∂μ = ⨆ J : Finset ↑S, ∫⁻ x, (G_fin J x) ^ p ∂μ := by
      rw [hG_sup]
      exact lintegral_iSup_directed (fun J ↦ ((hGJ_meas J).pow_const p).aemeasurable) hdir
    rw [hlint_G]
    calc (⨆ J : Finset ↑S, ∫⁻ x, (G_fin J x) ^ p ∂μ) ^ (1 / p)
        ≤ (B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (iSup_le hJ_bound) (by positivity)
      _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Discrete `L^p(μ)` dyadic Carleson embedding inequality (`1 ≤ p < ∞`, `ℝ` scalars via
`ENNReal.ofReal`). -/
theorem eLpNorm_tsum_indicator_ofReal_le_iSup {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {S : Set (Set (ι → ℝ))} (hS_sub : S ⊆ dyadicSubtree R)
    {ξ : ℝ} (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) {p : ℝ} (hp : 1 ≤ p)
    (a : Set (ι → ℝ) → ℝ) :
    eLpNorm (fun x ↦ ∑' Q : ↑S, Set.indicator Q.1 (fun _ ↦ ENNReal.ofReal (a Q.1)) x)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (ξ * p) *
        eLpNorm (fun x ↦ ⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ ENNReal.ofReal (a Q.1)) x)
          (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_indicator_le_iSup h𝒟 hR hμR hS_sub hS hp fun Q ↦ Real.toNNReal (a Q)

/-- Global-Carleson form of the discrete `L^p(μ)` dyadic Carleson embedding inequality (`ℝ≥0`
scalars), summing and taking the supremum over `{Q ∈ S | Q ⊆ R}`. -/
theorem eLpNorm_tsum_indicator_subset_le_iSup {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) {p : ℝ} (hp : 1 ≤ p) (a : Set (ι → ℝ) → ℝ≥0) :
    eLpNorm (fun x ↦ ∑' Q : ↑{Q ∈ S | Q ⊆ R}, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (ξ * p) *
        eLpNorm (fun x ↦ ⨆ Q : ↑{Q ∈ S | Q ⊆ R}, Set.indicator Q.1 (fun _ ↦ (a Q.1 : ℝ≥0∞)) x)
          (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_indicator_le_iSup (S := {Q ∈ S | Q ⊆ R}) h𝒟 hR hμR
    (fun _ hQ ↦ (h𝒟.subset_iff_mem_dyadicSubtree (hS.subset hQ.1) hR).1 hQ.2)
    (hS.mono_subset (sep_subset S _)) hp a

/-- Global-Carleson form of the discrete `L^p(μ)` dyadic Carleson embedding inequality (`ℝ` scalars
via `ENNReal.ofReal`), summing and taking the supremum over `{Q ∈ S | Q ⊆ R}`. -/
theorem eLpNorm_tsum_indicator_ofReal_subset_le_iSup {ι : Type*} [Finite ι] [Nonempty ι]
    {𝒟 : Set (Set (ι → ℝ))} (h𝒟 : IsDyadicLattice 𝒟) {R : Set (ι → ℝ)} (hR : R ∈ 𝒟)
    {μ : Measure (ι → ℝ)} (hμR : μ R ≠ ∞) {S : Set (Set (ι → ℝ))} {ξ : ℝ}
    (hS : IsMeasureDyadicCarlesonWith 𝒟 S μ ξ) {p : ℝ} (hp : 1 ≤ p) (a : Set (ι → ℝ) → ℝ) :
    eLpNorm (fun x ↦ ∑' Q : ↑{Q ∈ S | Q ⊆ R},
          Set.indicator Q.1 (fun _ ↦ ENNReal.ofReal (a Q.1)) x)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (ξ * p) *
        eLpNorm (fun x ↦ ⨆ Q : ↑{Q ∈ S | Q ⊆ R},
            Set.indicator Q.1 (fun _ ↦ ENNReal.ofReal (a Q.1)) x)
          (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_indicator_subset_le_iSup h𝒟 hR hμR hS hp fun Q ↦ Real.toNNReal (a Q)

end CarlesonEmbedding

/-! ### Section 6: Concrete Non-Vacuity Witness on `altDyadicLattice (Fin 1)` -/

section Witness

/-- Concrete non-vacuity check on `altDyadicLattice (Fin 1)` at `R₀ = altRootCube (Fin 1) 0`:
both Doob's `L^2` dyadic tree maximal bound and the discrete `L^2` Carleson embedding bound hold
with positive finite `L^2` norm. -/
theorem carlesonEmbedding_singleton_altRootCube_zero :
    let 𝒟 := altDyadicLattice (Fin 1)
    let R₀ := altRootCube (Fin 1) 0
    let S : Set (Set (Fin 1 → ℝ)) := {R₀}
    let f : (Fin 1 → ℝ) → ℝ≥0∞ := Set.indicator R₀ (fun _ ↦ 1)
    IsMeasureDyadicCarlesonWith 𝒟 S volume 2 ∧
      0 < eLpNorm f (ENNReal.ofReal 2) volume ∧ eLpNorm f (ENNReal.ofReal 2) volume < ∞ ∧
      eLpNorm (dyadicTreeMaximal volume R₀ f) (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal 2 * eLpNorm f (ENNReal.ofReal 2) volume ∧
      eLpNorm (fun x ↦ ∑' Q : ↑S, Set.indicator Q.1 (fun _ ↦ (1 : ℝ≥0∞)) x)
          (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal 4 * eLpNorm (fun x ↦ ⨆ Q : ↑S, Set.indicator Q.1 (fun _ ↦ (1 : ℝ≥0∞)) x)
          (ENNReal.ofReal 2) volume := by
  intro 𝒟 R₀ S f
  have h𝒟 : IsDyadicLattice 𝒟 := isDyadicLattice_altDyadicLattice
  have hR₀_cube : IsAxisCube R₀ := isAxisCube_altRootCube (Fin 1) 0
  have hR₀_mem : R₀ ∈ 𝒟 := mem_altDyadicLattice.2 ⟨0, self_mem_dyadicSubtree hR₀_cube⟩
  have hS_carl : IsMeasureDyadicCarlesonWith 𝒟 S volume 2 := by
    rw [isMeasureDyadicCarlesonWith_volume]
    exact (isDyadicSparseWith_singleton h𝒟 hR₀_mem one_lt_two).isDyadicCarlesonWith
  have hR₀_meas : MeasurableSet R₀ := hR₀_cube.measurableSet
  have hf_meas : Measurable f := measurable_const.indicator hR₀_meas
  have hnorm_eq : eLpNorm f (ENNReal.ofReal 2) volume = (volume R₀) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
      hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two]
    simp only [eNorm_eq_self]
    have hpow : (fun x ↦ (f x) ^ (2 : ℝ)) = f := by ext x; by_cases hx : x ∈ R₀ <;> simp [f, hx]
    rw [hpow, lintegral_indicator_const hR₀_meas, one_mul]
  have hpos : 0 < eLpNorm f (ENNReal.ofReal 2) volume := by
    rw [hnorm_eq]; exact ENNReal.rpow_pos hR₀_cube.volume_pos hR₀_cube.volume_ne_top
  have hfin : eLpNorm f (ENNReal.ofReal 2) volume < ∞ := by
    rw [hnorm_eq]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hR₀_cube.volume_ne_top
  have hdoob := eLpNorm_dyadicTreeMaximal_le h𝒟 hR₀_mem hR₀_cube.volume_ne_top one_lt_two f
  have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [h2] at hdoob
  have hS_sub : S ⊆ dyadicSubtree R₀ := singleton_subset_iff.2 (self_mem_dyadicSubtree hR₀_cube)
  have hcarl := eLpNorm_tsum_indicator_le_iSup h𝒟 hR₀_mem hR₀_cube.volume_ne_top hS_sub hS_carl
    one_le_two (fun _ ↦ (1 : ℝ≥0))
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4] at hcarl
  exact ⟨hS_carl, hpos, hfin, hdoob, by simpa using hcarl⟩

end Witness

end MeasureTheory
