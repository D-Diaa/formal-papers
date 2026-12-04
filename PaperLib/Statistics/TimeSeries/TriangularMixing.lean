/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.MixingMoments

import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Triangular-Array Strong Mixing Coefficients, Moment Variance Bounds, and Truncation

This module provides the mixing, covariance, second-moment, and $L^{2+\delta}$ truncation bounds
for triangular arrays of strongly ($\alpha$-) mixing random variables satisfying Magnus Ekström's
(2014) polynomial decay condition
$\sum_{k=0}^\infty (k+1)^2 \alpha_N(k)^{\delta/(4+\delta)} \le C_2$.

## Main declarations

- `ProbabilityTheory.triangularAlphaMixing`: lag-`k` strong mixing coefficient of row `N` via
  zero-padding beyond `d N`.
- `ProbabilityTheory.IsTriangularMixingArray`: Ekström's uniform moment and mixing-rate condition.
- `ProbabilityTheory.natProcessAlphaMixing_comp_le`: measurable coordinatewise post-composition
  does not increase one-sided process $\alpha$-mixing coefficients.
- `ProbabilityTheory.triangularAlphaMixing_le_of_sq_mul_rpow_tsum_le`,
  `ProbabilityTheory.summable_alphaMixing_and_tail_of_sq_mul`: cubic lag decay
  $\alpha_N(q) = O((q+1)^{-3})$ and quadratic tail summability from Ekström's condition.
- `ProbabilityTheory.variance_sum_mem_le_of_alphaMixing_bdd`: uniform variance bound for sums of
  bounded $\alpha$-mixing variables.
- `ProbabilityTheory.IsTriangularMixingArray.variance_sum_div_sqrt_le`: uniform $O(1)$ variance
  bound for scaled partial sums `(∑ i < d N, X N i) / √(d N)`.
- `ProbabilityTheory.triangularTruncArray` and
  `ProbabilityTheory.IsTriangularMixingArray.exists_truncation_sq_integral_bound`: centered
  $L^{2+\delta}$ truncation at threshold `M > 0` with uniform $L^2$ approximation rate
  `O(M ^ (-α))`.
-/

public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section TriangularMixingDefs

/-- Lag-`k` strong ($\alpha$-) mixing coefficient of row `N` of a triangular array `X` with row
lengths `d`, defined as `natProcessAlphaMixing` of the zero-padded extension
`i ↦ if i < d N then X N i else 0`. -/
noncomputable def triangularAlphaMixing {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N k : ℕ) : ℝ :=
  natProcessAlphaMixing (fun i ω ↦ if i < d N then X N i ω else 0) (P N) k

/-- Definitional equality for `ProbabilityTheory.triangularAlphaMixing`. -/
lemma triangularAlphaMixing_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N k : ℕ) :
    triangularAlphaMixing X d P N k =
      natProcessAlphaMixing (fun i ω ↦ if i < d N then X N i ω else 0) (P N) k := by
  unfold triangularAlphaMixing; rfl

/-- Nonnegativity of `ProbabilityTheory.triangularAlphaMixing`. -/
lemma triangularAlphaMixing_nonneg {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N k : ℕ) :
    0 ≤ triangularAlphaMixing X d P N k :=
  natProcessAlphaMixing_nonneg _ (P N) k

/-- Lag antitonicity of `ProbabilityTheory.triangularAlphaMixing` on each row `N`. -/
lemma triangularAlphaMixing_anti {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N : ℕ)
    [IsFiniteMeasure (P N)] :
    Antitone (triangularAlphaMixing X d P N) :=
  natProcessAlphaMixing_anti _ (P N)

private lemma natPastSigma_zeroPad_le {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (m t : ℕ) :
    natPastSigma (fun i ω ↦ if i < m then Y i ω else 0) t ≤ natPastSigma Y t := by
  refine sSup_le fun _ ⟨s, hst, hm⟩ ↦ hm ▸ ?_
  by_cases hs : s < m
  · simp only [hs, ↓reduceIte]; exact le_sSup ⟨s, hst, rfl⟩
  · simp only [hs, ↓reduceIte]
    have hbot : MeasurableSpace.comap (fun _ : Ω ↦ (0 : ℝ)) inferInstance = ⊥ :=
      le_antisymm (@measurable_const ℝ Ω _ ⊥ 0).comap_le bot_le
    rw [hbot]; exact bot_le

private lemma natFutureSigma_zeroPad_le {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (m t : ℕ) :
    natFutureSigma (fun i ω ↦ if i < m then Y i ω else 0) t ≤ natFutureSigma Y t := by
  refine sSup_le fun _ ⟨s, hts, hm⟩ ↦ hm ▸ ?_
  by_cases hs : s < m
  · simp only [hs, ↓reduceIte]; exact le_sSup ⟨s, hts, rfl⟩
  · simp only [hs, ↓reduceIte]
    have hbot : MeasurableSpace.comap (fun _ : Ω ↦ (0 : ℝ)) inferInstance = ⊥ :=
      le_antisymm (@measurable_const ℝ Ω _ ⊥ 0).comap_le bot_le
    rw [hbot]; exact bot_le

/-- The row-wise zero-padded strong mixing coefficient `triangularAlphaMixing X d P N k` is at
most `natProcessAlphaMixing (X N) (P N) k`. -/
theorem triangularAlphaMixing_le_natProcessAlphaMixing {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ)
    (P : (N : ℕ) → Measure (Ω N)) (N k : ℕ) [IsFiniteMeasure (P N)] :
    triangularAlphaMixing X d P N k ≤ natProcessAlphaMixing (X N) (P N) k := by
  refine natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_
  exact (alphaMixing_mono (natPastSigma_zeroPad_le (X N) (d N) t)
    (natFutureSigma_zeroPad_le (X N) (d N) (t + k))).trans
    (alphaMixing_natPastSigma_natFutureSigma_le (X N) (P N) t k)

/-- Positive-lag triangular strong mixing coefficients vanish when the active entries of row `N`
are mutually independent. -/
theorem triangularAlphaMixing_eq_zero_of_iIndepFun {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} (N : ℕ) [IsProbabilityMeasure (P N)]
    (hmeas : ∀ i < d N, Measurable (X N i))
    (hindep : iIndepFun ((Finset.range (d N)).restrict (X N)) (P N))
    {k : ℕ} (hk : 1 ≤ k) :
    triangularAlphaMixing X d P N k = 0 := by
  classical
  let Z : ℕ → Ω N → ℝ := fun i ω ↦ if i < d N then X N i ω else 0
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ by
    by_cases hi : i < d N
    · simp [Z, hi, hmeas i hi]
    · simp [Z, hi]
  have hZ_indep : iIndepFun Z (P N) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let S₁ := S.filter (· < d N)
    let S₂ := S.filter (fun i ↦ ¬ i < d N)
    have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hS_union : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq (· < d N) S
    have hS2_zero_or_univ : ∀ i ∈ S₂, Z i ⁻¹' sets i = ∅ ∨ Z i ⁻¹' sets i = Set.univ := by
      intro i hi
      have hni : ¬ i < d N := (Finset.mem_filter.mp hi).2
      have hZi : Z i = fun _ ↦ 0 := funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hni
      rw [hZi]
      by_cases h0 : (0 : ℝ) ∈ sets i
      · right; ext ω; simp [h0]
      · left; ext ω; simp [h0]
    by_cases hempty : ∃ i ∈ S₂, Z i ⁻¹' sets i = ∅
    · obtain ⟨i₀, hi₀S₂, hi₀⟩ := hempty
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀S₂).1
      have hinter : (⋂ i ∈ S, Z i ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_subset_empty (fun ω hω ↦ by
          have := Set.mem_iInter₂.mp hω i₀ hi₀S
          rw [hi₀] at this; exact this)
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀S (by rw [hi₀, measure_empty])]
    · push Not at hempty
      have hS2_univ : ∀ i ∈ S₂, Z i ⁻¹' sets i = Set.univ := fun i hi ↦
        (hS2_zero_or_univ i hi).resolve_left (hempty i hi).ne_empty
      have hinter_eq : (⋂ i ∈ S, Z i ⁻¹' sets i) = ⋂ i ∈ S₁, X N i ⁻¹' sets i := by
        rw [← hS_union]
        ext ω
        simp only [Finset.mem_union, Set.mem_iInter]
        constructor
        · intro h i hi
          have hi1 : i < d N := (Finset.mem_filter.mp hi).2
          simpa [Z, hi1] using h i (Or.inl hi)
        · intro h i hi
          rcases hi with hi | hi
          · have hi1 : i < d N := (Finset.mem_filter.mp hi).2
            simpa [Z, hi1] using h i hi
          · rw [hS2_univ i hi]; trivial
      let T₁ : Finset (Finset.range (d N)) := Finset.univ.filter fun j ↦ j.1 ∈ S₁
      have hind_fin := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
        T₁ (sets := fun j ↦ sets j.1) (fun j hj ↦ hsets j.1 (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2).1)
      have hlhs : (⋂ j ∈ T₁, (Finset.range (d N)).restrict (X N) j ⁻¹' sets j.1) =
          ⋂ i ∈ S₁, X N i ⁻¹' sets i := by
        ext ω
        simp only [Set.mem_iInter, T₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.restrict]
        exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2⟩ hi,
          fun h j hj ↦ h j.1 hj⟩
      have hrhs : (∏ j ∈ T₁, P N ((Finset.range (d N)).restrict (X N) j ⁻¹' sets j.1)) =
          ∏ i ∈ S₁, P N (Z i ⁻¹' sets i) := by
        refine Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
        · intro j hj; simpa [T₁] using hj
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro b hb
          exact ⟨⟨b, Finset.mem_range.mpr (Finset.mem_filter.mp hb).2⟩, by simp [T₁, hb], rfl⟩
        · intro j _
          simp [Z, Finset.mem_range.mp j.2, Finset.restrict]
      rw [hinter_eq, ← hlhs, hind_fin, hrhs, ← hS_union, Finset.prod_union hS_disj]
      have hprod2 : ∏ i ∈ S₂, P N (Z i ⁻¹' sets i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [hS2_univ i hi, measure_univ]
      rw [hprod2, mul_one]
  exact natProcessAlphaMixing_eq_zero_of_iIndepFun hZ_meas hZ_indep hk

/-- **Ekström's (2014) triangular-array mixing and moment condition**: row lengths `d N → ∞`,
all active entries `X N i` (`i < d N`) are measurable, and there exist uniform constants `δ > 0`,
`C₁`, `C₂` such that for all `N` and `i < d N`, `X N i ∈ L^{2+δ}(P N)` with centered
`(2 + δ)`-moment `≤ C₁`, and
`∑' k, (k + 1)^2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂`. -/
def IsTriangularMixingArray {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) : Prop :=
  Tendsto d atTop atTop ∧
  (∀ N, ∀ i < d N, Measurable (X N i)) ∧
  ∃ (δ C₁ C₂ : ℝ), 0 < δ ∧
    (∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N)) ∧
    (∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (2 + δ) ∂P N ≤ C₁) ∧
    (∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ))) ∧
    (∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)

/-- Definitional equality for `ProbabilityTheory.IsTriangularMixingArray`. -/
theorem isTriangularMixingArray_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) :
    IsTriangularMixingArray X d P =
      (Tendsto d atTop atTop ∧
      (∀ N, ∀ i < d N, Measurable (X N i)) ∧
      ∃ (δ C₁ C₂ : ℝ), 0 < δ ∧
        (∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N)) ∧
        (∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (2 + δ) ∂P N ≤ C₁) ∧
        (∀ N, Summable fun k : ℕ ↦
          ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ))) ∧
        (∀ N, ∑' k : ℕ,
          ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)) := by
  unfold IsTriangularMixingArray; rfl

/-- Equivalence characterization for `ProbabilityTheory.IsTriangularMixingArray`. -/
@[simp, grind =]
theorem isTriangularMixingArray_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)} :
    IsTriangularMixingArray X d P ↔
      (Tendsto d atTop atTop ∧
      (∀ N, ∀ i < d N, Measurable (X N i)) ∧
      ∃ (δ C₁ C₂ : ℝ), 0 < δ ∧
        (∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N)) ∧
        (∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (2 + δ) ∂P N ≤ C₁) ∧
        (∀ N, Summable fun k : ℕ ↦
          ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ))) ∧
        (∀ N, ∑' k : ℕ,
          ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)) := by
  unfold IsTriangularMixingArray; rfl

end TriangularMixingDefs

section MixingAndVarianceBounds

/-- Measurable coordinatewise post-composition does not increase one-sided strong process mixing
coefficients. -/
theorem natProcessAlphaMixing_comp_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hcomp : ∀ i, ∃ g : ℝ → ℝ, Measurable g ∧ Y i = g ∘ X i) (k : ℕ) :
    natProcessAlphaMixing Y μ k ≤ natProcessAlphaMixing X μ k := by
  have hle_comap : ∀ i, MeasurableSpace.comap (Y i) inferInstance ≤
      MeasurableSpace.comap (X i) inferInstance := by
    intro i; obtain ⟨g, hg, hY⟩ := hcomp i
    rw [hY]; exact (hg.comp (comap_measurable (X i))).comap_le
  have hpast : ∀ t, natPastSigma Y t ≤ natPastSigma X t := fun t ↦
    sSup_le fun _ ⟨s, hst, hm⟩ ↦ hm ▸ (hle_comap s).trans (le_sSup ⟨s, hst, rfl⟩)
  have hfut : ∀ t, natFutureSigma Y t ≤ natFutureSigma X t := fun t ↦
    sSup_le fun _ ⟨s, hts, hm⟩ ↦ hm ▸ (hle_comap s).trans (le_sSup ⟨s, hts, rfl⟩)
  exact natProcessAlphaMixing_le_iff.mpr fun t ↦
    (alphaMixing_mono (hpast t) (hfut (t + k))).trans
      (alphaMixing_natPastSigma_natFutureSigma_le X μ t k)

private lemma sum_sq_range_succ_ge (q : ℕ) :
    ((q : ℝ) + 1) ^ 3 ≤ 3 * ∑ k ∈ Finset.range (q + 1), ((k : ℝ) + 1) ^ 2 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (((q + 1 : ℕ) : ℝ) + 1) ^ 3 - ((q : ℝ) + 1) ^ 3 ≤
        3 * (((q + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    linarith

/-- Cubic lag decay $\alpha_N(q) \le (3 \max C_2 0)^{(4+\delta)/\delta} (q+1)^{-3}$ implied by
Ekström's weighted series bound. -/
theorem triangularAlphaMixing_le_of_sq_mul_rpow_tsum_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {δ C₂ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)))
    (hC₂ : ∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)
    (N q : ℕ) :
    triangularAlphaMixing X d P N q ≤
      (3 * max C₂ 0) ^ ((4 + δ) / δ) * ((q : ℝ) + 1) ^ (-3 : ℝ) := by
  set αq : ℝ := triangularAlphaMixing X d P N q
  have hαq_nn : 0 ≤ αq := triangularAlphaMixing_nonneg X d P N q
  have hexp_pos : 0 < δ / (4 + δ) := by positivity
  have hpart : αq ^ (δ / (4 + δ)) * ∑ k ∈ Finset.range (q + 1), ((k : ℝ) + 1) ^ 2 ≤
      max C₂ 0 := by
    rw [Finset.mul_sum]
    have hle : ∑ k ∈ Finset.range (q + 1), αq ^ (δ / (4 + δ)) * ((k : ℝ) + 1) ^ 2 ≤
        ∑ k ∈ Finset.range (q + 1),
          ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hr := Real.rpow_le_rpow hαq_nn
        (triangularAlphaMixing_anti X d P N (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        hexp_pos.le
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
    exact hle.trans (((hsum N).sum_le_tsum _ fun k _ ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (triangularAlphaMixing_nonneg _ _ _ _ _) _)).trans
      ((hC₂ N).trans (le_max_left _ _)))
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hcube : αq ^ (δ / (4 + δ)) * ((q : ℝ) + 1) ^ 3 ≤ 3 * max C₂ 0 := by
    have := mul_le_mul_of_nonneg_left (sum_sq_range_succ_ge q)
      (Real.rpow_nonneg hαq_nn (δ / (4 + δ)))
    linarith
  have hle1 : αq ^ (δ / (4 + δ)) ≤ (3 * max C₂ 0) * ((q : ℝ) + 1) ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
    exact (le_mul_inv_iff₀ (pow_pos hq_pos 3)).mpr hcube
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hαq_nn _) hle1 (by positivity : 0 ≤ (4 + δ) / δ)
  rw [← Real.rpow_mul hαq_nn,
    show (δ / (4 + δ)) * ((4 + δ) / δ) = 1 by field_simp [hδ.ne', (by linarith : 4 + δ ≠ 0)],
    Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _)] at hpow
  have hq_le1 : ((q : ℝ) + 1) ^ (-3 : ℝ) ≤ 1 := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
      (by linarith : (1 : ℝ) ≤ (q : ℝ) + 1) (by norm_num : (-3 : ℝ) ≤ 0)
  have htail := Real.rpow_le_rpow_of_exponent_ge' (Real.rpow_nonneg hq_pos.le _) hq_le1
    zero_le_one ((one_le_div hδ).mpr (by linarith : δ ≤ 4 + δ))
  rw [Real.rpow_one] at htail
  exact hpow.trans (mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg (by positivity) _))

/-- Summability and quadratic tail bound for any process whose mixing coefficients are dominated
by an array satisfying Ekström's mixing series bound. -/
theorem summable_alphaMixing_and_tail_of_sq_mul {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {δ C₂ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)))
    (hC₂ : ∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)
    (N : ℕ) {Y : ℕ → Ω N → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_α : ∀ k, natProcessAlphaMixing Y (P N) k ≤ triangularAlphaMixing X d P N k) :
    Summable (fun k : ℕ ↦ natProcessAlphaMixing Y (P N) k) ∧
      (∑' k : ℕ, natProcessAlphaMixing Y (P N) k ≤ max C₂ 0) ∧
      ∀ q : ℕ, ∑' m : ℕ, natProcessAlphaMixing Y (P N) (q + m + 1) ≤
        ((q : ℝ) + 1) ^ (-2 : ℝ) * max C₂ 0 := by
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ))
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (triangularAlphaMixing_nonneg _ _ _ _ _) _)
  have hle_rpow : ∀ k, natProcessAlphaMixing Y (P N) k ≤
      (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) := fun k ↦ by
    have hnn := natProcessAlphaMixing_nonneg Y (P N) k
    have h1 := (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge'
      (y := 1) (z := δ / (4 + δ))
      hnn ((natProcessAlphaMixing_le_quarter hY_meas k).trans (by norm_num))
      (by positivity) ((div_le_one (by linarith)).mpr (by linarith)))
    exact h1.trans (Real.rpow_le_rpow hnn (hY_α k) (by positivity : 0 ≤ δ / (4 + δ)))
  have hle_g : ∀ k, natProcessAlphaMixing Y (P N) k ≤ g k := fun k ↦
    (hle_rpow k).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (triangularAlphaMixing_nonneg _ _ _ _ _) _)
      (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith))
  have hsumY : Summable (fun k ↦ natProcessAlphaMixing Y (P N) k) :=
    Summable.of_nonneg_of_le (fun k ↦ natProcessAlphaMixing_nonneg _ _ _) hle_g (hsum N)
  refine ⟨hsumY, (hsumY.tsum_le_tsum hle_g (hsum N)).trans ((hC₂ N).trans (le_max_left _ _)),
    fun q ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have htail_le : ∀ m : ℕ, natProcessAlphaMixing Y (P N) (q + m + 1) ≤
      ((q : ℝ) + 1) ^ (-2 : ℝ) * g (q + m + 1) := fun m ↦ by
    have hq_le : ((q : ℝ) + 1) ^ 2 ≤ ((q + m + 1 : ℕ) + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hq_pos.le (by push_cast; linarith) 2
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le, Real.rpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (pow_pos hq_pos 2), mul_comm]
    exact mul_le_mul hq_le (hle_rpow _) (natProcessAlphaMixing_nonneg _ _ _) (sq_nonneg _)
  have hinj : Function.Injective (fun m : ℕ ↦ q + m + 1) := fun a b hab ↦ by
    dsimp only at hab; omega
  have htsum_tail := (hsumY.comp_injective hinj).tsum_le_tsum htail_le
    (Summable.mul_left _ ((hsum N).comp_injective hinj))
  rw [tsum_mul_left] at htsum_tail
  exact htsum_tail.trans (mul_le_mul_of_nonneg_left
    ((tsum_comp_le_tsum_of_inj (hsum N) hg_nn hinj).trans ((hC₂ N).trans (le_max_left _ _)))
    (Real.rpow_nonneg hq_pos.le _))

private lemma integral_sq_eq_eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, f ω ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have hnn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  have hint_eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, sq,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, ← sq]
  rw [hint_eq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnn, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hnn]

private lemma eLpNorm_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) (ENNReal.ofReal p) μ).toReal ≤
      2 * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  set c : ℝ := ∫ ω', f ω' ∂μ
  have hc_norm : eLpNorm (fun _ : Ω ↦ c) (ENNReal.ofReal p) μ = ‖c‖ₑ := by
    rw [eLpNorm_const c hp_ne0 (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one]
  have hc_le : (‖c‖ₑ).toReal ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    have h1 : |∫ ω', f ω' ∂μ| ≤ ∫ ω', |f ω'| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    have h2 : ∫ ω', |f ω'| ∂μ = (eLpNorm f 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hf.mono_exponent hp1).integrable le_rfl).abs
          (.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact h1.trans (h2.trans_le (ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hp1)))
  calc (eLpNorm (fun ω ↦ f ω - c) (ENNReal.ofReal p) μ).toReal
      ≤ (eLpNorm f (ENNReal.ofReal p) μ +
          eLpNorm (fun _ : Ω ↦ c) (ENNReal.ofReal p) μ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hc_norm ▸ ENNReal.coe_ne_top⟩)
          (eLpNorm_sub_le hp1)
    _ = (eLpNorm f (ENNReal.ofReal p) μ).toReal + (‖c‖ₑ).toReal := by
        rw [ENNReal.toReal_add hf.eLpNorm_ne_top (hc_norm ▸ ENNReal.coe_ne_top), hc_norm]
    _ ≤ 2 * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by linarith

private lemma sum_finset_offDiag_abs_le (I : Finset ℕ) (f : ℕ → ℕ → ℝ) {B : ℝ} {g : ℕ → ℝ}
    (hB : 0 ≤ B) (hg : ∀ m, 0 ≤ g m) (hsum : Summable g) (hdiag : ∀ j, f j j = 0)
    (hoff : ∀ {a b : ℕ}, a < b → |f a b| ≤ B * g (b - a - 1))
    (hsym : ∀ a b, |f a b| = |f b a|) :
    |∑ i ∈ I, ∑ j ∈ I, f i j| ≤ (I.card : ℝ) * (2 * B * ∑' m : ℕ, g m) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hsplit : ∀ j, |f i j| ≤ (if j < i then B * g (i - j - 1) else 0) +
      (if i < j then B * g (j - i - 1) else 0) := fun j ↦ by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero, hsym]
      exact hoff hlt
    · simp [hdiag j]
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), zero_add]
      exact hoff hgt
  refine (Finset.sum_le_sum fun j _ ↦ hsplit j).trans ?_
  rw [Finset.sum_add_distrib]
  have hsub : ∀ (p : ℕ → Prop) [DecidablePred p] (φ : ℕ → ℕ)
      (hφ : Set.InjOn φ (I.filter p : Set ℕ)),
      ∑ j ∈ I, (if p j then B * g (φ j) else 0) ≤ B * ∑' m : ℕ, g m := by
    intro p _ φ hφ
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_image hφ]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ ↦ hg _) hB
  have h1 := hsub (· < i) (fun j ↦ i - j - 1) fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    dsimp only at hab; omega
  have h2 := hsub (i < ·) (fun j ↦ j - i - 1) fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    dsimp only at hab; omega
  linarith

private lemma variance_sum_mem_le_of_diag_off {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {D B : ℝ} {g : ℕ → ℝ}
    (hY2 : ∀ i, MemLp (Y i) 2 μ) (hD : ∀ i, cov[Y i, Y i; μ] ≤ D)
    (hB_nn : 0 ≤ B) (hg_nn : ∀ k, 0 ≤ g k) (hsum : Summable g)
    (hoff : ∀ {a b : ℕ}, a < b → |cov[Y a, Y b; μ]| ≤ B * g (b - a)) (I : Finset ℕ) :
    Var[∑ i ∈ I, Y i; μ] ≤ (I.card : ℝ) * (D + 2 * B * ∑' k : ℕ, g k) := by
  let f : ℕ → ℕ → ℝ := fun i j ↦ if i = j then 0 else cov[Y i, Y j; μ]
  have hsum_split : ∑ i ∈ I, ∑ j ∈ I, cov[Y i, Y j; μ] =
      (∑ i ∈ I, cov[Y i, Y i; μ]) + ∑ i ∈ I, ∑ j ∈ I, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdiag : cov[Y i, Y i; μ] = ∑ j ∈ I, (if i = j then cov[Y i, Y j; μ] else 0) := by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rw [hdiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; split_ifs <;> ring
  rw [variance_sum' fun i _ ↦ hY2 i, hsum_split]
  have hdiag_le : ∑ i ∈ I, cov[Y i, Y i; μ] ≤ (I.card : ℝ) * D :=
    (Finset.sum_le_sum fun i _ ↦ hD i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hgs : Summable (fun m ↦ g (m + 1)) := hsum.comp_injective Nat.succ_injective
  have hoff' := (le_abs_self _).trans (sum_finset_offDiag_abs_le I f hB_nn
    (fun m ↦ hg_nn (m + 1)) hgs (fun j ↦ by simp [f])
    (fun {a b} hab ↦ by
      dsimp only [f]; rw [ite_eq_right_iff.mpr (by omega), show b - a - 1 + 1 = b - a by omega]
      exact hoff hab)
    (fun a b ↦ by
      dsimp only [f]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rw [covariance_comm]))
  have htsum : ∑' m : ℕ, g (m + 1) ≤ ∑' k : ℕ, g k :=
    tsum_comp_le_tsum_of_inj hsum hg_nn Nat.succ_injective
  have h_le : (I.card : ℝ) * (2 * B * ∑' m : ℕ, g (m + 1)) ≤
      (I.card : ℝ) * (2 * B * ∑' k : ℕ, g k) := by gcongr
  linarith

private lemma variance_sum_mem_le_of_alphaMixing_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {p R : ℝ}
    (hmeas : ∀ i, Measurable (Y i)) (hp : 2 < p)
    (hLp : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hR_nn : 0 ≤ R) (hR : ∀ i, (eLpNorm (Y i) (ENNReal.ofReal p) μ).toReal ≤ R)
    (hsum : Summable fun k : ℕ ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p))
    (I : Finset ℕ) :
    Var[∑ i ∈ I, Y i; μ] ≤
      (I.card : ℝ) * (1 + 20 * ∑' k : ℕ, (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p)) * R ^ 2 := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp.le
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ (hLp i).mono_exponent hp2
  set g : ℕ → ℝ := fun k ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p)
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ Real.rpow_nonneg (natProcessAlphaMixing_nonneg Y μ k) _
  have hD : ∀ i, cov[Y i, Y i; μ] ≤ R ^ 2 := fun i ↦ by
    rw [covariance_self (hY2 i).aemeasurable]
    refine (variance_le_expectation_sq (hY2 i).aestronglyMeasurable).trans ?_
    change ∫ ω, Y i ω ^ 2 ∂μ ≤ R ^ 2
    rw [integral_sq_eq_eLpNorm_two_sq (hY2 i)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono (hLp i).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp2)).trans
        (hR i)) 2
  have hoff : ∀ {a b : ℕ}, a < b → |cov[Y a, Y b; μ]| ≤ (10 * R ^ 2) * g (b - a) := by
    intro a b hab
    have hdav := abs_covariance_le_ten_mul_alphaMixing_rpow_self
      (natPastSigma_le hmeas a) (natFutureSigma_le hmeas (a + (b - a))) hp
      (measurable_natPastSigma_self Y a).stronglyMeasurable
      ((show b = a + (b - a) by omega) ▸ (measurable_natFutureSigma_self Y b).stronglyMeasurable)
      (hLp a) (hLp b)
    have hα_le : (alphaMixing (natPastSigma Y a) (natFutureSigma Y (a + (b - a))) μ) ^
          (1 - 2 / p) ≤ g (b - a) :=
      Real.rpow_le_rpow (alphaMixing_nonneg _ _ μ)
        (alphaMixing_natPastSigma_natFutureSigma_le Y μ a (b - a))
        (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp.le))
    have hprod : (eLpNorm (Y a) (ENNReal.ofReal p) μ).toReal *
          (eLpNorm (Y b) (ENNReal.ofReal p) μ).toReal ≤ R ^ 2 :=
      (sq R).symm ▸ mul_le_mul (hR a) (hR b) ENNReal.toReal_nonneg hR_nn
    calc |cov[Y a, Y b; μ]|
        ≤ (10 * (alphaMixing (natPastSigma Y a) (natFutureSigma Y (a + (b - a))) μ) ^
            (1 - 2 / p)) * ((eLpNorm (Y a) (ENNReal.ofReal p) μ).toReal *
              (eLpNorm (Y b) (ENNReal.ofReal p) μ).toReal) := hdav.trans_eq (by ring)
      _ ≤ (10 * g (b - a)) * R ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hprod
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (mul_nonneg (by norm_num) (hg_nn _))
      _ = (10 * R ^ 2) * g (b - a) := by ring
  exact (variance_sum_mem_le_of_diag_off hY2 hD (by positivity) hg_nn hsum hoff I).trans_eq
    (by ring)

/-- Uniform variance bound `Var[∑ i ∈ I, Y i; μ] ≤ |I| * (1 + 8 * ∑' k, α_Y(k)) * B^2` for any
uniformly bounded `α`-mixing sequence `|Y i ω| ≤ B`. -/
theorem variance_sum_mem_le_of_alphaMixing_bdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {B : ℝ}
    (hmeas : ∀ i, Measurable (Y i)) (hB_nn : 0 ≤ B)
    (hbdd : ∀ i ω, |Y i ω| ≤ B)
    (hsum : Summable fun k : ℕ ↦ natProcessAlphaMixing Y μ k) (I : Finset ℕ) :
    Var[∑ i ∈ I, Y i; μ] ≤
      (I.card : ℝ) * (1 + 8 * ∑' k : ℕ, natProcessAlphaMixing Y μ k) * B ^ 2 := by
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd i ω)
  have hD : ∀ i, cov[Y i, Y i; μ] ≤ B ^ 2 := fun i ↦ by
    rw [covariance_self (hY2 i).aemeasurable]
    refine (variance_le_expectation_sq (hY2 i).aestronglyMeasurable).trans ?_
    simpa using integral_mono (hY2 i).integrable_sq (integrable_const (B ^ 2)) fun ω ↦ by
      rw [← sq_abs (Y i ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd i ω) 2
  have hoff : ∀ {a b : ℕ}, a < b →
      |cov[Y a, Y b; μ]| ≤ (4 * B ^ 2) * natProcessAlphaMixing Y μ (b - a) := by
    intro a b hab
    have hcov := abs_covariance_le_four_mul_alphaMixing (μ := μ)
      (natPastSigma_le hmeas a) (natFutureSigma_le hmeas (a + (b - a)))
      (measurable_natPastSigma_self Y a).stronglyMeasurable
      ((show b = a + (b - a) by omega) ▸ (measurable_natFutureSigma_self Y b).stronglyMeasurable)
      (.of_forall (hbdd a)) (.of_forall (hbdd b))
    have hα := alphaMixing_natPastSigma_natFutureSigma_le Y μ a (b - a)
    have h4B : 0 ≤ 4 * B * B := by positivity
    calc |cov[Y a, Y b; μ]|
        ≤ 4 * alphaMixing (natPastSigma Y a) (natFutureSigma Y (a + (b - a))) μ * B * B := hcov
      _ ≤ 4 * natProcessAlphaMixing Y μ (b - a) * B * B := by nlinarith
      _ = (4 * B ^ 2) * natProcessAlphaMixing Y μ (b - a) := by ring
  exact (variance_sum_mem_le_of_diag_off hY2 hD (by positivity)
    (natProcessAlphaMixing_nonneg Y μ) hsum hoff I).trans_eq (by ring)

private lemma memLp_and_eLpNorm_le_of_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {p B : ℝ} (hp : 1 ≤ p)
    (hf : Measurable f) (hint : Integrable (fun ω ↦ |f ω| ^ p) μ)
    (hle : ∫ ω, |f ω| ^ p ∂μ ≤ B) :
    MemLp f (ENNReal.ofReal p) μ ∧
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ B ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hlin : ∫⁻ ω, ‖f ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂μ =
      ENNReal.ofReal (∫ ω, |f ω| ^ p ∂μ) := by
    rw [htoReal, ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hmem : MemLp f (ENNReal.ofReal p) μ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hf.aestronglyMeasurable).mpr
      (hlin ▸ ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable, hlin, htoReal,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hle
    (by positivity)

private noncomputable def centeredZeroPad {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N))
    (N i : ℕ) (ω : Ω N) : ℝ :=
  if i < d N then X N i ω - ∫ ω', X N i ω' ∂P N else 0

private lemma centeredZeroPad_measurable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    (hmeas : ∀ N, ∀ i < d N, Measurable (X N i)) (N i : ℕ) :
    Measurable (centeredZeroPad X d P N i) := by
  by_cases hi : i < d N
  · have hfn : centeredZeroPad X d P N i = fun ω ↦ X N i ω - ∫ ω', X N i ω' ∂P N := by
      ext ω; simp [centeredZeroPad, hi]
    rw [hfn]; exact (hmeas N i hi).sub measurable_const
  · have hfn : centeredZeroPad X d P N i = fun _ ↦ 0 := by
      ext ω; simp [centeredZeroPad, hi]
    rw [hfn]; exact measurable_const

private lemma centeredZeroPad_integral {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N)) (N i : ℕ) :
    ∫ ω, centeredZeroPad X d P N i ω ∂P N = 0 := by
  by_cases hi : i < d N
  · simp only [centeredZeroPad, hi, ↓reduceIte]
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hint : Integrable (X N i) (P N) := ((hLp N i hi).mono_exponent h1le).integrable le_rfl
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  · simp only [centeredZeroPad, hi, ↓reduceIte, integral_zero]

private lemma centeredZeroPad_alphaMixing_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsFiniteMeasure (P N)] (N k : ℕ) :
    natProcessAlphaMixing (centeredZeroPad X d P N) (P N) k ≤
      triangularAlphaMixing X d P N k :=
  natProcessAlphaMixing_comp_le (P N) (fun i ↦
    ⟨fun x ↦ if i < d N then x - ∫ ω', X N i ω' ∂P N else 0,
      by
        by_cases hi : i < d N
        · simp only [hi, ↓reduceIte]; exact measurable_id.sub measurable_const
        · simp only [hi, ↓reduceIte]; exact measurable_const,
      by ext ω; dsimp only [centeredZeroPad, Function.comp_apply]; split_ifs <;> rfl⟩) k

private lemma summable_alphaMixing_rpow_of_sq_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    {δ C₂ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)))
    (hC₂ : ∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)
    (N : ℕ) {Y : ℕ → Ω N → ℝ}
    (hY_α : ∀ k, natProcessAlphaMixing Y (P N) k ≤ triangularAlphaMixing X d P N k) :
    0 ≤ C₂ ∧
      Summable (fun k : ℕ ↦ (natProcessAlphaMixing Y (P N) k) ^ (1 - 2 / (2 + δ / 2))) ∧
      ∑' k : ℕ, (natProcessAlphaMixing Y (P N) k) ^ (1 - 2 / (2 + δ / 2)) ≤ C₂ := by
  have hexp : 1 - 2 / (2 + δ / 2) = δ / (4 + δ) := by
    have h2 : 2 + δ / 2 ≠ 0 := by linarith
    have h4 : 4 + δ ≠ 0 := by linarith
    field_simp [h2, h4]; ring
  have hC₂_nn : 0 ≤ C₂ := (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (triangularAlphaMixing_nonneg X d P N k) _)).trans (hC₂ N)
  have hle : ∀ k : ℕ, (natProcessAlphaMixing Y (P N) k) ^ (1 - 2 / (2 + δ / 2)) ≤
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) := fun k ↦ by
    rw [hexp]
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    exact (Real.rpow_le_rpow (natProcessAlphaMixing_nonneg Y (P N) k) (hY_α k)
      (by positivity)).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (triangularAlphaMixing_nonneg X d P N k) _) hk1)
  have hsumY := Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (natProcessAlphaMixing_nonneg Y (P N) k) _) hle (hsum N)
  exact ⟨hC₂_nn, hsumY, (hsumY.tsum_le_tsum hle (hsum N)).trans (hC₂ N)⟩

private lemma centeredZeroPad_memLp_and_bound {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {δ C₁ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    (hLp : ∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N))
    (hmom : ∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (2 + δ) ∂P N ≤ C₁)
    (N i : ℕ) :
    MemLp (centeredZeroPad X d P N i) (ENNReal.ofReal (2 + δ)) (P N) ∧
      ∫ ω, |centeredZeroPad X d P N i ω| ^ (2 + δ) ∂P N ≤ max C₁ 0 ∧
      MemLp (centeredZeroPad X d P N i) (ENNReal.ofReal (2 + δ / 2)) (P N) ∧
      (eLpNorm (centeredZeroPad X d P N i) (ENNReal.ofReal (2 + δ / 2)) (P N)).toReal ≤
        (max C₁ 0) ^ (1 / (2 + δ)) := by
  have h2δ : (0 : ℝ) < 2 + δ := by linarith
  have h2δ_le : ENNReal.ofReal (2 + δ / 2) ≤ ENNReal.ofReal (2 + δ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hXc_mem : MemLp (centeredZeroPad X d P N i) (ENNReal.ofReal (2 + δ)) (P N) := by
    by_cases hi : i < d N
    · have hfn : centeredZeroPad X d P N i = fun ω ↦ X N i ω - ∫ ω', X N i ω' ∂P N := by
        ext ω; simp [centeredZeroPad, hi]
      rw [hfn]; exact (hLp N i hi).sub (memLp_const _)
    · have hfn : centeredZeroPad X d P N i = 0 := by
        ext ω; simp [centeredZeroPad, hi]
      rw [hfn]; exact MemLp.zero
  have hint : Integrable (fun ω ↦ |centeredZeroPad X d P N i ω| ^ (2 + δ)) (P N) := by
    have hr := hXc_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2δ).ne' ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal h2δ.le] using hr
  have hle : ∫ ω, |centeredZeroPad X d P N i ω| ^ (2 + δ) ∂P N ≤ max C₁ 0 := by
    by_cases hi : i < d N
    · simp only [centeredZeroPad, hi, ↓reduceIte]; exact (hmom N i hi).trans (le_max_left _ _)
    · simp only [centeredZeroPad, hi, ↓reduceIte, abs_zero, Real.zero_rpow h2δ.ne', integral_zero,
        le_max_right]
  have hres := memLp_and_eLpNorm_le_of_integral_rpow_le (by linarith)
    (centeredZeroPad_measurable hmeas N i) hint hle
  exact ⟨hXc_mem, hle, hXc_mem.mono_exponent h2δ_le, (ENNReal.toReal_mono hXc_mem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h2δ_le)).trans hres.2⟩

private lemma variance_centeredZeroPad_sum_eq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i)) (N : ℕ) :
    Var[fun ω ↦ (∑ i ∈ Finset.range (d N), centeredZeroPad X d P N i ω) / Real.sqrt (d N); P N] =
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] := by
  let c : ℝ := (∑ i ∈ Finset.range (d N), ∫ ω', X N i ω' ∂P N) / Real.sqrt (d N)
  have hfn : (fun ω ↦ (∑ i ∈ Finset.range (d N), centeredZeroPad X d P N i ω) /
        Real.sqrt (d N)) =
      fun ω ↦ ((∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N)) - c := by
    ext ω; dsimp only [c]; rw [← sub_div, ← Finset.sum_sub_distrib]
    refine congrArg (· / Real.sqrt (d N)) (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp [centeredZeroPad, Finset.mem_range.mp hi]
  have hsm : Measurable (fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N)) :=
    (Finset.measurable_sum _ fun i hi ↦ hmeas N i (Finset.mem_range.mp hi)).div_const _
  rw [hfn, variance_sub_const hsm.aestronglyMeasurable c]

private lemma variance_scaled_sum_range_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {p R C₂ : ℝ} (hmeas : ∀ i, Measurable (Y i))
    (hp : 2 < p) (hLp : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hR_nn : 0 ≤ R) (hR : ∀ i, (eLpNorm (Y i) (ENNReal.ofReal p) μ).toReal ≤ R)
    (hsum : Summable fun k : ℕ ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p))
    (hC₂_nn : 0 ≤ C₂)
    (hC₂ : ∑' k : ℕ, (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p) ≤ C₂) (m : ℕ) :
    Var[fun ω ↦ (∑ i ∈ Finset.range m, Y i ω) / Real.sqrt m; μ] ≤
      (1 + 20 * C₂) * R ^ 2 := by
  by_cases hm0 : m = 0
  · have h0 : (fun ω ↦ (∑ i ∈ Finset.range m, Y i ω) / Real.sqrt m) = 0 := by
      ext ω; simp [hm0]
    rw [h0, variance_zero]; positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hvar := variance_sum_mem_le_of_alphaMixing_rpow hmeas hp hLp hR_nn hR hsum
      (Finset.range m)
    have hsum_eq : (fun ω ↦ (∑ i ∈ Finset.range m, Y i ω) / Real.sqrt m) =
        fun ω ↦ (Real.sqrt m)⁻¹ * (∑ i ∈ Finset.range m, Y i) ω := by
      ext ω; simp [div_eq_inv_mul]
    rw [Finset.card_range] at hvar
    rw [hsum_eq, variance_const_mul, inv_pow, Real.sq_sqrt hm_pos.le,
      ← div_eq_inv_mul, div_le_iff₀ hm_pos]
    have hmul : (m : ℝ) * (1 + 20 * ∑' k : ℕ, (natProcessAlphaMixing Y μ k) ^ (1 - 2 / p)) *
        R ^ 2 ≤ (m : ℝ) * (1 + 20 * C₂) * R ^ 2 := by gcongr
    exact hvar.trans (hmul.trans_eq (by ring))

/-- Uniform $O(1)$ variance bound for scaled row sums `(∑ i < d N, X N i) / √(d N)` under
Ekström's triangular-array mixing condition. -/
theorem IsTriangularMixingArray.variance_sum_div_sqrt_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N,
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] ≤ K := by
  rcases hX with ⟨_, hmeas, δ, C₁, C₂, hδ, hLp, hmom, hsum, hC₂⟩
  set R : ℝ := (max C₁ 0) ^ (1 / (2 + δ))
  refine ⟨(1 + 20 * max C₂ 0) * R ^ 2, by positivity, fun N ↦ ?_⟩
  rw [← variance_centeredZeroPad_sum_eq hmeas N]
  have hα := summable_alphaMixing_rpow_of_sq_mul hδ hsum hC₂ N
    (fun k ↦ centeredZeroPad_alphaMixing_le N k)
  exact variance_scaled_sum_range_le (centeredZeroPad_measurable hmeas N)
    (by linarith : 2 < 2 + δ / 2)
    (fun i ↦ (centeredZeroPad_memLp_and_bound hδ hmeas hLp hmom N i).2.2.1)
    (Real.rpow_nonneg (le_max_right C₁ 0) _)
    (fun i ↦ (centeredZeroPad_memLp_and_bound hδ hmeas hLp hmom N i).2.2.2)
    hα.2.1 (le_max_right _ _) (hα.2.2.trans (le_max_left _ _)) (d N)

end MixingAndVarianceBounds

section Truncation

private noncomputable def truncFun (M x : ℝ) : ℝ := if |x| ≤ M then x else 0

private lemma measurable_truncFun (M : ℝ) : Measurable (truncFun M) :=
  measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const

private lemma abs_truncFun_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncFun M x| ≤ M := by
  dsimp [truncFun]; split_ifs with h
  · exact h
  · simpa using hM

private lemma abs_sub_truncFun_rpow_le {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (x : ℝ) :
    |x - truncFun M x| ^ (2 + δ / 2) ≤ M ^ (-(δ / 2)) * |x| ^ (2 + δ) := by
  dsimp [truncFun]; split_ifs with h
  · rw [sub_self, abs_zero, Real.zero_rpow (by linarith)]
    positivity
  · have hxM : M < |x| := lt_of_not_ge h
    have hx0 : 0 < |x| := hM.trans hxM
    rw [sub_zero]
    calc |x| ^ (2 + δ / 2)
        = |x| ^ (-(δ / 2)) * |x| ^ (2 + δ) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ M ^ (-(δ / 2)) * |x| ^ (2 + δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hM hxM.le (by linarith)

/-- Centered truncation at threshold `M` of the zero-padded centered array `centeredZeroPad`:
zero-pads for `i ≥ d N`, truncates `|X N i - E[X N i]| ≤ M`, and re-centers to mean zero. -/
noncomputable def triangularTruncArray {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N))
    (M : ℝ) (N i : ℕ) (ω : Ω N) : ℝ :=
  truncFun M (centeredZeroPad X d P N i ω) -
    ∫ ω', truncFun M (centeredZeroPad X d P N i ω') ∂P N

/-- Definitional unfolding of `ProbabilityTheory.triangularTruncArray`. -/
lemma triangularTruncArray_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N))
    (M : ℝ) (N i : ℕ) (ω : Ω N) :
    triangularTruncArray X d P M N i ω =
      (if |if i < d N then X N i ω - ∫ ω', X N i ω' ∂P N else 0| ≤ M then
        (if i < d N then X N i ω - ∫ ω', X N i ω' ∂P N else 0) else 0) -
      ∫ ω', (if |if i < d N then X N i ω' - ∫ ω'', X N i ω'' ∂P N else 0| ≤ M then
        (if i < d N then X N i ω' - ∫ ω'', X N i ω'' ∂P N else 0) else 0) ∂P N := by
  unfold triangularTruncArray truncFun centeredZeroPad; rfl

private lemma truncCentered_props {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    {M : ℝ} (hM : 0 ≤ M) (N i : ℕ) :
    Measurable (triangularTruncArray X d P M N i) ∧
      ∫ ω, triangularTruncArray X d P M N i ω ∂P N = 0 ∧
      (∀ ω, |triangularTruncArray X d P M N i ω| ≤ 2 * M) ∧
      ∀ k, natProcessAlphaMixing (triangularTruncArray X d P M N) (P N) k ≤
        triangularAlphaMixing X d P N k := by
  have hm : ∀ j, Measurable (fun ω ↦ truncFun M (centeredZeroPad X d P N j ω)) := fun j ↦
    (measurable_truncFun M).comp (centeredZeroPad_measurable hmeas N j)
  have hint0 : Integrable (fun ω ↦ truncFun M (centeredZeroPad X d P N i ω)) (P N) :=
    Integrable.of_bound (hm i).aestronglyMeasurable M
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_truncFun_le hM _)
  have hint_norm : |∫ ω', truncFun M (centeredZeroPad X d P N i ω') ∂P N| ≤
      ∫ ω', |truncFun M (centeredZeroPad X d P N i ω')| ∂P N := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ω' ↦ truncFun M (centeredZeroPad X d P N i ω'))
  have hint_abs : |∫ ω', truncFun M (centeredZeroPad X d P N i ω') ∂P N| ≤ M :=
    hint_norm.trans ((integral_mono hint0.abs (integrable_const M) fun ω ↦
      abs_truncFun_le hM _).trans_eq (by simp))
  refine ⟨(hm i).sub measurable_const, ?_, ?_, fun k ↦ ?_⟩
  · dsimp only [triangularTruncArray]
    rw [integral_sub hint0 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  · intro ω
    dsimp only [triangularTruncArray]
    exact (abs_sub _ _).trans (by
      linarith [abs_truncFun_le hM (centeredZeroPad X d P N i ω), hint_abs])
  · exact (natProcessAlphaMixing_comp_le (P N) (fun j ↦ ⟨fun x ↦ truncFun M x -
        ∫ ω', truncFun M (centeredZeroPad X d P N j ω') ∂P N,
      (measurable_truncFun M).sub measurable_const, rfl⟩) k).trans
      (centeredZeroPad_alphaMixing_le N k)

/-- Measurability of `triangularTruncArray X d P M N i`. -/
lemma triangularTruncArray_measurable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    {M : ℝ} (hM : 0 ≤ M) (N i : ℕ) :
    Measurable (triangularTruncArray X d P M N i) :=
  (truncCentered_props hmeas hM N i).1

/-- Zero expectation of `triangularTruncArray X d P M N i`. -/
lemma triangularTruncArray_integral_eq_zero {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    {M : ℝ} (hM : 0 ≤ M) (N i : ℕ) :
    ∫ ω, triangularTruncArray X d P M N i ω ∂P N = 0 :=
  (truncCentered_props hmeas hM N i).2.1

/-- Uniform `2 * M` pointwise bound on `triangularTruncArray X d P M N i`. -/
lemma abs_triangularTruncArray_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    {M : ℝ} (hM : 0 ≤ M) (N i : ℕ) (ω : Ω N) :
    |triangularTruncArray X d P M N i ω| ≤ 2 * M :=
  (truncCentered_props hmeas hM N i).2.2.1 ω

/-- Strong mixing coefficients of `triangularTruncArray X d P M N` are bounded by
`triangularAlphaMixing X d P N`. -/
lemma natProcessAlphaMixing_triangularTruncArray_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hmeas : ∀ N, ∀ i < d N, Measurable (X N i)) {M : ℝ} (hM : 0 ≤ M) (N k : ℕ) :
    natProcessAlphaMixing (triangularTruncArray X d P M N) (P N) k ≤
      triangularAlphaMixing X d P N k :=
  (truncCentered_props hmeas hM N 0).2.2.2 k

private lemma truncTail_sum_integral_sq_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {δ C₁ C₂ : ℝ} (hδ : 0 < δ)
    (hmeas : ∀ N, ∀ i < d N, Measurable (X N i))
    (hLp : ∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal (2 + δ)) (P N))
    (hmom : ∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (2 + δ) ∂P N ≤ C₁)
    (hsum : ∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)))
    (hC₂ : ∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)
    {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∫ ω, ((∑ i ∈ Finset.range (d N), centeredZeroPad X d P N i ω -
        ∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N)) ^ 2 ∂P N ≤
      (1 + 20 * max C₂ 0) *
        (2 * (M ^ (-(δ / 2)) * max C₁ 0) ^ (1 / (2 + δ / 2))) ^ 2 := by
  let V : ℕ → Ω N → ℝ := fun i ω ↦
    centeredZeroPad X d P N i ω - triangularTruncArray X d P M N i ω
  have hV_meas : ∀ i, Measurable (V i) := fun i ↦
    (centeredZeroPad_measurable hmeas N i).sub (triangularTruncArray_measurable hmeas hM.le N i)
  set RV : ℝ := 2 * (M ^ (-(δ / 2)) * max C₁ 0) ^ (1 / (2 + δ / 2))
  have hV_Lp : ∀ i, MemLp (V i) (ENNReal.ofReal (2 + δ / 2)) (P N) ∧
      (eLpNorm (V i) (ENNReal.ofReal (2 + δ / 2)) (P N)).toReal ≤ RV ∧
      ∫ ω, V i ω ∂P N = 0 := fun i ↦ by
    let T : Ω N → ℝ := fun ω ↦
      centeredZeroPad X d P N i ω - truncFun M (centeredZeroPad X d P N i ω)
    have hT_meas : Measurable T := (centeredZeroPad_measurable hmeas N i).sub
      ((measurable_truncFun M).comp (centeredZeroPad_measurable hmeas N i))
    have hXc := centeredZeroPad_memLp_and_bound hδ hmeas hLp hmom N i
    have hXc_int : Integrable (fun ω ↦ |centeredZeroPad X d P N i ω| ^ (2 + δ)) (P N) := by
      have hr := hXc.1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 + δ)] using hr
    have hT_int : Integrable (fun ω ↦ |T ω| ^ (2 + δ / 2)) (P N) :=
      (hXc_int.const_mul (M ^ (-(δ / 2)))).mono'
        ((continuous_abs.measurable.comp hT_meas).pow_const _).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact abs_sub_truncFun_rpow_le hM hδ _)
    have hT_le : ∫ ω, |T ω| ^ (2 + δ / 2) ∂P N ≤ M ^ (-(δ / 2)) * max C₁ 0 := by
      calc ∫ ω, |T ω| ^ (2 + δ / 2) ∂P N
          ≤ ∫ ω, M ^ (-(δ / 2)) * |centeredZeroPad X d P N i ω| ^ (2 + δ) ∂P N :=
            integral_mono hT_int (hXc_int.const_mul _) fun ω ↦ abs_sub_truncFun_rpow_le hM hδ _
        _ = M ^ (-(δ / 2)) * ∫ ω, |centeredZeroPad X d P N i ω| ^ (2 + δ) ∂P N :=
            integral_const_mul _ _
        _ ≤ M ^ (-(δ / 2)) * max C₁ 0 := mul_le_mul_of_nonneg_left hXc.2.1 (by positivity)
    have hT_res := memLp_and_eLpNorm_le_of_integral_rpow_le (by linarith) hT_meas hT_int hT_le
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hT1 : Integrable T (P N) := (hT_res.1.mono_exponent h1).integrable le_rfl
    have h1_δ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hXc1 : Integrable (centeredZeroPad X d P N i) (P N) :=
      (hXc.1.mono_exponent h1_δ).integrable le_rfl
    have htr1 : Integrable (fun ω' ↦ truncFun M (centeredZeroPad X d P N i ω')) (P N) :=
      Integrable.of_bound ((measurable_truncFun M).comp
        (centeredZeroPad_measurable hmeas N i)).aestronglyMeasurable M
        (.of_forall fun ω' ↦ by simpa only [Real.norm_eq_abs] using abs_truncFun_le hM.le _)
    have hV_eq : V i = fun ω ↦ T ω - ∫ ω', T ω' ∂P N := by
      ext ω
      have hT_int_eq : ∫ ω', T ω' ∂P N =
          -∫ ω', truncFun M (centeredZeroPad X d P N i ω') ∂P N := by
        dsimp only [T]; rw [integral_sub hXc1 htr1, centeredZeroPad_integral hδ hLp N i, zero_sub]
      dsimp only [V, T, triangularTruncArray]; rw [hT_int_eq]; ring
    rw [hV_eq]
    refine ⟨hT_res.1.sub (memLp_const _), (eLpNorm_sub_integral_le (by linarith) hT_res.1).trans
      (mul_le_mul_of_nonneg_left hT_res.2 (by norm_num)), ?_⟩
    rw [integral_sub hT1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hV_α : ∀ k, natProcessAlphaMixing V (P N) k ≤ triangularAlphaMixing X d P N k := fun k ↦
    (natProcessAlphaMixing_comp_le (P N) (fun j ↦ ⟨fun x ↦ x - (truncFun M x -
        ∫ ω', truncFun M (centeredZeroPad X d P N j ω') ∂P N),
      measurable_id.sub ((measurable_truncFun M).sub measurable_const), rfl⟩) k).trans
      (centeredZeroPad_alphaMixing_le N k)
  have hα := summable_alphaMixing_rpow_of_sq_mul hδ hsum hC₂ N hV_α
  have hV2 : ∀ i, MemLp (V i) 2 (P N) := fun i ↦ (hV_Lp i).1.mono_exponent
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hsum_V2 : MemLp (fun ω ↦ (∑ i ∈ Finset.range (d N), V i ω) / Real.sqrt (d N)) 2 (P N) := by
    have heq : (fun ω ↦ (∑ i ∈ Finset.range (d N), V i ω) / Real.sqrt (d N)) =
        fun ω ↦ (Real.sqrt (d N))⁻¹ * ∑ i ∈ Finset.range (d N), V i ω := by
      ext ω; rw [div_eq_inv_mul]
    rw [heq]
    exact (memLp_finsetSum (Finset.range (d N)) fun i _ ↦ hV2 i).const_mul (Real.sqrt (d N))⁻¹
  have hsum_mean : ∫ ω, (∑ i ∈ Finset.range (d N), V i ω) / Real.sqrt (d N) ∂P N = 0 := by
    rw [integral_div, integral_finsetSum _ fun i _ ↦ (hV2 i).integrable one_le_two]
    simp [fun i ↦ (hV_Lp i).2.2]
  have hint_eq_var : ∫ ω, ((∑ i ∈ Finset.range (d N), centeredZeroPad X d P N i ω -
        ∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N)) ^ 2 ∂P N =
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), V i ω) / Real.sqrt (d N); P N] := by
    rw [variance_eq_sub hsum_V2, hsum_mean, zero_pow (by norm_num), sub_zero]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp only [V, Pi.pow_apply, Finset.sum_sub_distrib])
  rw [hint_eq_var]
  exact variance_scaled_sum_range_le hV_meas (by linarith : 2 < 2 + δ / 2)
    (fun i ↦ (hV_Lp i).1) (by positivity) (fun i ↦ (hV_Lp i).2.1) hα.2.1
    (le_max_right _ _) (hα.2.2.trans (le_max_left _ _)) (d N)

/-- Uniform $L^2$ approximation rate `O(M ^ (-α))` (`α > 0`) for replacing centered partial sums
by `triangularTruncArray` at truncation level `M > 0`. -/
theorem IsTriangularMixingArray.exists_truncation_sq_integral_bound {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P) :
    ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧ ∀ {M : ℝ}, 0 < M → ∀ N,
      ∫ ω, ((∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) /
          Real.sqrt (d N) -
        (∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) /
          Real.sqrt (d N)) ^ 2 ∂P N ≤ K * M ^ (-α) := by
  rcases hX with ⟨_, hmeas, δ, C₁, C₂, hδ, hLp, hmom, hsum, hC₂⟩
  let α : ℝ := δ / (2 + δ / 2)
  let K : ℝ := (1 + 20 * max C₂ 0) * (4 * (max C₁ 0) ^ (2 / (2 + δ / 2)))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨α, K, hα_pos, hK_nn, fun {M} hM N ↦ ?_⟩
  have hbase := truncTail_sum_integral_sq_le hδ hmeas hLp hmom hsum hC₂ hM N
  have hsum_eq : ∀ ω, (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) /
        Real.sqrt (d N) -
      (∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N) =
      (∑ i ∈ Finset.range (d N), centeredZeroPad X d P N i ω -
        ∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N) := by
    intro ω; rw [← sub_div]; congr 1
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i hi ↦ ?_) rfl
    simp [centeredZeroPad, Finset.mem_range.mp hi]
  simp_rw [hsum_eq]
  refine hbase.trans_eq ?_
  have h2δ : (0 : ℝ) < 2 + δ / 2 := by linarith
  have hpow : (2 * (M ^ (-(δ / 2)) * max C₁ 0) ^ (1 / (2 + δ / 2))) ^ 2 =
      4 * (max C₁ 0) ^ (2 / (2 + δ / 2)) * M ^ (-α) := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.mul_rpow (by positivity) (le_max_right _ _),
      mul_pow, ← Real.rpow_natCast ((M ^ (-(δ / 2))) ^ (1 / (2 + δ / 2))) 2,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((max C₁ 0) ^ (1 / (2 + δ / 2))) 2, ← Real.rpow_mul (le_max_right _ _),
      ← Real.rpow_mul hM.le]
    have h1 : (-(δ / 2)) * ((1 / (2 + δ / 2)) * (2 : ℕ)) = -α := by
      dsimp [α]; norm_num; ring
    have h2 : (1 / (2 + δ / 2)) * ((2 : ℕ) : ℝ) = 2 / (2 + δ / 2) := by norm_num; ring
    rw [h1, h2]; ring
  rw [hpow]; dsimp [K]; ring

end Truncation

end ProbabilityTheory
