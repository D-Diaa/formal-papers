/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Constrained Quantization, Asymptotics, and Steiner Variance Identities

This module develops constrained $r$-quantization for finite and probability measures on
pseudometric and real Hilbert spaces under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building canonically on `MeasureTheory.voronoiCellIn`,
`MeasureTheory.disjointVoronoiCellIn`, `MeasureTheory.voronoiQuantizedMeasure`,
`TauCeti.wassersteinEDist`, `TauCeti.wassersteinQuantizationError`, and `TauCeti.HasFiniteMoment`.

## Main definitions

* `PaperLib.MeasureTheory.quantizationDistortion`: total $r$-th quantization distortion
  $\int \mathrm{dist}(x, \alpha)^r \, dP$ of a measure `P` with respect to a finite codebook `α`.
* `PaperLib.MeasureTheory.constrainedQuantizationErrorOn`: $n$-th constrained $r$-quantization
  error of `P` over nonempty codebooks of cardinality at most `n` inside a fixed set `C`.
* `PaperLib.MeasureTheory.constrainedQuantizationError`: $n$-th constrained $r$-quantization error
  of `P` along a sequence of constraint sets `S : ℕ → Set X` (over $\bigcup_{j=1}^n S(j)$).
* `PaperLib.MeasureTheory.IsOptimalConstrainedQuantizerOn`,
  `PaperLib.MeasureTheory.IsOptimalConstrainedQuantizer`: optimality predicates for constrained
  $n$-point codebooks on a fixed set `C` or along a sequence `S`.
* `PaperLib.MeasureTheory.constrainedQuantizationLimit`: asymptotic constrained quantization limit
  `limUnder atTop (constrainedQuantizationError r P S)`.
* `PaperLib.MeasureTheory.HasConstrainedQuantizationDim`,
  `PaperLib.MeasureTheory.HasConstrainedQuantizationCoeff`: constrained quantization dimension and
  $\kappa$-dimensional constrained quantization coefficient of order `r` along `S`.

## Main results

* `PaperLib.MeasureTheory.quantizationDistortion_eq_integral_infDist`,
  `PaperLib.MeasureTheory.quantizationDistortion_antitone_finset`,
  `PaperLib.MeasureTheory.quantizationDistortion_eq_sum_disjointVoronoiCellIn`,
  `PaperLib.MeasureTheory.quantizationDistortion_eq_wassersteinEDist_voronoiQuantizedMeasure`,
  `PaperLib.MeasureTheory.quantizationDistortion_eq_sum_voronoiCellIn`: `Metric.infDist`
  representation, finset antitonicity, Voronoi partition decompositions, and the $r \ge 1$
  `voronoiQuantizedMeasure` Wasserstein bridge.
* `PaperLib.MeasureTheory.constrainedQuantizationErrorOn_univ_eq_wassersteinQuantizationError`,
  `PaperLib.MeasureTheory.constrainedQuantizationErrorOn_antitone_n`,
  `PaperLib.MeasureTheory.constrainedQuantizationErrorOn_antitone_set`,
  `PaperLib.MeasureTheory.constrainedQuantizationError_antitone`: monotonicity and the unconstrained
  `TauCeti.wassersteinQuantizationError` identification.
* `PaperLib.MeasureTheory.exists_isOptimalConstrainedQuantizerOn_of_isCompact`,
  `PaperLib.MeasureTheory.exists_isOptimalConstrainedQuantizer_of_isCompact`: existence of optimal
  constrained quantizers on compact constraint sets and compact sequences for `0 < r`.
* `PaperLib.MeasureTheory.tendsto_constrainedQuantizationError`,
  `PaperLib.MeasureTheory.HasConstrainedQuantizationDim.eq`,
  `PaperLib.MeasureTheory.HasConstrainedQuantizationCoeff.hasConstrainedQuantizationDim`,
  `PaperLib.MeasureTheory.HasConstrainedQuantizationCoeff.eq_of_pos`: convergence, uniqueness,
  and dimension--coefficient transfer.
* `PaperLib.MeasureTheory.integral_dist_sq_eq_centroid_add`,
  `PaperLib.MeasureTheory.integral_sq_sub_eq_centroid_add`,
  `PaperLib.MeasureTheory.integral_dist_sq_centroid_le`: parallel-axis / Steiner variance identity
  around conditional centroids on real Hilbert spaces and on `ℝ`.

## References

* Siegfried Graf and Harald Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Mathematics **1730**, Springer-Verlag, Berlin, 2000,
  `doi:10.1007/bfb0103945`, `ISBN 3-540-67394-6`.
* Cédric Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`,
  `ISBN 978-3-540-71049-3`.

## Tags

constrained quantization, Voronoi partition, Wasserstein distance, Steiner variance, dimension
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Quantization distortion and Voronoi cell decomposition -/

section QuantizationDistortion

variable {X : Type*} [PseudoMetricSpace X]

private lemma inf'_dist_eq_infDist {α : Finset X} (h : α.Nonempty) (x : X) :
    (α.inf' h fun a ↦ dist x a) = Metric.infDist x (α : Set X) := by
  obtain ⟨a₀, ha₀, hmin⟩ := α.exists_min_image (fun a ↦ dist x a) h
  refine le_antisymm ((Metric.le_infDist ⟨a₀, ha₀⟩).2 fun a ha ↦
    Finset.inf'_le (fun b ↦ dist x b) ha) ?_
  calc
    Metric.infDist x (α : Set X) ≤ dist x a₀ := Metric.infDist_le_dist_of_mem ha₀
    _ = α.inf' h fun a ↦ dist x a :=
      le_antisymm (Finset.le_inf' h _ hmin) (Finset.inf'_le (fun a ↦ dist x a) ha₀)

private lemma continuous_inf'_dist' {α : Finset X} (h : α.Nonempty) :
    Continuous fun x : X ↦ α.inf' h fun a ↦ dist x a :=
  (Metric.continuous_infDist_pt (α : Set X)).congr fun x ↦ (inf'_dist_eq_infDist h x).symm

private lemma inf'_dist_rpow {r : ℝ} (hr : 0 ≤ r) {α : Finset X} (h : α.Nonempty) (x : X) :
    (α.inf' h fun a ↦ dist x a) ^ r = α.inf' h fun a ↦ dist x a ^ r := by
  obtain ⟨a₀, ha₀, hmin⟩ := α.exists_min_image (fun a ↦ dist x a) h
  rw [le_antisymm (Finset.inf'_le (fun a ↦ dist x a) ha₀) (Finset.le_inf' h _ hmin),
    le_antisymm (Finset.inf'_le (fun a ↦ dist x a ^ r) ha₀)
      (Finset.le_inf' h _ fun a ha ↦ Real.rpow_le_rpow dist_nonneg (hmin a ha) hr)]

variable [MeasurableSpace X]

/-- Total `r`-th quantization distortion of `P` with respect to `α : Finset X`. -/
def quantizationDistortion (r : ℝ) (P : Measure X) (α : Finset X) : ℝ :=
  if h : α.Nonempty then ∫ x, (α.inf' h fun a ↦ dist x a) ^ r ∂P else 0

@[simp, grind =]
theorem quantizationDistortion_empty (r : ℝ) (P : Measure X) :
    quantizationDistortion r P ∅ = 0 := by
  rw [quantizationDistortion, dite_eq_right Finset.not_nonempty_empty]

/-- Integral formula for `PaperLib.MeasureTheory.quantizationDistortion` on a nonempty
codebook. -/
theorem quantizationDistortion_of_nonempty {r : ℝ} {P : Measure X} {α : Finset X}
    (h : α.Nonempty) :
    quantizationDistortion r P α = ∫ x, (α.inf' h fun a ↦ dist x a) ^ r ∂P := by
  rw [quantizationDistortion, dite_eq_left h]

/-- On a nonempty codebook `α`, `quantizationDistortion r P α` integrates `Metric.infDist^r`. -/
theorem quantizationDistortion_eq_integral_infDist {r : ℝ} {P : Measure X} {α : Finset X}
    (h : α.Nonempty) :
    quantizationDistortion r P α = ∫ x, Metric.infDist x (α : Set X) ^ r ∂P := by
  rw [quantizationDistortion_of_nonempty h]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inf'_dist_eq_infDist h x])

/-- For `0 ≤ r` and nonempty `α`, `(· ^ r)` commutes with `Finset.inf'` inside distortion. -/
theorem quantizationDistortion_eq_integral_inf_rpow {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {α : Finset X} (h : α.Nonempty) :
    quantizationDistortion r P α = ∫ x, (α.inf' h fun a ↦ dist x a ^ r) ∂P := by
  rw [quantizationDistortion_of_nonempty h]
  exact integral_congr_ae (ae_of_all _ fun x ↦ inf'_dist_rpow hr h x)

/-- `PaperLib.MeasureTheory.quantizationDistortion` is always nonnegative. -/
theorem quantizationDistortion_nonneg (r : ℝ) (P : Measure X) (α : Finset X) :
    0 ≤ quantizationDistortion r P α := by
  by_cases h : α.Nonempty
  · rw [quantizationDistortion_of_nonempty h]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.le_inf' h _ fun _ _ ↦ dist_nonneg) r
  · rw [quantizationDistortion, dite_eq_right h]

section QuantizationDistortionProperties

variable [OpensMeasurableSpace X]

private lemma integrable_inf'_dist_rpow_of_nonneg {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {α : Finset X}
    (hα : α.Nonempty) : Integrable (fun x : X ↦ (α.inf' hα fun a ↦ dist x a) ^ r) P := by
  obtain ⟨a₀, ha₀⟩ := hα
  refine (integrable_dist_rpow_of_hasFiniteMoment hP hr (by simp [ENNReal.toReal_ofReal hr])
    a₀).mono' ((continuous_inf'_dist' ⟨a₀, ha₀⟩).measurable.pow_const r).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ α.inf' ⟨a₀, ha₀⟩ fun a ↦ dist x a := Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn r)]
  exact Real.rpow_le_rpow hnn (Finset.inf'_le (fun a ↦ dist x a) ha₀) hr

/-- Enlarging a nonempty codebook does not increase `quantizationDistortion` for `0 ≤ r`. -/
@[gcongr]
theorem quantizationDistortion_antitone_finset {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {α β : Finset X} (hα : α.Nonempty) (hαβ : α ⊆ β) :
    quantizationDistortion r P β ≤ quantizationDistortion r P α := by
  have hβ : β.Nonempty := hα.mono hαβ
  rw [quantizationDistortion_of_nonempty hβ, quantizationDistortion_of_nonempty hα]
  exact integral_mono (integrable_inf'_dist_rpow_of_nonneg hr hP hβ)
    (integrable_inf'_dist_rpow_of_nonneg hr hP hα) fun x ↦ Real.rpow_le_rpow
      (Finset.le_inf' hβ _ fun _ _ ↦ dist_nonneg)
      (Finset.le_inf' hα _ fun a ha ↦ Finset.inf'_le (fun b ↦ dist x b) (hαβ ha)) hr

/-- Voronoi partition decomposition of `quantizationDistortion` under integrability. -/
theorem quantizationDistortion_eq_sum_disjointVoronoiCellIn_of_integrable {r : ℝ}
    {P : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω) (hPΩ : P Ωᶜ = 0) {α : Finset X}
    (hα : α.Nonempty) (hint : Integrable (fun x : X ↦ (α.inf' hα fun a ↦ dist x a) ^ r) P) :
    quantizationDistortion r P α =
      ∑ a ∈ α, ∫ x in disjointVoronoiCellIn Ω α a, dist x a ^ r ∂P := by
  rw [quantizationDistortion_of_nonempty hα]
  have hunion : (⋃ a : α, disjointVoronoiCellIn Ω α a.1) = Ω := by
    rw [← biUnion_disjointVoronoiCellIn Ω hα]; ext x; simp [mem_iUnion, Subtype.exists]
  conv_lhs =>
    rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hPΩ), ← hunion,
      integral_iUnion_fintype (fun a : α ↦ measurableSet_disjointVoronoiCellIn hΩ α a.1)
        (fun _ _ hne ↦ pairwiseDisjoint_disjointVoronoiCellIn Ω α (Subtype.coe_prop _)
          (Subtype.coe_prop _) (Subtype.coe_ne_coe.2 hne))
        (fun _ ↦ hint.integrableOn), Finset.sum_coe_sort α fun a ↦
          ∫ x in disjointVoronoiCellIn Ω α a, (α.inf' hα fun b ↦ dist x b) ^ r ∂P]
  exact Finset.sum_congr rfl fun a ha ↦
    setIntegral_congr_fun (measurableSet_disjointVoronoiCellIn hΩ α a) fun x hx ↦ by
      rw [dist_eq_inf'_of_mem_voronoiCellIn hα ha (disjointVoronoiCellIn_subset Ω α a hx)]

/-- Voronoi partition decomposition of `quantizationDistortion` over `disjointVoronoiCellIn`. -/
theorem quantizationDistortion_eq_sum_disjointVoronoiCellIn {r : ℝ} (hr : 0 ≤ r)
    {P : Measure X} [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P)
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hPΩ : P Ωᶜ = 0) {α : Finset X} (hα : α.Nonempty) :
    quantizationDistortion r P α =
      ∑ a ∈ α, ∫ x in disjointVoronoiCellIn Ω α a, dist x a ^ r ∂P :=
  quantizationDistortion_eq_sum_disjointVoronoiCellIn_of_integrable hΩ hPΩ hα
    (integrable_inf'_dist_rpow_of_nonneg hr hP hα)

/-- For `1 ≤ r`, `quantizationDistortion` equals the `r`-th power of the Wasserstein distance to
`voronoiQuantizedMeasure Ω α P`. -/
theorem quantizationDistortion_eq_wassersteinEDist_voronoiQuantizedMeasure
    [MeasurableSingletonClass X] {r : ℝ} (hr : 1 ≤ r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hPΩ : P Ωᶜ = 0) {α : Finset X} (hα : α.Nonempty) :
    quantizationDistortion r P α = (TauCeti.wassersteinEDist (ENNReal.ofReal r) P
      (voronoiQuantizedMeasure Ω α P)).toReal ^ r := by
  rw [quantizationDistortion_eq_sum_disjointVoronoiCellIn (zero_le_one.trans hr) hP hΩ hPΩ hα, ←
    wassersteinEDist_voronoiQuantizedMeasure_toReal_rpow_eq_sum_disjointVoronoiCellIn
      hr hΩ hα hP hPΩ]

/-- Under null pairwise bisectors, `quantizationDistortion` decomposes over `voronoiCellIn`. -/
theorem quantizationDistortion_eq_sum_voronoiCellIn {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    [IsFiniteMeasure P] (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hPΩ : P Ωᶜ = 0) {α : Finset X} (hα : α.Nonempty)
    (hbis : ∀ a ∈ α, ∀ b ∈ α, b ≠ a → P {x ∈ Ω | dist x a = dist x b} = 0) :
    quantizationDistortion r P α = ∑ a ∈ α, ∫ x in voronoiCellIn Ω α a, dist x a ^ r ∂P := by
  rw [quantizationDistortion_eq_sum_disjointVoronoiCellIn hr hP hΩ hPΩ hα]
  exact Finset.sum_congr rfl fun a ha ↦
    setIntegral_congr_set (voronoiCellIn_ae_eq_disjointVoronoiCellIn (hbis a ha)).symm

end QuantizationDistortionProperties

end QuantizationDistortion

/-! ### 2. Constrained quantization error on a fixed set and unconstrained bridge -/

section ConstrainedQuantizationErrorOn

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- `n`-th constrained `r`-quantization error of `P` on `C : Set X`. -/
def constrainedQuantizationErrorOn (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧
    v = quantizationDistortion r P α}

private lemma bddBelow_constrainedDistortionSet (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ) :
    BddBelow {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧
      v = quantizationDistortion r P α} :=
  ⟨0, fun _ ⟨α, _, _, _, hv⟩ ↦ hv ▸ quantizationDistortion_nonneg r P α⟩

private lemma nonempty_constrainedDistortionSet (r : ℝ) (P : Measure X) {C : Set X}
    (hC : C.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧
      v = quantizationDistortion r P α}.Nonempty := by
  obtain ⟨c₀, hc₀⟩ := hC
  exact ⟨quantizationDistortion r P {c₀}, {c₀}, Finset.singleton_nonempty c₀,
    by simpa using hn, by simpa using hc₀, rfl⟩

@[simp, grind =]
theorem constrainedQuantizationErrorOn_zero (r : ℝ) (P : Measure X) (C : Set X) :
    constrainedQuantizationErrorOn r P C 0 = 0 := by
  rw [constrainedQuantizationErrorOn, show {v : ℝ | ∃ α : Finset X, α.Nonempty ∧
      α.card ≤ 0 ∧ (α : Set X) ⊆ C ∧ v = quantizationDistortion r P α} = ∅ from
    eq_empty_of_forall_notMem fun _ ⟨_, hα, hc, _, _⟩ ↦
      Nat.not_lt_zero _ (hc.trans_lt' (Finset.Nonempty.card_pos hα)), Real.sInf_empty]

@[simp, grind =]
theorem constrainedQuantizationErrorOn_empty (r : ℝ) (P : Measure X) (n : ℕ) :
    constrainedQuantizationErrorOn r P ∅ n = 0 := by
  rw [constrainedQuantizationErrorOn, show {v : ℝ | ∃ α : Finset X, α.Nonempty ∧
      α.card ≤ n ∧ (α : Set X) ⊆ ∅ ∧ v = quantizationDistortion r P α} = ∅ from
    eq_empty_of_forall_notMem fun _ ⟨_, ⟨_, ha⟩, _, hs, _⟩ ↦ hs ha, Real.sInf_empty]

/-- `PaperLib.MeasureTheory.constrainedQuantizationErrorOn` is always nonnegative. -/
theorem constrainedQuantizationErrorOn_nonneg (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ) :
    0 ≤ constrainedQuantizationErrorOn r P C n := by
  rw [constrainedQuantizationErrorOn]
  exact Real.sInf_nonneg fun _ ⟨α, _, _, _, hv⟩ ↦ hv ▸ quantizationDistortion_nonneg r P α

/-- Every feasible finite codebook gives an upper bound on `constrainedQuantizationErrorOn`. -/
theorem constrainedQuantizationErrorOn_le {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ}
    {α : Finset X} (hα : α.Nonempty) (hcard : α.card ≤ n) (hsub : (α : Set X) ⊆ C) :
    constrainedQuantizationErrorOn r P C n ≤ quantizationDistortion r P α :=
  csInf_le (bddBelow_constrainedDistortionSet r P C n) ⟨α, hα, hcard, hsub, rfl⟩

/-- A lower bound valid for every feasible codebook bounds `constrainedQuantizationErrorOn` from
below whenever `C` is nonempty and `1 ≤ n`. -/
theorem le_constrainedQuantizationErrorOn {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ} {c : ℝ}
    (hC : C.Nonempty) (hn : 1 ≤ n)
    (h : ∀ α : Finset X, α.Nonempty → α.card ≤ n → (α : Set X) ⊆ C →
      c ≤ quantizationDistortion r P α) :
    c ≤ constrainedQuantizationErrorOn r P C n :=
  le_csInf (nonempty_constrainedDistortionSet r P hC hn)
    fun _ ⟨α, hα, hcard, hsub, hv⟩ ↦ hv ▸ h α hα hcard hsub

/-- `constrainedQuantizationErrorOn r P C` is antitone in the codebook size on `1 ≤ m ≤ n`. -/
@[gcongr]
theorem constrainedQuantizationErrorOn_antitone_n {r : ℝ} {P : Measure X} {C : Set X}
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    constrainedQuantizationErrorOn r P C n ≤ constrainedQuantizationErrorOn r P C m := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · refine csInf_le_csInf (bddBelow_constrainedDistortionSet r P C n)
      (nonempty_constrainedDistortionSet r P hC hm) ?_
    rintro _ ⟨α, hα, hcard, hsub, rfl⟩; exact ⟨α, hα, hcard.trans hmn, hsub, rfl⟩

/-- Enlarging a nonempty constraint set does not increase `constrainedQuantizationErrorOn`. -/
@[gcongr]
theorem constrainedQuantizationErrorOn_antitone_set {r : ℝ} {P : Measure X} {C₁ C₂ : Set X}
    {n : ℕ} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    constrainedQuantizationErrorOn r P C₂ n ≤ constrainedQuantizationErrorOn r P C₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine csInf_le_csInf (bddBelow_constrainedDistortionSet r P C₂ n)
      (nonempty_constrainedDistortionSet r P hC₁ hn) ?_
    rintro _ ⟨α, hα, hcard, hαsub, rfl⟩; exact ⟨α, hα, hcard, hαsub.trans hsub, rfl⟩

/-- On `Set.univ`, `constrainedQuantizationErrorOn r P Set.univ n` equals
`(TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n P).toReal ^ r` for `1 ≤ r` and
`1 ≤ n`. -/
theorem constrainedQuantizationErrorOn_univ_eq_wassersteinQuantizationError
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]
    {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) {P : Measure X} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) :
    constrainedQuantizationErrorOn r P Set.univ n =
      (TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n P).toReal ^ r := by
  rw [wassersteinQuantizationError_toReal_rpow_eq_iInf_disjointVoronoiCellIn hr hn
      MeasurableSet.univ hP (by simp), constrainedQuantizationErrorOn]
  congr 1; ext v; simp only [mem_ofPred_eq, subset_univ, true_and]
  constructor <;> rintro ⟨α, hα, hcard, rfl⟩
  · exact ⟨α, hα, hcard, quantizationDistortion_eq_sum_disjointVoronoiCellIn
      (zero_le_one.trans hr) hP MeasurableSet.univ (by simp) hα⟩
  · exact ⟨α, hα, hcard, (quantizationDistortion_eq_sum_disjointVoronoiCellIn
      (zero_le_one.trans hr) hP MeasurableSet.univ (by simp) hα).symm⟩

end ConstrainedQuantizationErrorOn

/-! ### 3. Sequence-constrained quantization error -/

section ConstrainedQuantizationError

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- `n`-th constrained `r`-quantization error of `P` with respect to `S : ℕ → Set X`. -/
def constrainedQuantizationError (r : ℝ) (P : Measure X) (S : ℕ → Set X) (n : ℕ) : ℝ :=
  constrainedQuantizationErrorOn r P (⋃ j ∈ Finset.Icc 1 n, S j) n

/-- Bridge between sequence-constrained and fixed-set constrained quantization error over
`⋃ j ∈ Finset.Icc 1 n, S j`. -/
theorem constrainedQuantizationError_eq_on_iUnion (r : ℝ) (P : Measure X) (S : ℕ → Set X)
    (n : ℕ) :
    constrainedQuantizationError r P S n =
      constrainedQuantizationErrorOn r P (⋃ j ∈ Finset.Icc 1 n, S j) n := by
  rfl

/-- Constant-sequence bridge between `constrainedQuantizationError` and
`constrainedQuantizationErrorOn`. -/
theorem constrainedQuantizationError_eq_const (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ) :
    constrainedQuantizationError r P (fun _ ↦ C) n =
      constrainedQuantizationErrorOn r P C n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [constrainedQuantizationError_eq_on_iUnion]
  · have hunion : (⋃ _ ∈ Finset.Icc 1 n, C) = C := by
      ext x; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, hx⟩⟩
    rw [constrainedQuantizationError_eq_on_iUnion, hunion]

@[simp, grind =]
theorem constrainedQuantizationError_zero (r : ℝ) (P : Measure X) (S : ℕ → Set X) :
    constrainedQuantizationError r P S 0 = 0 := by
  rw [constrainedQuantizationError_eq_on_iUnion, constrainedQuantizationErrorOn_zero]

/-- `PaperLib.MeasureTheory.constrainedQuantizationError` is always nonnegative. -/
theorem constrainedQuantizationError_nonneg (r : ℝ) (P : Measure X) (S : ℕ → Set X) (n : ℕ) :
    0 ≤ constrainedQuantizationError r P S n := constrainedQuantizationErrorOn_nonneg r P _ n

/-- Any feasible codebook in `⋃ j ∈ Finset.Icc 1 n, S j` bounds `constrainedQuantizationError`. -/
theorem constrainedQuantizationError_le {r : ℝ} {P : Measure X} {S : ℕ → Set X} {n : ℕ}
    {α : Finset X} (hα : α.Nonempty) (hcard : α.card ≤ n)
    (hsub : (α : Set X) ⊆ ⋃ j ∈ Finset.Icc 1 n, S j) :
    constrainedQuantizationError r P S n ≤ quantizationDistortion r P α :=
  constrainedQuantizationErrorOn_le hα hcard hsub

/-- Lower bound criterion for `constrainedQuantizationError r P S n` when `(S 1).Nonempty`. -/
theorem le_constrainedQuantizationError {r : ℝ} {P : Measure X} {S : ℕ → Set X} {n : ℕ}
    {c : ℝ} (hS₁ : (S 1).Nonempty) (hn : 1 ≤ n)
    (h : ∀ α : Finset X, α.Nonempty → α.card ≤ n →
      (α : Set X) ⊆ (⋃ j ∈ Finset.Icc 1 n, S j) → c ≤ quantizationDistortion r P α) :
    c ≤ constrainedQuantizationError r P S n :=
  le_constrainedQuantizationErrorOn
    (hS₁.mono (subset_biUnion_of_mem (u := S) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))) hn h

/-- When `(S 1).Nonempty`, `constrainedQuantizationError r P S` is antitone on `1 ≤ m ≤ n`. -/
@[gcongr]
theorem constrainedQuantizationError_antitone {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    (hS₁ : (S 1).Nonempty) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    constrainedQuantizationError r P S n ≤ constrainedQuantizationError r P S m := by
  have hm_ne : (⋃ j ∈ Finset.Icc 1 m, S j).Nonempty :=
    hS₁.mono (subset_biUnion_of_mem (u := S) (Finset.mem_Icc.2 ⟨le_rfl, hm⟩))
  rw [constrainedQuantizationError_eq_on_iUnion, constrainedQuantizationError_eq_on_iUnion]
  exact (constrainedQuantizationErrorOn_antitone_n hm hmn).trans
    (constrainedQuantizationErrorOn_antitone_set hm_ne
      (biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right hmn)))

end ConstrainedQuantizationError

/-! ### 4. Optimal constrained quantizers and compact attainment -/

section OptimalConstrainedQuantizer

private lemma finset_eq_image_fin {X : Type*} [DecidableEq X] {n : ℕ} {β : Finset X}
    (hβ : β.Nonempty) (hcard : β.card ≤ n) :
    ∃ b : Fin n → X, (∀ i, b i ∈ β) ∧ Finset.univ.image b = β := by
  obtain ⟨z₀, hz₀⟩ := hβ
  let b : Fin n → X := fun i ↦
    if h : (i : ℕ) < β.card then (β.equivFin.symm ⟨i, h⟩ : X) else z₀
  have hb : ∀ i, b i ∈ β := fun i ↦ by
    change (if h : (i : ℕ) < β.card then (β.equivFin.symm ⟨i, h⟩ : X) else z₀) ∈ β
    split_ifs with h
    · exact (β.equivFin.symm ⟨i, h⟩).2
    · exact hz₀
  refine ⟨b, hb, ?_⟩
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hb i, fun hy ↦
    ⟨⟨β.equivFin ⟨y, hy⟩, (β.equivFin ⟨y, hy⟩).isLt.trans_le hcard⟩,
      by simp [b, (β.equivFin ⟨y, hy⟩).isLt]⟩⟩

private lemma inf'_image_fin {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {n : ℕ}
    (hn : 1 ≤ n) (b : Fin n → X) (x : X) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ((Finset.univ.image b).inf' (Finset.univ_nonempty.image b) fun a ↦ dist x a) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (b i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ Finset.inf'_le
      (fun a ↦ dist x a) (Finset.mem_image_of_mem b (Finset.mem_univ i)))
    (Finset.le_inf' (Finset.univ_nonempty.image b) _ fun _ ha ↦ by
      rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
      exact Finset.inf'_le (fun j ↦ dist x (b j)) (Finset.mem_univ i))

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Predicate expressing that `α` is an optimal `n`-point constrained `r`-quantizer for `P` on the
constraint set `C`. -/
def IsOptimalConstrainedQuantizerOn (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ)
    (α : Finset X) : Prop :=
  α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧
    quantizationDistortion r P α = constrainedQuantizationErrorOn r P C n

/-- Characterization of `PaperLib.MeasureTheory.IsOptimalConstrainedQuantizerOn`. -/
@[grind =]
theorem isOptimalConstrainedQuantizerOn_iff (r : ℝ) (P : Measure X) (C : Set X) (n : ℕ)
    (α : Finset X) : IsOptimalConstrainedQuantizerOn r P C n α ↔
      α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧ quantizationDistortion r P α =
        constrainedQuantizationErrorOn r P C n :=
  Iff.rfl

/-- An optimal constrained quantizer on `C` is nonempty. -/
theorem IsOptimalConstrainedQuantizerOn.nonempty {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizerOn r P C n α) : α.Nonempty := h.1

/-- An optimal constrained quantizer on `C` has cardinality at most `n`. -/
theorem IsOptimalConstrainedQuantizerOn.card_le {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizerOn r P C n α) : α.card ≤ n := h.2.1

/-- An optimal constrained quantizer on `C` is contained in `C`. -/
theorem IsOptimalConstrainedQuantizerOn.subset {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizerOn r P C n α) : (α : Set X) ⊆ C := h.2.2.1

/-- An optimal constrained quantizer on `C` achieves `constrainedQuantizationErrorOn r P C n`. -/
theorem IsOptimalConstrainedQuantizerOn.quantizationDistortion_eq {r : ℝ} {P : Measure X}
    {C : Set X} {n : ℕ} {α : Finset X} (h : IsOptimalConstrainedQuantizerOn r P C n α) :
    quantizationDistortion r P α = constrainedQuantizationErrorOn r P C n := h.2.2.2

/-- A feasible codebook `α` is an optimal constrained quantizer on `C` iff its distortion is at
most that of every other feasible codebook in `C`. -/
theorem isOptimalConstrainedQuantizerOn_iff_le {r : ℝ} {P : Measure X} {C : Set X} {n : ℕ}
    {α : Finset X} :
    IsOptimalConstrainedQuantizerOn r P C n α ↔ α.Nonempty ∧ α.card ≤ n ∧ (α : Set X) ⊆ C ∧
      ∀ β : Finset X, β.Nonempty → β.card ≤ n → (β : Set X) ⊆ C →
        quantizationDistortion r P α ≤ quantizationDistortion r P β := by
  rw [isOptimalConstrainedQuantizerOn_iff]
  refine ⟨fun ⟨hα, hc, hs, heq⟩ ↦ ⟨hα, hc, hs, fun β hβ hβc hβs ↦
      heq ▸ constrainedQuantizationErrorOn_le hβ hβc hβs⟩, fun ⟨hα, hc, hs, hmin⟩ ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hα
  exact ⟨⟨a₀, ha₀⟩, hc, hs, le_antisymm (le_constrainedQuantizationErrorOn ⟨a₀, hs ha₀⟩
    ((Nat.one_le_of_lt (Finset.Nonempty.card_pos ⟨a₀, ha₀⟩)).trans hc) hmin)
    (constrainedQuantizationErrorOn_le ⟨a₀, ha₀⟩ hc hs)⟩

/-- An optimal constrained quantizer on `C` has distortion at most that of every feasible codebook
in `C`. -/
theorem IsOptimalConstrainedQuantizerOn.quantizationDistortion_le {r : ℝ} {P : Measure X}
    {C : Set X} {n : ℕ} {α : Finset X} (h : IsOptimalConstrainedQuantizerOn r P C n α)
    {β : Finset X} (hβ : β.Nonempty) (hβc : β.card ≤ n) (hβs : (β : Set X) ⊆ C) :
    quantizationDistortion r P α ≤ quantizationDistortion r P β :=
  (isOptimalConstrainedQuantizerOn_iff_le.1 h).2.2.2 β hβ hβc hβs

/-- Predicate expressing that `α` is an optimal `n`-point constrained `r`-quantizer for `P` under
the constraint sequence `S`. -/
def IsOptimalConstrainedQuantizer (r : ℝ) (P : Measure X) (S : ℕ → Set X) (n : ℕ)
    (α : Finset X) : Prop :=
  IsOptimalConstrainedQuantizerOn r P (⋃ j ∈ Finset.Icc 1 n, S j) n α

/-- Bridge between `IsOptimalConstrainedQuantizer` and `IsOptimalConstrainedQuantizerOn`. -/
theorem isOptimalConstrainedQuantizer_iff_on (r : ℝ) (P : Measure X) (S : ℕ → Set X) (n : ℕ)
    (α : Finset X) : IsOptimalConstrainedQuantizer r P S n α ↔ IsOptimalConstrainedQuantizerOn
      r P (⋃ j ∈ Finset.Icc 1 n, S j) n α :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsOptimalConstrainedQuantizer`. -/
@[grind =]
theorem isOptimalConstrainedQuantizer_iff (r : ℝ) (P : Measure X) (S : ℕ → Set X) (n : ℕ)
    (α : Finset X) : IsOptimalConstrainedQuantizer r P S n α ↔ α.Nonempty ∧ α.card ≤ n ∧
      (α : Set X) ⊆ (⋃ j ∈ Finset.Icc 1 n, S j) ∧
        quantizationDistortion r P α = constrainedQuantizationError r P S n := by
  rw [isOptimalConstrainedQuantizer_iff_on, isOptimalConstrainedQuantizerOn_iff,
    constrainedQuantizationError_eq_on_iUnion]

/-- An optimal constrained quantizer along `S` is nonempty. -/
theorem IsOptimalConstrainedQuantizer.nonempty {r : ℝ} {P : Measure X} {S : ℕ → Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizer r P S n α) : α.Nonempty := h.1

/-- An optimal constrained quantizer along `S` has cardinality at most `n`. -/
theorem IsOptimalConstrainedQuantizer.card_le {r : ℝ} {P : Measure X} {S : ℕ → Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizer r P S n α) : α.card ≤ n := h.2.1

/-- An optimal constrained quantizer along `S` is contained in `⋃ j ∈ Finset.Icc 1 n, S j`. -/
theorem IsOptimalConstrainedQuantizer.subset {r : ℝ} {P : Measure X} {S : ℕ → Set X} {n : ℕ}
    {α : Finset X} (h : IsOptimalConstrainedQuantizer r P S n α) :
    (α : Set X) ⊆ ⋃ j ∈ Finset.Icc 1 n, S j := h.2.2.1

/-- An optimal constrained quantizer along `S` achieves `constrainedQuantizationError r P S n`. -/
theorem IsOptimalConstrainedQuantizer.quantizationDistortion_eq {r : ℝ} {P : Measure X}
    {S : ℕ → Set X} {n : ℕ} {α : Finset X} (h : IsOptimalConstrainedQuantizer r P S n α) :
    quantizationDistortion r P α = constrainedQuantizationError r P S n := h.2.2.2

/-- An optimal constrained quantizer along `S` has distortion at most that of every feasible
codebook in `⋃ j ∈ Finset.Icc 1 n, S j`. -/
theorem IsOptimalConstrainedQuantizer.quantizationDistortion_le {r : ℝ} {P : Measure X}
    {S : ℕ → Set X} {n : ℕ} {α : Finset X} (h : IsOptimalConstrainedQuantizer r P S n α)
    {β : Finset X} (hβ : β.Nonempty) (hβc : β.card ≤ n)
    (hβs : (β : Set X) ⊆ ⋃ j ∈ Finset.Icc 1 n, S j) :
    quantizationDistortion r P α ≤ quantizationDistortion r P β :=
  IsOptimalConstrainedQuantizerOn.quantizationDistortion_le h hβ hβc hβs

omit [MeasurableSpace X] in
private lemma continuous_inf'_dist_pi {n : ℕ}
    (s : Finset (Fin n)) (hs : s.Nonempty) (x : X) :
    Continuous fun b : Fin n → X ↦ s.inf' hs fun i ↦ dist x (b i) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons i t hit ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using continuous_const.dist (continuous_apply i)
      · rw [show (fun b : Fin n → X ↦ (Finset.cons i t hit).inf' hs fun j ↦ dist x (b j)) =
            fun b ↦ min (dist x (b i)) (t.inf' ht fun j ↦ dist x (b j)) from
          funext fun b ↦ Finset.inf'_cons ht (fun j ↦ dist x (b j))]
        exact (continuous_const.dist (continuous_apply i)).min (ih ht)

private lemma continuous_quantizationDistortion_pi [DecidableEq X] [OpensMeasurableSpace X]
    {r : ℝ} (hr : 0 < r) {P : Measure X} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {n : ℕ} (hn : 1 ≤ n) :
    Continuous fun b : Fin n → X ↦ quantizationDistortion r P (Finset.univ.image b) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hobj : (fun b : Fin n → X ↦ quantizationDistortion r P (Finset.univ.image b)) =
      fun b ↦ ∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (b i)) ^ r ∂P := by
    ext b
    rw [quantizationDistortion_of_nonempty (Finset.univ_nonempty.image b)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [inf'_image_fin hn b x])
  rw [hobj, continuous_iff_continuousAt]
  intro b₀
  let bound : X → ℝ := fun x ↦ (2 : ℝ) ^ r * (dist x (b₀ i₀) ^ r + 1)
  have hbound : Integrable bound P := ((integrable_dist_rpow_of_hasFiniteMoment hP hr.le
    (by simp [ENNReal.toReal_ofReal hr.le]) (b₀ i₀)).add (integrable_const 1)).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun b ↦ ?_
    rw [show (fun x : X ↦ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (b i)) ^ r) =
        fun x ↦ ((Finset.univ.image b).inf' (Finset.univ_nonempty.image b) fun a ↦ dist x a) ^ r
      from funext fun x ↦ by congr 1; exact (inf'_image_fin hn b x).symm]
    exact ((continuous_inf'_dist' (Finset.univ_nonempty.image b)).rpow_const
      fun _ ↦ Or.inr hr.le).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds b₀ zero_lt_one] with b hb
    refine ae_of_all _ fun x ↦ ?_
    have hnn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (b i) :=
      Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ dist_nonneg
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn r)]
    have hbi : dist (b₀ i₀) (b i₀) ≤ 1 :=
      dist_comm (b₀ i₀) (b i₀) ▸ (dist_le_pi_dist b b₀ i₀).trans (Metric.mem_ball.1 hb).le
    have hle1 : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ dist x (b i)) ≤
        dist x (b₀ i₀) + 1 := (Finset.inf'_le (fun i ↦ dist x (b i)) (Finset.mem_univ i₀)).trans
      ((dist_triangle x (b₀ i₀) (b i₀)).trans (add_le_add_right hbi _))
    have hmax : dist x (b₀ i₀) + 1 ≤ 2 * max (dist x (b₀ i₀)) 1 := by
      linarith [le_max_left (dist x (b₀ i₀)) 1, le_max_right (dist x (b₀ i₀)) 1]
    refine (Real.rpow_le_rpow hnn hle1 hr.le).trans ((Real.rpow_le_rpow (by positivity) hmax
      hr.le).trans ?_)
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_right zero_le_one)]
    dsimp only [bound]
    gcongr
    rcases max_cases (dist x (b₀ i₀)) 1 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · linarith
    · rw [Real.one_rpow]
      linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := b₀ i₀)) r]
  · refine ae_of_all _ fun x ↦ ?_
    exact ((continuous_inf'_dist_pi Finset.univ Finset.univ_nonempty x).rpow_const
      fun _ ↦ Or.inr hr.le).continuousAt

/-- **Existence of optimal constrained quantizers on compact sets**: for `0 < r`, a probability
measure `P` with finite `r`-moment, any nonempty compact set `C : Set X`, and `1 ≤ n`, there
exists an optimal `n`-point constrained quantizer on `C`. -/
theorem exists_isOptimalConstrainedQuantizerOn_of_isCompact [OpensMeasurableSpace X]
    {r : ℝ} (hr : 0 < r) {P : Measure X} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {C : Set X} (hC_comp : IsCompact C)
    (hC_ne : C.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset X, IsOptimalConstrainedQuantizerOn r P C n α := by
  classical
  obtain ⟨c₀, hc₀⟩ := hC_ne
  obtain ⟨b₀, hb₀K, hb₀min⟩ := (isCompact_univ_pi fun _ : Fin n ↦ hC_comp).exists_isMinOn
    ⟨fun _ ↦ c₀, fun _ _ ↦ hc₀⟩ (continuous_quantizationDistortion_pi hr hP hn).continuousOn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Finset.univ.image b₀, isOptimalConstrainedQuantizerOn_iff_le.2
    ⟨Finset.univ_nonempty.image b₀, Finset.card_image_le.trans (by rw [Finset.card_fin]),
      fun a ha ↦ ?_, fun β hβ hβc hβs ↦ ?_⟩⟩
  · rcases Finset.mem_image.1 (Finset.mem_coe.1 ha) with ⟨i, _, rfl⟩; exact hb₀K i (mem_univ i)
  · obtain ⟨b, hbβ, rfl⟩ := finset_eq_image_fin hβ hβc; exact hb₀min fun i _ ↦ hβs (hbβ i)

/-- **Existence of optimal constrained quantizers for compact constraint sequences**: when every
`S j` (`1 ≤ j`) is compact and `(S 1).Nonempty`, an optimal `n`-point constrained quantizer for
`S` exists for every `1 ≤ n`. -/
theorem exists_isOptimalConstrainedQuantizer_of_isCompact [OpensMeasurableSpace X]
    {r : ℝ} (hr : 0 < r) {P : Measure X} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment (ENNReal.ofReal r) P) {S : ℕ → Set X}
    (hS_comp : ∀ j, 1 ≤ j → IsCompact (S j)) (hS₁ : (S 1).Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset X, IsOptimalConstrainedQuantizer r P S n α :=
  exists_isOptimalConstrainedQuantizerOn_of_isCompact hr hP
    ((Finset.Icc 1 n).isCompact_biUnion fun j hj ↦ hS_comp j (Finset.mem_Icc.1 hj).1)
    (hS₁.mono (subset_biUnion_of_mem (u := S) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩))) hn

end OptimalConstrainedQuantizer

/-! ### 5. Constrained quantization limit, dimension, and coefficient -/

section ConstrainedAsymptotics

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Asymptotic constrained quantization limit
`limUnder atTop (constrainedQuantizationError r P S)`. -/
def constrainedQuantizationLimit (r : ℝ) (P : Measure X) (S : ℕ → Set X) : ℝ :=
  limUnder atTop (constrainedQuantizationError r P S)

/-- If `constrainedQuantizationError r P S` converges to `l`, then
`constrainedQuantizationLimit r P S = l`. -/
theorem constrainedQuantizationLimit_eq_of_tendsto {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    {l : ℝ} (h : Tendsto (constrainedQuantizationError r P S) atTop (𝓝 l)) :
    constrainedQuantizationLimit r P S = l :=
  h.limUnder_eq

/-- Whenever `(S 1).Nonempty`, `constrainedQuantizationError r P S` converges to
`constrainedQuantizationLimit r P S`. -/
theorem tendsto_constrainedQuantizationError {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    (hS₁ : (S 1).Nonempty) : Tendsto (constrainedQuantizationError r P S) atTop
      (𝓝 (constrainedQuantizationLimit r P S)) := by
  let g : ℕ → ℝ := fun k ↦ constrainedQuantizationError r P S (k + 1)
  have hf_lim : Tendsto (constrainedQuantizationError r P S) atTop (𝓝 (⨅ k, g k)) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf
      (fun _ _ _ ↦ constrainedQuantizationError_antitone hS₁ (by omega) (by omega))
      ⟨0, by rintro _ ⟨k, rfl⟩; exact constrainedQuantizationError_nonneg r P S (k + 1)⟩)
  rwa [constrainedQuantizationLimit_eq_of_tendsto hf_lim]

/-- Whenever `(S 1).Nonempty`, `constrainedQuantizationLimit r P S` is nonnegative. -/
theorem constrainedQuantizationLimit_nonneg {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    (hS₁ : (S 1).Nonempty) : 0 ≤ constrainedQuantizationLimit r P S :=
  ge_of_tendsto (tendsto_constrainedQuantizationError hS₁)
    (Eventually.of_forall fun n ↦ constrainedQuantizationError_nonneg r P S n)

/-- Whenever `(S 1).Nonempty` and `1 ≤ n`, `constrainedQuantizationLimit r P S` is at most
`constrainedQuantizationError r P S n`. -/
theorem constrainedQuantizationLimit_le {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    (hS₁ : (S 1).Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationLimit r P S ≤ constrainedQuantizationError r P S n :=
  le_of_tendsto (tendsto_constrainedQuantizationError hS₁)
    (eventually_atTop.2 ⟨n, fun _ hnm ↦ constrainedQuantizationError_antitone hS₁ hn hnm⟩)

/-- Predicate asserting that `P` has constrained quantization dimension `d` of order `r` along
`S`, requiring `constrainedQuantizationLimit r P S < constrainedQuantizationError r P S n`
eventually so the logarithm and quotient avoid totalized defaults at `0`. -/
def HasConstrainedQuantizationDim (r : ℝ) (P : Measure X) (S : ℕ → Set X) (d : ℝ) :
    Prop :=
  (∀ᶠ n in atTop, constrainedQuantizationLimit r P S < constrainedQuantizationError r P S n) ∧
    Tendsto (fun n : ℕ ↦ (r * Real.log n) /
      (-Real.log (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)))
      atTop (𝓝 d)

/-- Characterization of `PaperLib.MeasureTheory.HasConstrainedQuantizationDim`. -/
@[grind =]
theorem hasConstrainedQuantizationDim_iff (r : ℝ) (P : Measure X) (S : ℕ → Set X) (d : ℝ) :
    HasConstrainedQuantizationDim r P S d ↔ (∀ᶠ n in atTop,
        constrainedQuantizationLimit r P S < constrainedQuantizationError r P S n) ∧
      Tendsto (fun n : ℕ ↦ (r * Real.log n) / (-Real.log (constrainedQuantizationError r P S n -
        constrainedQuantizationLimit r P S))) atTop (𝓝 d) :=
  Iff.rfl

/-- If `P` has constrained quantization dimension `d`, then the excess quantization error is
eventually strictly positive. -/
theorem HasConstrainedQuantizationDim.eventually_lt {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    {d : ℝ} (h : HasConstrainedQuantizationDim r P S d) :
    ∀ᶠ n in atTop, constrainedQuantizationLimit r P S < constrainedQuantizationError r P S n :=
  h.1

/-- If `P` has constrained quantization dimension `d`, then the logarithmic ratio converges to
`d`. -/
theorem HasConstrainedQuantizationDim.tendsto {r : ℝ} {P : Measure X} {S : ℕ → Set X} {d : ℝ}
    (h : HasConstrainedQuantizationDim r P S d) :
    Tendsto (fun n : ℕ ↦ (r * Real.log n) /
      (-Real.log (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)))
      atTop (𝓝 d) :=
  h.2

/-- Uniqueness of the constrained quantization dimension. -/
theorem HasConstrainedQuantizationDim.eq {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    {d₁ d₂ : ℝ} (h₁ : HasConstrainedQuantizationDim r P S d₁)
    (h₂ : HasConstrainedQuantizationDim r P S d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- When `0 ≤ r` and `(S 1).Nonempty`, any constrained quantization dimension is nonnegative. -/
theorem HasConstrainedQuantizationDim.nonneg {r : ℝ} (hr : 0 ≤ r) {P : Measure X}
    {S : ℕ → Set X} (hS₁ : (S 1).Nonempty) {d : ℝ}
    (hd : HasConstrainedQuantizationDim r P S d) : 0 ≤ d := by
  have hdiff : Tendsto (fun n ↦ constrainedQuantizationError r P S n -
      constrainedQuantizationLimit r P S) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_constrainedQuantizationError (r := r) (P := P)
      hS₁).sub_const (constrainedQuantizationLimit r P S)
  refine ge_of_tendsto hd.tendsto ?_
  filter_upwards [hd.eventually_lt, hdiff.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with n hn_pos hn_lt hn1
  exact div_nonneg (mul_nonneg hr (Real.log_nonneg (by exact_mod_cast hn1)))
    (neg_pos.2 (Real.log_neg (sub_pos.2 hn_pos) hn_lt)).le

/-- Predicate asserting that `P` has `κ`-dimensional constrained quantization coefficient `L` of
order `r` along `S`, with `0 < κ`. -/
def HasConstrainedQuantizationCoeff (r : ℝ) (P : Measure X) (S : ℕ → Set X) (κ L : ℝ) :
    Prop :=
  0 < κ ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / κ) *
    (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)) atTop (𝓝 L)

/-- Characterization of `PaperLib.MeasureTheory.HasConstrainedQuantizationCoeff`. -/
@[grind =]
theorem hasConstrainedQuantizationCoeff_iff (r : ℝ) (P : Measure X) (S : ℕ → Set X) (κ L : ℝ) :
    HasConstrainedQuantizationCoeff r P S κ L ↔ 0 < κ ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / κ) *
      (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S))
      atTop (𝓝 L) :=
  Iff.rfl

/-- Positivity of the dimension `κ` in `HasConstrainedQuantizationCoeff r P S κ L`. -/
theorem HasConstrainedQuantizationCoeff.pos {r : ℝ} {P : Measure X} {S : ℕ → Set X} {κ L : ℝ}
    (h : HasConstrainedQuantizationCoeff r P S κ L) : 0 < κ := h.1

/-- Convergence of the rescaled excess error to `L` in
`HasConstrainedQuantizationCoeff r P S κ L`. -/
theorem HasConstrainedQuantizationCoeff.tendsto {r : ℝ} {P : Measure X} {S : ℕ → Set X} {κ L : ℝ}
    (h : HasConstrainedQuantizationCoeff r P S κ L) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / κ) *
      (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)) atTop (𝓝 L) :=
  h.2

/-- For fixed `κ`, the constrained quantization coefficient `L` is unique. -/
theorem HasConstrainedQuantizationCoeff.eq {r : ℝ} {P : Measure X} {S : ℕ → Set X}
    {κ L₁ L₂ : ℝ} (h₁ : HasConstrainedQuantizationCoeff r P S κ L₁)
    (h₂ : HasConstrainedQuantizationCoeff r P S κ L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- A positive constrained `κ`-dimensional quantization coefficient (`0 < L`, `0 < r`) forces the
constrained quantization dimension to equal `κ`. -/
theorem HasConstrainedQuantizationCoeff.hasConstrainedQuantizationDim {r : ℝ} (hr : 0 < r)
    {P : Measure X} {S : ℕ → Set X} {κ L : ℝ} (hL : 0 < L)
    (h : HasConstrainedQuantizationCoeff r P S κ L) : HasConstrainedQuantizationDim r P S κ := by
  have hpos_prod := h.tendsto.eventually (lt_mem_nhds hL)
  have hgt : ∀ᶠ n in atTop, constrainedQuantizationLimit r P S <
      constrainedQuantizationError r P S n := by
    filter_upwards [hpos_prod, eventually_ge_atTop 1] with n hn hn1
    exact sub_pos.1 (pos_of_mul_pos_right hn (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _).le)
  have hratio : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) ^ (r / κ) *
      (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)) /
      (r * Real.log (n : ℝ))) atTop (𝓝 0) :=
    ((Real.continuousAt_log hL.ne').tendsto.comp h.tendsto).div_atTop
      (Tendsto.const_mul_atTop hr (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hinv := Filter.Tendsto.inv₀ (tendsto_const_nhds (x := κ⁻¹).sub hratio)
    (by simpa only [sub_zero] using inv_ne_zero h.pos.ne')
  rw [sub_zero, inv_inv] at hinv
  refine ⟨hgt, hinv.congr' ?_⟩
  filter_upwards [hpos_prod, hgt, eventually_ge_atTop 2] with n _ hngt hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
  rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (sub_pos.2 hngt).ne', Real.log_rpow hn_pos]
  have hκ_ne : κ ≠ 0 := h.pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  rw [show κ⁻¹ - ((r / κ) * Real.log n + Real.log (constrainedQuantizationError r P S n -
      constrainedQuantizationLimit r P S)) / (r * Real.log n) = (-Real.log
      (constrainedQuantizationError r P S n - constrainedQuantizationLimit r P S)) /
      (r * Real.log n) by field_simp [hr_ne, hκ_ne, hlog_ne]; ring, inv_div]

/-- When `0 < r`, a positive constrained quantization coefficient uniquely determines both `κ` and
`L`. -/
theorem HasConstrainedQuantizationCoeff.eq_of_pos {r : ℝ} (hr : 0 < r) {P : Measure X}
    {S : ℕ → Set X} {κ₁ κ₂ L₁ L₂ : ℝ} (h₁ : HasConstrainedQuantizationCoeff r P S κ₁ L₁)
    (h₂ : HasConstrainedQuantizationCoeff r P S κ₂ L₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    κ₁ = κ₂ ∧ L₁ = L₂ := by
  have hκ :=
    (h₁.hasConstrainedQuantizationDim hr hL₁).eq (h₂.hasConstrainedQuantizationDim hr hL₂)
  subst hκ; exact ⟨rfl, h₁.eq h₂⟩

end ConstrainedAsymptotics

/-! ### 6. Parallel-axis / Steiner variance identity on Hilbert spaces -/

section ParallelAxisSteiner

/-- **Parallel-axis / Steiner variance identity on any real Hilbert space**: for `s : Set E`
with `0 < P.real s`, `IntegrableOn id s P`, `IntegrableOn (fun x ↦ ‖x‖ ^ 2) s P`, and
`m = (P.real s)⁻¹ • ∫ x in s, x ∂P`, every `a : E` satisfies
`∫ x in s, dist x a ^ 2 ∂P = ∫ x in s, dist x m ^ 2 ∂P + P.real s * dist m a ^ 2`. -/
theorem integral_dist_sq_eq_centroid_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {P : Measure E} {s : Set E}
    (hpos : 0 < P.real s) (h1 : IntegrableOn id s P) (h2 : IntegrableOn (fun x ↦ ‖x‖ ^ 2) s P)
    {m : E} (hm : m = (P.real s)⁻¹ • ∫ x in s, x ∂P) (a : E) :
    ∫ x in s, dist x a ^ 2 ∂P = ∫ x in s, dist x m ^ 2 ∂P + P.real s * dist m a ^ 2 := by
  have : IsFiniteMeasure (P.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (ENNReal.toReal_pos_iff.1 hpos).2⟩
  have h_int_sq : ∀ c : E, Integrable (fun x : E ↦ dist x c ^ 2) (P.restrict s) := fun c ↦ by
    rw [show (fun x : E ↦ dist x c ^ 2) = fun x ↦ ‖x‖ ^ 2 - 2 * ⟪x, c⟫_ℝ + ‖c‖ ^ 2 from
      funext fun x ↦ by rw [dist_eq_norm, norm_sub_sq_real]]
    exact (h2.sub ((h1.inner_const c).const_mul 2)).add (integrable_const _)
  have hcross : ∫ x in s, ⟪x - m, a - m⟫_ℝ ∂P = 0 := by
    rw [show (fun x : E ↦ ⟪x - m, a - m⟫_ℝ) = fun x ↦ ⟪x, a - m⟫_ℝ - ⟪m, a - m⟫_ℝ from
        funext fun x ↦ inner_sub_left x m (a - m),
      integral_sub (h1.inner_const (a - m)) (integrable_const _),
      show (fun x : E ↦ ⟪x, a - m⟫_ℝ) = fun x ↦ ⟪a - m, id x⟫_ℝ from
        funext fun x ↦ (real_inner_comm x (a - m)).symm,
      integral_inner h1 (a - m), show (∫ x in s, id x ∂P) = ∫ x in s, x ∂P from rfl,
      show ∫ x in s, x ∂P = P.real s • m by
        rw [hm, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul],
      real_inner_smul_right, real_inner_comm (a - m) m]
    simp [Measure.real_def]
  have hexpand : (fun x : E ↦ dist x a ^ 2) =
      fun x ↦ (dist x m ^ 2 + dist m a ^ 2) - 2 * ⟪x - m, a - m⟫_ℝ := funext fun x ↦ by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show x - a = (x - m) - (a - m) by abel,
      norm_sub_sq_real (x - m) (a - m), norm_sub_rev m a]; ring
  have hint_m : Integrable (fun x : E ↦ dist x m ^ 2 + dist m a ^ 2) (P.restrict s) :=
    (h_int_sq m).add (integrable_const _)
  have hint_cross : Integrable (fun x : E ↦ 2 * ⟪x - m, a - m⟫_ℝ) (P.restrict s) := by
    rw [show (fun x : E ↦ 2 * ⟪x - m, a - m⟫_ℝ) = fun x ↦ 2 * (⟪x, a - m⟫_ℝ - ⟪m, a - m⟫_ℝ) from
      funext fun x ↦ by rw [inner_sub_left]]
    exact ((h1.inner_const (a - m)).sub (integrable_const _)).const_mul 2
  rw [hexpand, integral_sub hint_m hint_cross, integral_add (h_int_sq m) (integrable_const _),
    integral_const_mul, hcross, mul_zero, sub_zero, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, ← Measure.real_def, smul_eq_mul]

/-- **One-dimensional parallel-axis / Steiner identity on `ℝ`**: for `s : Set ℝ` with
`0 < P.real s`, `IntegrableOn id s P`, `IntegrableOn (fun x ↦ x ^ 2) s P`, and
`m = (P.real s)⁻¹ * ∫ x in s, x ∂P`, every `a : ℝ` satisfies
`∫ x in s, (x - a) ^ 2 ∂P = ∫ x in s, (x - m) ^ 2 ∂P + P.real s * (m - a) ^ 2`. -/
theorem integral_sq_sub_eq_centroid_add {P : Measure ℝ} {s : Set ℝ} (hpos : 0 < P.real s)
    (h1 : IntegrableOn id s P) (h2 : IntegrableOn (fun x : ℝ ↦ x ^ 2) s P)
    {m : ℝ} (hm : m = (P.real s)⁻¹ * ∫ x in s, x ∂P) (a : ℝ) :
    ∫ x in s, (x - a) ^ 2 ∂P = ∫ x in s, (x - m) ^ 2 ∂P + P.real s * (m - a) ^ 2 := by
  simpa only [Real.dist_eq, sq_abs] using integral_dist_sq_eq_centroid_add hpos h1
    (by simpa only [Real.norm_eq_abs, sq_abs] using h2) (by simpa only [smul_eq_mul] using hm) a

/-- The centroid `m = (P.real s)⁻¹ • ∫ x in s, x ∂P` minimizes `a ↦ ∫ x in s, dist x a ^ 2 ∂P`
over `E`. -/
theorem integral_dist_sq_centroid_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {P : Measure E} {s : Set E}
    (hpos : 0 < P.real s) (h1 : IntegrableOn id s P) (h2 : IntegrableOn (fun x ↦ ‖x‖ ^ 2) s P)
    {m : E} (hm : m = (P.real s)⁻¹ • ∫ x in s, x ∂P) (a : E) :
    ∫ x in s, dist x m ^ 2 ∂P ≤ ∫ x in s, dist x a ^ 2 ∂P := by
  rw [integral_dist_sq_eq_centroid_add hpos h1 h2 hm a]
  exact le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _))

end ParallelAxisSteiner

/-! ### 7. Non-vacuity and sharpness checks on `ℝ` -/

section Witnesses

-- Constrained Dirac check on `ℝ`: for `P = Measure.dirac 0` and constraint `C = Icc 1 2`
-- (constant sequence `S _ = C`), the constrained `2`-quantization error is `1` for every `n ≥ 1`
-- (attained by `{1}`), yielding limit `1` compared to `0` on `Set.univ`, while `{0}` is excluded.
example :
    let P : Measure ℝ := Measure.dirac 0
    let C : Set ℝ := Set.Icc 1 2
    let S : ℕ → Set ℝ := fun _ ↦ C
    (∀ n, 1 ≤ n → constrainedQuantizationErrorOn 2 P C n = 1) ∧
      (∀ n, 1 ≤ n → IsOptimalConstrainedQuantizerOn 2 P C n {1}) ∧
      (∀ n, 1 ≤ n → constrainedQuantizationErrorOn 2 P Set.univ n = 0) ∧
      constrainedQuantizationLimit 2 P S = 1 ∧
      ¬ IsOptimalConstrainedQuantizerOn 2 P C 1 {0} := by
  intro P C S
  have hdist_one : quantizationDistortion 2 P {1} = 1 := by
    rw [quantizationDistortion_of_nonempty (Finset.singleton_nonempty _)]
    simp [P, Real.dist_eq]
  have hlb : ∀ n, 1 ≤ n → ∀ α : Finset ℝ, α.Nonempty → α.card ≤ n → (α : Set ℝ) ⊆ C →
      (1 : ℝ) ≤ quantizationDistortion 2 P α := fun n _ α hα _ hsub ↦ by
    rw [quantizationDistortion_of_nonempty hα]
    simp only [P, integral_dirac]
    have hinf_ge : (1 : ℝ) ≤ α.inf' hα fun a ↦ dist (0 : ℝ) a := Finset.le_inf' hα _ fun a ha ↦ by
      have haC : a ∈ C := hsub ha
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [haC.1])]
      exact haC.1
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hinf_ge zero_le_two
  have herr_C : ∀ n, 1 ≤ n → constrainedQuantizationErrorOn 2 P C n = 1 := fun n hn ↦
    le_antisymm ((constrainedQuantizationErrorOn_le (Finset.singleton_nonempty (1 : ℝ))
        (by simpa using hn) (by simp [C])).trans_eq hdist_one)
      (le_constrainedQuantizationErrorOn ⟨1, by norm_num [C]⟩ hn (hlb n hn))
  refine ⟨herr_C, fun n hn ↦ ⟨Finset.singleton_nonempty _, by simpa using hn, by simp [C],
      by rw [hdist_one, herr_C n hn]⟩, fun n hn ↦ le_antisymm
      ((constrainedQuantizationErrorOn_le (Finset.singleton_nonempty (0 : ℝ)) (by simpa using hn)
        (subset_univ _)).trans_eq (by
          rw [quantizationDistortion_of_nonempty (Finset.singleton_nonempty _)]; simp [P]))
      (constrainedQuantizationErrorOn_nonneg 2 P Set.univ n), ?_, ?_⟩
  · have ht : Tendsto (constrainedQuantizationError 2 P S) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        rw [constrainedQuantizationError_eq_const, herr_C n hn])
    exact constrainedQuantizationLimit_eq_of_tendsto ht
  · rintro ⟨_, _, hsub, _⟩
    have h0 : (0 : ℝ) ∈ C := hsub (by simp)
    norm_num [C] at h0

-- Asymptotic constrained quantization coefficient and dimension check on `ℝ`: for
-- `P = Measure.dirac 0` and `S j = {(max j 1 : ℝ)⁻¹}`, every `n ≥ 1` has
-- `constrainedQuantizationError 2 P S n = (n : ℝ)⁻¹ ^ 2`, limit `0`, coefficient `1` in
-- dimension `1`, and constrained quantization dimension `1`.
example :
    let P : Measure ℝ := Measure.dirac 0
    let S : ℕ → Set ℝ := fun j ↦ {((max j 1 : ℕ) : ℝ)⁻¹}
    (∀ n, 1 ≤ n → constrainedQuantizationError 2 P S n = (n : ℝ)⁻¹ ^ 2) ∧
      constrainedQuantizationLimit 2 P S = 0 ∧
      HasConstrainedQuantizationCoeff 2 P S 1 1 ∧
      HasConstrainedQuantizationDim 2 P S 1 := by
  intro P S
  have herr : ∀ n, 1 ≤ n → constrainedQuantizationError 2 P S n = (n : ℝ)⁻¹ ^ 2 := by
    intro n hn
    have hmem : ((n : ℝ)⁻¹) ∈ ⋃ j ∈ Finset.Icc 1 n, S j :=
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, by simp [S, hn]⟩
    have hdist_n : quantizationDistortion 2 P {(n : ℝ)⁻¹} = (n : ℝ)⁻¹ ^ 2 := by
      rw [quantizationDistortion_of_nonempty (Finset.singleton_nonempty _)]
      simp [P, Real.dist_eq]
    refine le_antisymm ((constrainedQuantizationError_le (Finset.singleton_nonempty _)
        (by simpa using hn)
        (by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hmem)).trans_eq
        hdist_n) ?_
    refine le_constrainedQuantizationError ⟨1, by norm_num [S]⟩ hn fun α hα _ hsub ↦ ?_
    rw [quantizationDistortion_of_nonempty hα]
    simp only [P, integral_dirac]
    have hinf_ge : (n : ℝ)⁻¹ ≤ α.inf' hα fun a ↦ dist (0 : ℝ) a := by
      refine Finset.le_inf' hα _ fun a ha ↦ ?_
      rcases Set.mem_iUnion₂.1 (hsub ha) with ⟨j, hj, hja⟩
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have ha_eq : a = (j : ℝ)⁻¹ := by simpa [S, hj1] using hja
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      rw [ha_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (inv_pos.2 hj_pos)]
      exact inv_anti₀ hj_pos hjn
    have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
    simpa [Real.rpow_two] using Real.rpow_le_rpow hinv_nonneg hinf_ge zero_le_two
  have hlim_tendsto : Tendsto (constrainedQuantizationError 2 P S) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (0 : ℝ) ^ 2 by norm_num]
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2
    exact ht.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (herr n hn).symm)
  have hlim : constrainedQuantizationLimit 2 P S = 0 :=
    constrainedQuantizationLimit_eq_of_tendsto hlim_tendsto
  have hcoeff : HasConstrainedQuantizationCoeff 2 P S 1 1 := by
    refine ⟨one_pos, tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only
    rw [herr n hn, hlim, sub_zero, div_one, Real.rpow_two]
    field_simp [hn_pos.ne']
  exact ⟨herr, hlim, hcoeff, hcoeff.hasConstrainedQuantizationDim zero_lt_two one_pos⟩

-- Symmetric two-point constrained Steiner check on `ℝ`: for
-- `halfDiracZeroTwo = (1/2) δ₀ + (1/2) δ₂` on `C = Icc 0 2`, `{1}` is optimal at `n = 1` with error
-- `1`, every `n ≥ 2` achieves error `0` via `{0, 2}`, and `{0}` is strictly suboptimal at `n = 1`.
example :
    let C : Set ℝ := Set.Icc 0 2
    constrainedQuantizationErrorOn 2 halfDiracZeroTwo C 1 = 1 ∧
      IsOptimalConstrainedQuantizerOn 2 halfDiracZeroTwo C 1 {1} ∧
      (∀ n, 2 ≤ n → constrainedQuantizationErrorOn 2 halfDiracZeroTwo C n = 0) ∧
      (∀ n, 2 ≤ n → IsOptimalConstrainedQuantizerOn 2 halfDiracZeroTwo C n {0, 2}) ∧
      quantizationDistortion 2 halfDiracZeroTwo {0} = 2 ∧
      ¬ IsOptimalConstrainedQuantizerOn 2 halfDiracZeroTwo C 1 {0} := by
  intro C
  have h_smul : ∀ {c : ℝ≥0∞} {a : ℝ} {f : ℝ → ℝ}, c ≠ ∞ →
      Integrable f (c • Measure.dirac a) := fun hc ↦
    (integrable_dirac eNorm_lt_top).smul_measure hc
  have h_intable : ∀ f : ℝ → ℝ, Integrable f halfDiracZeroTwo := fun f ↦ by
    rw [halfDiracZeroTwo_def, integrable_add_measure]; exact ⟨h_smul (by simp), h_smul (by simp)⟩
  have h_int : ∀ f : ℝ → ℝ,
      ∫ x, f x ∂halfDiracZeroTwo = (2 : ℝ)⁻¹ * f 0 + (2 : ℝ)⁻¹ * f 2 := fun f ↦ by
    rw [halfDiracZeroTwo_def, integral_add_measure (h_smul (by simp)) (h_smul (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    norm_num
  have : IsProbabilityMeasure halfDiracZeroTwo := ⟨by
    simp only [halfDiracZeroTwo_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩
  have hm_eq : (1 : ℝ) = (halfDiracZeroTwo.real Set.univ)⁻¹ *
      ∫ x in Set.univ, x ∂halfDiracZeroTwo := by
    rw [Measure.restrict_univ, h_int (fun x ↦ x)]
    simp [Measure.real_def]
  have hsteiner : ∀ a : ℝ, quantizationDistortion 2 halfDiracZeroTwo {a} = 1 + (1 - a) ^ 2 := by
    intro a
    rw [quantizationDistortion_of_nonempty (Finset.singleton_nonempty a),
      show (fun x : ℝ ↦ (({a} : Finset ℝ).inf' (Finset.singleton_nonempty a)
          fun b ↦ dist x b) ^ (2 : ℝ)) = fun x ↦ (x - a) ^ 2 from
        funext fun x ↦ by simp [Real.dist_eq, sq_abs],
      ← setIntegral_univ (f := fun x : ℝ ↦ (x - a) ^ 2),
      integral_sq_sub_eq_centroid_add (by simp [Measure.real_def])
        (integrableOn_univ.2 (h_intable id)) (integrableOn_univ.2 (h_intable _)) hm_eq a,
      Measure.restrict_univ, h_int (fun x ↦ (x - 1) ^ 2)]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    norm_num
  have herr1 : constrainedQuantizationErrorOn 2 halfDiracZeroTwo C 1 = 1 :=
    le_antisymm ((constrainedQuantizationErrorOn_le (Finset.singleton_nonempty 1) le_rfl
        (by norm_num [C])).trans (by rw [hsteiner 1]; norm_num))
      (le_constrainedQuantizationErrorOn ⟨1, by norm_num [C]⟩ le_rfl fun α hα hcard _ ↦ by
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.Nonempty.card_pos hα))
        rw [hsteiner a]; linarith [sq_nonneg (1 - a)])
  have hdist02 : quantizationDistortion 2 halfDiracZeroTwo {0, 2} = 0 := by
    rw [quantizationDistortion_of_nonempty (by simp), h_int]
    simp [Real.dist_eq]
  have hsub02 : ({0, 2} : Set ℝ) ⊆ C := fun x hx ↦ by
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [C]
  have herr2 : ∀ n, 2 ≤ n → constrainedQuantizationErrorOn 2 halfDiracZeroTwo C n = 0 :=
    fun n hn ↦ le_antisymm ((constrainedQuantizationErrorOn_le (by simp) (by simpa using hn)
        (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub02)).trans_eq hdist02)
      (constrainedQuantizationErrorOn_nonneg 2 halfDiracZeroTwo C n)
  have hdist0 : quantizationDistortion 2 halfDiracZeroTwo {0} = 2 := by
    rw [hsteiner 0]
    norm_num
  refine ⟨herr1, ⟨Finset.singleton_nonempty 1, le_rfl, by norm_num [C],
      by rw [hsteiner 1, herr1]; norm_num⟩, herr2, fun n hn ↦ ⟨by simp, by simpa using hn,
      by simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub02,
      by rw [hdist02, herr2 n hn]⟩,
    hdist0, fun ⟨_, _, _, heq⟩ ↦ by rw [hdist0, herr1] at heq; norm_num at heq⟩

end Witnesses

end PaperLib.MeasureTheory
