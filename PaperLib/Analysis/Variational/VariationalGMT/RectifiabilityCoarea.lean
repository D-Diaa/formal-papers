/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

import PaperLib.Geometry.MeasureTheory.RectifiableSlicing
import PaperLib.Geometry.MeasureTheory.TangentialCalculus
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Rectifiable Sets, Approximate Tangent Planes, Area and Coarea Formulas, and Covering Theorems

This module develops reusable geometric measure theory for Federer `(ℋ^k, k)`-rectifiable sets of
finite Hausdorff measure (`PaperLib.MeasureTheory.IsRectifiableSet`), `σ`-finiteness of general
countably `k`-rectifiable sets, approximate tangent planes, Banach indicatrix multiplicity and
Federer area and coarea formulas, and Besicovitch/Vitali covering and Radon–Nikodym
differentiation. All results are proved unconditionally under standard Lean axioms:

1. **Finite-measure `k`-rectifiable sets (`IsRectifiableSet`) and `σ`-finiteness**: Boolean and
   Lipschitz permanence (`empty`, `singleton`, `mono`, `congr`, `union`, `sdiff`,
   `image_lipschitzOnWith`, `isometryEquiv_image_iff`), automatic finiteness of the restricted
   Hausdorff measure `μHE[k].restrict M`, zero-dimensional characterizations
   (`countablyRectifiable_zero_iff_countable` and `isRectifiableSet_zero_iff_finite`), countable
   finite-`ℋ^k` exhaustion of general `CountablyRectifiable` sets, and Euclidean separation
   witnesses (`Metric.ball 0 1` vs `Set.univ`).
2. **Approximate tangent planes and Hausdorff density one**: unconditional almost-everywhere
   existence and uniqueness of `MeasureTheory.approxTangentPlane k M x` together with Euclidean
   Hausdorff density `1` on every null-measurable `IsRectifiableSet k M`.
3. **Banach indicatrix (`banachIndicatrix`) and Federer area and coarea formulas**: fiber
   multiplicity `banachIndicatrix f s y`, identity with `μHE[0] (s ∩ f ⁻¹' {y})`, rectifiable area
   formula with multiplicity and injective specialization, explicit non-injective folding witness
   `x ↦ |x|` on `[-1, 1]` refuting the unweighted area identity without `InjOn`, rectifiable
   slicing into finite-measure `(k - finrank ℝ F)`-rectifiable fibers, and the scalar Lipschitz
   level-set coarea formula `∫⁻ x in s, ‖fderiv ℝ u x‖ₑ = ∫⁻ t, μHE[finrank ℝ E - 1] (s ∩ u⁻¹{t})`.
4. **Besicovitch and Vitali covering and Radon-measure differentiation**: countable pairwise
   disjoint closed-ball exhaustion up to `μ`-null sets on finite-dimensional normed spaces,
   `5 ^ finrank ℝ E` satellite multiplicity bound, symmetric closed-ball Radon–Nikodym and Lebesgue
   density differentiation, and a sharpness witness refuting exhaustion when the fine-radius
   hypothesis is omitted.

## Main definitions

* `PaperLib.MeasureTheory.IsRectifiableSet`: countably `k`-rectifiable sets with `μHE[k] s < ∞`.
* `PaperLib.MeasureTheory.banachIndicatrix`: extended fiber cardinality `((s ∩ f ⁻¹' {y}).encard)`
  coerced to `ℝ≥0∞`.

## Main results

* `PaperLib.MeasureTheory.countablyRectifiable_zero_iff_countable`,
  `PaperLib.MeasureTheory.isRectifiableSet_zero_iff_finite`: exact `k = 0` characterizations.
* `PaperLib.MeasureTheory.exists_countable_finite_hausdorff_cover_of_countablyRectifiable`:
  `σ`-finite `μHE[k]` exhaustion of countably `k`-rectifiable sets.
* `PaperLib.MeasureTheory.IsRectifiableSet.ae_existsUnique_approximateTangentPlane`,
  `PaperLib.MeasureTheory.IsRectifiableSet.ae_tendsto_hausdorff_density_one`: approximate tangent
  plane uniqueness and density one a.e. on `IsRectifiableSet`.
* `PaperLib.MeasureTheory.IsRectifiableSet`:
  `lintegral_approxTangentialJacobian_eq_lintegral_banachIndicatrix`, Federer's rectifiable area
  formula with Banach indicatrix multiplicity.
* `PaperLib.MeasureTheory.IsRectifiableSet.ae_fiber_isRectifiableSet`,
  `PaperLib.MeasureTheory.lintegral_enorm_fderiv_eq_lintegral_fiber_hausdorff`: rectifiable coarea
  slicing and scalar Lipschitz coarea formula.
* `PaperLib.MeasureTheory.exists_vitali_disjoint_closedBall_enlargement`,
  `PaperLib.MeasureTheory.exists_besicovitch_disjoint_closedBall_exhaustion`,
  `PaperLib.MeasureTheory.besicovitch_multiplicity_le_five_pow`,
  `PaperLib.MeasureTheory.ae_tendsto_closedBall_rnDeriv_and_density`: Vitali and Besicovitch
  covering and differentiation theorems, paired with
  `PaperLib.MeasureTheory.exists_non_fine_closedBall_not_exhausting`.

## References

* [H. Federer, *Geometric Measure Theory*][Federer1996] (1996), Springer-Verlag Berlin Heidelberg,
  Sections 2.8–2.9 and 3.2, doi:10.1007/978-3-642-62010-2.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995),
  Cambridge University Press, Chapters 2 and 15–16, doi:10.1017/CBO9780511623813,
  ISBN 0-521-46576-1.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2nd ed., 2025), CRC Press, Chapters 1 and 3,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
* [Z. Füredi and P. A. Loeb, *On the best constant for the Besicovitch covering
  theorem*][furedi-loeb1994] (1994), Proc. Amer. Math. Soc. 121(4), 1063–1073,
  doi:10.2307/2161215, Zbl 0802.28002.

## Tags

rectifiable set, approximate tangent plane, area formula, coarea formula, banach indicatrix,
besicovitch covering, vitali covering
-/

public section

noncomputable section

open Filter Function Metric Module Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Finite-measure `k`-rectifiable sets and `σ`-finite Hausdorff exhaustion -/

section RectifiableSets

/-- A subset `s ⊆ X` is `(ℋ^k, k)`-*rectifiable* (`IsRectifiableSet k s`, in the sense of Federer
§3.2.14) if `s` is countably `k`-rectifiable (`TauCeti.CountablyRectifiable k s`) and has finite
`k`-dimensional Euclidean Hausdorff measure `μHE[k] s < ∞`. -/
def IsRectifiableSet {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) (s : Set X) : Prop :=
  TauCeti.CountablyRectifiable k s ∧ μHE[k] s < ∞

/-- Definitional unfolding of `IsRectifiableSet`. -/
theorem isRectifiableSet_def {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) (s : Set X) :
    IsRectifiableSet k s = (TauCeti.CountablyRectifiable k s ∧ μHE[k] s < ∞) := by
  rfl

/-- Characterization of `IsRectifiableSet`. -/
theorem isRectifiableSet_iff {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s : Set X} :
    IsRectifiableSet k s ↔ TauCeti.CountablyRectifiable k s ∧ μHE[k] s < ∞ :=
  Iff.rfl

/-- Every `IsRectifiableSet` is countably `k`-rectifiable. -/
theorem IsRectifiableSet.countablyRectifiable {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} {s : Set X} (hs : IsRectifiableSet k s) :
    TauCeti.CountablyRectifiable k s :=
  hs.1

/-- Every `IsRectifiableSet k s` satisfies `μHE[k] s < ∞`. -/
theorem IsRectifiableSet.measure_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} {s : Set X} (hs : IsRectifiableSet k s) : μHE[k] s < ∞ :=
  hs.2

/-- Non-infinite Hausdorff measure form of `IsRectifiableSet`. -/
theorem IsRectifiableSet.measure_ne_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} {s : Set X} (hs : IsRectifiableSet k s) : μHE[k] s ≠ ∞ :=
  hs.2.ne

/-- Restricting `μHE[k]` to an `IsRectifiableSet k s` yields a finite measure (and hence a locally
finite measure). -/
theorem IsRectifiableSet.isFiniteMeasure_restrict {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} {s : Set X} (hs : IsRectifiableSet k s) :
    IsFiniteMeasure (μHE[k].restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hs.2⟩

/-- Every `μHE[k]`-null set is `IsRectifiableSet k`. -/
theorem IsRectifiableSet.of_null {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s : Set X} (hs : μHE[k] s = 0) : IsRectifiableSet k s :=
  ⟨TauCeti.CountablyRectifiable.of_null hs, hs ▸ ENNReal.zero_lt_top⟩

/-- The empty set is `IsRectifiableSet k` for all `k : ℕ`. -/
@[simp]
theorem IsRectifiableSet.empty {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) : IsRectifiableSet k (∅ : Set X) :=
  IsRectifiableSet.of_null measure_empty

/-- Every singleton `{x}` in a metric Borel space is `IsRectifiableSet k` for all `k : ℕ`. -/
@[simp]
theorem IsRectifiableSet.singleton {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) (x : X) : IsRectifiableSet k ({x} : Set X) := by
  refine ⟨TauCeti.CountablyRectifiable.singleton x, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    exact ENNReal.one_lt_top
  · rcases Measure.euclideanHausdorffMeasure_zero_or_top hk ({x} : Set X) with h0 | htop
    · rw [h0]
      exact ENNReal.zero_lt_top
    · rw [Measure.euclideanHausdorffMeasure_zero,
        Measure.hausdorffMeasure_zero_singleton] at htop
      exact absurd htop ENNReal.one_ne_top

/-- Subset monotonicity of `IsRectifiableSet`. -/
theorem IsRectifiableSet.mono {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s t : Set X} (hs : IsRectifiableSet k s) (ht : t ⊆ s) : IsRectifiableSet k t :=
  ⟨hs.1.mono ht, (measure_mono ht).trans_lt hs.2⟩

/-- `μHE[k]`-almost-everywhere congruence of `IsRectifiableSet`. -/
theorem IsRectifiableSet.congr {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s t : Set X} (hs : IsRectifiableSet k s) (hst : s =ᵐ[μHE[k]] t) :
    IsRectifiableSet k t :=
  ⟨hs.1.congr hst, measure_congr hst ▸ hs.2⟩

/-- Finite-union closure of `IsRectifiableSet`. -/
theorem IsRectifiableSet.union {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s t : Set X} (hs : IsRectifiableSet k s) (ht : IsRectifiableSet k t) :
    IsRectifiableSet k (s ∪ t) :=
  ⟨hs.1.union ht.1, (measure_union_le s t).trans_lt (ENNReal.add_lt_top.2 ⟨hs.2, ht.2⟩)⟩

/-- Set-difference closure of `IsRectifiableSet`. -/
theorem IsRectifiableSet.sdiff {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {s : Set X} (hs : IsRectifiableSet k s) (t : Set X) : IsRectifiableSet k (s \ t) :=
  hs.mono Set.sdiff_subset

/-- Lipschitz-image closure of `IsRectifiableSet`: if `g` is `K`-Lipschitz on `s`, then `g '' s`
is `IsRectifiableSet k` with `μHE[k] (g '' s) ≤ K^k * μHE[k] s < ∞`. -/
theorem IsRectifiableSet.image_lipschitzOnWith {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {k : ℕ} {s : Set X}
    (hs : IsRectifiableSet k s) {g : X → Y} {K : ℝ≥0} (hg : LipschitzOnWith K g s) :
    IsRectifiableSet k (g '' s) := by
  refine ⟨hs.1.image hg, ?_⟩
  exact (hg.euclideanHausdorffMeasure_image_le k).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hs.2)

/-- Isometric-equivalence invariance of `IsRectifiableSet`. -/
@[simp]
theorem IsRectifiableSet.isometryEquiv_image_iff {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {k : ℕ} {s : Set X}
    (e : X ≃ᵢ Y) :
    IsRectifiableSet k (e '' s) ↔ IsRectifiableSet k s :=
  ⟨fun h ↦ e.symm_image_image s ▸
      h.image_lipschitzOnWith e.symm.isometry.lipschitzWith.lipschitzOnWith,
    fun h ↦ h.image_lipschitzOnWith e.isometry.lipschitzWith.lipschitzOnWith⟩

/-- Zero-dimensional characterization of `TauCeti.CountablyRectifiable`: a subset `s` of a metric
Borel space is countably `0`-rectifiable if and only if `s` is countable. -/
theorem countablyRectifiable_zero_iff_countable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} :
    TauCeti.CountablyRectifiable 0 s ↔ s.Countable := by
  constructor
  · intro hs
    rw [TauCeti.countablyRectifiable_iff] at hs
    obtain ⟨A, f, _, hnull⟩ := hs
    have hunion : (⋃ i, Set.range (f i)).Countable :=
      Set.countable_iUnion fun i ↦ Set.countable_range (f i)
    have hdiff : s \ ⋃ i, Set.range (f i) = ∅ := by
      by_contra hne
      have h1 : (1 : ℝ≥0∞) ≤ μHE[0] (s \ ⋃ i, Set.range (f i)) := by
        rw [Measure.euclideanHausdorffMeasure_zero]
        exact Measure.one_le_hausdorffMeasure_zero_of_nonempty (Set.nonempty_iff_ne_empty.2 hne)
      rw [hnull] at h1
      exact absurd h1 (by simp)
    exact hunion.mono fun x hx ↦
      by_contra fun hx' ↦ Set.notMem_empty x (hdiff ▸ ⟨hx, hx'⟩)
  · intro hs
    exact hs.countablyRectifiable

/-- Zero-dimensional characterization of `IsRectifiableSet`: a subset `s` of a metric Borel space
is `(ℋ^0, 0)`-rectifiable of finite measure if and only if `s` is finite. -/
theorem isRectifiableSet_zero_iff_finite {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} :
    IsRectifiableSet 0 s ↔ s.Finite := by
  rw [isRectifiableSet_iff, countablyRectifiable_zero_iff_countable,
    Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
    Measure.count_apply_lt_top]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.countable, h⟩⟩

/-- **Countable finite-Hausdorff-measure exhaustion (`σ`-finiteness)**: every countably
`k`-rectifiable subset `s` of a metric Borel space `X` is covered by a sequence `B : ℕ → Set X`
satisfying `∀ n, μHE[k] (B n) < ∞`. -/
theorem exists_countable_finite_hausdorff_cover_of_countablyRectifiable {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ} {s : Set X}
    (hs : TauCeti.CountablyRectifiable k s) :
    ∃ B : ℕ → Set X, s ⊆ ⋃ n, B n ∧ ∀ n, μHE[k] (B n) < ∞ := by
  -- Step 1: Extract a countable Lipschitz cover and isolate its `μHE[k]`-null remainder.
  rw [TauCeti.countablyRectifiable_iff] at hs
  obtain ⟨A, f, hf, hnull⟩ := hs
  let N : Set X := s \ ⋃ i, Set.range (f i)
  -- Step 2: Truncate each chart domain `A i` to closed balls `closedBall 0 r` of finite `μHE[k]`.
  let subPiece : ℕ × ℕ → Set X := fun p ↦
    f p.1 '' {u : A p.1 | (u : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall 0 (p.2 : ℝ)}
  have hsub_fin : ∀ p : ℕ × ℕ, μHE[k] (subPiece p) < ∞ := by
    intro p
    obtain ⟨K, hK⟩ := hf p.1
    let S : Set (A p.1) :=
      {u : A p.1 | (u : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall 0 (p.2 : ℝ)}
    have hlip_f : LipschitzOnWith K (f p.1) S := hK.lipschitzOnWith
    have hle1 : μHE[k] (f p.1 '' S) ≤ (K : ℝ≥0∞) ^ k * μHE[k] S :=
      hlip_f.euclideanHausdorffMeasure_image_le k
    have hle2 : μHE[k] S ≤ μHE[k] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (p.2 : ℝ)) := by
      have himg : ((↑) : A p.1 → EuclideanSpace ℝ (Fin k)) '' S ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (p.2 : ℝ) := by
        rintro _ ⟨u, hu, rfl⟩
        exact hu
      have hiso : μHE[k] (((↑) : A p.1 → EuclideanSpace ℝ (Fin k)) '' S) = μHE[k] S :=
        euclideanHausdorffMeasure_image_eq_of_dist_eq fun _ _ _ _ ↦ rfl
      rw [← hiso]
      exact measure_mono himg
    have hball_lt : μHE[k] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (p.2 : ℝ)) < ∞ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_closedBall_lt_top
    exact (hle1.trans (mul_le_mul_right hle2 _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hball_lt)
  -- Step 3: Re-index `{N} ∪ {subPiece p}` over `ℕ` via `Nat.pairEquiv`.
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun n ↦ Nat.casesOn n N fun m ↦ subPiece (e m), ?_, ?_⟩
  · intro x hx
    by_cases hxr : x ∈ ⋃ i, Set.range (f i)
    · obtain ⟨i, ⟨u, rfl⟩⟩ := Set.mem_iUnion.1 hxr
      obtain ⟨r, hr⟩ := exists_nat_ge ‖(u : EuclideanSpace ℝ (Fin k))‖
      refine Set.mem_iUnion.2 ⟨(e.symm (i, r)) + 1, ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hr, rfl⟩
    · exact Set.mem_iUnion.2 ⟨0, hx, hxr⟩
  · rintro (_ | m)
    · exact hnull ▸ ENNReal.zero_lt_top
    · exact hsub_fin (e m)

/-- Separation witness in `ℝ^k` (`k ≥ 1`): the unit ball is `IsRectifiableSet k`, whereas the
ambient space `Set.univ` is `CountablyRectifiable k` but not `IsRectifiableSet k`. -/
theorem isRectifiableSet_ball_and_not_univ {k : ℕ} (hk : 1 ≤ k) :
    IsRectifiableSet k (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
      TauCeti.CountablyRectifiable k (Set.univ : Set (EuclideanSpace ℝ (Fin k))) ∧
      ¬ IsRectifiableSet k (Set.univ : Set (EuclideanSpace ℝ (Fin k))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin k)) ?_
    rw [finrank_euclideanSpace_fin]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  refine ⟨⟨TauCeti.CountablyRectifiable.euclidean _, ?_⟩,
    TauCeti.CountablyRectifiable.euclidean _, fun huniv ↦ ?_⟩
  · rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact measure_ball_lt_top
  · have htop : μHE[k] (Set.univ : Set (EuclideanSpace ℝ (Fin k))) = ∞ := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_univ_of_isAddLeftInvariant volume
    exact huniv.measure_ne_top htop

end RectifiableSets

/-! ### Approximate tangent planes and Hausdorff density one on `IsRectifiableSet` -/

section ApproximateTangents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rectifiable density-one theorem**: every `μHE[k]`-null-measurable `(ℋ^k, k)`-rectifiable set
`M ⊆ E` of finite `μHE[k]` measure has Euclidean `k`-dimensional density `1` at `μHE[k]`-almost
every `x ∈ M`. -/
theorem IsRectifiableSet.ae_tendsto_hausdorff_density_one {k : ℕ} {M : Set E}
    (hM : IsRectifiableSet k M) (hMm : NullMeasurableSet M μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      Tendsto (fun r ↦ μHE[k] (M ∩ Metric.closedBall x r) /
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r))
        (𝓝[>] 0) (𝓝 1) := by
  have : IsFiniteMeasure (μHE[k].restrict M) := hM.isFiniteMeasure_restrict
  exact hM.1.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hMm

/-- **Existence and uniqueness of approximate tangent planes a.e.**: at `μHE[k]`-almost every point
`x` of a `μHE[k]`-null-measurable `IsRectifiableSet k M` (`M ⊆ E`), `approxTangentPlane k M x` is
the unique `k`-dimensional subspace `P ≤ E` satisfying `IsApproximateTangentPlaneAt k M x P`. -/
theorem IsRectifiableSet.ae_existsUnique_approximateTangentPlane {k : ℕ} {M : Set E}
    (hM : IsRectifiableSet k M) (hMm : NullMeasurableSet M μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      IsApproximateTangentPlaneAt k M x (approxTangentPlane k M x) ∧
        Module.finrank ℝ (approxTangentPlane k M x) = k ∧
        ∀ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P →
          P = approxTangentPlane k M x := by
  have : IsFiniteMeasure (μHE[k].restrict M) := hM.isFiniteMeasure_restrict
  filter_upwards [hM.1.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm] with x hx hxM
  obtain ⟨hP, huniq⟩ := hx hxM
  exact ⟨hP, (isApproximateTangentPlaneAt_iff.1 hP).1, huniq⟩

end ApproximateTangents

/-! ### Banach indicatrix and Federer's rectifiable area and coarea formulas -/

section AreaAndCoarea

/-- The *Banach indicatrix* (fiber multiplicity function) `𝒩(f|_s, y) ∈ [0, ∞]` of a map
`f : X → Y` restricted to `s ⊆ X` at `y ∈ Y`, defined as the extended cardinality
`(s ∩ f ⁻¹' {y}).encard` coerced to `ℝ≥0∞`. -/
def banachIndicatrix {X Y : Type*} (f : X → Y) (s : Set X) (y : Y) : ℝ≥0∞ :=
  ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)

/-- Definitional unfolding of `banachIndicatrix`. -/
theorem banachIndicatrix_def {X Y : Type*} (f : X → Y) (s : Set X) (y : Y) :
    banachIndicatrix f s y = ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  rfl

/-- The Banach indicatrix over the empty domain vanishes identically. -/
@[simp]
theorem banachIndicatrix_empty {X Y : Type*} (f : X → Y) (y : Y) :
    banachIndicatrix f (∅ : Set X) y = 0 := by
  simp [banachIndicatrix]

/-- `banachIndicatrix f s y = 0` if and only if `y ∉ f '' s`. -/
@[simp]
theorem banachIndicatrix_eq_zero_iff {X Y : Type*} {f : X → Y} {s : Set X} {y : Y} :
    banachIndicatrix f s y = 0 ↔ y ∉ f '' s := by
  rw [banachIndicatrix_def, ENat.toENNReal_eq_zero, Set.encard_eq_zero,
    Set.eq_empty_iff_forall_notMem]
  simp [Set.mem_image]

/-- When `f` is injective on `s`, `banachIndicatrix f s y` equals `(f '' s).indicator 1 y`. -/
theorem banachIndicatrix_eq_one_of_injOn {X Y : Type*} {f : X → Y} {s : Set X}
    (hinj : Set.InjOn f s) (y : Y) :
    banachIndicatrix f s y = (f '' s).indicator 1 y := by
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hxs, rfl⟩ := hy
    have hsub : s ∩ f ⁻¹' {f x} = {x} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨hzs, hfz⟩ ↦ hinj hzs hxs hfz, by rintro rfl; exact ⟨hxs, rfl⟩⟩
    rw [banachIndicatrix_def, hsub, Set.encard_singleton,
      Set.indicator_of_mem (Set.mem_image_of_mem f hxs)]
    simp
  · rw [Set.indicator_of_notMem hy]
    exact banachIndicatrix_eq_zero_iff.2 hy

/-- On any metric Borel space `X`, `banachIndicatrix f s y` equals `μHE[0] (s ∩ f ⁻¹' {y})`
whenever the fiber `s ∩ f ⁻¹' {y}` is Borel measurable. -/
theorem banachIndicatrix_eq_euclideanHausdorffMeasure_zero {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → Y} {s : Set X} {y : Y}
    (hm : MeasurableSet (s ∩ f ⁻¹' {y})) :
    banachIndicatrix f s y = μHE[0] (s ∩ f ⁻¹' {y}) := by
  rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
    Measure.count_apply hm, banachIndicatrix_def]

section EuclideanRectifiableCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Federer's Rectifiable Area Formula with Banach Indicatrix**: for every Borel measurable
`(ℋ^k, k)`-rectifiable set `M ⊆ E` of finite `μHE[k]` measure and every map `f : E → F` that is
Lipschitz on `M`, the integral of `approxTangentialJacobian k f M` over `M` equals the `μHE[k]`
integral of `banachIndicatrix f M`. -/
theorem IsRectifiableSet.lintegral_approxTangentialJacobian_eq_lintegral_banachIndicatrix
    {k : ℕ} {M : Set E} (hM : IsRectifiableSet k M) (hMm : MeasurableSet M) {f : E → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f M) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] =
      ∫⁻ y : F, banachIndicatrix f M y ∂μHE[k] := by
  have : IsFiniteMeasure (μHE[k].restrict M) := hM.isFiniteMeasure_restrict
  have h1 := lintegral_approxTangentialJacobian_mul_eq_lintegral_tsum_fiber (k := k) hMm hM.1 hf
    (g := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h1
  rw [h1]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.tsum_set_one, banachIndicatrix_def]

/-- **Injective Rectifiable Area Formula** on `IsRectifiableSet`: when `f` is `K`-Lipschitz and
injective on `M`, `μHE[k] (f '' M)` equals the integral of `approxTangentialJacobian k f M` over
`M`. -/
theorem IsRectifiableSet.euclideanHausdorffMeasure_image_eq_lintegral_approxTangentialJacobian
    {k : ℕ} {M : Set E} (hM : IsRectifiableSet k M) (hMm : MeasurableSet M) {f : E → F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f M) (hinj : Set.InjOn f M) :
    μHE[k] (f '' M) =
      ∫⁻ x in M, ENNReal.ofReal (approxTangentialJacobian k f M x) ∂μHE[k] := by
  have : IsFiniteMeasure (μHE[k].restrict M) := hM.isFiniteMeasure_restrict
  exact MeasureTheory.euclideanHausdorffMeasure_image_eq_lintegral_approxTangentialJacobian
    hMm hM.1 hf hinj

/-- **Federer's Rectifiable Coarea Formula** on `IsRectifiableSet`: for `finrank ℝ F ≤ k`, any
Borel measurable `IsRectifiableSet k M` (`M ⊆ E`), and any `K`-Lipschitz map `f : E → F` on `M`,
the integral of `approxTangentialCojacobian k f M` over `M` equals the Lebesgue integral over `F`
of the `(k - finrank ℝ F)`-dimensional Hausdorff measure of the fibers `M ∩ f ⁻¹' {y}`. -/
theorem IsRectifiableSet.lintegral_approxTangentialCojacobian_eq_lintegral_fiber
    {k : ℕ} (hdim : Module.finrank ℝ F ≤ k) {M : Set E} (hM : IsRectifiableSet k M)
    (hMm : MeasurableSet M) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∫⁻ x in M, ENNReal.ofReal (approxTangentialCojacobian k f M x) ∂μHE[k] =
      ∫⁻ y : F, μHE[k - Module.finrank ℝ F] (M ∩ f ⁻¹' {y}) ∂volume := by
  have : IsFiniteMeasure (μHE[k].restrict M) := hM.isFiniteMeasure_restrict
  exact lintegral_approxTangentialCojacobian_eq_lintegral_measure_fiber hdim hMm hM.1 hf

/-- **Rectifiable Coarea Slicing Theorem**: for `finrank ℝ F ≤ k`, any `IsRectifiableSet k M`
(`M ⊆ X`) and any `K`-Lipschitz map `f : X → F` on `M`, for Lebesgue-almost every `y : F` the
slice `M ∩ f ⁻¹' {y}` is `IsRectifiableSet (k - finrank ℝ F)` (both countably rectifiable and of
finite Hausdorff measure). -/
theorem IsRectifiableSet.ae_fiber_isRectifiableSet {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} (hdim : Module.finrank ℝ F ≤ k) {M : Set X} (hM : IsRectifiableSet k M)
    {f : X → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∀ᵐ y : F ∂volume, IsRectifiableSet (k - Module.finrank ℝ F) (M ∩ f ⁻¹' {y}) := by
  filter_upwards [hM.1.ae_fiber_countablyRectifiable hf hdim,
    TauCeti.CountablyRectifiable.ae_fiber_euclideanHausdorffMeasure_lt_top hf hdim hM.2] with
    y hrect hfin
  exact ⟨hrect, hfin⟩

/-- **Scalar Lipschitz Level-Set Coarea Formula**: for any `K`-Lipschitz scalar function `u : E → ℝ`
on a finite-dimensional Borel real inner product space `E` (`1 ≤ finrank ℝ E`) and any
`volume`-null-measurable subset `s ⊆ E`,
`∫⁻ x in s, ‖fderiv ℝ u x‖ₑ ∂volume = ∫⁻ t : ℝ, μHE[finrank ℝ E - 1] (s ∩ u ⁻¹' {t}) ∂volume`. -/
theorem lintegral_enorm_fderiv_eq_lintegral_fiber_hausdorff (hdim : 1 ≤ Module.finrank ℝ E)
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzWith K u) {s : Set E} (hs : NullMeasurableSet s volume) :
    ∫⁻ x in s, ‖fderiv ℝ u x‖ₑ ∂volume =
      ∫⁻ t : ℝ, μHE[Module.finrank ℝ E - 1] (s ∩ u ⁻¹' {t}) ∂volume := by
  have hdim_le : Module.finrank ℝ ℝ ≤ Module.finrank ℝ E := by simpa using hdim
  have hco := hu.lintegral_normDet_adjoint_fderiv_eq_lintegral_euclideanHausdorffMeasure_fiber
    hdim_le hs
  have hlhs : ∫⁻ x in s, ‖fderiv ℝ u x‖ₑ ∂volume =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ u x).adjoint.normDet ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm]
  have hrhs : Module.finrank ℝ E - Module.finrank ℝ ℝ = Module.finrank ℝ E - 1 := by simp
  rw [hlhs, hco, hrhs]

/-- **Sharpness of injectivity in the unweighted area formula**: for the `1`-Lipschitz folding map
`f = abs : ℝ → ℝ` on `s = Set.Icc (-1) 1`, the Banach indicatrix integral equals `2`, whereas
`volume (f '' s) = 1 < 2`. -/
theorem lintegral_banachIndicatrix_abs_Icc_gt_measure_image :
    let s : Set ℝ := Set.Icc (-1) 1
    (∫⁻ y : ℝ, banachIndicatrix abs s y ∂volume) = 2 ∧
      volume (abs '' s) = 1 ∧
      volume (abs '' s) < ∫⁻ y : ℝ, banachIndicatrix abs s y ∂volume := by
  intro s
  -- Step 1: Identify `abs '' [-1, 1] = [0, 1]` and its Lebesgue measure `1`.
  have himg : abs '' s = Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [s, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨abs_nonneg x, abs_le.2 ⟨hx1, hx2⟩⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨y, ⟨by linarith, hy1⟩, abs_of_nonneg hy0⟩
  have hvol_img : volume (abs '' s) = 1 := by
    rw [himg, Real.volume_Icc]
    norm_num
  -- Step 2: Evaluate `banachIndicatrix abs s y = 2` a.e. on `(0, 1)` and `0` outside `[0, 1]`.
  have hae_ind : (fun y : ℝ ↦ banachIndicatrix abs s y) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
    have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
      ({(0 : ℝ), 1} : Set ℝ).toFinite.measure_zero volume
    filter_upwards [compl_mem_ae_iff.2 hnull] with y hy
    change y ∉ ({(0 : ℝ), 1} : Set ℝ) at hy
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    rcases hy with ⟨hy0, hy1⟩
    by_cases hyIoo : y ∈ Set.Ioo (0 : ℝ) 1
    · rcases hyIoo with ⟨hy_pos, hy_lt⟩
      have hpair : s ∩ abs ⁻¹' {y} = {y, -y} := by
        ext x
        simp only [s, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨_, hxy⟩
          exact abs_eq hy_pos.le |>.1 hxy
        · rintro (rfl | rfl)
          · exact ⟨⟨by linarith, hy_lt.le⟩, abs_of_pos hy_pos⟩
          · exact ⟨⟨by linarith, by linarith⟩, by rw [abs_neg, abs_of_pos hy_pos]⟩
      have hne : y ≠ -y := by linarith
      rw [banachIndicatrix_def, hpair, Set.encard_pair hne,
        Set.indicator_of_mem (Set.mem_Ioo.2 ⟨hy_pos, hy_lt⟩)]
      norm_num
    · rw [Set.indicator_of_notMem hyIoo]
      refine banachIndicatrix_eq_zero_iff.2 ?_
      rw [himg]
      rintro ⟨hy_nn, hy_le⟩
      exact hyIoo ⟨lt_of_le_of_ne hy_nn (Ne.symm hy0), lt_of_le_of_ne hy_le hy1⟩
  -- Step 3: Integrate the Banach indicatrix to `2` and contrast with `volume (abs '' s) = 1`.
  have hlint : (∫⁻ y : ℝ, banachIndicatrix abs s y ∂volume) = 2 := by
    rw [lintegral_congr_ae hae_ind, lintegral_indicator isOpen_Ioo.measurableSet]
    simp [Real.volume_Ioo]
  exact ⟨hlint, hvol_img, by rw [hvol_img, hlint]; norm_num⟩

end EuclideanRectifiableCalculus

end AreaAndCoarea

/-! ### Besicovitch and Vitali covering and Radon-measure differentiation -/

section CoveringAndDifferentiation

/-- Dimensional upper bound on the Besicovitch satellite multiplicity constant of any
finite-dimensional real normed space `E`: `Besicovitch.multiplicity E ≤ 5 ^ finrank ℝ E`. -/
theorem besicovitch_multiplicity_le_five_pow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Besicovitch.multiplicity E ≤ 5 ^ Module.finrank ℝ E :=
  Besicovitch.multiplicity_le

/-- **Vitali `5r`-Enlargement Covering Lemma** on any pseudo-metric space: every bounded-radius
closed-ball family `(closedBall (x a) (r a))_{a ∈ t}` admits a pairwise disjoint subfamily `u ⊆ t`
whose `5`-fold enlargements cover every ball in the original family. -/
theorem exists_vitali_disjoint_closedBall_enlargement {α ι : Type*} [PseudoMetricSpace α]
    (t : Set ι) (x : ι → α) (r : ι → ℝ) {R : ℝ} (hr : ∀ a ∈ t, r a ≤ R) :
    ∃ u ⊆ t, (u.PairwiseDisjoint fun a ↦ Metric.closedBall (x a) (r a)) ∧
      ∀ a ∈ t, ∃ b ∈ u, Metric.closedBall (x a) (r a) ⊆ Metric.closedBall (x b) (5 * r b) :=
  Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t x r R hr 5 (by norm_num)

/-- **Besicovitch–Vitali Disjoint Closed-Ball Exhaustion Theorem** on any finite-dimensional real
normed Borel space `E`: for any `SFinite` Borel measure `μ`, subset `s ⊆ E`, fine radius set-valued
map `f : E → Set ℝ` (`∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty`), and upper radius bound
`R : E → ℝ` (`∀ x ∈ s, 0 < R x`), there exist a countable set `t ⊆ s` and radii `r : E → ℝ` such
that the closed balls `closedBall x (r x)` (`x ∈ t`) are pairwise disjoint, satisfy
`r x ∈ f x ∩ Ioo 0 (R x)`, and exhaust `s` up to `μ`-measure zero. -/
theorem exists_besicovitch_disjoint_closedBall_exhaustion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] (f : E → Set ℝ) (s : Set E)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty) (R : E → ℝ) (hR : ∀ x ∈ s, 0 < R x) :
    ∃ (t : Set E) (r : E → ℝ), t.Countable ∧ t ⊆ s ∧
      (∀ x ∈ t, r x ∈ f x ∩ Set.Ioo 0 (R x)) ∧
      (t.PairwiseDisjoint fun x ↦ Metric.closedBall x (r x)) ∧
      μ (s \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0 := by
  obtain ⟨t, r, hc, hts, hrf, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f s hf R hR
  exact ⟨t, r, hc, hts, hrf, hdisj, hnull⟩

/-- **Besicovitch Radon–Nikodym Differentiation and Lebesgue Density Theorem** on any
finite-dimensional real normed Borel space `E`: for locally finite Borel measures `ρ, μ` on `E`
and any Borel set `s ⊆ E`, symmetric closed-ball ratios `ρ(B̄(x, r)) / μ(B̄(x, r))` converge
`μ`-a.e. to `(ρ.rnDeriv μ) x`, and `μ(s ∩ B̄(x, r)) / μ(B̄(x, r))` converges `μ`-a.e. to
`s.indicator 1 x`. -/
theorem ae_tendsto_closedBall_rnDeriv_and_density {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ μ : Measure E) [IsLocallyFiniteMeasure ρ] [IsLocallyFiniteMeasure μ] {s : Set E}
    (hs : MeasurableSet s) :
    (∀ᵐ x ∂μ, Tendsto (fun r ↦ ρ (Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (ρ.rnDeriv μ x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun r ↦ μ (s ∩ Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (s.indicator (1 : E → ℝ≥0∞) x))) :=
  ⟨Besicovitch.ae_tendsto_rnDeriv ρ μ,
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hs⟩

/-- **Sharpness of the fine-radius hypothesis in Besicovitch–Vitali exhaustion**: on `ℝ`, taking
`s = Set.Ioo 0 1`, non-fine allowed radii `f _ = {2}` (which violates `(f x ∩ Ioo 0 δ).Nonempty`
for `δ ≤ 2`), and upper radius cap `R _ = 1`, no subfamily `t ⊆ s` with `r x ∈ f x ∩ Ioo 0 (R x)`
exhausts `s` up to Lebesgue measure zero. -/
theorem exists_non_fine_closedBall_not_exhausting :
    let s : Set ℝ := Set.Ioo 0 1
    let f : ℝ → Set ℝ := fun _ ↦ {2}
    let R : ℝ → ℝ := fun _ ↦ 1
    (∀ x ∈ s, (f x).Nonempty ∧ 0 < R x) ∧
      ¬ ∃ (t : Set ℝ) (r : ℝ → ℝ), t ⊆ s ∧
        (∀ x ∈ t, r x ∈ f x ∩ Set.Ioo 0 (R x)) ∧
        volume (s \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0 := by
  refine ⟨fun _ _ ↦ ⟨Set.singleton_nonempty 2, zero_lt_one⟩, ?_⟩
  rintro ⟨t, r, _, hr, hnull⟩
  have ht_empty : t = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxt
    obtain ⟨h2, _, hlt1⟩ := hr x hxt
    rw [Set.mem_singleton_iff] at h2
    linarith
  subst ht_empty
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty,
    Real.volume_Ioo] at hnull
  norm_num at hnull

end CoveringAndDifferentiation

end PaperLib.MeasureTheory
