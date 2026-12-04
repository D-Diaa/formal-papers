module

public import PaperLib.MeasureTheory.Measure.Prevalence.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Finite-Dimensional Haar Equivalence, Subspace Probes, and Euclidean Examples

This module establishes the finite-dimensional Haar and Lebesgue characterizations of shyness and
prevalence, the subspace-probe countability criterion in arbitrary real normed spaces, and concrete
examples on Euclidean spaces `EuclideanSpace ℝ (Fin n)`.

In any finite-dimensional real normed space equipped with an additive Haar measure `μ` (in
particular, `volume` on `ℝ` or `EuclideanSpace ℝ (Fin n)`), a subset is shy if and only if it has
`μ`-measure zero, and prevalent if and only if its complement has `μ`-measure zero. In arbitrary
(possibly infinite-dimensional) real normed spaces, any Borel set whose intersection with every
affine translate of a positive-dimensional finite-dimensional subspace is countable is shy.

## Main results

- `PaperLib.MeasureTheory.isShy_iff_addHaar_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalent_iff_addHaar_compl_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalent_iff_ae_addHaar`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_addHaar_diff_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_ae_restrict_addHaar`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_addHaar_inter_eq`: equivalence of shyness, prevalence,
  and relative prevalence with additive Haar nullity on finite-dimensional real normed spaces.
- `PaperLib.MeasureTheory.isShy_iff_volume_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalent_iff_volume_compl_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalent_iff_ae_volume`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_volume_diff_eq_zero`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_ae_restrict_volume`,
  `PaperLib.MeasureTheory.isPrevalentIn_iff_volume_inter_eq`: canonical `volume` specializations
  for finite-dimensional measure spaces whose `volume` is an additive Haar measure (including `ℝ`
  and `EuclideanSpace ℝ (Fin n)`).
- `PaperLib.MeasureTheory.isShy_of_countable_inter_vadd_submodule`,
  `PaperLib.MeasureTheory.isShy_of_countable_inter_vadd_submodule_of_finite`,
  `PaperLib.MeasureTheory.isShy_of_subset_measurable_of_countable_inter_vadd_submodule`,
  `PaperLib.MeasureTheory.isShy_of_countable_inter_add_submodule`,
  `PaperLib.MeasureTheory.isPrevalent_of_countable_compl_inter_vadd_submodule`: subspace-probe
  countability criterion in arbitrary real normed spaces.
- `PaperLib.MeasureTheory.isShy_ratLattice_euclideanSpace`,
  `PaperLib.MeasureTheory.isPrevalent_compl_ratLattice_euclideanSpace`,
  `PaperLib.MeasureTheory.dense_compl_ratLattice_euclideanSpace`,
  `PaperLib.MeasureTheory.not_isShy_ratLattice_euclideanSpace_zero`,
  `PaperLib.MeasureTheory.isShy_coordHyperplane_euclideanSpace`,
  `PaperLib.MeasureTheory.isPrevalent_coordNeZero_euclideanSpace`,
  `PaperLib.MeasureTheory.dense_coordNeZero_euclideanSpace`,
  `PaperLib.MeasureTheory.not_isShy_ball_euclideanSpace`: Euclidean examples and sharpness on
  `EuclideanSpace ℝ (Fin n)`.

## References

- J. P. R. Christensen, *On sets of Haar measure zero in abelian Polish groups*, Israel J. Math.
  13 (1972), 255–260, DOI `10.1007/bf02762799`.
- B. R. Hunt, T. Sauer, J. A. Yorke, *Prevalence: a translation-invariant "almost every" on
  infinite-dimensional spaces*, Bull. Amer. Math. Soc. 27 (1992), 217–238,
  DOI `10.1090/s0273-0979-1992-00328-2`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`.
- D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, Springer New York, 2013,
  DOI `10.1007/978-1-4614-6956-8`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Finite-Dimensional Haar and Lebesgue Equivalence -/

section FiniteDimensionalHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite-dimensional Haar equivalence (shyness)**: on a finite-dimensional real normed Borel
space equipped with an additive Haar measure `μ`, a subset `W` is shy if and only if `μ W = 0`. -/
theorem isShy_iff_addHaar_eq_zero {W : Set E} (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsShy W ↔ μ W = 0 := by
  constructor
  · intro hW
    rcases isShy_iff.mp hW with ⟨B, hBm, hWB, ν, hν⟩
    rw [witnessesShyness_iff_preimage_add_right, isCompactTransverseMeasure_iff] at hν
    rcases hν with ⟨⟨hν_fin, hν_ne, _⟩, hν_zero⟩
    let S : Set (E × E) := (fun p : E × E ↦ p.1 + p.2) ⁻¹' B
    have hS : MeasurableSet S := continuous_add.measurable hBm
    let f : E × E → ℝ≥0∞ := S.indicator 1
    have hswap : ∫⁻ x, ∫⁻ v, f (x, v) ∂μ ∂ν = ∫⁻ v, ∫⁻ x, f (x, v) ∂ν ∂μ := by
      refine lintegral_lintegral_swap ?_
      change AEMeasurable f (ν.prod μ)
      exact (measurable_const.indicator hS).aemeasurable
    have hlhs : ∫⁻ x, ∫⁻ v, f (x, v) ∂μ ∂ν = μ B * ν Set.univ := by
      have hinner (x : E) : ∫⁻ v, f (x, v) ∂μ = μ B := by
        have hind : (fun v : E ↦ f (x, v)) = ((x + ·) ⁻¹' B).indicator 1 := rfl
        rw [hind, lintegral_indicator_one (measurable_const_add x hBm), measure_preimage_add]
      simp_rw [hinner, lintegral_const]
    have hrhs : ∫⁻ v, ∫⁻ x, f (x, v) ∂ν ∂μ = 0 := by
      have hinner (v : E) : ∫⁻ x, f (x, v) ∂ν = 0 := by
        have hind : (fun x : E ↦ f (x, v)) = ((· + v) ⁻¹' B).indicator 1 := rfl
        rw [hind, lintegral_indicator_one (measurable_add_const v hBm), hν_zero v]
      simp_rw [hinner, lintegral_zero]
    have hmul : μ B * ν Set.univ = 0 := hlhs.symm.trans (hswap.trans hrhs)
    have hν_univ_ne : ν Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hν_ne
    have hμB : μ B = 0 := (mul_eq_zero.mp hmul).resolve_right hν_univ_ne
    exact measure_mono_null hWB hμB
  · intro hW
    let B : Set E := toMeasurable μ W
    have hBm : MeasurableSet B := measurableSet_toMeasurable μ W
    have hWB : W ⊆ B := subset_toMeasurable μ W
    have hμB : μ B = 0 := by simpa [B] using hW
    let K : Set E := Metric.closedBall 0 1
    have hK_comp : IsCompact K := isCompact_closedBall 0 1
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    have hK_pos : 0 < μ K :=
      (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    let ν : Measure E := μ.restrict K
    have hν_fin : IsFiniteMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
    have hν_ne : ν ≠ 0 := by
      intro h0
      have hu : ν Set.univ = 0 := by simp [h0]
      rw [Measure.restrict_apply_univ] at hu
      exact hK_pos.ne' hu
    have hν_Kc : ν Kᶜ = 0 := by
      rw [Measure.restrict_apply hK_meas.compl, compl_inter_self, measure_empty]
    refine isShy_iff.mpr ⟨B, hBm, hWB, ν,
      witnessesShyness_iff.mpr
        ⟨isCompactTransverseMeasure_iff.mpr ⟨hν_fin, hν_ne, K, hK_comp, hν_Kc⟩, fun v ↦ ?_⟩⟩
    have htrans : μ ((v + ·) '' B) = 0 := by
      rw [Set.image_add_left, measure_preimage_add μ (-v) B, hμB]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le K _).trans htrans.le)

/-- **Finite-dimensional Haar equivalence (prevalence)**: on a finite-dimensional real normed
Borel space equipped with an additive Haar measure `μ`, `W` is prevalent if and only if
`μ Wᶜ = 0`. -/
theorem isPrevalent_iff_addHaar_compl_eq_zero {W : Set E} (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsPrevalent W ↔ μ Wᶜ = 0 := by
  rw [isPrevalent_iff, isShy_iff_addHaar_eq_zero μ]

/-- **Finite-dimensional Haar equivalence (almost everywhere)**: on a finite-dimensional real
normed Borel space equipped with an additive Haar measure `μ`, `W` is prevalent if and only if
`x ∈ W` for `μ`-almost every `x`. -/
theorem isPrevalent_iff_ae_addHaar {W : Set E} (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsPrevalent W ↔ ∀ᵐ x ∂μ, x ∈ W := by
  rw [isPrevalent_iff_addHaar_compl_eq_zero μ, ae_iff]
  rfl

/-- **Finite-dimensional Haar equivalence (relative prevalence)**: on a finite-dimensional real
normed Borel space equipped with an additive Haar measure `μ`, `W` is prevalent in `A` if and only
if `μ (A \ W) = 0`. -/
theorem isPrevalentIn_iff_addHaar_diff_eq_zero {W A : Set E} (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    IsPrevalentIn W A ↔ μ (A \ W) = 0 := by
  rw [isPrevalentIn_iff, isShy_iff_addHaar_eq_zero μ]

/-- **Finite-dimensional Haar equivalence (restricted almost everywhere)**: for a measurable
ambient set `A`, `W` is prevalent in `A` if and only if `x ∈ W` for `(μ.restrict A)`-almost every
`x`. -/
theorem isPrevalentIn_iff_ae_restrict_addHaar {W A : Set E} (μ : Measure E) [μ.IsAddHaarMeasure]
    (hA : MeasurableSet A) :
    IsPrevalentIn W A ↔ ∀ᵐ x ∂(μ.restrict A), x ∈ W := by
  rw [isPrevalentIn_iff_addHaar_diff_eq_zero μ, ae_iff, Measure.restrict_apply' hA]
  have heq : {x | x ∉ W} ∩ A = A \ W := by
    ext x
    simp [and_comm]
  rw [heq]

/-- **Finite-dimensional Haar equivalence (finite-measure intersection)**: for measurable sets
`A` and `W` with `μ A ≠ ⊤`, `W` is prevalent in `A` if and only if `μ (A ∩ W) = μ A`. -/
theorem isPrevalentIn_iff_addHaar_inter_eq {W A : Set E} (μ : Measure E) [μ.IsAddHaarMeasure]
    (hA : MeasurableSet A) (hW : MeasurableSet W) (hfin : μ A ≠ ⊤) :
    IsPrevalentIn W A ↔ μ (A ∩ W) = μ A := by
  rw [isPrevalentIn_iff_ae_restrict_addHaar μ hA, ae_iff]
  have hsum : (μ.restrict A) W + (μ.restrict A) Wᶜ = (μ.restrict A) Set.univ :=
    measure_add_measure_compl hW
  rw [Measure.restrict_apply' hA, Measure.restrict_apply' hA, Measure.restrict_apply' hA,
    Set.univ_inter, Set.inter_comm W A] at hsum
  have hcompl : (μ.restrict A) {x | x ∉ W} = μ (Wᶜ ∩ A) := Measure.restrict_apply' hA
  rw [hcompl]
  constructor
  · intro h0
    rw [h0, add_zero] at hsum
    exact hsum
  · intro heq
    rw [heq] at hsum
    calc
      μ (Wᶜ ∩ A) = μ A + μ (Wᶜ ∩ A) - μ A := (ENNReal.add_sub_cancel_left hfin).symm
      _ = μ A - μ A := by rw [hsum]
      _ = 0 := tsub_self _

end FiniteDimensionalHaar

section FiniteDimensionalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure (in particular `ℝ` and `EuclideanSpace ℝ (Fin n)`), `W` is shy if and only if
`volume W = 0`. -/
theorem isShy_iff_volume_eq_zero {W : Set E} : IsShy W ↔ volume W = 0 :=
  isShy_iff_addHaar_eq_zero volume

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure, `W` is prevalent if and only if `volume Wᶜ = 0`. -/
theorem isPrevalent_iff_volume_compl_eq_zero {W : Set E} : IsPrevalent W ↔ volume Wᶜ = 0 :=
  isPrevalent_iff_addHaar_compl_eq_zero volume

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure, `W` is prevalent if and only if `x ∈ W` for `volume`-almost every `x`. -/
theorem isPrevalent_iff_ae_volume {W : Set E} : IsPrevalent W ↔ ∀ᵐ x, x ∈ W :=
  isPrevalent_iff_ae_addHaar volume

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure, `W` is prevalent in `A` if and only if `volume (A \ W) = 0`. -/
theorem isPrevalentIn_iff_volume_diff_eq_zero {W A : Set E} :
    IsPrevalentIn W A ↔ volume (A \ W) = 0 :=
  isPrevalentIn_iff_addHaar_diff_eq_zero volume

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure, for a measurable ambient set `A`, `W` is prevalent in `A` if and only if `x ∈ W` for
`(volume.restrict A)`-almost every `x`. -/
theorem isPrevalentIn_iff_ae_restrict_volume {W A : Set E} (hA : MeasurableSet A) :
    IsPrevalentIn W A ↔ ∀ᵐ x ∂(volume.restrict A), x ∈ W :=
  isPrevalentIn_iff_ae_restrict_addHaar volume hA

/-- On a finite-dimensional real normed Borel space whose canonical `volume` is an additive Haar
measure, for measurable sets `A` and `W` with `volume A ≠ ⊤`, `W` is prevalent in `A` if and only
if `volume (A ∩ W) = volume A`. -/
theorem isPrevalentIn_iff_volume_inter_eq {W A : Set E} (hA : MeasurableSet A)
    (hW : MeasurableSet W) (hfin : volume A ≠ ⊤) :
    IsPrevalentIn W A ↔ volume (A ∩ W) = volume A :=
  isPrevalentIn_iff_addHaar_inter_eq volume hA hW hfin

end FiniteDimensionalVolume

/-! ### Section 2: Subspace-Probe Countability Criterion for Shyness -/

section SubspaceProbe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Subspace-probe countability criterion for shyness**: in any real normed Borel space `E`
(finite- or infinite-dimensional), if `P ≤ E` is a finite-dimensional real linear subspace with
`1 ≤ Module.finrank ℝ P` and `W` is a Borel set whose intersection with every affine translate
`(v + ·) '' (P : Set E)` is countable, then `W` is shy. -/
theorem isShy_of_countable_inter_vadd_submodule {P : Submodule ℝ E} [FiniteDimensional ℝ P]
    (hP : 1 ≤ Module.finrank ℝ P) {W : Set E} (hW : MeasurableSet W)
    (hslice : ∀ v : E, (W ∩ ((v + ·) '' (P : Set E))).Countable) : IsShy W := by
  have hP_pos : 0 < Module.finrank ℝ P := Nat.lt_of_lt_of_le Nat.zero_lt_one hP
  have hP_nontriv : Nontrivial P := Module.finrank_pos_iff.mp hP_pos
  let μP : Measure P := Measure.addHaar
  let D_P : Set P := Metric.closedBall 0 1
  have hD_comp : IsCompact D_P := isCompact_closedBall 0 1
  have hD_meas : MeasurableSet D_P := measurableSet_closedBall
  have hD_pos : 0 < μP D_P :=
    (Metric.isOpen_ball.measure_pos μP ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  let μ : Measure E := (μP.restrict D_P).map (Subtype.val : P → E)
  have hι_meas : Measurable (Subtype.val : P → E) := continuous_subtype_val.measurable
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hι_meas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact hD_comp.measure_lt_top
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by simp [h0]
    rw [Measure.map_apply hι_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at hu
    exact hD_pos.ne' hu
  let K : Set E := Subtype.val '' D_P
  have hK_comp : IsCompact K := hD_comp.image continuous_subtype_val
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hμ_Kc : μ Kᶜ = 0 := by
    have hdisj : (Subtype.val : P → E) ⁻¹' Kᶜ ∩ D_P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hpK, hpD⟩ ↦ hpK ⟨p, hpD, rfl⟩
    rw [Measure.map_apply hι_meas hK_meas.compl, Measure.restrict_apply' hD_meas, hdisj,
      measure_empty]
  refine (isShy_iff_of_measurableSet hW).mpr
    ⟨μ, witnessesShyness_iff.mpr
      ⟨isCompactTransverseMeasure_iff.mpr ⟨hμ_fin, hμ_ne, K, hK_comp, hμ_Kc⟩, fun v ↦ ?_⟩⟩
  have hvW_meas : MeasurableSet ((v + ·) '' W) := by
    rw [Set.image_add_left]
    exact measurable_const_add (-v) hW
  rw [Measure.map_apply hι_meas hvW_meas]
  let S_v : Set P := Subtype.val ⁻¹' ((v + ·) '' W)
  have himg : (Subtype.val : P → E) '' S_v = (v + ·) '' (W ∩ ((-v + ·) '' (P : Set E))) := by
    ext y
    simp only [S_v, Set.mem_image, Set.mem_preimage, SetLike.mem_coe, Set.mem_inter_iff]
    constructor
    · rintro ⟨p, ⟨w, hwW, hvw⟩, rfl⟩
      refine ⟨w, ⟨hwW, p.1, p.2, ?_⟩, hvw⟩
      rw [← hvw, neg_add_cancel_left]
    · rintro ⟨w, ⟨hwW, u, huP, hvu⟩, rfl⟩
      refine ⟨⟨v + w, ?_⟩, ⟨w, hwW, rfl⟩, rfl⟩
      have heq : v + w = u := by
        rw [← hvu, add_neg_cancel_left]
      rwa [heq]
  have himg_cnt : ((Subtype.val : P → E) '' S_v).Countable := by
    rw [himg]
    exact (hslice (-v)).image (v + ·)
  have hSv_cnt : S_v.Countable :=
    countable_of_injective_of_countable_image Subtype.val_injective.injOn himg_cnt
  have hμSv : μP S_v = 0 := hSv_cnt.measure_zero μP
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le D_P _).trans hμSv.le)

/-- Variant of `PaperLib.MeasureTheory.isShy_of_countable_inter_vadd_submodule` taking
`Module.Finite ℝ P` as an explicit hypothesis. -/
theorem isShy_of_countable_inter_vadd_submodule_of_finite {P : Submodule ℝ E}
    (hP_fin : Module.Finite ℝ P) (hP : 1 ≤ Module.finrank ℝ P) {W : Set E}
    (hW : MeasurableSet W) (hslice : ∀ v : E, (W ∩ ((v + ·) '' (P : Set E))).Countable) :
    IsShy W :=
  @isShy_of_countable_inter_vadd_submodule E _ _ _ _ P hP_fin hP W hW hslice

/-- Subsets of a Borel set `B` having countable intersection with every affine translate of a
positive-dimensional finite-dimensional subspace `P ≤ E` are shy. -/
theorem isShy_of_subset_measurable_of_countable_inter_vadd_submodule {P : Submodule ℝ E}
    [FiniteDimensional ℝ P] (hP : 1 ≤ Module.finrank ℝ P) {W B : Set E} (hWB : W ⊆ B)
    (hB : MeasurableSet B) (hslice : ∀ v : E, (B ∩ ((v + ·) '' (P : Set E))).Countable) :
    IsShy W :=
  (isShy_of_countable_inter_vadd_submodule hP hB hslice).mono hWB

/-- Right-translation variant of
`PaperLib.MeasureTheory.isShy_of_countable_inter_vadd_submodule`. -/
theorem isShy_of_countable_inter_add_submodule {P : Submodule ℝ E} [FiniteDimensional ℝ P]
    (hP : 1 ≤ Module.finrank ℝ P) {W : Set E} (hW : MeasurableSet W)
    (hslice : ∀ v : E, (W ∩ ((· + v) '' (P : Set E))).Countable) : IsShy W := by
  refine isShy_of_countable_inter_vadd_submodule hP hW fun v ↦ ?_
  simpa [add_comm] using hslice v

/-- A Borel set `W` in a real normed Borel space is prevalent whenever its complement `Wᶜ` meets
every affine translate of a positive-dimensional finite-dimensional subspace `P ≤ E` in an at most
countable set. -/
theorem isPrevalent_of_countable_compl_inter_vadd_submodule {P : Submodule ℝ E}
    [FiniteDimensional ℝ P] (hP : 1 ≤ Module.finrank ℝ P) {W : Set E} (hW : MeasurableSet W)
    (hslice : ∀ v : E, (Wᶜ ∩ ((v + ·) '' (P : Set E))).Countable) : IsPrevalent W := by
  rw [isPrevalent_iff]
  exact isShy_of_countable_inter_vadd_submodule hP hW.compl hslice

end SubspaceProbe

/-! ### Section 3: Euclidean Examples on `EuclideanSpace ℝ (Fin n)` -/

section EuclideanExamples

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, the rational lattice
`{x | ∀ i, ∃ q : ℚ, x i = q}` is shy. -/
theorem isShy_ratLattice_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    IsShy {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, x i = q} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let W : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, ∃ q : ℚ, x i = q}
  let φ : (Fin n → ℚ) → EuclideanSpace ℝ (Fin n) := fun q ↦ WithLp.toLp 2 (fun i ↦ (q i : ℝ))
  have hW_sub : W ⊆ Set.range φ := by
    intro x hx
    choose q hq using hx
    refine ⟨q, ?_⟩
    ext i
    simp [φ, (hq i).symm]
  have hW_cnt : W.Countable := (Set.countable_range φ).mono hW_sub
  rw [isShy_iff_volume_eq_zero]
  exact hW_cnt.measure_zero volume

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, the complement of the rational lattice is
prevalent. -/
theorem isPrevalent_compl_ratLattice_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    IsPrevalent ({x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, x i = q}ᶜ) := by
  rw [isPrevalent_iff, compl_compl]
  exact isShy_ratLattice_euclideanSpace hn

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, the complement of the rational lattice is dense. -/
theorem dense_compl_ratLattice_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Dense ({x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, x i = q}ᶜ) :=
  (isPrevalent_compl_ratLattice_euclideanSpace hn).dense

/-- Sharpness of `1 ≤ n`: on `EuclideanSpace ℝ (Fin 0)` (which is a singleton `{0}`), the
rational lattice equals `Set.univ` and is not shy. -/
theorem not_isShy_ratLattice_euclideanSpace_zero :
    ¬ IsShy {x : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, ∃ q : ℚ, x i = q} := by
  have heq : {x : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, ∃ q : ℚ, x i = q} = Set.univ := by
    ext x
    simp
  rw [heq]
  exact not_isShy_univ

/-- On `EuclideanSpace ℝ (Fin n)`, every coordinate hyperplane `{x | x i = 0}` is shy. -/
theorem isShy_coordHyperplane_euclideanSpace {n : ℕ} (i : Fin n) :
    IsShy {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | x i = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [ha, hb]
      smul_mem' := fun c {x} hx ↦ by
        dsimp only [Set.mem_ofPred_eq] at hx ⊢
        simp [hx] }
  have hV_closed : IsClosed (V : Set (EuclideanSpace ℝ (Fin n))) :=
    isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hmem : (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) ∈ V :=
      htop ▸ Submodule.mem_top
    change (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) i = 0 at hmem
    simp at hmem
  exact isShy_submodule_of_isClosed_of_ne_top V hV_closed hV_ne_top

/-- On `EuclideanSpace ℝ (Fin n)`, the complement `{x | x i ≠ 0}` of every coordinate hyperplane is
prevalent. -/
theorem isPrevalent_coordNeZero_euclideanSpace {n : ℕ} (i : Fin n) :
    IsPrevalent {x : EuclideanSpace ℝ (Fin n) | x i ≠ 0} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | x i ≠ 0}ᶜ =
      {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
    ext x
    simp
  rw [isPrevalent_iff, heq]
  exact isShy_coordHyperplane_euclideanSpace i

/-- On `EuclideanSpace ℝ (Fin n)`, the complement `{x | x i ≠ 0}` of every coordinate hyperplane is
dense. -/
theorem dense_coordNeZero_euclideanSpace {n : ℕ} (i : Fin n) :
    Dense {x : EuclideanSpace ℝ (Fin n) | x i ≠ 0} :=
  (isPrevalent_coordNeZero_euclideanSpace i).dense

/-- On `EuclideanSpace ℝ (Fin n)`, no open ball `Metric.ball x r` with `r > 0` is shy. -/
theorem not_isShy_ball_euclideanSpace {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : ¬ IsShy (Metric.ball x r) :=
  not_isShy_of_isOpen Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)

end EuclideanExamples

end PaperLib.MeasureTheory
