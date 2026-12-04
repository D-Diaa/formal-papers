module

public import PaperLib.MeasureTheory.Geometric.PatternAvoidance.Universal

import Mathlib.Data.Int.Log

/-!
# Compact Reduction, Closure Stability, and Erdős Points for Measure-Universal Sets

Reusable infrastructure extending `PaperLib.MeasureTheory.IsUniversalInMeasure` and
`PaperLib.MeasureTheory.ErdosSimilarityConjecture` (from
`PaperLib.MeasureTheory.Geometric.PatternAvoidance.Universal`) with compact/Borel reductions,
Svetic's closure lemma, sequential reformulation, and the theory of Erdős points.

## Main definitions

* `PaperLib.MeasureTheory.erdosPoints`: points `x ∈ K` avoiding nontrivial affine copies
  `x + δ * a` of `A` inside `K`.
* `PaperLib.MeasureTheory.affineCopyParams`: parameter pairs `(x, δ)` (`δ ≠ 0`) with
  `x + δ * A ⊆ K`.
* `PaperLib.MeasureTheory.affineCopyBand`: dyadic-scale parameter bands `ℱ_j` of
  `affineCopyParams K A`.
* `PaperLib.MeasureTheory.affineCopyCenters`: translation basepoints `x ∈ K` of nontrivial affine
  copies of `A` inside `K`.

## Main results

* `PaperLib.MeasureTheory.isUniversalInMeasure_iff_measurableSet`,
  `PaperLib.MeasureTheory.isUniversalInMeasure_iff_isCompact`: reduction of measure universality to
  Borel measurable sets and to compact sets of positive Lebesgue measure.
* `PaperLib.MeasureTheory.isUniversalInMeasure_closure`: Svetic's closure lemma showing that if `A`
  is universal in measure, then `closure A` is also universal in measure.
* `PaperLib.MeasureTheory.ErdosSimilarityConjecture.exists_measurableSet_not_containsSimilarCopy`,
  `PaperLib.MeasureTheory.erdosSimilarityConjecture_iff_seq`: Borel-avoidance consequence and
  sequential characterization of `PaperLib.MeasureTheory.ErdosSimilarityConjecture`.
* `PaperLib.MeasureTheory.erdosPoints_def`, `PaperLib.MeasureTheory.mem_erdosPoints_iff`,
  `PaperLib.MeasureTheory.erdosPoints_subset`, `PaperLib.MeasureTheory.erdosPoints_mono_pattern`,
  `PaperLib.MeasureTheory.not_containsSimilarCopy_erdosPoints_insert_zero`,
  `PaperLib.MeasureTheory.erdosPoints_eq_diff`: basic properties and set-difference decomposition
  of Erdős points.
* `PaperLib.MeasureTheory.isClosed_affineCopyBand`,
  `PaperLib.MeasureTheory.isCompact_affineCopyBand`,
  `PaperLib.MeasureTheory.measurableSet_affineCopyCenters_of_isClosed`,
  `PaperLib.MeasureTheory.measurableSet_erdosPoints_of_isClosed`,
  `PaperLib.MeasureTheory.measurableSet_erdosPoints_of_isCompact`: Borel measurability of
  `erdosPoints K A` and `affineCopyCenters K A` for closed/compact `K`.
* `PaperLib.MeasureTheory.measure_erdosPoints_eq_zero_of_isUniversalInMeasure`,
  `PaperLib.MeasureTheory.volume_affineCopyCenters_eq_of_isUniversalInMeasure`: null measure of
  `erdosPoints K A` and full measure of `affineCopyCenters K A` when `A` is universal in measure
  with `0 ∈ closure A`.
* `PaperLib.MeasureTheory.not_isUniversalInMeasure_nat_succ`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_sq_succ`: concrete non-universality witnesses.

## References

* P. Erdős, *Problems*, Math. Balkanica **4** (1974), 203–204.
* M. N. Kolountzakis, *Infinite patterns that can be avoided by measure*, Bull. London Math. Soc.
  29 (1997), `doi:10.1112/s0024609397003056`.
* R. E. Svetic, *The Erdős similarity problem: a survey*, Real Anal. Exchange 26 (2000),
  `doi:10.2307/44154057`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`.
* K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section UniversalityReduction

/-- A subset `A ⊆ ℝ` is universal in measure if and only if every Borel measurable set `E ⊆ ℝ` of
positive Lebesgue measure contains a nontrivial similar copy of `A`. -/
theorem isUniversalInMeasure_iff_measurableSet (A : Set ℝ) :
    IsUniversalInMeasure A ↔
      ∀ E : Set ℝ, MeasurableSet E → 0 < volume E → ContainsSimilarCopy E A := by
  rw [isUniversalInMeasure_iff]
  refine ⟨fun h E hEm hEpos ↦ h E hEm.nullMeasurableSet hEpos, fun h E hEm hEpos ↦ ?_⟩
  obtain ⟨E', hE'sub, hE'm, hE'ae⟩ := hEm.exists_measurable_subset_ae_eq
  have hE'pos : 0 < volume E' := by rwa [measure_congr hE'ae]
  exact (h E' hE'm hE'pos).mono_left hE'sub

/-- A subset `A ⊆ ℝ` is universal in measure if and only if every compact set `K ⊆ ℝ` of positive
Lebesgue measure contains a nontrivial similar copy of `A`. -/
theorem isUniversalInMeasure_iff_isCompact (A : Set ℝ) :
    IsUniversalInMeasure A ↔
      ∀ K : Set ℝ, IsCompact K → 0 < volume K → ContainsSimilarCopy K A := by
  rw [isUniversalInMeasure_iff_measurableSet]
  refine ⟨fun h K hKc hKpos ↦ h K hKc.isClosed.measurableSet hKpos, fun h E hEm hEpos ↦ ?_⟩
  obtain ⟨K, hKE, hKc, hKpos⟩ := hEm.exists_lt_isCompact hEpos
  exact (h K hKc hKpos).mono_left hKE

/-- Svetic's closure lemma: if `A ⊆ ℝ` is universal in measure, then its topological closure
`closure A` is also universal in measure. -/
theorem isUniversalInMeasure_closure {A : Set ℝ} (hA : IsUniversalInMeasure A) :
    IsUniversalInMeasure (closure A) := by
  rw [isUniversalInMeasure_iff_isCompact]
  intro K hKc hKpos
  obtain ⟨a, b, ha, hsub⟩ :=
    containsSimilarCopy_iff.mp
      (isUniversalInMeasure_iff.mp hA K hKc.isClosed.measurableSet.nullMeasurableSet hKpos)
  refine containsSimilarCopy_iff.mpr ⟨a, b, ha, ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ a * x + b) :=
    (continuous_const_mul a).add continuous_const
  exact (image_closure_subset_closure_image hcont).trans (closure_minimal hsub hKc.isClosed)

end UniversalityReduction

section Conjecture

/-- Conditional avoidance consequence of `PaperLib.MeasureTheory.ErdosSimilarityConjecture`: under
the conjecture, every infinite subset `A ⊆ ℝ` admits a Borel measurable set `E ⊆ ℝ` of positive
Lebesgue measure containing no nontrivial similar copy of `A`. -/
theorem ErdosSimilarityConjecture.exists_measurableSet_not_containsSimilarCopy
    (h : ErdosSimilarityConjecture) {A : Set ℝ} (hA : A.Infinite) :
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ ¬ ContainsSimilarCopy E A := by
  have hnot := erdosSimilarityConjecture_iff.mp h A hA
  rw [isUniversalInMeasure_iff_measurableSet] at hnot
  push Not at hnot
  exact hnot

/-- Sequential formulation of `PaperLib.MeasureTheory.ErdosSimilarityConjecture`: no injective real
sequence has a range that is universal in measure. -/
theorem erdosSimilarityConjecture_iff_seq :
    ErdosSimilarityConjecture ↔
      ∀ a : ℕ → ℝ, Function.Injective a → ¬ IsUniversalInMeasure (Set.range a) := by
  rw [erdosSimilarityConjecture_iff]
  refine ⟨fun h a ha ↦ h _ (Set.infinite_range_of_injective ha), fun h A hA huniv ↦ ?_⟩
  have : Infinite A := hA.to_subtype
  let f : ℕ ↪ A := Infinite.natEmbedding A
  have hinj : Function.Injective (fun n : ℕ ↦ (f n : ℝ)) :=
    Subtype.coe_injective.comp f.injective
  have hsub : Set.range (fun n : ℕ ↦ (f n : ℝ)) ⊆ A := by
    rintro _ ⟨n, rfl⟩
    exact (f n).2
  exact h _ hinj (huniv.anti hsub)

end Conjecture

section ErdosPoints

/-- The set of *Erdős points* of `K ⊆ ℝ` with respect to `A ⊆ ℝ`:
`erdosPoints K A = {x ∈ K | ∀ δ ≠ 0, ∃ a ∈ A, x + δ * a ∉ K}`. -/
def erdosPoints (K A : Set ℝ) : Set ℝ :=
  {x ∈ K | ∀ δ : ℝ, δ ≠ 0 → ∃ a ∈ A, x + δ * a ∉ K}

/-- Definitional unfolding of `PaperLib.MeasureTheory.erdosPoints`. -/
theorem erdosPoints_def (K A : Set ℝ) :
    erdosPoints K A = {x ∈ K | ∀ δ : ℝ, δ ≠ 0 → ∃ a ∈ A, x + δ * a ∉ K} := by
  rfl

/-- Membership characterization of `PaperLib.MeasureTheory.erdosPoints`. -/
@[grind =]
theorem mem_erdosPoints_iff {K A : Set ℝ} {x : ℝ} :
    x ∈ erdosPoints K A ↔ x ∈ K ∧ ∀ δ : ℝ, δ ≠ 0 → ∃ a ∈ A, x + δ * a ∉ K :=
  Iff.rfl

/-- The Erdős points of `K` form a subset of `K`. -/
theorem erdosPoints_subset (K A : Set ℝ) : erdosPoints K A ⊆ K :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `PaperLib.MeasureTheory.erdosPoints` in the pattern `A`: enlarging `A` enlarges
the set of Erdős points. -/
theorem erdosPoints_mono_pattern {K A B : Set ℝ} (hAB : A ⊆ B) :
    erdosPoints K A ⊆ erdosPoints K B := by
  rintro x ⟨hxK, hx⟩
  refine ⟨hxK, fun δ hδ ↦ ?_⟩
  obtain ⟨a, ha, hnot⟩ := hx δ hδ
  exact ⟨a, hAB ha, hnot⟩

/-- The set `erdosPoints K A` contains no nontrivial affine copy of `insert 0 A`. -/
theorem not_containsSimilarCopy_erdosPoints_insert_zero (K A : Set ℝ) :
    ¬ ContainsSimilarCopy (erdosPoints K A) (insert 0 A) := by
  intro hcopy
  obtain ⟨δ, x, hδ, hsub⟩ := containsSimilarCopy_iff.mp hcopy
  have hx0 : δ * 0 + x ∈ erdosPoints K A := hsub ⟨0, Set.mem_insert 0 A, rfl⟩
  rw [mul_zero, zero_add] at hx0
  obtain ⟨_, hx⟩ := hx0
  obtain ⟨a, ha, hnot⟩ := hx δ hδ
  have hxa : δ * a + x ∈ erdosPoints K A := hsub ⟨a, Set.mem_insert_of_mem 0 ha, rfl⟩
  rw [add_comm] at hxa
  exact hnot hxa.1

/-- Parameter pairs `(x, δ) ∈ ℝ × ℝ` (`δ ≠ 0`) whose affine image `x + δ * A` lies in `K`. -/
def affineCopyParams (K A : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ≠ 0 ∧ ∀ a ∈ A, p.1 + p.2 * a ∈ K}

/-- Dyadic scaling band `ℱ_j` of `affineCopyParams K A` for `j : ℤ`, restricting `|δ|` to
`[2^j, 2^(j+1)]`. -/
def affineCopyBand (K A : Set ℝ) (j : ℤ) : Set (ℝ × ℝ) :=
  {p ∈ affineCopyParams K A |
    p.2 ∈ Set.Icc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) ∪
      Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))}

/-- Points `x ∈ K` that serve as translation basepoints of some nontrivial affine copy of `A` in
`K`. -/
def affineCopyCenters (K A : Set ℝ) : Set ℝ :=
  {x ∈ K | ∃ δ : ℝ, δ ≠ 0 ∧ ∀ a ∈ A, x + δ * a ∈ K}

/-- Definitional unfolding of `PaperLib.MeasureTheory.affineCopyParams`. -/
theorem affineCopyParams_def (K A : Set ℝ) :
    affineCopyParams K A = {p : ℝ × ℝ | p.2 ≠ 0 ∧ ∀ a ∈ A, p.1 + p.2 * a ∈ K} := by
  rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.affineCopyBand`. -/
theorem affineCopyBand_def (K A : Set ℝ) (j : ℤ) :
    affineCopyBand K A j = {p ∈ affineCopyParams K A |
      p.2 ∈ Set.Icc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) ∪
        Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))} := by
  rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.affineCopyCenters`. -/
theorem affineCopyCenters_def (K A : Set ℝ) :
    affineCopyCenters K A = {x ∈ K | ∃ δ : ℝ, δ ≠ 0 ∧ ∀ a ∈ A, x + δ * a ∈ K} := by
  rfl

/-- Set-difference decomposition `erdosPoints K A = K \ affineCopyCenters K A`. -/
theorem erdosPoints_eq_diff (K A : Set ℝ) :
    erdosPoints K A = K \ affineCopyCenters K A := by
  ext x
  simp [erdosPoints_def, affineCopyCenters_def]

private noncomputable def dyadicScaleBand (j : ℤ) : Set ℝ :=
  Set.Icc (-(2 : ℝ) ^ (j + 1)) (-(2 : ℝ) ^ j) ∪ Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))

private lemma isClosed_dyadicScaleBand (j : ℤ) : IsClosed (dyadicScaleBand j) :=
  isClosed_Icc.union isClosed_Icc

private lemma ne_zero_of_mem_dyadicScaleBand {j : ℤ} {δ : ℝ} (hδ : δ ∈ dyadicScaleBand j) :
    δ ≠ 0 := by
  have hj : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  rcases hδ with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith

private lemma abs_le_of_mem_dyadicScaleBand {j : ℤ} {δ : ℝ} (hδ : δ ∈ dyadicScaleBand j) :
    |δ| ≤ (2 : ℝ) ^ (j + 1) := by
  rcases hδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    rw [abs_of_neg (by linarith)]
    linarith
  · have hj : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    rw [abs_of_pos (by linarith)]
    exact h2

private lemma exists_mem_dyadicScaleBand {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ j : ℤ, δ ∈ dyadicScaleBand j := by
  refine ⟨Int.log 2 |δ|, ?_⟩
  have h1 : (2 : ℝ) ^ Int.log 2 |δ| ≤ |δ| :=
    Int.zpow_log_le_self (by norm_num : 1 < 2) (abs_pos.mpr hδ)
  have h2 : |δ| ≤ (2 : ℝ) ^ (Int.log 2 |δ| + 1) :=
    (Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) |δ|).le
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have habs : |δ| = -δ := abs_of_neg hneg
    exact Or.inl ⟨by linarith, by linarith⟩
  · have habs : |δ| = δ := abs_of_pos hpos
    exact Or.inr ⟨by linarith, by linarith⟩

private lemma affineCopyBand_eq_inter (K A : Set ℝ) (j : ℤ) :
    affineCopyBand K A j =
      (Prod.snd ⁻¹' dyadicScaleBand j) ∩
        ⋂ a ∈ A, (fun p : ℝ × ℝ ↦ p.1 + p.2 * a) ⁻¹' K := by
  ext p
  simp only [affineCopyBand_def, affineCopyParams_def, dyadicScaleBand, Set.mem_sep_iff,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
  refine ⟨fun ⟨⟨_, hpA⟩, hpB⟩ ↦ ⟨hpB, hpA⟩, fun ⟨hpB, hpA⟩ ↦
    ⟨⟨ne_zero_of_mem_dyadicScaleBand hpB, hpA⟩, hpB⟩⟩

/-- For any closed set `K ⊆ ℝ` and any `A ⊆ ℝ`, each dyadic scaling band `affineCopyBand K A j`
is closed in `ℝ × ℝ`. -/
theorem isClosed_affineCopyBand {K : Set ℝ} (hK : IsClosed K) (A : Set ℝ) (j : ℤ) :
    IsClosed (affineCopyBand K A j) := by
  rw [affineCopyBand_eq_inter]
  refine (isClosed_dyadicScaleBand j).preimage continuous_snd |>.inter ?_
  refine isClosed_biInter fun a _ ↦ ?_
  exact hK.preimage (continuous_fst.add (continuous_snd.mul continuous_const))

/-- For any compact set `K ⊆ ℝ` and nonempty `A ⊆ ℝ`, each dyadic scaling band
`affineCopyBand K A j` is compact in `ℝ × ℝ`. -/
theorem isCompact_affineCopyBand {K : Set ℝ} (hK : IsCompact K) {A : Set ℝ} (hA : A.Nonempty)
    (j : ℤ) : IsCompact (affineCopyBand K A j) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let B : ℝ := R + (2 : ℝ) ^ (j + 1) * |a₀|
  have hsub : affineCopyBand K A j ⊆
      Set.Icc (-B) B ×ˢ Set.Icc (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)) := by
    rintro ⟨x, δ⟩ ⟨⟨_, hpA⟩, hpB⟩
    have hδ_le : |δ| ≤ (2 : ℝ) ^ (j + 1) := abs_le_of_mem_dyadicScaleBand hpB
    have hxa : |x + δ * a₀| ≤ R := by
      simpa [Real.dist_eq, sub_zero] using hR (hpA a₀ ha₀)
    have hx_le : |x| ≤ B := by
      calc |x| = |(x + δ * a₀) - δ * a₀| := by ring_nf
        _ ≤ |x + δ * a₀| + |δ * a₀| := abs_sub _ _
        _ = |x + δ * a₀| + |δ| * |a₀| := by rw [abs_mul]
        _ ≤ R + (2 : ℝ) ^ (j + 1) * |a₀| := by gcongr
    exact ⟨abs_le.mp hx_le, abs_le.mp hδ_le⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_affineCopyBand hK.isClosed A j) hsub

/-- For any closed set `K ⊆ ℝ` and any `A ⊆ ℝ`, `affineCopyCenters K A` is Borel measurable. -/
theorem measurableSet_affineCopyCenters_of_isClosed {K : Set ℝ} (hK : IsClosed K) (A : Set ℝ) :
    MeasurableSet (affineCopyCenters K A) := by
  rcases Set.eq_empty_or_nonempty A with rfl | _
  · have heq : affineCopyCenters K ∅ = K := by
      ext x
      simp only [affineCopyCenters_def, Set.mem_empty_iff_false, false_imp_iff, implies_true,
        and_true, Set.mem_sep_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, 1, one_ne_zero⟩⟩
    rw [heq]
    exact hK.measurableSet
  · have heq : affineCopyCenters K A =
        K ∩ ⋃ (j : ℤ) (n : ℕ), Prod.fst ''
          (affineCopyBand K A j ∩ (Set.Icc (-(n : ℝ)) n ×ˢ Set.univ)) := by
      ext x
      simp only [affineCopyCenters_def, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true, Prod.exists]
      refine ⟨fun ⟨hxK, δ, hδ, hxA⟩ ↦ ?_, fun ⟨hxK, j, _, x', δ, hp, hxeq⟩ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := exists_mem_dyadicScaleBand hδ
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨hxK, j, n, x, δ, ⟨⟨⟨hδ, hxA⟩, hj⟩, abs_le.mp hn⟩, rfl⟩
      · exact ⟨hxK, δ, hp.1.1.1, hxeq ▸ hp.1.1.2⟩
    rw [heq]
    refine hK.measurableSet.inter (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun n ↦ ?_)
    have hcomp : IsCompact (affineCopyBand K A j ∩ (Set.Icc (-(n : ℝ)) n ×ˢ Set.univ)) := by
      let B : ℝ := (n : ℝ) + (2 : ℝ) ^ (j + 1)
      have hsub : affineCopyBand K A j ∩ (Set.Icc (-(n : ℝ)) n ×ˢ Set.univ) ⊆
          Set.Icc (-B) B ×ˢ Set.Icc (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)) := by
        rintro ⟨x, δ⟩ ⟨⟨_, hpB⟩, hxIcc, _⟩
        have hδ_le : |δ| ≤ (2 : ℝ) ^ (j + 1) := abs_le_of_mem_dyadicScaleBand hpB
        have hjpos : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := (zpow_pos two_pos (j + 1)).le
        exact ⟨⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩, abs_le.mp hδ_le⟩
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((isClosed_affineCopyBand hK A j).inter (isClosed_Icc.prod isClosed_univ)) hsub
    exact (hcomp.image continuous_fst).isClosed.measurableSet

/-- For any closed set `K ⊆ ℝ` and any `A ⊆ ℝ`, `erdosPoints K A` is Borel measurable. -/
theorem measurableSet_erdosPoints_of_isClosed {K : Set ℝ} (hK : IsClosed K) (A : Set ℝ) :
    MeasurableSet (erdosPoints K A) := by
  rw [erdosPoints_eq_diff]
  exact hK.measurableSet.diff (measurableSet_affineCopyCenters_of_isClosed hK A)

/-- For any compact set `K ⊆ ℝ` and any `A ⊆ ℝ`, `erdosPoints K A` is Borel measurable. -/
theorem measurableSet_erdosPoints_of_isCompact {K : Set ℝ} (hK : IsCompact K) (A : Set ℝ) :
    MeasurableSet (erdosPoints K A) :=
  measurableSet_erdosPoints_of_isClosed hK.isClosed A

/-- If `A ⊆ ℝ` is universal in measure and `0 ∈ closure A`, then for every closed set `K ⊆ ℝ`, the
set of Erdős points `erdosPoints K A` has Lebesgue measure zero (so `volume (affineCopyCenters K A)
= volume K`). -/
theorem measure_erdosPoints_eq_zero_of_isUniversalInMeasure {A : Set ℝ}
    (hA : IsUniversalInMeasure A) (h0 : (0 : ℝ) ∈ closure A) {K : Set ℝ} (hK : IsClosed K) :
    volume (erdosPoints K A) = 0 := by
  by_contra hne
  have hpos : 0 < volume (erdosPoints K A) := pos_iff_ne_zero.mpr hne
  obtain ⟨K₀, hK₀sub, hK₀comp, hK₀pos⟩ :=
    (measurableSet_erdosPoints_of_isClosed hK A).exists_lt_isCompact hpos
  obtain ⟨δ, x, hδ, himg⟩ :=
    containsSimilarCopy_iff.mp
      ((isUniversalInMeasure_iff_isCompact (closure A)).mp (isUniversalInMeasure_closure hA)
        K₀ hK₀comp hK₀pos)
  have hx0 : x ∈ erdosPoints K A := by
    have : δ * 0 + x ∈ K₀ := himg ⟨0, h0, rfl⟩
    rw [mul_zero, zero_add] at this
    exact hK₀sub this
  obtain ⟨a, ha, hnot⟩ := hx0.2 δ hδ
  have hxa : x + δ * a ∈ erdosPoints K A := by
    have : δ * a + x ∈ K₀ := himg ⟨a, subset_closure ha, rfl⟩
    rw [add_comm] at this
    exact hK₀sub this
  exact hnot hxa.1

/-- If `A ⊆ ℝ` is universal in measure and `0 ∈ closure A`, then for every closed set `K ⊆ ℝ`,
`volume (affineCopyCenters K A) = volume K`. -/
theorem volume_affineCopyCenters_eq_of_isUniversalInMeasure {A : Set ℝ}
    (hA : IsUniversalInMeasure A) (h0 : (0 : ℝ) ∈ closure A) {K : Set ℝ} (hK : IsClosed K) :
    volume (affineCopyCenters K A) = volume K := by
  refine le_antisymm (measure_mono fun _ hx ↦ hx.1) ?_
  have hsub : K ⊆ affineCopyCenters K A ∪ erdosPoints K A := by
    intro x hx
    by_cases hF : x ∈ affineCopyCenters K A
    · exact Or.inl hF
    · exact Or.inr (by rw [erdosPoints_eq_diff]; exact ⟨hx, hF⟩)
  calc
    volume K ≤ volume (affineCopyCenters K A ∪ erdosPoints K A) := measure_mono hsub
    _ ≤ volume (affineCopyCenters K A) + volume (erdosPoints K A) := measure_union_le _ _
    _ = volume (affineCopyCenters K A) := by
      rw [measure_erdosPoints_eq_zero_of_isUniversalInMeasure hA h0 hK, add_zero]

end ErdosPoints

section Witnesses

/-- Concrete witness: the positive integers `{n + 1 : n ∈ ℕ}` are not universal in measure. -/
theorem not_isUniversalInMeasure_nat_succ :
    ¬ IsUniversalInMeasure (Set.range (fun n : ℕ ↦ (n : ℝ) + 1)) := by
  refine not_isUniversalInMeasure_of_not_bddAbove ?_
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hmem : ((n : ℝ) + 1) ∈ Set.range (fun k : ℕ ↦ (k : ℝ) + 1) := ⟨n, rfl⟩
  linarith [hu hmem]

/-- Concrete witness: the squares `{(n + 1)^2 : n ∈ ℕ}` are not universal in measure. -/
theorem not_isUniversalInMeasure_sq_succ :
    ¬ IsUniversalInMeasure (Set.range (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2)) := by
  refine not_isUniversalInMeasure_of_not_bddAbove ?_
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hmem : (((n : ℝ) + 1) ^ 2) ∈ Set.range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) := ⟨n, rfl⟩
  have hle : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  linarith [hu hmem]

end Witnesses

end PaperLib.MeasureTheory
