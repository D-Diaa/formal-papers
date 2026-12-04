module

public import PaperLib.Probability.Decision.CoherentPrevision.ConditionalEvent

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fundamental Extension Theorem, Stratified Coherence, and p-Consistency

This module develops de Finetti's extension theory and structural coherence criteria on top of
`PaperLib.Probability.Decision.CoherentPrevision.ConditionalEvent`:

1. **Lower and upper coherent previsions**: `PaperLib.ProbabilityTheory.lowerSeparatingSet`,
   `PaperLib.ProbabilityTheory.upperSeparatingSet`, `PaperLib.ProbabilityTheory.lowerPrevision`,
   and `PaperLib.ProbabilityTheory.upperPrevision`, defining the sharp interval of coherent
   extensions for a finite-range payoff `X : Ω → ℝ` conditioned on a nonempty event `H`.
2. **de Finetti's Fundamental Theorem of Prevision**: nonemptiness and mutual ordering of the
   separating sets, `lowerPrevision ≤ upperPrevision`, exact characterization of coherent one-step
   extensions (`IsCoherent.coherent_extend_iff_mem_Icc`), and inductive existence of coherent
   extensions to arbitrary finite families (`IsCoherent.exists_coherent_extend_of_finite`).
3. **Stratified layer and quasi-conjunction criteria**: sufficient stratified weighted-layer
   criterion (`IsCoherent.of_stratified_layers`), finite-measure single-layer specialization
   (`IsCoherent.of_nonneg_weights`), and exact characterization of coherent constant-`1`
   conditional probability assessments via quasi-conjunctions
   (`isCoherent_const_one_iff_forall_exists`, `isCoherent_const_one_iff_quasiConjunction`).
4. **Separating finite-space witnesses**: explicit `Fin 3` witness with a strict gap
   `lowerPrevision < upperPrevision` (`strict_prevision_gap_fin3`) and a two-layer stratified
   coherence witness (`isCoherent_fin3TwoLayerBook`).

## Main declarations

* `PaperLib.ProbabilityTheory.lowerSeparatingSet`,
  `PaperLib.ProbabilityTheory.upperSeparatingSet`,
  `PaperLib.ProbabilityTheory.lowerPrevision`,
  `PaperLib.ProbabilityTheory.upperPrevision`: lower/upper separating sets and coherent prevision
  bounds.
* `PaperLib.ProbabilityTheory.IsCoherent.lowerSeparatingSet_nonempty`,
  `PaperLib.ProbabilityTheory.IsCoherent.upperSeparatingSet_nonempty`,
  `PaperLib.ProbabilityTheory.IsCoherent.lowerSeparatingSet_le_upperSeparatingSet`,
  `PaperLib.ProbabilityTheory.IsCoherent.lowerPrevision_le_upperPrevision`,
  `PaperLib.ProbabilityTheory.IsCoherent.coherent_extend_iff_mem_Icc`,
  `PaperLib.ProbabilityTheory.IsCoherent.exists_coherent_extend_of_finite`: de Finetti's
  Fundamental Theorem of Prevision.
* `PaperLib.ProbabilityTheory.IsCoherent.of_stratified_layers`,
  `PaperLib.ProbabilityTheory.IsCoherent.of_nonneg_weights`,
  `PaperLib.ProbabilityTheory.isCoherent_const_one_iff_forall_exists`,
  `PaperLib.ProbabilityTheory.isCoherent_const_one_iff_quasiConjunction`: stratified-layer and
  quasi-conjunction coherence criteria.
* `PaperLib.ProbabilityTheory.strict_prevision_gap_fin3`,
  `PaperLib.ProbabilityTheory.isCoherent_fin3TwoLayerBook`: concrete `Fin 3` witnesses.

## References

* B. de Finetti, *Theory of Probability*, John Wiley & Sons, 2017,
  doi:10.1002/9781119286387.
* G. Coletti and R. Scozzafava, "Characterization of coherent conditional probabilities as a tool
  for their assessment and extension", *Internat. J. Uncertain. Fuzziness Knowledge-Based Systems*
  (1996), doi:10.1142/s021848859600007x.
* P. M. Williams, "Notes on conditional previsions", *Internat. J. Approx. Reason.* (2007),
  doi:10.1016/j.ijar.2006.07.019.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991,
  doi:10.1007/978-1-4899-3472-7.
* K. R. Parthasarathy, *Introduction to Probability and Measure*, Springer, 1977,
  doi:10.1007/978-1-349-03365-2.
-/

public section

open Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lower and upper separating sets and coherent previsions -/

section SeparatingSets

/-- Lower separating set `𝓛(B, X, H)` of real numbers `a` dominated on `H` by `X + ∑ sᵢ(Yᵢ - μᵢ)`
for some finite gamble `(J, s)` with strictly positive net gain on `(⋃ i ∈ J, (B i).active) \ H`. -/
@[expose] def lowerSeparatingSet {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) : Set ℝ :=
  {a : ℝ | ∃ (J : Finset ι) (s : ι → ℝ),
    (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
      0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
    (∀ ω ∈ H, a ≤ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision))}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lowerSeparatingSet`. -/
theorem lowerSeparatingSet_def {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) :
    lowerSeparatingSet B X H =
      {a : ℝ | ∃ (J : Finset ι) (s : ι → ℝ),
        (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
        (∀ ω ∈ H, a ≤ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision))} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.lowerSeparatingSet`. -/
@[grind =]
theorem mem_lowerSeparatingSet_iff {Ω ι : Type*} {B : ι → AssessedQuantity Ω} {X : Ω → ℝ}
    {H : Set Ω} {a : ℝ} :
    a ∈ lowerSeparatingSet B X H ↔
      ∃ (J : Finset ι) (s : ι → ℝ),
        (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
        (∀ ω ∈ H, a ≤ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) :=
  Iff.rfl

/-- Upper separating set `𝓤(B, X, H)` of real numbers `c` dominating `X - ∑ sᵢ(Yᵢ - μᵢ)` on `H`
for some finite gamble `(J, s)` with strictly positive net gain on `(⋃ i ∈ J, (B i).active) \ H`. -/
@[expose] def upperSeparatingSet {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) : Set ℝ :=
  {c : ℝ | ∃ (J : Finset ι) (s : ι → ℝ),
    (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
      0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
    (∀ ω ∈ H, X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) ≤ c)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.upperSeparatingSet`. -/
theorem upperSeparatingSet_def {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) :
    upperSeparatingSet B X H =
      {c : ℝ | ∃ (J : Finset ι) (s : ι → ℝ),
        (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
        (∀ ω ∈ H, X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) ≤ c)} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.upperSeparatingSet`. -/
@[grind =]
theorem mem_upperSeparatingSet_iff {Ω ι : Type*} {B : ι → AssessedQuantity Ω} {X : Ω → ℝ}
    {H : Set Ω} {c : ℝ} :
    c ∈ upperSeparatingSet B X H ↔
      ∃ (J : Finset ι) (s : ι → ℝ),
        (∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) ∧
        (∀ ω ∈ H, X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) ≤ c) :=
  Iff.rfl

/-- **Lower coherent prevision** `sSup (lowerSeparatingSet B X H)` of `X ∣ H` given `B`. -/
@[expose] noncomputable def lowerPrevision {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) : ℝ :=
  sSup (lowerSeparatingSet B X H)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lowerPrevision`. -/
theorem lowerPrevision_def {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) :
    lowerPrevision B X H = sSup (lowerSeparatingSet B X H) :=
  rfl

/-- **Upper coherent prevision** `sInf (upperSeparatingSet B X H)` of `X ∣ H` given `B`. -/
@[expose] noncomputable def upperPrevision {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) : ℝ :=
  sInf (upperSeparatingSet B X H)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.upperPrevision`. -/
theorem upperPrevision_def {Ω ι : Type*} (B : ι → AssessedQuantity Ω) (X : Ω → ℝ)
    (H : Set Ω) :
    upperPrevision B X H = sInf (upperSeparatingSet B X H) :=
  rfl

end SeparatingSets

/-! ### 2. de Finetti's Fundamental Theorem of Prevision -/

section FundamentalTheorem

private lemma finite_image_add_gamble {Ω ι : Type*} (B : ι → AssessedQuantity Ω)
    (J : Finset ι) (s : ι → ℝ) (X : Ω → ℝ) (H : Set Ω) (hX : (Set.range X).Finite) :
    ((fun ω ↦ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) '' H).Finite := by
  classical
  induction J using Finset.induction with
  | empty =>
    simpa using hX.subset (Set.image_subset_range X H)
  | @insert a J ha ih =>
    have hq : (Set.range (fun ω ↦ s a * ((B a).quantity ω - (B a).prevision))).Finite := by
      refine ((B a).finite_range.image (fun y ↦ s a * (y - (B a).prevision))).subset ?_
      rintro _ ⟨ω, rfl⟩
      exact ⟨(B a).quantity ω, ⟨ω, rfl⟩, rfl⟩
    have hsum :
        ((fun ω ↦ X ω + ∑ i ∈ insert a J, s i * ((B i).quantity ω - (B i).prevision)) ''
          H) ⊆
          Set.image2 (· + ·)
            ((fun ω ↦ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) '' H)
            (Set.range (fun ω ↦ s a * ((B a).quantity ω - (B a).prevision))) := by
      rintro _ ⟨ω, hω, rfl⟩
      refine ⟨_, ⟨ω, hω, rfl⟩, _, ⟨ω, rfl⟩, ?_⟩
      dsimp only
      rw [Finset.sum_insert ha]
      ring
    exact (ih.image2 (· + ·) hq).subset hsum

private lemma finite_image_sub_gamble {Ω ι : Type*} (B : ι → AssessedQuantity Ω)
    (J : Finset ι) (s : ι → ℝ) (X : Ω → ℝ) (H : Set Ω) (hX : (Set.range X).Finite) :
    ((fun ω ↦ X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) '' H).Finite := by
  have hneg := finite_image_add_gamble B J (-s) X H hX
  have heq :
      ((fun ω ↦ X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) '' H) =
        ((fun ω ↦ X ω + ∑ i ∈ J, (-s) i * ((B i).quantity ω - (B i).prevision)) '' H) := by
    refine Set.image_congr fun ω _ ↦ ?_
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [heq]
  exact hneg

/-- If `X` has finite range and `H` is nonempty, `lowerSeparatingSet B X H` is nonempty. -/
theorem IsCoherent.lowerSeparatingSet_nonempty {Ω ι : Type*} (B : ι → AssessedQuantity Ω)
    {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty) (hX : (Set.range X).Finite) :
    (lowerSeparatingSet B X H).Nonempty := by
  classical
  have himg_ne : (X '' H).Nonempty := hH.image X
  have himg_fin : (X '' H).Finite := hX.subset (Set.image_subset_range X H)
  let a : ℝ := himg_fin.toFinset.min' (himg_fin.toFinset_nonempty.mpr himg_ne)
  refine ⟨a, ?_⟩
  rw [mem_lowerSeparatingSet_iff]
  refine ⟨∅, fun _ ↦ 0, ?_, ?_⟩
  · intro ω hω
    simp at hω
  · intro ω hω
    simpa only [Finset.sum_empty, add_zero] using
      Finset.min'_le himg_fin.toFinset (X ω) (himg_fin.mem_toFinset.mpr (Set.mem_image_of_mem X hω))

/-- If `X` has finite range and `H` is nonempty, `upperSeparatingSet B X H` is nonempty. -/
theorem IsCoherent.upperSeparatingSet_nonempty {Ω ι : Type*} (B : ι → AssessedQuantity Ω)
    {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty) (hX : (Set.range X).Finite) :
    (upperSeparatingSet B X H).Nonempty := by
  classical
  have himg_ne : (X '' H).Nonempty := hH.image X
  have himg_fin : (X '' H).Finite := hX.subset (Set.image_subset_range X H)
  let c : ℝ := himg_fin.toFinset.max' (himg_fin.toFinset_nonempty.mpr himg_ne)
  refine ⟨c, ?_⟩
  rw [mem_upperSeparatingSet_iff]
  refine ⟨∅, fun _ ↦ 0, ?_, ?_⟩
  · intro ω hω
    simp at hω
  · intro ω hω
    simpa only [Finset.sum_empty, sub_zero] using
      Finset.le_max' himg_fin.toFinset (X ω) (himg_fin.mem_toFinset.mpr (Set.mem_image_of_mem X hω))

/-- Under coherence of `B`, every element of `lowerSeparatingSet B X H` is at most every element
of `upperSeparatingSet B X H`. -/
theorem IsCoherent.lowerSeparatingSet_le_upperSeparatingSet {Ω ι : Type*}
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty)
    {a c : ℝ} (ha : a ∈ lowerSeparatingSet B X H) (hc : c ∈ upperSeparatingSet B X H) :
    a ≤ c := by
  classical
  rw [mem_lowerSeparatingSet_iff] at ha
  rw [mem_upperSeparatingSet_iff] at hc
  rcases ha with ⟨J, s, hJ_out, hJ_in⟩
  rcases hc with ⟨J', s', hJ'_out, hJ'_in⟩
  by_contra hlt
  push Not at hlt
  let K : Finset ι := J ∪ J'
  let t : ι → ℝ := fun i ↦ (if i ∈ J then s i else 0) + (if i ∈ J' then s' i else 0)
  have hsum_K : ∀ ω : Ω,
      ∑ i ∈ K, t i * ((B i).quantity ω - (B i).prevision) =
        (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) +
          (∑ i ∈ J', s' i * ((B i).quantity ω - (B i).prevision)) := by
    intro ω
    have h1 :
        ∑ i ∈ K, (if i ∈ J then s i else 0) * ((B i).quantity ω - (B i).prevision) =
          ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi
        simp [hi]
    have h2 :
        ∑ i ∈ K, (if i ∈ J' then s' i else 0) * ((B i).quantity ω - (B i).prevision) =
          ∑ i ∈ J', s' i * ((B i).quantity ω - (B i).prevision) := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi
        simp [hi]
    have hsplit :
        ∑ i ∈ K, t i * ((B i).quantity ω - (B i).prevision) =
          (∑ i ∈ K, (if i ∈ J then s i else 0) * ((B i).quantity ω - (B i).prevision)) +
            (∑ i ∈ K, (if i ∈ J' then s' i else 0) * ((B i).quantity ω - (B i).prevision)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [t, add_mul]
    rw [hsplit, h1, h2]
  have hK_ne : K.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := hH
    have h1 := hJ_in ω₀ hω₀
    have h2 := hJ'_in ω₀ hω₀
    by_contra hK_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hK_empty
    have hJ_empty : J = ∅ := Finset.subset_empty.mp (hK_empty ▸ Finset.subset_union_left)
    have hJ'_empty : J' = ∅ := Finset.subset_empty.mp (hK_empty ▸ Finset.subset_union_right)
    simp only [hJ_empty, hJ'_empty, Finset.sum_empty, add_zero, sub_zero] at h1 h2
    linarith
  refine hB K hK_ne t fun ω hω ↦ ?_
  rw [hsum_K ω]
  by_cases hωH : ω ∈ H
  · linarith [hJ_in ω hωH, hJ'_in ω hωH]
  · have hω_union : ω ∈ (⋃ i ∈ J, (B i).active) ∨ ω ∈ (⋃ i ∈ J', (B i).active) := by
      simp only [K, mem_iUnion, Finset.mem_union, exists_prop] at hω
      rcases hω with ⟨i, hiJ | hiJ', hωi⟩
      · exact Or.inl (Set.mem_biUnion hiJ hωi)
      · exact Or.inr (Set.mem_biUnion hiJ' hωi)
    have hJ_nonneg : 0 ≤ ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) := by
      by_cases hωJ : ω ∈ ⋃ i ∈ J, (B i).active
      · exact (hJ_out ω ⟨hωJ, hωH⟩).le
      · have hzero : ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot : ω ∉ (B i).active := fun hact ↦ hωJ (Set.mem_biUnion hi hact)
            rw [(B i).sub_prevision_eq_zero_of_notMem hnot, mul_zero]
        exact hzero.ge
    have hJ'_nonneg : 0 ≤ ∑ i ∈ J', s' i * ((B i).quantity ω - (B i).prevision) := by
      by_cases hωJ' : ω ∈ ⋃ i ∈ J', (B i).active
      · exact (hJ'_out ω ⟨hωJ', hωH⟩).le
      · have hzero : ∑ i ∈ J', s' i * ((B i).quantity ω - (B i).prevision) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot : ω ∉ (B i).active := fun hact ↦ hωJ' (Set.mem_biUnion hi hact)
            rw [(B i).sub_prevision_eq_zero_of_notMem hnot, mul_zero]
        exact hzero.ge
    rcases hω_union with hωJ | hωJ'
    · exact add_pos_of_pos_of_nonneg (hJ_out ω ⟨hωJ, hωH⟩) hJ'_nonneg
    · exact add_pos_of_nonneg_of_pos hJ_nonneg (hJ'_out ω ⟨hωJ', hωH⟩)

/-- Under coherence of `B`, `lowerSeparatingSet B X H` is bounded above whenever `X` has finite
range and `H` is nonempty. -/
theorem IsCoherent.bddAbove_lowerSeparatingSet {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty)
    (hX : (Set.range X).Finite) :
    BddAbove (lowerSeparatingSet B X H) := by
  obtain ⟨c, hc⟩ := upperSeparatingSet_nonempty B hH hX
  exact ⟨c, fun _ ha ↦ hB.lowerSeparatingSet_le_upperSeparatingSet hH ha hc⟩

/-- Under coherence of `B`, `upperSeparatingSet B X H` is bounded below whenever `X` has finite
range and `H` is nonempty. -/
theorem IsCoherent.bddBelow_upperSeparatingSet {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty)
    (hX : (Set.range X).Finite) :
    BddBelow (upperSeparatingSet B X H) := by
  obtain ⟨a, ha⟩ := lowerSeparatingSet_nonempty B hH hX
  exact ⟨a, fun _ hc ↦ hB.lowerSeparatingSet_le_upperSeparatingSet hH ha hc⟩

/-- Under coherence of `B`, `lowerPrevision B X H ≤ upperPrevision B X H` whenever `X` has finite
range and `H` is nonempty. -/
theorem IsCoherent.lowerPrevision_le_upperPrevision {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty)
    (hX : (Set.range X).Finite) :
    lowerPrevision B X H ≤ upperPrevision B X H := by
  rw [lowerPrevision_def, upperPrevision_def]
  exact csSup_le (lowerSeparatingSet_nonempty B hH hX) fun a ha ↦
    le_csInf (upperSeparatingSet_nonempty B hH hX) fun c hc ↦
      hB.lowerSeparatingSet_le_upperSeparatingSet hH ha hc

/-- **de Finetti's Fundamental Theorem of Prevision**: adjoining `X ∣_μ H` to a coherent family `B`
yields a coherent family if and only if `μ ∈ [lowerPrevision B X H, upperPrevision B X H]`. -/
theorem IsCoherent.coherent_extend_iff_mem_Icc {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (hB : IsCoherent B) {X : Ω → ℝ} {H : Set Ω} (hH : H.Nonempty)
    (hX : (Set.range X).Finite) (μ : ℝ) :
    IsCoherent (Sum.elim B (fun _ : Unit ↦ AssessedQuantity.ofConditional X H hH hX μ)) ↔
      μ ∈ Set.Icc (lowerPrevision B X H) (upperPrevision B X H) := by
  classical
  let qμ := AssessedQuantity.ofConditional X H hH hX μ
  let B' := Sum.elim B (fun _ : Unit ↦ qμ)
  have hB'_unit_prev : (B' (Sum.inr ())).prevision = μ := rfl
  have hB'_unit_val_mem : ∀ {ω}, ω ∈ H → (B' (Sum.inr ())).quantity ω = X ω := by
    intro ω hω
    change (if ω ∈ H then X ω else μ) = X ω
    simp [hω]
  have hB'_unit_val_notMem : ∀ {ω}, ω ∉ H → (B' (Sum.inr ())).quantity ω = μ := by
    intro ω hω
    exact (B' (Sum.inr ())).called_off ω hω
  constructor
  · intro hB'
    constructor
    · by_contra hlt
      push Not at hlt
      rw [lowerPrevision_def, lt_csSup_iff (hB.bddAbove_lowerSeparatingSet hH hX)
        (lowerSeparatingSet_nonempty B hH hX)] at hlt
      rcases hlt with ⟨a, ha_mem, hμa⟩
      rw [mem_lowerSeparatingSet_iff] at ha_mem
      rcases ha_mem with ⟨J, s, hJ_out, hJ_in⟩
      let K : Finset (ι ⊕ Unit) := insert (Sum.inr ()) (J.image Sum.inl)
      let t : ι ⊕ Unit → ℝ := Sum.elim s (fun _ ↦ 1)
      refine hB' K (Finset.insert_nonempty _ _) t fun ω hω ↦ ?_
      have hsub_union :
          ∑ k ∈ K, t k * ((B' k).quantity ω - (B' k).prevision) =
            (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) +
              ((B' (Sum.inr ())).quantity ω - μ) := by
        have hnot : Sum.inr () ∉ J.image Sum.inl := by simp
        rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ hab ↦ Sum.inl_injective hab)]
        simp [t, B', qμ, add_comm]
      rw [hsub_union]
      by_cases hωH : ω ∈ H
      · rw [hB'_unit_val_mem hωH]
        linarith [hJ_in ω hωH]
      · have hωJ : ω ∈ ⋃ i ∈ J, (B i).active := by
          simp only [K, mem_iUnion, Finset.mem_insert, Finset.mem_image, exists_prop] at hω
          rcases hω with ⟨k, rfl | ⟨i, hi, rfl⟩, hωk⟩
          · exact False.elim (hωH hωk)
          · exact Set.mem_biUnion hi hωk
        rw [hB'_unit_val_notMem hωH, sub_self, add_zero]
        exact hJ_out ω ⟨hωJ, hωH⟩
    · by_contra hlt
      push Not at hlt
      rw [upperPrevision_def, csInf_lt_iff (hB.bddBelow_upperSeparatingSet hH hX)
        (upperSeparatingSet_nonempty B hH hX)] at hlt
      rcases hlt with ⟨c, hc_mem, hcμ⟩
      rw [mem_upperSeparatingSet_iff] at hc_mem
      rcases hc_mem with ⟨J, s, hJ_out, hJ_in⟩
      let K : Finset (ι ⊕ Unit) := insert (Sum.inr ()) (J.image Sum.inl)
      let t : ι ⊕ Unit → ℝ := Sum.elim s (fun _ ↦ -1)
      refine hB' K (Finset.insert_nonempty _ _) t fun ω hω ↦ ?_
      have hsub_union :
          ∑ k ∈ K, t k * ((B' k).quantity ω - (B' k).prevision) =
            (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) -
              ((B' (Sum.inr ())).quantity ω - μ) := by
        have hnot : Sum.inr () ∉ J.image Sum.inl := by simp
        rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ hab ↦ Sum.inl_injective hab)]
        simp [t, B', qμ, sub_eq_add_neg, add_comm]
      rw [hsub_union]
      by_cases hωH : ω ∈ H
      · rw [hB'_unit_val_mem hωH]
        linarith [hJ_in ω hωH]
      · have hωJ : ω ∈ ⋃ i ∈ J, (B i).active := by
          simp only [K, mem_iUnion, Finset.mem_insert, Finset.mem_image, exists_prop] at hω
          rcases hω with ⟨k, rfl | ⟨i, hi, rfl⟩, hωk⟩
          · exact False.elim (hωH hωk)
          · exact Set.mem_biUnion hi hωk
        rw [hB'_unit_val_notMem hωH, sub_self, sub_zero]
        exact hJ_out ω ⟨hωJ, hωH⟩
  · rintro ⟨hlow, hupp⟩ K hK t hpos
    let J : Finset ι := K.preimage Sum.inl Sum.inl_injective.injOn
    let u : ℝ := if Sum.inr () ∈ K then t (Sum.inr ()) else 0
    have hsplit : ∀ ω : Ω,
        ∑ k ∈ K, t k * ((B' k).quantity ω - (B' k).prevision) =
          (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) +
            u * ((B' (Sum.inr ())).quantity ω - μ) := by
      intro ω
      have hinl :
          ∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision) =
            ∑ k ∈ J.image Sum.inl, t k * ((B' k).quantity ω - (B' k).prevision) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Sum.inl_injective hab)]
        rfl
      by_cases hunit : Sum.inr () ∈ K
      · have hK_eq : K = insert (Sum.inr ()) (J.image Sum.inl) := by
          ext k
          rcases k with i | ⟨⟩
          · simp [J]
          · simp [hunit]
        have hnot : Sum.inr () ∉ J.image Sum.inl := by simp
        rw [hK_eq, Finset.sum_insert hnot, ← hinl]
        simp [u, hunit, hB'_unit_prev, add_comm]
      · have hK_eq : K = J.image Sum.inl := by
          ext k
          rcases k with i | ⟨⟩
          · simp [J]
          · simp [hunit]
        rw [hK_eq, ← hinl]
        simp [u, hunit]
    have hact_inl : ∀ {ω}, ω ∈ ⋃ i ∈ J, (B i).active → ω ∈ ⋃ k ∈ K, (B' k).active := by
      intro ω hω
      simp only [J, mem_iUnion, Finset.mem_preimage, exists_prop] at hω
      rcases hω with ⟨i, hi, hωi⟩
      exact Set.mem_biUnion hi hωi
    rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
    · have hu_pos' : 0 < -u := neg_pos.mpr hu_neg
      let s : ι → ℝ := fun i ↦ t (Sum.inl i) / (-u)
      have hJ_out : ∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) := by
        intro ω hω
        have hlt := hpos ω (hact_inl hω.1)
        rw [hsplit ω, hB'_unit_val_notMem hω.2, sub_self, mul_zero, add_zero] at hlt
        have hdiv :
            ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) =
              (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / (-u) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [s, div_eq_mul_inv]
          ring
        rw [hdiv]
        exact div_pos hlt hu_pos'
      have h_in : ∀ ω ∈ H,
          X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) < μ := by
        intro ω hωH
        have hωK : ω ∈ ⋃ k ∈ K, (B' k).active := by
          have hunit : Sum.inr () ∈ K := by
            by_contra hnot
            simp [u, hnot] at hu_neg
          exact Set.mem_biUnion hunit hωH
        have hlt := hpos ω hωK
        rw [hsplit ω, hB'_unit_val_mem hωH] at hlt
        have hdiv :
            ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) =
              (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / (-u) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [s, div_eq_mul_inv]
          ring
        rw [hdiv]
        have h1 :
            (-u) * (X ω - μ) < ∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision) := by
          linarith
        have h2 :
            X ω - μ < (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / (-u) :=
          (lt_div_iff₀' hu_pos').mpr h1
        linarith
      let f : Ω → ℝ := fun ω ↦ X ω - ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)
      have hfin : (f '' H).Finite := finite_image_sub_gamble B J s X H hX
      let c : ℝ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr (hH.image f))
      have hc_mem : c ∈ hfin.toFinset := Finset.max'_mem _ _
      rcases hfin.mem_toFinset.mp hc_mem with ⟨ω₀, hω₀, hω₀_eq⟩
      have hc_sep : c ∈ upperSeparatingSet B X H := by
        rw [mem_upperSeparatingSet_iff]
        refine ⟨J, s, hJ_out, fun ω hω ↦ ?_⟩
        exact Finset.le_max' hfin.toFinset (f ω) (hfin.mem_toFinset.mpr (Set.mem_image_of_mem f hω))
      have hle_upp : upperPrevision B X H ≤ c :=
        csInf_le (hB.bddBelow_upperSeparatingSet hH hX) hc_sep
      have hlt0 := h_in ω₀ hω₀
      change f ω₀ < μ at hlt0
      linarith
    · by_cases hJ : J.Nonempty
      · refine hB J hJ (fun i ↦ t (Sum.inl i)) fun ω hω ↦ ?_
        have hlt := hpos ω (hact_inl hω)
        rw [hsplit ω, hu_zero, zero_mul, add_zero] at hlt
        exact hlt
      · rcases hK with ⟨k₀, hk₀⟩
        rcases k₀ with i₀ | ⟨⟩
        · exact False.elim (hJ ⟨i₀, Finset.mem_preimage.mpr hk₀⟩)
        · obtain ⟨ω₀, hω₀⟩ := hH
          have hlt := hpos ω₀ (Set.mem_biUnion hk₀ hω₀)
          rw [hsplit ω₀, Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty, hu_zero,
            zero_mul, add_zero] at hlt
          exact lt_irrefl 0 hlt
    · let s : ι → ℝ := fun i ↦ t (Sum.inl i) / u
      have hJ_out : ∀ ω ∈ (⋃ i ∈ J, (B i).active) \ H,
          0 < ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) := by
        intro ω hω
        have hlt := hpos ω (hact_inl hω.1)
        rw [hsplit ω, hB'_unit_val_notMem hω.2, sub_self, mul_zero, add_zero] at hlt
        have hdiv :
            ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) =
              (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / u := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [s, div_eq_mul_inv]
          ring
        rw [hdiv]
        exact div_pos hlt hu_pos
      have h_in : ∀ ω ∈ H,
          μ < X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) := by
        intro ω hωH
        have hωK : ω ∈ ⋃ k ∈ K, (B' k).active := by
          have hunit : Sum.inr () ∈ K := by
            by_contra hnot
            simp [u, hnot] at hu_pos
          exact Set.mem_biUnion hunit hωH
        have hlt := hpos ω hωK
        rw [hsplit ω, hB'_unit_val_mem hωH] at hlt
        have hdiv :
            ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) =
              (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / u := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [s, div_eq_mul_inv]
          ring
        rw [hdiv]
        have h1 :
            u * (μ - X ω) < ∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision) := by
          linarith
        have h2 :
            μ - X ω < (∑ i ∈ J, t (Sum.inl i) * ((B i).quantity ω - (B i).prevision)) / u :=
          (lt_div_iff₀' hu_pos).mpr h1
        linarith
      let f : Ω → ℝ := fun ω ↦ X ω + ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)
      have hfin : (f '' H).Finite := finite_image_add_gamble B J s X H hX
      let a : ℝ := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr (hH.image f))
      have ha_mem : a ∈ hfin.toFinset := Finset.min'_mem _ _
      rcases hfin.mem_toFinset.mp ha_mem with ⟨ω₀, hω₀, hω₀_eq⟩
      have ha_sep : a ∈ lowerSeparatingSet B X H := by
        rw [mem_lowerSeparatingSet_iff]
        refine ⟨J, s, hJ_out, fun ω hω ↦ ?_⟩
        exact Finset.min'_le hfin.toFinset (f ω) (hfin.mem_toFinset.mpr (Set.mem_image_of_mem f hω))
      have hlow_le : a ≤ lowerPrevision B X H :=
        le_csSup (hB.bddAbove_lowerSeparatingSet hH hX) ha_sep
      have hlt0 := h_in ω₀ hω₀
      change μ < f ω₀ at hlt0
      linarith

/-- Finite inductive extension of de Finetti's Fundamental Theorem of Prevision: any coherent
family `B` extends coherently to any finite family of conditional random quantities `(X k, H k)`
with finite-range `X k` and nonempty `H k`. -/
theorem IsCoherent.exists_coherent_extend_of_finite {Ω ι κ : Type*} [Finite κ]
    {B : ι → AssessedQuantity Ω} (hB : IsCoherent B) (X : κ → Ω → ℝ) (H : κ → Set Ω)
    (hH : ∀ k, (H k).Nonempty) (hX : ∀ k, (Set.range (X k)).Finite) :
    ∃ μ : κ → ℝ,
      IsCoherent (Sum.elim B (fun k ↦ AssessedQuantity.ofConditional (X k) (H k) (hH k) (hX k)
        (μ k))) := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rcases ih (fun k ↦ X (e k)) (fun k ↦ H (e k)) (fun k ↦ hH (e k)) (fun k ↦ hX (e k)) with
      ⟨μ, hμ⟩
    refine ⟨fun k ↦ μ (e.symm k), ?_⟩
    have hcomp := hμ.comp (Sum.map id e.symm)
    have heq :
        (Sum.elim B (fun k ↦ AssessedQuantity.ofConditional (X (e k)) (H (e k))
            (hH (e k)) (hX (e k)) (μ k)) ∘ Sum.map id e.symm) =
          Sum.elim B (fun k ↦ AssessedQuantity.ofConditional (X k) (H k) (hH k) (hX k)
            (μ (e.symm k))) := by
      funext k
      rcases k with i | k
      · rfl
      · simp
    rwa [heq] at hcomp
  | h_empty =>
    refine ⟨fun k ↦ isEmptyElim k, ?_⟩
    have hcomp := hB.comp (Sum.elim id (fun k : PEmpty ↦ isEmptyElim k))
    have heq :
        (B ∘ Sum.elim id (fun k : PEmpty ↦ isEmptyElim k)) =
          Sum.elim B (fun k : PEmpty ↦ AssessedQuantity.ofConditional (X k) (H k) (hH k) (hX k)
            (isEmptyElim k)) := by
      funext k
      rcases k with i | k
      · rfl
      · exact k.elim
    rwa [heq] at hcomp
  | @h_option α _ ih =>
    rcases ih (fun a ↦ X (some a)) (fun a ↦ H (some a)) (fun a ↦ hH (some a))
      (fun a ↦ hX (some a)) with ⟨μ₀, hμ₀⟩
    let B₀ := Sum.elim B (fun a : α ↦ AssessedQuantity.ofConditional (X (some a)) (H (some a))
      (hH (some a)) (hX (some a)) (μ₀ a))
    let μ_none : ℝ := lowerPrevision B₀ (X none) (H none)
    have hmem : μ_none ∈ Set.Icc (lowerPrevision B₀ (X none) (H none))
        (upperPrevision B₀ (X none) (H none)) :=
      ⟨le_rfl, hμ₀.lowerPrevision_le_upperPrevision (hH none) (hX none)⟩
    have hB₁ := (hμ₀.coherent_extend_iff_mem_Icc (hH none) (hX none) μ_none).mpr hmem
    let μ : Option α → ℝ := fun k ↦ Option.elim k μ_none μ₀
    refine ⟨μ, ?_⟩
    let f : ι ⊕ Option α → (ι ⊕ α) ⊕ Unit := fun k ↦ match k with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr none => Sum.inr ()
      | Sum.inr (some a) => Sum.inl (Sum.inr a)
    have hcomp := hB₁.comp f
    have heq :
        (Sum.elim B₀ (fun _ : Unit ↦ AssessedQuantity.ofConditional (X none) (H none)
            (hH none) (hX none) μ_none) ∘ f) =
          Sum.elim B (fun k ↦ AssessedQuantity.ofConditional (X k) (H k) (hH k) (hX k) (μ k)) := by
      funext k
      rcases k with i | (_ | a) <;> rfl
    rwa [heq] at hcomp

end FundamentalTheorem

/-! ### 3. Stratified probability layers and quasi-conjunction criterion for constant-`1` -/

section StratifiedAndQuasiConjunction

/-- **Stratified probability-layer criterion for coherence**: if there exist finitely many finite
supports `S r` and nonnegative weights `w r` such that each assessed quantity `B i` has a positive
active weight on layer `r i`, vanishes on earlier layers `r' < r i`, and has zero weighted net
payoff on `S (r i)`, then `B` is coherent. -/
theorem IsCoherent.of_stratified_layers {Ω ι : Type*} {B : ι → AssessedQuantity Ω} {m : ℕ}
    (S : Fin m → Finset Ω) (w : Fin m → Ω → ℝ) (hw_nonneg : ∀ r ω, 0 ≤ w r ω)
    (r : ι → Fin m)
    (hpos_wt : ∀ i, ∃ ω ∈ S (r i), ω ∈ (B i).active ∧ 0 < w (r i) ω)
    (hearlier : ∀ i, ∀ r' < r i, ∀ ω ∈ S r', ω ∈ (B i).active → w r' ω = 0)
    (hzero : ∀ i, ∑ ω ∈ S (r i), w (r i) ω * ((B i).quantity ω - (B i).prevision) = 0) :
    IsCoherent B := by
  classical
  intro J hJ s hpos
  let R : Finset (Fin m) := J.image r
  have hR : R.Nonempty := hJ.image r
  let r₀ : Fin m := R.min' hR
  have hr₀_mem : r₀ ∈ R := Finset.min'_mem R hR
  rcases Finset.mem_image.mp hr₀_mem with ⟨i₀, hi₀, hri₀⟩
  have hr₀_le : ∀ i ∈ J, r₀ ≤ r i := fun i hi ↦
    Finset.min'_le R (r i) (Finset.mem_image_of_mem r hi)
  have hterm_zero : ∀ i ∈ J,
      ∑ ω ∈ S r₀, w r₀ ω * ((B i).quantity ω - (B i).prevision) = 0 := by
    intro i hi
    rcases (hr₀_le i hi).eq_or_lt with heq | hlt
    · rw [heq]
      exact hzero i
    · refine Finset.sum_eq_zero fun ω hω ↦ ?_
      by_cases hact : ω ∈ (B i).active
      · rw [hearlier i r₀ hlt ω hω hact, zero_mul]
      · rw [(B i).sub_prevision_eq_zero_of_notMem hact, mul_zero]
  have hsum_G :
      ∑ ω ∈ S r₀, w r₀ ω * (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) = 0 := by
    have hswap :
        ∑ ω ∈ S r₀, w r₀ ω * (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) =
          ∑ i ∈ J, s i * (∑ ω ∈ S r₀, w r₀ ω * ((B i).quantity ω - (B i).prevision)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hterm_zero i hi, mul_zero]
  obtain ⟨ω₀, hω₀S, hω₀act, hw₀pos⟩ := hpos_wt i₀
  rw [hri₀] at hω₀S hw₀pos
  have hterm_nonneg : ∀ ω ∈ S r₀,
      0 ≤ w r₀ ω * (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) := by
    intro ω _
    by_cases hact : ω ∈ ⋃ i ∈ J, (B i).active
    · exact mul_nonneg (hw_nonneg r₀ ω) (hpos ω hact).le
    · have hg0 : ∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ω ∉ (B i).active := fun hmem ↦ hact (Set.mem_biUnion hi hmem)
          rw [(B i).sub_prevision_eq_zero_of_notMem hnot, mul_zero]
      rw [hg0, mul_zero]
  have hω₀_pos :
      0 < w r₀ ω₀ * (∑ i ∈ J, s i * ((B i).quantity ω₀ - (B i).prevision)) :=
    mul_pos hw₀pos (hpos ω₀ (Set.mem_biUnion hi₀ hω₀act))
  have hsum_pos :
      0 < ∑ ω ∈ S r₀, w r₀ ω * (∑ i ∈ J, s i * ((B i).quantity ω - (B i).prevision)) :=
    Finset.sum_pos' hterm_nonneg ⟨ω₀, hω₀S, hω₀_pos⟩
  linarith

/-- Single-layer specialization of `IsCoherent.of_stratified_layers`: a nonnegative weight
function `w` on a finite support `S` giving every bet a positive active weight and zero net
weighted payoff guarantees coherence. -/
theorem IsCoherent.of_nonneg_weights {Ω ι : Type*} {B : ι → AssessedQuantity Ω}
    (S : Finset Ω) (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω)
    (hpos_wt : ∀ i, ∃ ω ∈ S, ω ∈ (B i).active ∧ 0 < w ω)
    (hzero : ∀ i, ∑ ω ∈ S, w ω * ((B i).quantity ω - (B i).prevision) = 0) :
    IsCoherent B :=
  IsCoherent.of_stratified_layers (m := 1) (fun _ ↦ S) (fun _ ↦ w) (fun _ ↦ hw_nonneg)
    (fun _ ↦ 0) hpos_wt (fun _ _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)) hzero

/-- **Characterization of constant-`1` coherence**: assessing `P(e) = 1` for every `e : ι →
ConditionalEvent Ω` is coherent if and only if every nonempty finite subfamily `J` admits a sample
point `ω ∈ ⋃ i ∈ J, (e i).condition` realizing every active member as true. -/
theorem isCoherent_const_one_iff_forall_exists {Ω ι : Type*} (e : ι → ConditionalEvent Ω) :
    IsCoherent (fun i ↦ AssessedQuantity.ofConditionalEvent (e i) 1) ↔
      ∀ (J : Finset ι), J.Nonempty →
        ∃ ω ∈ ⋃ i ∈ J, (e i).condition, ∀ i ∈ J, ω ∈ (e i).condition → ω ∈ (e i).event := by
  classical
  constructor
  · intro hB J hJ
    by_contra hno
    push Not at hno
    refine hB J hJ (fun _ ↦ -1) fun ω hω ↦ ?_
    have hω' : ω ∈ ⋃ i ∈ J, (e i).condition := by
      simpa [AssessedQuantity.ofConditionalEvent_active] using hω
    obtain ⟨i₀, hi₀, hH₀, hE₀⟩ := hno ω hω'
    have hterm_nonneg : ∀ i ∈ J,
        0 ≤ (-1 : ℝ) *
          ((AssessedQuantity.ofConditionalEvent (e i) 1).quantity ω -
            (AssessedQuantity.ofConditionalEvent (e i) 1).prevision) := by
      intro i _
      simp only [AssessedQuantity.ofConditionalEvent_quantity,
        AssessedQuantity.ofConditionalEvent_prevision]
      by_cases hH : ω ∈ (e i).condition
      · by_cases hE : ω ∈ (e i).event
        · rw [(e i).indicator_of_mem_inter hE hH]; norm_num
        · rw [(e i).indicator_of_notMem_event hE hH]; norm_num
      · rw [(e i).indicator_of_notMem_condition hH]; norm_num
    have hterm_pos :
        0 < (-1 : ℝ) *
          ((AssessedQuantity.ofConditionalEvent (e i₀) 1).quantity ω -
            (AssessedQuantity.ofConditionalEvent (e i₀) 1).prevision) := by
      simp only [AssessedQuantity.ofConditionalEvent_quantity,
        AssessedQuantity.ofConditionalEvent_prevision]
      rw [(e i₀).indicator_of_notMem_event hE₀ hH₀]
      norm_num
    exact Finset.sum_pos' (fun i hi ↦ hterm_nonneg i hi) ⟨i₀, hi₀, hterm_pos⟩
  · intro hqc J hJ s hpos
    obtain ⟨ω₀, hω₀, hall⟩ := hqc J hJ
    have hω₀' : ω₀ ∈ ⋃ i ∈ J, (AssessedQuantity.ofConditionalEvent (e i) 1).active := by
      simpa [AssessedQuantity.ofConditionalEvent_active] using hω₀
    have hzero :
        ∑ i ∈ J,
          s i * ((AssessedQuantity.ofConditionalEvent (e i) 1).quantity ω₀ -
            (AssessedQuantity.ofConditionalEvent (e i) 1).prevision) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [AssessedQuantity.ofConditionalEvent_quantity,
        AssessedQuantity.ofConditionalEvent_prevision]
      by_cases hH : ω₀ ∈ (e i).condition
      · rw [(e i).indicator_of_mem_inter (hall i hi hH) hH, sub_self, mul_zero]
      · rw [(e i).indicator_of_notMem_condition hH, sub_self, mul_zero]
    have hlt := hpos ω₀ hω₀'
    rw [hzero] at hlt
    exact lt_irrefl 0 hlt

/-- **Quasi-conjunction criterion for constant-`1` coherence**: assessing `P(e) = 1` on `e : ι →
ConditionalEvent Ω` is coherent if and only if for every nonempty finite `J : Finset ι`, the true
part of `ConditionalEvent.quasiConjunction (e '' ↑J)` is nonempty. -/
theorem isCoherent_const_one_iff_quasiConjunction {Ω ι : Type*} (e : ι → ConditionalEvent Ω) :
    IsCoherent (fun i ↦ AssessedQuantity.ofConditionalEvent (e i) 1) ↔
      ∀ (J : Finset ι) (hJ : J.Nonempty),
        let qc := ConditionalEvent.quasiConjunction (e '' ↑J) (hJ.to_set.image e)
        (qc.event ∩ qc.condition).Nonempty := by
  rw [isCoherent_const_one_iff_forall_exists]
  constructor
  · intro h J hJ
    obtain ⟨ω, hω, hall⟩ := h J hJ
    refine ⟨ω, ?_⟩
    rw [ConditionalEvent.mem_quasiConjunction_true_iff]
    constructor
    · simp only [mem_iUnion, exists_prop] at hω
      rcases hω with ⟨i, hi, hHi⟩
      exact ⟨e i, Set.mem_image_of_mem e hi, hHi⟩
    · rintro _ ⟨i, hi, rfl⟩ hHi
      exact hall i hi hHi
  · intro h J hJ
    obtain ⟨ω, hω⟩ := h J hJ
    rw [ConditionalEvent.mem_quasiConjunction_true_iff] at hω
    rcases hω with ⟨⟨_, ⟨i, hi, rfl⟩, hHi⟩, hall⟩
    exact ⟨ω, Set.mem_biUnion hi hHi, fun j hj hHj ↦ hall (e j) (Set.mem_image_of_mem e hj) hHj⟩

end StratifiedAndQuasiConjunction

/-! ### 4. Concrete `Fin 3` witnesses for extension intervals and stratified layers -/

section Fin3Witnesses

/-- Indicator of `{0}` on `Fin 3`, taking value `1` at `0` and `0` elsewhere. -/
def fin3StrictGapIndicator : Fin 3 → ℝ := fun ω ↦ if ω = 0 then 1 else 0

/-- Finiteness of the range of `fin3StrictGapIndicator`. -/
theorem fin3StrictGapIndicator_finite : (Set.range fin3StrictGapIndicator).Finite :=
  Set.toFinite _

/-- Two-layer coherent book on `Fin 3`: `P({0} ∣ {0, 1, 2}) = 0` (supported on layer `0` at `{2}`)
and `P({0} ∣ {0, 1}) = 1 / 2` (supported on layer `1` at `{0, 1}`). -/
noncomputable def fin3TwoLayerBook : Fin 2 → AssessedQuantity (Fin 3) :=
  fun i ↦
    if i = 0 then
      AssessedQuantity.ofConditional fin3StrictGapIndicator ({0, 1, 2} : Set (Fin 3))
        (Set.insert_nonempty 0 {1, 2}) fin3StrictGapIndicator_finite 0
    else AssessedQuantity.ofConditionalEvent fin3ConditionalEventZero (1 / 2)

/-- Concrete stratified two-layer coherence witness on `Fin 3`. -/
theorem isCoherent_fin3TwoLayerBook : IsCoherent fin3TwoLayerBook := by
  let S : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {2} else {0, 1}
  let w : Fin 2 → Fin 3 → ℝ := fun k ω ↦
    if k = 0 then (if ω = 2 then 1 else 0) else (if ω = 0 ∨ ω = 1 then 1 / 2 else 0)
  let r : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  refine IsCoherent.of_stratified_layers S w (fun k ω ↦ ?_) r ?_ ?_ ?_
  · dsimp [w]
    split_ifs <;> norm_num
  · intro i
    fin_cases i
    · refine ⟨2, by simp [S, r], ?_, by simp [w, r]⟩
      change (2 : Fin 3) ∈ ({0, 1, 2} : Set (Fin 3))
      simp
    · refine ⟨0, by simp [S, r],
        by simp [fin3TwoLayerBook, fin3ConditionalEventZero_condition], by simp [w, r]⟩
  · intro i r' hr' ω hωS hωact
    fin_cases i
    · exact False.elim (Nat.not_lt_zero _ hr')
    · have hr'0 : r' = 0 := Fin.ext (by omega)
      subst hr'0
      have hω2 : ω = 2 := by simpa [S] using hωS
      exfalso
      have hmem : ω ∈ ({0, 1} : Set (Fin 3)) := hωact
      rw [hω2] at hmem
      simp at hmem
  · intro i
    fin_cases i
    · have hS0 : S (r 0) = {2} := rfl
      have hw2 : w (r 0) 2 = 1 := rfl
      have hq : (fin3TwoLayerBook 0).quantity 2 = 0 := by
        simp [fin3TwoLayerBook, fin3StrictGapIndicator]
      have hp : (fin3TwoLayerBook 0).prevision = 0 := rfl
      change ∑ ω ∈ S (r 0),
          w (r 0) ω * ((fin3TwoLayerBook 0).quantity ω - (fin3TwoLayerBook 0).prevision) = 0
      rw [hS0, Finset.sum_singleton, hw2, hq, hp]
      norm_num
    · have hS1 : S (r 1) = {0, 1} := rfl
      have hq0 : (fin3TwoLayerBook 1).quantity 0 = 1 := by
        change fin3ConditionalEventZero.indicator (1 / 2) 0 = 1
        exact ConditionalEvent.indicator_of_mem_inter
          (by simp [fin3ConditionalEventZero_event])
          (by simp [fin3ConditionalEventZero_condition])
      have hq1 : (fin3TwoLayerBook 1).quantity 1 = 0 := by
        change fin3ConditionalEventZero.indicator (1 / 2) 1 = 0
        exact ConditionalEvent.indicator_of_notMem_event
          (by simp [fin3ConditionalEventZero_event])
          (by simp [fin3ConditionalEventZero_condition])
      have hp : (fin3TwoLayerBook 1).prevision = 1 / 2 := rfl
      change ∑ ω ∈ S (r 1),
          w (r 1) ω * ((fin3TwoLayerBook 1).quantity ω - (fin3TwoLayerBook 1).prevision) = 0
      rw [hS1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hq0, hq1, hp]
      simp [w, r]
      norm_num

/-- Concrete `Fin 3` witness for `lowerPrevision < upperPrevision`: given `P({0} ∣ {0, 1}) = 1 / 2`,
the unconditional indicator `1_{0}` on `{0, 1, 2}` admits coherent extensions at both `0` and
`1 / 2`, so `lowerPrevision < upperPrevision`. -/
theorem strict_prevision_gap_fin3 :
    let B : Fin 1 → AssessedQuantity (Fin 3) :=
      fun _ ↦ AssessedQuantity.ofConditionalEvent fin3ConditionalEventZero (1 / 2)
    lowerPrevision B fin3StrictGapIndicator ({0, 1, 2} : Set (Fin 3)) <
      upperPrevision B fin3StrictGapIndicator ({0, 1, 2} : Set (Fin 3)) := by
  let B : Fin 1 → AssessedQuantity (Fin 3) :=
    fun _ ↦ AssessedQuantity.ofConditionalEvent fin3ConditionalEventZero (1 / 2)
  have hB : IsCoherent B := by
    refine IsCoherent.of_nonneg_weights ({0, 1} : Finset (Fin 3)) (fun _ ↦ 1 / 2)
      (fun _ ↦ by norm_num) ?_ ?_
    · intro _
      exact ⟨0, by simp, by simp [B, fin3ConditionalEventZero_condition], by norm_num⟩
    · intro _
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      have h0 : (B 0).quantity 0 = 1 := by
        simp only [B, AssessedQuantity.ofConditionalEvent_quantity]
        exact ConditionalEvent.indicator_of_mem_inter
          (by simp [fin3ConditionalEventZero_event])
          (by simp [fin3ConditionalEventZero_condition])
      have h1 : (B 0).quantity 1 = 0 := by
        change fin3ConditionalEventZero.indicator (1 / 2) 1 = 0
        exact ConditionalEvent.indicator_of_notMem_event
          (by simp [fin3ConditionalEventZero_event])
          (by simp [fin3ConditionalEventZero_condition])
      have hp : (B 0).prevision = 1 / 2 := rfl
      rw [h0, h1, hp]
      norm_num
  have hH : ({0, 1, 2} : Set (Fin 3)).Nonempty := ⟨0, by simp⟩
  have hX := fin3StrictGapIndicator_finite
  have h0_coh :
      IsCoherent (Sum.elim B (fun _ : Unit ↦
        AssessedQuantity.ofConditional fin3StrictGapIndicator
          ({0, 1, 2} : Set (Fin 3)) hH hX 0)) := by
    let f : Fin 1 ⊕ Unit → Fin 2 := fun k ↦ match k with
      | Sum.inl _ => 1
      | Sum.inr () => 0
    have hcomp := isCoherent_fin3TwoLayerBook.comp f
    have heq : (fin3TwoLayerBook ∘ f) = Sum.elim B (fun _ : Unit ↦
        AssessedQuantity.ofConditional fin3StrictGapIndicator
          ({0, 1, 2} : Set (Fin 3)) hH hX 0) := by
      funext k
      rcases k with i | ⟨⟩
      · simp [f, fin3TwoLayerBook, B]
      · simp [f, fin3TwoLayerBook]
    rwa [heq] at hcomp
  have hhalf_coh :
      IsCoherent (Sum.elim B (fun _ : Unit ↦
        AssessedQuantity.ofConditional fin3StrictGapIndicator
          ({0, 1, 2} : Set (Fin 3)) hH hX (1 / 2))) := by
    refine IsCoherent.of_nonneg_weights ({0, 1} : Finset (Fin 3)) (fun _ ↦ 1 / 2)
      (fun _ ↦ by norm_num) ?_ ?_
    · rintro (i | ⟨⟩)
      · exact ⟨0, by simp, by simp [B, fin3ConditionalEventZero_condition], by norm_num⟩
      · exact ⟨0, by simp, by simp, by norm_num⟩
    · rintro (i | ⟨⟩)
      · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        have h0 : (B i).quantity 0 = 1 := by
          simp only [B, AssessedQuantity.ofConditionalEvent_quantity]
          exact ConditionalEvent.indicator_of_mem_inter
            (by simp [fin3ConditionalEventZero_event])
            (by simp [fin3ConditionalEventZero_condition])
        have h1 : (B i).quantity 1 = 0 := by
          change fin3ConditionalEventZero.indicator (1 / 2) 1 = 0
          exact ConditionalEvent.indicator_of_notMem_event
            (by simp [fin3ConditionalEventZero_event])
            (by simp [fin3ConditionalEventZero_condition])
        have hp : (B i).prevision = 1 / 2 := rfl
        simp only [Sum.elim_inl]
        rw [h0, h1, hp]
        norm_num
      · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        have h0 : (AssessedQuantity.ofConditional fin3StrictGapIndicator
            ({0, 1, 2} : Set (Fin 3)) hH hX (1 / 2)).quantity 0 = 1 := by
          simp [fin3StrictGapIndicator]
        have h1 : (AssessedQuantity.ofConditional fin3StrictGapIndicator
            ({0, 1, 2} : Set (Fin 3)) hH hX (1 / 2)).quantity 1 = 0 := by
          simp [fin3StrictGapIndicator]
        have hp : (AssessedQuantity.ofConditional fin3StrictGapIndicator
            ({0, 1, 2} : Set (Fin 3)) hH hX (1 / 2)).prevision = 1 / 2 := rfl
        simp only [Sum.elim_inr]
        rw [h0, h1, hp]
        norm_num
  have hmem0 := (hB.coherent_extend_iff_mem_Icc hH hX 0).mp h0_coh
  have hmemhalf := (hB.coherent_extend_iff_mem_Icc hH hX (1 / 2)).mp hhalf_coh
  dsimp only
  linarith [hmem0.1, hmemhalf.2]

end Fin3Witnesses

end PaperLib.ProbabilityTheory
