module

public import PaperLib.Probability.AncestralGraph.Defs
public import Mathlib.Probability.Independence.Conditional

/-!
# Measure-Theoretic Conditional Independence Bridges and Semi-Graphoid Calculus

Bridge lemmas connecting `TauCeti.Probability.blockSigma`,
`PaperLib.Probability.GraphicalModel.Graphoid` (`ProbabilityTheory.blockCondIndep`), and
Mathlib's `ProbabilityTheory.CondIndep` to the disjoint-subset semi-graphoid framework used for
ancestral graphical models (Dawid 1979, Pearl 1988, Lauritzen 1996).

## Main declarations

- `ProbabilityTheory.blockSigma_singleton`, `ProbabilityTheory.blockSigma_insert`,
  `ProbabilityTheory.blockSigma_iUnion`
- `ProbabilityTheory.condIndep_of_le_left`, `ProbabilityTheory.condIndep_of_le_right`,
  `ProbabilityTheory.CondIndep.weak_union_sup`, `ProbabilityTheory.condIndep_bot_iff`
- `ProbabilityTheory.blockCondIndep_iff_condExp_inter`,
  `ProbabilityTheory.isDisjointSemiGraphoid_blockCondIndep`,
  `ProbabilityTheory.blockCondIndep_empty_right`,
  `ProbabilityTheory.blockCondIndep_empty_left`,
  `ProbabilityTheory.blockCondIndep_symm`, `ProbabilityTheory.blockCondIndep_comm`,
  `ProbabilityTheory.blockCondIndep_mono_left`,
  `ProbabilityTheory.blockCondIndep_mono_right`,
  `ProbabilityTheory.blockCondIndep_weak_union`,
  `ProbabilityTheory.blockCondIndep_contraction`,
  `ProbabilityTheory.blockCondIndep_sdiff_iff`
- `ProbabilityTheory.condIndep_comap_blockSigma_of_measurable_left`,
  `ProbabilityTheory.condIndep_comap_blockSigma_of_measurable_right`,
  `ProbabilityTheory.blockCondIndep_of_measurable_left`,
  `ProbabilityTheory.blockCondIndep_of_measurable_right`,
  `ProbabilityTheory.blockCondIndep_empty_iff_indep`,
  `ProbabilityTheory.blockCondIndep_empty_of_iIndepFun`
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Coordinate-Subset Pullback Sub-$\sigma$-Algebra Lattice Lemmas -/

section BlockSigma

variable {V Ω : Type*} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]

/-- The pullback $\sigma$-algebra `blockSigma X {v}` of a singleton `{v}` is
`MeasurableSpace.comap (X v) inferInstance`. -/
@[simp] theorem blockSigma_singleton (X : ∀ v, Ω → 𝒳 v) (v : V) :
    blockSigma X ({v} : Set V) = MeasurableSpace.comap (X v) inferInstance := by
  simp [blockSigma_def]

/-- Inserting a coordinate `v` takes the supremum with `MeasurableSpace.comap (X v) _`. -/
theorem blockSigma_insert (X : ∀ v, Ω → 𝒳 v) (v : V) (S : Set V) :
    blockSigma X (insert v S) = MeasurableSpace.comap (X v) inferInstance ⊔ blockSigma X S := by
  rw [← Set.singleton_union, blockSigma_union, blockSigma_singleton]

/-- Indexed union distributes as indexed supremum of coordinate-subset $\sigma$-algebras. -/
theorem blockSigma_iUnion {ι : Sort*} (X : ∀ v, Ω → 𝒳 v) (S : ι → Set V) :
    blockSigma X (⋃ i, S i) = ⨆ i, blockSigma X (S i) := by
  simp only [blockSigma_def, Set.mem_iUnion, iSup_exists, iSup_comm (ι' := ι)]

end BlockSigma

/-! ### 2. Sub-$\sigma$-Algebra Conditional Independence Helpers -/

section CondIndepHelpers

variable {Ω : Type*}

/-- Left deterministic conditioning for `CondIndep`: if `m₁ ≤ m' ≤ mΩ` and `m₂ ≤ mΩ`, then `m₁`
and `m₂` are conditionally independent given `m'` under any finite measure on a standard Borel
space. -/
theorem condIndep_of_le_left {m' m₁ m₂ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ m') (hm₂ : m₂ ≤ mΩ) :
    CondIndep m' m₁ m₂ hm' μ :=
  (subsigmaCondIndep_iff_condIndep hm' (hm₁.trans hm') hm₂).mp
    (subsigmaCondIndep_of_le_left hm' hm₁ hm₂)

/-- Right deterministic conditioning for `CondIndep`: if `m₂ ≤ m' ≤ mΩ` and `m₁ ≤ mΩ`, then `m₁`
and `m₂` are conditionally independent given `m'` under any finite measure on a standard Borel
space. -/
theorem condIndep_of_le_right {m' m₁ m₂ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ m') :
    CondIndep m' m₁ m₂ hm' μ :=
  (condIndep_of_le_left hm' hm₂ hm₁).symm

/-- Measure-theoretic weak union for `CondIndep` on a standard Borel space: if `m₁` is
conditionally independent of `m₂ ⊔ m₃` given `m'`, then `m₁` is conditionally independent of `m₂`
given `m' ⊔ m₃`. -/
theorem CondIndep.weak_union_sup {m' m₁ m₂ m₃ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hm₃ : m₃ ≤ mΩ) (h : CondIndep m' m₁ (m₂ ⊔ m₃) hm' μ) :
    CondIndep (m' ⊔ m₃) m₁ m₂ (sup_le hm' hm₃) μ :=
  (subsigmaCondIndep_iff_condIndep (sup_le hm' hm₃) hm₁ hm₂).mp <|
    ((subsigmaCondIndep_iff_condIndep hm' hm₁ (sup_le hm₂ hm₃)).mpr h).weak_union_sup
      hm' hm₁ hm₂ hm₃

/-- Under a probability measure on a standard Borel space, conditional independence given the
bottom $\sigma$-algebra `⊥` is equivalent to unconditional independence `Indep m₁ m₂ μ`. -/
theorem condIndep_bot_iff {m₁ m₂ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    CondIndep ⊥ m₁ m₂ bot_le μ ↔ Indep m₁ m₂ μ := by
  rw [condIndep_iff ⊥ m₁ m₂ bot_le hm₁ hm₂ μ, Indep_iff m₁ m₂ μ]
  have hbot : ∀ {s : Set Ω}, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ (μ s).toReal := by
    intro s hs
    rw [condExp_bot, show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hs]
    simp [measureReal_def]
  refine forall₂_congr fun t₁ t₂ ↦ imp_congr_right fun ht₁ ↦ imp_congr_right fun ht₂ ↦ ?_
  have hm_t₁ : MeasurableSet t₁ := hm₁ _ ht₁
  have hm_t₂ : MeasurableSet t₂ := hm₂ _ ht₂
  rw [hbot (hm_t₁.inter hm_t₂), hbot hm_t₁, hbot hm_t₂]
  have hprod : ((fun _ : Ω ↦ (μ t₁).toReal) * fun _ : Ω ↦ (μ t₂).toReal) =
      fun _ : Ω ↦ (μ t₁ * μ t₂).toReal := by
    ext
    simp [ENNReal.toReal_mul]
  rw [hprod]
  refine ⟨fun hae ↦ ?_, fun heq ↦ Filter.EventuallyEq.of_eq (funext fun _ ↦ congrArg _ heq)⟩
  have hreal : (μ (t₁ ∩ t₂)).toReal = (μ t₁ * μ t₂).toReal := hae.exists.choose_spec
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp hreal

end CondIndepHelpers

/-! ### 3. Pearl's Semi-Graphoid Theorem for `blockCondIndep` -/

section BlockCondIndep

variable {V Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]

/-- Indicator conditional-expectation characterization of `blockCondIndep X μ A B C` on a
standard Borel finite-measure space. -/
theorem blockCondIndep_iff_condExp_inter [StandardBorelSpace Ω] (X : ∀ v, Ω → 𝒳 v)
    (hX : ∀ v, Measurable (X v)) (μ : Measure Ω) [IsFiniteMeasure μ] (A B C : Set V) :
    blockCondIndep X μ A B C ↔
      ∀ t₁ t₂, MeasurableSet[blockSigma X A] t₁ → MeasurableSet[blockSigma X B] t₂ →
        μ[Set.indicator (t₁ ∩ t₂) (fun _ ↦ (1 : ℝ)) | blockSigma X C] =ᵐ[μ]
          μ[Set.indicator t₁ (fun _ ↦ (1 : ℝ)) | blockSigma X C] *
            μ[Set.indicator t₂ (fun _ ↦ (1 : ℝ)) | blockSigma X C] := by
  rw [blockCondIndep_iff_condIndep hX A B C,
    condIndep_iff (blockSigma X C) (blockSigma X A) (blockSigma X B)
      (blockSigma_le C fun _ _ ↦ hX _) (blockSigma_le A fun _ _ ↦ hX _)
      (blockSigma_le B fun _ _ ↦ hX _) μ]

/-- **Pearl's Semi-Graphoid Theorem**: `blockCondIndep X μ` satisfies the disjoint-subset
semi-graphoid axioms (`IsDisjointSemiGraphoid`). -/
theorem isDisjointSemiGraphoid_blockCondIndep {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsDisjointSemiGraphoid (blockCondIndep X μ) :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).isDisjointSemiGraphoid

/-- Right triviality: every coordinate subset `A` is conditionally independent of `∅` given `C`. -/
theorem blockCondIndep_empty_right {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] (A C : Set V) :
    blockCondIndep X μ A ∅ C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).trivial_right A C

/-- Left triviality: `∅` is conditionally independent of every coordinate subset `B` given `C`. -/
theorem blockCondIndep_empty_left {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] (B C : Set V) :
    blockCondIndep X μ ∅ B C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).trivial_left B C

/-- Symmetry of `blockCondIndep` in its first two subset arguments. -/
theorem blockCondIndep_symm {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B C : Set V} (h : blockCondIndep X μ A B C) :
    blockCondIndep X μ B A C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).symm h

/-- Equivalence form of symmetry for `blockCondIndep`. -/
theorem blockCondIndep_comm {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B C : Set V} :
    blockCondIndep X μ A B C ↔ blockCondIndep X μ B A C :=
  ⟨blockCondIndep_symm hX, blockCondIndep_symm hX⟩

/-- Left subset monotonicity of `blockCondIndep`. -/
theorem blockCondIndep_mono_left {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A A' B C : Set V} (hA : A' ⊆ A)
    (h : blockCondIndep X μ A B C) :
    blockCondIndep X μ A' B C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).mono_left hA h

/-- Right subset monotonicity of `blockCondIndep`. -/
theorem blockCondIndep_mono_right {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B B' C : Set V} (hB : B' ⊆ B)
    (h : blockCondIndep X μ A B C) :
    blockCondIndep X μ A B' C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).mono_right hB h

/-- Weak union for `blockCondIndep`: `A ⟂ (B ∪ D) | C` implies `A ⟂ B | (C ∪ D)`. -/
theorem blockCondIndep_weak_union {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B D C : Set V}
    (h : blockCondIndep X μ A (B ∪ D) C) :
    blockCondIndep X μ A B (C ∪ D) :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).weak_union h

/-- Contraction for `blockCondIndep`: `A ⟂ B | C` and `A ⟂ D | (B ∪ C)` imply
`A ⟂ (B ∪ D) | C`. -/
theorem blockCondIndep_contraction {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B D C : Set V}
    (h₁ : blockCondIndep X μ A B C) (h₂ : blockCondIndep X μ A D (B ∪ C)) :
    blockCondIndep X μ A (B ∪ D) C :=
  (isSemiGraphoid_blockCondIndep (μ := μ) hX).contraction h₁ h₂

/-- Subtracting `C` from both `A` and `B` leaves `blockCondIndep X μ A B C` unchanged. -/
theorem blockCondIndep_sdiff_iff {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B C : Set V) :
    blockCondIndep X μ (A \ C) (B \ C) C ↔ blockCondIndep X μ A B C := by
  rw [blockCondIndep_sdiff_left_iff hX, blockCondIndep_sdiff_right_iff hX]

end BlockCondIndep

/-! ### 4. Deterministic Conditioning and Mutual Independence Bridges -/

section Bridges

variable {V Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒳 : V → Type*} [∀ v, MeasurableSpace (𝒳 v)]

/-- **Deterministic Conditioning Lemma (pullback form, left)**: if `Y : Ω → β` is measurable with
respect to `blockSigma X K`, then `MeasurableSpace.comap Y inferInstance` is conditionally
independent of `blockSigma X B` given `blockSigma X K` under `μ`. -/
theorem condIndep_comap_blockSigma_of_measurable_left {β : Type*} [MeasurableSpace β]
    [StandardBorelSpace Ω] {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v)) (μ : Measure Ω)
    [IsFiniteMeasure μ] {K : Set V} (B : Set V) {Y : Ω → β}
    (hY : Measurable[blockSigma X K] Y) :
    CondIndep (blockSigma X K) (MeasurableSpace.comap Y inferInstance) (blockSigma X B)
      (blockSigma_le K fun _ _ ↦ hX _) μ :=
  condIndep_of_le_left (blockSigma_le K fun _ _ ↦ hX _) hY.comap_le
    (blockSigma_le B fun _ _ ↦ hX _)

/-- **Deterministic Conditioning Lemma (pullback form, right)**: if `Y : Ω → β` is measurable with
respect to `blockSigma X K`, then `blockSigma X A` is conditionally independent of
`MeasurableSpace.comap Y inferInstance` given `blockSigma X K` under `μ`. -/
theorem condIndep_comap_blockSigma_of_measurable_right {β : Type*} [MeasurableSpace β]
    [StandardBorelSpace Ω] {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Set V) {K : Set V} {Y : Ω → β}
    (hY : Measurable[blockSigma X K] Y) :
    CondIndep (blockSigma X K) (blockSigma X A) (MeasurableSpace.comap Y inferInstance)
      (blockSigma_le K fun _ _ ↦ hX _) μ :=
  (condIndep_comap_blockSigma_of_measurable_left hX μ A hY).symm

/-- **Deterministic Conditioning Lemma**: if every variable `X a` (`a ∈ A`) is measurable with
respect to `blockSigma X C`, then `blockCondIndep X μ A B C` holds for every `B : Set V`. -/
theorem blockCondIndep_of_measurable_left {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set V} (B : Set V) {C : Set V}
    (hA : ∀ a ∈ A, Measurable[blockSigma X C] (X a)) :
    blockCondIndep X μ A B C := by
  rw [blockCondIndep_iff]
  exact subsigmaCondIndep_of_le_left (blockSigma_le C fun _ _ ↦ hX _)
    (blockSigma_le_iff.mpr hA) (blockSigma_le B fun _ _ ↦ hX _)

/-- Symmetric right-hand deterministic conditioning lemma for `blockCondIndep`. -/
theorem blockCondIndep_of_measurable_right {X : ∀ v, Ω → 𝒳 v} (hX : ∀ v, Measurable (X v))
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set V) {B C : Set V}
    (hB : ∀ b ∈ B, Measurable[blockSigma X C] (X b)) :
    blockCondIndep X μ A B C :=
  blockCondIndep_symm hX (blockCondIndep_of_measurable_left hX μ A hB)

/-- Conditioning on `∅` in `blockCondIndep` is equivalent to unconditional independence
`Indep (blockSigma X A) (blockSigma X B) μ`. -/
theorem blockCondIndep_empty_iff_indep [StandardBorelSpace Ω] (X : ∀ v, Ω → 𝒳 v)
    (hX : ∀ v, Measurable (X v)) (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Set V) :
    blockCondIndep X μ A B ∅ ↔ Indep (blockSigma X A) (blockSigma X B) μ := by
  have hcond : blockCondIndep X μ A B ∅ ↔
      CondIndep ⊥ (blockSigma X A) (blockSigma X B) bot_le μ := by
    rw [blockCondIndep_iff_condIndep hX A B ∅]
    simp only [blockSigma_empty]
  exact hcond.trans (condIndep_bot_iff (blockSigma_le A fun _ _ ↦ hX _)
    (blockSigma_le B fun _ _ ↦ hX _))

/-- **Mutual Independence Bridge**: if `(X v)_{v : V}` is mutually independent (`iIndepFun X μ`),
then disjoint subsets `A, B ⊆ V` satisfy `blockCondIndep X μ A B ∅`. -/
theorem blockCondIndep_empty_of_iIndepFun [StandardBorelSpace Ω] {X : ∀ v, Ω → 𝒳 v}
    (hX : ∀ v, Measurable (X v)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X μ) {A B : Set V} (hAB : Disjoint A B) :
    blockCondIndep X μ A B ∅ := by
  rw [blockCondIndep_empty_iff_indep X hX]
  exact indep_blockSigma_of_disjoint hindep hX hAB

end Bridges

end ProbabilityTheory
