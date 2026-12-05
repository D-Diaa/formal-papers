module

public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Order.Antichain
public import Mathlib.Data.Finset.Prod

import Mathlib.Data.List.Sort

/-!
# Binary Concept Classes, Labeled Samples, Saturating Matchings, and Free Combinations

Combinatorial foundations for binary concept classes over finite domains `X : Finset α`
(`C : Finset (Finset α)` with `C ⊆ X.powerset`): labeled samples (`PaperLib.Finset.IsLabeledSample`,
`PaperLib.Finset.labeledSamples`, `PaperLib.Finset.labeledSamplesCard`,
`PaperLib.Finset.labeledSamplesLe`), consistency and realizability (`PaperLib.Finset.IsConsistent`,
`PaperLib.Finset.fullSample`, `PaperLib.Finset.IsRealizable`,
`PaperLib.Finset.realizableSamplesCard`, `PaperLib.Finset.realizableSamplesLe`), saturating,
antichain, and greedy matchings (`PaperLib.Finset.IsSaturatingMatching`,
`PaperLib.Finset.matchingCost`, `PaperLib.Finset.IsAntichainMatching`,
`PaperLib.Finset.IsDirectImprovement`, `PaperLib.Finset.IsGreedyMatching`,
`PaperLib.Finset.greedyMatchingList`), and extensions and free combinations
(`PaperLib.Finset.IsClassExtension`, `PaperLib.Finset.IsDomainExtension`,
`PaperLib.Finset.freeCombine`, `PaperLib.Finset.vcDim_freeCombine`).

## Main definitions

- `PaperLib.Finset.IsLabeledSample`, `PaperLib.Finset.labeledSamples`,
  `PaperLib.Finset.labeledSamplesCard`, `PaperLib.Finset.labeledSamplesLe`.
- `PaperLib.Finset.IsConsistent`, `PaperLib.Finset.fullSample`, `PaperLib.Finset.IsRealizable`,
  `PaperLib.Finset.realizableSamplesCard`, `PaperLib.Finset.realizableSamplesLe`.
- `PaperLib.Finset.IsSaturatingMatching`, `PaperLib.Finset.matchingCost`,
  `PaperLib.Finset.IsAntichainMatching`, `PaperLib.Finset.IsDirectImprovement`,
  `PaperLib.Finset.IsGreedyMatching`, `PaperLib.Finset.greedyMatchingList`.
- `PaperLib.Finset.IsClassExtension`, `PaperLib.Finset.IsDomainExtension`,
  `PaperLib.Finset.freeCombine`.

## Main results

- `PaperLib.Finset.card_labeledSamplesCard`, `PaperLib.Finset.card_labeledSamplesLe`.
- `PaperLib.Finset.isConsistent_iff_subset_fullSample`, `PaperLib.Finset.fullSample_injOn`,
  `PaperLib.Finset.not_fullSample_subset_of_ne`, `PaperLib.Finset.card_realizableSamplesLe_eq_sum`,
  `PaperLib.Finset.card_realizableSamplesCard_le`, `PaperLib.Finset.card_realizableSamplesLe_le`,
  `PaperLib.Finset.isRealizable_powerset`, `PaperLib.Finset.card_realizableSamplesCard_powerset`,
  `PaperLib.Finset.card_realizableSamplesLe_powerset`.
- `PaperLib.Finset.isSaturatingMatching_fullSample`,
  `PaperLib.Finset.isAntichainMatching_iff_isAntichain`,
  `PaperLib.Finset.isGreedyMatching_iff_exists_greedyMatchingList`,
  `PaperLib.Finset.exists_isGreedyMatching`.
- `PaperLib.Finset.IsClassExtension.vcDim_le`, `PaperLib.Finset.IsDomainExtension.injOn_inter`,
  `PaperLib.Finset.IsDomainExtension.realizable_mono`, `PaperLib.Finset.IsDomainExtension.vcDim_le`,
  `PaperLib.Finset.card_freeCombine`, `PaperLib.Finset.isConsistent_union_iff`,
  `PaperLib.Finset.vcDim_freeCombine`.

## References

- Thorsten Doliwa, Gaojian Fan, Hans Ulrich Simon, and Sandra Zilles,
  *Recursive teaching dimension, VC-dimension and sample compression*,
  Journal of Machine Learning Research, 2014, doi:10.5555/2627435.2697064.
- Norbert Sauer, *On the density of families of sets*,
  Journal of Combinatorial Theory, Series A, 1972, doi:10.1016/0097-3165(72)90019-2.
- Saharon Shelah, *A combinatorial problem; stability and order for models and theories in
  infinitary languages*, Pacific Journal of Mathematics, 1972, doi:10.2140/pjm.1972.41.247.
- Béla Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- Stasys Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### Labeled samples -/

section LabeledSample
variable {α : Type*} {X Y : Finset α} {S T : Finset (α × Bool)}

/-- A finite set `S : Finset (α × Bool)` is a labeled sample over domain `X` if every instance
in `S` belongs to `X` and no instance carries conflicting labels. -/
@[expose] def IsLabeledSample (X : Finset α) (S : Finset (α × Bool)) : Prop :=
  (∀ p ∈ S, p.1 ∈ X) ∧ ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂

/-- Definitional unfolding of `PaperLib.Finset.IsLabeledSample`. -/
theorem isLabeledSample_def (X : Finset α) (S : Finset (α × Bool)) : IsLabeledSample X S =
    ((∀ p ∈ S, p.1 ∈ X) ∧ ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂) := rfl

/-- Characterization of `PaperLib.Finset.IsLabeledSample`. -/
@[grind =] theorem isLabeledSample_iff : IsLabeledSample X S ↔
    (∀ p ∈ S, p.1 ∈ X) ∧ ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂ := Iff.rfl

/-- Decidability of `PaperLib.Finset.IsLabeledSample X`. -/
instance instDecidablePredIsLabeledSample [DecidableEq α] (X : Finset α) :
    DecidablePred (IsLabeledSample X) := fun S ↦
  decidable_of_iff ((∀ p ∈ S, p.1 ∈ X) ∧ ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2)
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hb₁ hb₂ ↦ h2 _ hb₁ _ hb₂ rfl⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp q hq hpq ↦ h2 p.1 p.2 q.2 hp (hpq ▸ hq)⟩⟩

/-- The empty sample is a labeled sample over any domain `X`. -/
theorem isLabeledSample_empty (X : Finset α) : IsLabeledSample X ∅ :=
  ⟨fun _ h ↦ (notMem_empty _ h).elim, fun _ _ _ h ↦ (notMem_empty _ h).elim⟩

/-- Monotonicity of `IsLabeledSample` in the domain `X`. -/
theorem IsLabeledSample.mono_domain (hXY : X ⊆ Y) (hS : IsLabeledSample X S) :
    IsLabeledSample Y S := ⟨fun p hp ↦ hXY (hS.1 p hp), hS.2⟩

/-- Every subset of a labeled sample over `X` is a labeled sample over `X`. -/
theorem IsLabeledSample.subset (hTS : T ⊆ S) (hS : IsLabeledSample X S) : IsLabeledSample X T :=
  ⟨fun p hp ↦ hS.1 p (hTS hp), fun x b₁ b₂ h₁ h₂ ↦ hS.2 x b₁ b₂ (hTS h₁) (hTS h₂)⟩

/-- Projecting a labeled sample `S` onto its first coordinate preserves cardinality. -/
theorem IsLabeledSample.card_image_fst [DecidableEq α] (hS : IsLabeledSample X S) :
    #(S.image Prod.fst) = #S :=
  card_image_of_injOn fun p hp q hq hpq ↦ Prod.ext hpq (hS.2 p.1 p.2 q.2 hp (hpq ▸ hq))

/-- Every labeled sample over `X` has cardinality at most `#X`. -/
theorem IsLabeledSample.card_le_card (hS : IsLabeledSample X S) : #S ≤ #X := by
  classical
  exact hS.card_image_fst ▸ Finset.card_le_card fun _ hx ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hS.1 p hp
end LabeledSample

section LabeledSampleFinsets
variable {α : Type*} [DecidableEq α] {X : Finset α} {S : Finset (α × Bool)} {d : ℕ}

/-- The finite set of all labeled samples over domain `X`. -/
@[expose] def labeledSamples (X : Finset α) : Finset (Finset (α × Bool)) :=
  (X ×ˢ (univ : Finset Bool)).powerset.filter (IsLabeledSample X)

/-- Definitional unfolding of `PaperLib.Finset.labeledSamples`. -/
theorem labeledSamples_def (X : Finset α) :
    labeledSamples X = (X ×ˢ (univ : Finset Bool)).powerset.filter (IsLabeledSample X) := rfl

/-- Membership characterization for `PaperLib.Finset.labeledSamples`. -/
@[simp, grind =] theorem mem_labeledSamples : S ∈ labeledSamples X ↔ IsLabeledSample X S := by
  rw [labeledSamples, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun p hp ↦ mem_product.2 ⟨h.1 p hp, mem_univ _⟩, h⟩⟩

/-- The finite set of all labeled samples over domain `X` of cardinality `d`. -/
@[expose] def labeledSamplesCard (X : Finset α) (d : ℕ) : Finset (Finset (α × Bool)) :=
  (labeledSamples X).filter fun S ↦ #S = d

/-- Membership characterization for `PaperLib.Finset.labeledSamplesCard`. -/
@[simp, grind =] theorem mem_labeledSamplesCard :
    S ∈ labeledSamplesCard X d ↔ IsLabeledSample X S ∧ #S = d := by
  rw [labeledSamplesCard, mem_filter, mem_labeledSamples]

/-- The finite set of all labeled samples over domain `X` of cardinality at most `d`. -/
@[expose] def labeledSamplesLe (X : Finset α) (d : ℕ) : Finset (Finset (α × Bool)) :=
  (labeledSamples X).filter fun S ↦ #S ≤ d

/-- Membership characterization for `PaperLib.Finset.labeledSamplesLe`. -/
@[simp, grind =] theorem mem_labeledSamplesLe :
    S ∈ labeledSamplesLe X d ↔ IsLabeledSample X S ∧ #S ≤ d := by
  rw [labeledSamplesLe, mem_filter, mem_labeledSamples]

private def sampleOf (U P : Finset α) : Finset (α × Bool) := U.image fun x ↦ (x, decide (x ∈ P))

private theorem mem_sampleOf {U P : Finset α} {p : α × Bool} :
    p ∈ sampleOf U P ↔ p.1 ∈ U ∧ decide (p.1 ∈ P) = p.2 := by
  rw [sampleOf, mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩, fun ⟨hx, hb⟩ ↦ ⟨p.1, hx, Prod.ext rfl hb⟩⟩

private theorem image_fst_sampleOf (U P : Finset α) : (sampleOf U P).image Prod.fst = U := by
  ext x; simp only [mem_image, mem_sampleOf]
  exact ⟨fun ⟨_, h, hx⟩ ↦ hx ▸ h.1, fun hx ↦ ⟨(x, decide (x ∈ P)), ⟨⟨hx, rfl⟩, rfl⟩⟩⟩

private theorem sampleOf_injOn (U : Finset α) : Set.InjOn (sampleOf U) U.powerset := by
  intro P₁ hP₁ P₂ hP₂ hEq; rw [mem_coe, mem_powerset] at hP₁ hP₂; ext x
  have hmem : ∀ P, x ∈ U → (x ∈ P ↔ (x, true) ∈ sampleOf U P) := fun P hx ↦ by
    simp [mem_sampleOf, hx]
  exact ⟨fun hx ↦ (hmem P₂ (hP₁ hx)).2 <| hEq ▸ (hmem P₁ (hP₁ hx)).1 hx,
    fun hx ↦ (hmem P₁ (hP₂ hx)).2 <| hEq.symm ▸ (hmem P₂ (hP₂ hx)).1 hx⟩

private theorem labeledSamplesCard_eq_biUnion (X : Finset α) (d : ℕ) :
    labeledSamplesCard X d = (X.powersetCard d).biUnion fun U ↦ U.powerset.image (sampleOf U) := by
  ext S; simp only [mem_labeledSamplesCard, mem_biUnion, mem_powersetCard, mem_image, mem_powerset]
  refine ⟨fun ⟨hS, hcard⟩ ↦ ⟨S.image Prod.fst, ⟨fun _ hx ↦ ?_, hS.card_image_fst.trans hcard⟩,
      (S.filter (·.2 = true)).image Prod.fst, fun _ hx ↦ ?_, ?_⟩, fun ⟨U, ⟨hUX, hUd⟩, P, _, h⟩ ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hS.1 p hp
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_image_of_mem Prod.fst (mem_filter.1 hp).1
  · ext p; rw [mem_sampleOf]
    refine ⟨fun ⟨hxU, hb⟩ ↦ ?_, fun hp ↦ ⟨mem_image_of_mem Prod.fst hp, ?_⟩⟩
    · obtain ⟨q, hq, hqx⟩ := mem_image.1 hxU; rcases p with ⟨_, b⟩; dsimp at hqx hb ⊢; subst hqx
      by_cases hxt : q.1 ∈ (S.filter (·.2 = true)).image Prod.fst
      · rw [decide_eq_true hxt] at hb; subst hb
        obtain ⟨r, hr, hrq⟩ := mem_image.1 hxt; have hr' := mem_filter.1 hr
        exact hrq ▸ (Prod.ext rfl hr'.2 : r = (r.1, true)) ▸ hr'.1
      · rw [decide_eq_false hxt] at hb; subst hb
        have hqb : q.2 = false := by
          cases hq2 : q.2; · rfl
          · exact (hxt (mem_image.2 ⟨q, mem_filter.2 ⟨hq, hq2⟩, rfl⟩)).elim
        exact (Prod.ext rfl hqb : q = (q.1, false)) ▸ hq
    · cases hp2 : p.2
      · simp only [decide_eq_false_iff_not, mem_image, mem_filter]; rintro ⟨q, ⟨hq, hq2⟩, hqx⟩
        have heq := hS.2 p.1 p.2 q.2 (Prod.eta p ▸ hp) (hqx.symm ▸ hq)
        rw [hp2, hq2] at heq; cases heq
      · simp only [decide_eq_true_iff, mem_image, mem_filter]; exact ⟨p, ⟨hp, hp2⟩, rfl⟩
  · subst h; exact ⟨⟨fun p hp ↦ hUX (mem_sampleOf.1 hp).1, fun _ _ _ h₁ h₂ ↦
      (mem_sampleOf.1 h₁).2.symm.trans (mem_sampleOf.1 h₂).2⟩,
      (card_image_of_injective U fun _ _ h ↦ (Prod.ext_iff.1 h).1).trans hUd⟩

/-- Exact cardinality of `labeledSamplesCard X d`: `2 ^ d * (#X).choose d`. -/
theorem card_labeledSamplesCard (X : Finset α) (d : ℕ) :
    #(labeledSamplesCard X d) = 2 ^ d * (#X).choose d := by
  rw [labeledSamplesCard_eq_biUnion, card_biUnion]
  · have hsum : ∀ U ∈ X.powersetCard d, #(U.powerset.image (sampleOf U)) = 2 ^ d := fun U hU ↦ by
      rw [card_image_of_injOn (sampleOf_injOn U), card_powerset, (mem_powersetCard.1 hU).2]
    rw [sum_congr rfl hsum, sum_const, card_powersetCard]; simp [mul_comm]
  · intro U₁ _ U₂ _ hne; rw [Function.onFun, disjoint_left]; rintro S hS₁ hS₂
    obtain ⟨P₁, _, rfl⟩ := mem_image.1 hS₁; obtain ⟨P₂, _, hEq⟩ := mem_image.1 hS₂
    exact hne ((image_fst_sampleOf U₁ P₁).symm.trans <|
      (congrArg (Finset.image Prod.fst) hEq.symm).trans (image_fst_sampleOf U₂ P₂))

/-- Exact cardinality of `labeledSamplesLe X d`: `∑ i ∈ Iic d, 2 ^ i * (#X).choose i`. -/
theorem card_labeledSamplesLe (X : Finset α) (d : ℕ) :
    #(labeledSamplesLe X d) = ∑ i ∈ Iic d, 2 ^ i * (#X).choose i := by
  have hbi : labeledSamplesLe X d = (Iic d).biUnion (labeledSamplesCard X) := by
    ext S; simp only [mem_labeledSamplesLe, mem_biUnion, mem_Iic, mem_labeledSamplesCard]
    exact ⟨fun ⟨hS, hd⟩ ↦ ⟨#S, hd, hS, rfl⟩, fun ⟨_, hi, hS, hc⟩ ↦ ⟨hS, hc ▸ hi⟩⟩
  rw [hbi, card_biUnion]
  · simp_rw [card_labeledSamplesCard]
  · intro i _ j _ hij; rw [Function.onFun, disjoint_left]
    intro S hi hj; rw [mem_labeledSamplesCard] at hi hj; exact hij (hi.2.symm.trans hj.2)
end LabeledSampleFinsets

/-! ### Consistency, full samples, and realizability -/

section Realizable
variable {α : Type*} [DecidableEq α] {X : Finset α} {c c₁ c₂ : Finset α}
  {C C' : Finset (Finset α)} {S T : Finset (α × Bool)} {d : ℕ}

/-- A concept `c : Finset α` is consistent with `S` if `decide (p.1 ∈ c) = p.2` on `S`. -/
@[expose] def IsConsistent (c : Finset α) (S : Finset (α × Bool)) : Prop :=
  ∀ p ∈ S, decide (p.1 ∈ c) = p.2

/-- Definitional unfolding of `PaperLib.Finset.IsConsistent`. -/
theorem isConsistent_def (c : Finset α) (S : Finset (α × Bool)) :
    IsConsistent c S = ∀ p ∈ S, decide (p.1 ∈ c) = p.2 := rfl

/-- Characterization of `PaperLib.Finset.IsConsistent`. -/
@[grind =] theorem isConsistent_iff :
    IsConsistent c S ↔ ∀ p ∈ S, decide (p.1 ∈ c) = p.2 := Iff.rfl

/-- Decidability of `PaperLib.Finset.IsConsistent c`. -/
instance instDecidablePredIsConsistent (c : Finset α) : DecidablePred (IsConsistent c) :=
  fun S ↦ inferInstanceAs (Decidable (∀ p ∈ S, decide (p.1 ∈ c) = p.2))

/-- Every concept `c` is consistent with the empty sample. -/
theorem isConsistent_empty (c : Finset α) : IsConsistent c ∅ := fun _ h ↦
  (notMem_empty _ h).elim

/-- Consistency is downward-closed under sample inclusion. -/
theorem IsConsistent.subset (hTS : T ⊆ S) (h : IsConsistent c S) : IsConsistent c T :=
  fun p hp ↦ h p (hTS hp)

/-- The full labeled sample of a concept `c` over domain `X`. -/
@[expose] def fullSample (X c : Finset α) : Finset (α × Bool) :=
  X.image fun x ↦ (x, decide (x ∈ c))

/-- Definitional unfolding of `PaperLib.Finset.fullSample`. -/
theorem fullSample_def (X c : Finset α) :
    fullSample X c = X.image fun x ↦ (x, decide (x ∈ c)) := rfl

/-- Membership characterization for `PaperLib.Finset.fullSample`. -/
@[simp, grind =] theorem mem_fullSample {p : α × Bool} :
    p ∈ fullSample X c ↔ p.1 ∈ X ∧ decide (p.1 ∈ c) = p.2 := by
  rw [fullSample, mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩, fun ⟨hx, hb⟩ ↦ ⟨p.1, hx, Prod.ext rfl hb⟩⟩

/-- Every full sample `fullSample X c` is a labeled sample over `X`. -/
theorem isLabeledSample_fullSample (X c : Finset α) : IsLabeledSample X (fullSample X c) :=
  ⟨fun _ hp ↦ (mem_fullSample.1 hp).1, fun _ _ _ h₁ h₂ ↦
    (mem_fullSample.1 h₁).2.symm.trans (mem_fullSample.1 h₂).2⟩

/-- The cardinality of `fullSample X c` equals `#X`. -/
@[simp] theorem card_fullSample (X c : Finset α) : #(fullSample X c) = #X :=
  card_image_of_injective X fun _ _ h ↦ (Prod.ext_iff.1 h).1

/-- Every concept `c` is consistent with its full sample `fullSample X c`. -/
theorem isConsistent_fullSample (X c : Finset α) : IsConsistent c (fullSample X c) :=
  fun _ hp ↦ (mem_fullSample.1 hp).2

/-- A sample over `X` is consistent with `c` if and only if it is a subset of `fullSample X c`. -/
theorem isConsistent_iff_subset_fullSample (hS : ∀ p ∈ S, p.1 ∈ X) :
    IsConsistent c S ↔ S ⊆ fullSample X c :=
  ⟨fun hc p hp ↦ mem_fullSample.2 ⟨hS p hp, hc p hp⟩,
   fun hsub _ hp ↦ (mem_fullSample.1 (hsub hp)).2⟩

/-- On `X.powerset`, the map `c ↦ fullSample X c` is injective. -/
theorem fullSample_injOn (X : Finset α) :
    Set.InjOn (fullSample X) (X.powerset : Set (Finset α)) := by
  intro c₁ hc₁ c₂ hc₂ hEq; rw [mem_coe, mem_powerset] at hc₁ hc₂; ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hm : (x, true) ∈ fullSample X c₂ :=
      hEq ▸ mem_fullSample.2 ⟨hc₁ hx, (decide_eq_true hx : decide (x ∈ c₁) = true)⟩
    exact of_decide_eq_true (mem_fullSample.1 hm).2
  · have hm : (x, true) ∈ fullSample X c₁ :=
      hEq.symm ▸ mem_fullSample.2 ⟨hc₂ hx, (decide_eq_true hx : decide (x ∈ c₂) = true)⟩
    exact of_decide_eq_true (mem_fullSample.1 hm).2

/-- Distinct subsets `c₁ ≠ c₂` of `X` have incomparable full samples. -/
theorem not_fullSample_subset_of_ne (hc₁ : c₁ ⊆ X) (hc₂ : c₂ ⊆ X) (hne : c₁ ≠ c₂) :
    ¬ fullSample X c₁ ⊆ fullSample X c₂ := fun hsub ↦
  hne (fullSample_injOn X (mem_powerset.2 hc₁) (mem_powerset.2 hc₂)
    (eq_of_subset_of_card_le hsub (by rw [card_fullSample, card_fullSample])))

/-- A labeled sample `S` is realizable by `C` if some concept `c ∈ C` is consistent with `S`. -/
@[expose] def IsRealizable (C : Finset (Finset α)) (S : Finset (α × Bool)) : Prop :=
  ∃ c ∈ C, IsConsistent c S

/-- Definitional unfolding of `PaperLib.Finset.IsRealizable`. -/
theorem isRealizable_def (C : Finset (Finset α)) (S : Finset (α × Bool)) :
    IsRealizable C S = ∃ c ∈ C, IsConsistent c S := rfl

/-- Characterization of `PaperLib.Finset.IsRealizable`. -/
@[grind =] theorem isRealizable_iff : IsRealizable C S ↔ ∃ c ∈ C, IsConsistent c S := Iff.rfl

/-- Decidability of `PaperLib.Finset.IsRealizable C`. -/
instance instDecidablePredIsRealizable (C : Finset (Finset α)) :
    DecidablePred (IsRealizable C) :=
  fun S ↦ inferInstanceAs (Decidable (∃ c ∈ C, IsConsistent c S))

/-- Monotonicity of realizability in the concept class `C`. -/
theorem IsRealizable.mono (hC : C ⊆ C') (h : IsRealizable C S) : IsRealizable C' S :=
  let ⟨c, hc, hcons⟩ := h; ⟨c, hC hc, hcons⟩

/-- The finite set of `C`-realizable labeled samples over `X` of cardinality `d`. -/
@[expose] def realizableSamplesCard (X : Finset α) (C : Finset (Finset α)) (d : ℕ) :
    Finset (Finset (α × Bool)) := (labeledSamplesCard X d).filter (IsRealizable C)

/-- Membership characterization for `PaperLib.Finset.realizableSamplesCard`. -/
@[simp, grind =] theorem mem_realizableSamplesCard :
    S ∈ realizableSamplesCard X C d ↔ IsLabeledSample X S ∧ #S = d ∧ IsRealizable C S := by
  rw [realizableSamplesCard, mem_filter, mem_labeledSamplesCard, and_assoc]

/-- The finite set of `C`-realizable labeled samples over `X` of cardinality at most `d`. -/
@[expose] def realizableSamplesLe (X : Finset α) (C : Finset (Finset α)) (d : ℕ) :
    Finset (Finset (α × Bool)) := (labeledSamplesLe X d).filter (IsRealizable C)

/-- Membership characterization for `PaperLib.Finset.realizableSamplesLe`. -/
@[simp, grind =] theorem mem_realizableSamplesLe :
    S ∈ realizableSamplesLe X C d ↔ IsLabeledSample X S ∧ #S ≤ d ∧ IsRealizable C S := by
  rw [realizableSamplesLe, mem_filter, mem_labeledSamplesLe, and_assoc]

/-- Decomposition of `#(realizableSamplesLe X C d)` into fixed-cardinality layers. -/
theorem card_realizableSamplesLe_eq_sum (X : Finset α) (C : Finset (Finset α)) (d : ℕ) :
    #(realizableSamplesLe X C d) = ∑ i ∈ Iic d, #(realizableSamplesCard X C i) := by
  have hbi : realizableSamplesLe X C d = (Iic d).biUnion (realizableSamplesCard X C) := by
    ext S; simp only [mem_realizableSamplesLe, mem_biUnion, mem_Iic, mem_realizableSamplesCard]
    exact ⟨fun ⟨hS, hd, hR⟩ ↦ ⟨#S, hd, hS, rfl, hR⟩, fun ⟨_, hi, hS, hc, hR⟩ ↦ ⟨hS, hc ▸ hi, hR⟩⟩
  rw [hbi, card_biUnion]
  intro i _ j _ hij; rw [Function.onFun, disjoint_left]
  intro S hi hj; rw [mem_realizableSamplesCard] at hi hj; exact hij (hi.2.1.symm.trans hj.2.1)

/-- Cardinality upper bound on `realizableSamplesCard X C d`. -/
theorem card_realizableSamplesCard_le (X : Finset α) (C : Finset (Finset α)) (d : ℕ) :
    #(realizableSamplesCard X C d) ≤ 2 ^ d * (#X).choose d :=
  (card_le_card (filter_subset _ _)).trans_eq (card_labeledSamplesCard X d)

/-- Cardinality upper bound on `realizableSamplesLe X C d`. -/
theorem card_realizableSamplesLe_le (X : Finset α) (C : Finset (Finset α)) (d : ℕ) :
    #(realizableSamplesLe X C d) ≤ ∑ i ∈ Iic d, 2 ^ i * (#X).choose i :=
  (card_le_card (filter_subset _ _)).trans_eq (card_labeledSamplesLe X d)

/-- Every labeled sample over `X` is realizable by the full powerset `X.powerset`. -/
theorem isRealizable_powerset (hS : IsLabeledSample X S) : IsRealizable X.powerset S := by
  refine ⟨(S.filter (·.2 = true)).image Prod.fst, mem_powerset.2 fun _ hx ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hS.1 p (mem_filter.1 hp).1
  · cases hp2 : p.2
    · simp only [decide_eq_false_iff_not, mem_image, mem_filter]; rintro ⟨q, ⟨hq, hq2⟩, hqp⟩
      have heq := hS.2 p.1 p.2 q.2 (Prod.eta p ▸ hp) (hqp.symm ▸ hq)
      rw [hp2, hq2] at heq; cases heq
    · simp only [decide_eq_true_iff, mem_image, mem_filter]; exact ⟨p, ⟨hp, hp2⟩, rfl⟩

/-- The `X.powerset`-realizable samples of size `d` are all labeled samples of size `d`. -/
@[simp] theorem realizableSamplesCard_powerset (X : Finset α) (d : ℕ) :
    realizableSamplesCard X X.powerset d = labeledSamplesCard X d := by
  ext S; simp only [mem_realizableSamplesCard, mem_labeledSamplesCard]
  exact ⟨fun ⟨hS, hc, _⟩ ↦ ⟨hS, hc⟩, fun ⟨hS, hc⟩ ↦ ⟨hS, hc, isRealizable_powerset hS⟩⟩

/-- The `X.powerset`-realizable samples of size at most `d` are all labeled samples of size at
most `d`. -/
@[simp] theorem realizableSamplesLe_powerset (X : Finset α) (d : ℕ) :
    realizableSamplesLe X X.powerset d = labeledSamplesLe X d := by
  ext S; simp only [mem_realizableSamplesLe, mem_labeledSamplesLe]
  exact ⟨fun ⟨hS, hc, _⟩ ↦ ⟨hS, hc⟩, fun ⟨hS, hc⟩ ↦ ⟨hS, hc, isRealizable_powerset hS⟩⟩

/-- Exact cardinality of `realizableSamplesCard X X.powerset d`. -/
theorem card_realizableSamplesCard_powerset (X : Finset α) (d : ℕ) :
    #(realizableSamplesCard X X.powerset d) = 2 ^ d * (#X).choose d := by
  rw [realizableSamplesCard_powerset, card_labeledSamplesCard]

/-- Exact cardinality of `realizableSamplesLe X X.powerset d`. -/
theorem card_realizableSamplesLe_powerset (X : Finset α) (d : ℕ) :
    #(realizableSamplesLe X X.powerset d) = ∑ i ∈ Iic d, 2 ^ i * (#X).choose i := by
  rw [realizableSamplesLe_powerset, card_labeledSamplesLe]
end Realizable

/-! ### Saturating matchings, antichains, and greedy matchings -/

section Matchings
variable {α : Type*} {X : Finset α} {C C' : Finset (Finset α)} {M M' : Finset α → Finset (α × Bool)}

/-- A `C`-saturating matching over `X` assigns to each `c ∈ C` a labeled sample `M c` over `X`
consistent with `c`, injectively on `C`. -/
@[expose] def IsSaturatingMatching [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (M : Finset α → Finset (α × Bool)) : Prop :=
  (∀ c ∈ C, IsLabeledSample X (M c) ∧ IsConsistent c (M c)) ∧ Set.InjOn M C

/-- Definitional unfolding of `PaperLib.Finset.IsSaturatingMatching`. -/
theorem isSaturatingMatching_def [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (M : Finset α → Finset (α × Bool)) : IsSaturatingMatching X C M =
      ((∀ c ∈ C, IsLabeledSample X (M c) ∧ IsConsistent c (M c)) ∧ Set.InjOn M C) := rfl

/-- Characterization of `PaperLib.Finset.IsSaturatingMatching`. -/
@[grind =] theorem isSaturatingMatching_iff [DecidableEq α] :
    IsSaturatingMatching X C M ↔
      (∀ c ∈ C, IsLabeledSample X (M c) ∧ IsConsistent c (M c)) ∧ Set.InjOn M C := Iff.rfl

/-- Every concept `c ∈ C` receives a labeled sample over `X` under a saturating matching. -/
theorem IsSaturatingMatching.isLabeledSample [DecidableEq α] (hM : IsSaturatingMatching X C M)
    {c : Finset α} (hc : c ∈ C) : IsLabeledSample X (M c) := (hM.1 c hc).1

/-- Every concept `c ∈ C` is consistent with its assigned sample under a saturating matching. -/
theorem IsSaturatingMatching.isConsistent [DecidableEq α] (hM : IsSaturatingMatching X C M)
    {c : Finset α} (hc : c ∈ C) : IsConsistent c (M c) := (hM.1 c hc).2

/-- A `C`-saturating matching is injective on `C`. -/
theorem IsSaturatingMatching.injOn [DecidableEq α] (hM : IsSaturatingMatching X C M) :
    Set.InjOn M C := hM.2

/-- The full-sample assignment `fullSample X` is a saturating matching for any `C ⊆ X.powerset`. -/
theorem isSaturatingMatching_fullSample [DecidableEq α] (hC : C ⊆ X.powerset) :
    IsSaturatingMatching X C (fullSample X) :=
  ⟨fun c _ ↦ ⟨isLabeledSample_fullSample X c, isConsistent_fullSample X c⟩,
    (fullSample_injOn X).mono hC⟩

/-- The cost of a matching `M` on `C`: the maximum cardinality of `M c` over `c ∈ C`. -/
@[expose] def matchingCost (C : Finset (Finset α)) (M : Finset α → Finset (α × Bool)) : ℕ :=
  C.sup fun c ↦ (M c).card

/-- Definitional unfolding of `PaperLib.Finset.matchingCost`. -/
theorem matchingCost_def (C : Finset (Finset α)) (M : Finset α → Finset (α × Bool)) :
    matchingCost C M = C.sup fun c ↦ (M c).card := rfl

/-- Every assigned sample `M c` for `c ∈ C` has cardinality at most `matchingCost C M`. -/
theorem card_le_matchingCost {c : Finset α} (hc : c ∈ C) : #(M c) ≤ matchingCost C M :=
  le_sup (f := fun c ↦ (M c).card) hc

/-- Upper-bound characterization for `PaperLib.Finset.matchingCost`. -/
theorem matchingCost_le_iff {d : ℕ} : matchingCost C M ≤ d ↔ ∀ c ∈ C, #(M c) ≤ d :=
  Finset.sup_le_iff

/-- If every `M c` for `c ∈ C` is a labeled sample over `X`, then `matchingCost C M ≤ #X`. -/
theorem matchingCost_le_card_domain (hM : ∀ c ∈ C, IsLabeledSample X (M c)) :
    matchingCost C M ≤ #X := Finset.sup_le fun c hc ↦ (hM c hc).card_le_card

/-- On a nonempty concept class `C`, some `c ∈ C` attains `matchingCost C M`. -/
theorem exists_mem_card_eq_matchingCost (hC : C.Nonempty) :
    ∃ c ∈ C, #(M c) = matchingCost C M := by
  obtain ⟨c, hc, hsup⟩ := exists_mem_eq_sup C hC fun c ↦ (M c).card; exact ⟨c, hc, hsup.symm⟩

/-- The matching cost on the empty concept class is `0`. -/
@[simp] theorem matchingCost_empty (M : Finset α → Finset (α × Bool)) : matchingCost ∅ M = 0 := by
  rw [matchingCost, sup_empty, Nat.bot_eq_zero]

/-- A matching `M` on `C` has the antichain property if distinct concepts `c ≠ c'` in `C` are
mapped to incomparable samples (`¬ M c ⊆ M c'`). -/
@[expose] def IsAntichainMatching (C : Finset (Finset α))
    (M : Finset α → Finset (α × Bool)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ M c ⊆ M c'

/-- Definitional unfolding of `PaperLib.Finset.IsAntichainMatching`. -/
theorem isAntichainMatching_def (C : Finset (Finset α)) (M : Finset α → Finset (α × Bool)) :
    IsAntichainMatching C M = ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ M c ⊆ M c' := rfl

/-- Characterization of `PaperLib.Finset.IsAntichainMatching`. -/
@[grind =] theorem isAntichainMatching_iff :
    IsAntichainMatching C M ↔ ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ¬ M c ⊆ M c' := Iff.rfl

/-- Every antichain matching on `C` is injective on `C`. -/
theorem IsAntichainMatching.injOn (h : IsAntichainMatching C M) : Set.InjOn M C := by
  intro c hc c' hc' hEq; by_contra hne; exact h c hc c' hc' hne (hEq ▸ Subset.rfl)

/-- A matching `M` is an antichain matching on `C` if and only if `M` is injective on `C` and its
image `M '' C` is a subset antichain. -/
theorem isAntichainMatching_iff_isAntichain : IsAntichainMatching C M ↔
    Set.InjOn M C ∧ IsAntichain (· ⊆ ·) (M '' (C : Set (Finset α))) := by
  refine ⟨fun h ↦ ⟨h.injOn, ?_⟩, fun ⟨hinj, hanti⟩ c hc c' hc' hne hsub ↦ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne hsub
    exact h c hc c' hc' (fun hcc' ↦ hne (congrArg M hcc')) hsub
  · exact hanti (Set.mem_image_of_mem M hc) (Set.mem_image_of_mem M hc') (hinj.ne hc hc' hne) hsub

/-- The full-sample matching on `C ⊆ X.powerset` has the antichain property. -/
theorem isAntichainMatching_fullSample [DecidableEq α] (hC : C ⊆ X.powerset) :
    IsAntichainMatching C (fullSample X) := fun _ hc _ hc' hne ↦
  not_fullSample_subset_of_ne (mem_powerset.1 (hC hc)) (mem_powerset.1 (hC hc')) hne

/-- `M'` is a direct improvement of `M` on `C` if it agrees with `M` on `C` except at a single
concept `c₀ ∈ C` where `#(M' c₀) < #(M c₀)`. -/
@[expose] def IsDirectImprovement (C : Finset (Finset α))
    (M M' : Finset α → Finset (α × Bool)) : Prop :=
  ∃ c₀ ∈ C, #(M' c₀) < #(M c₀) ∧ ∀ c ∈ C, c ≠ c₀ → M' c = M c

/-- Characterization of `PaperLib.Finset.IsDirectImprovement`. -/
@[grind =] theorem isDirectImprovement_iff : IsDirectImprovement C M M' ↔
    ∃ c₀ ∈ C, #(M' c₀) < #(M c₀) ∧ ∀ c ∈ C, c ≠ c₀ → M' c = M c := Iff.rfl

/-- A `C`-saturating matching `M` over `X` is greedy if no `C`-saturating matching `M'` over `X` is
a direct improvement of `M`. -/
@[expose] def IsGreedyMatching [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (M : Finset α → Finset (α × Bool)) : Prop :=
  IsSaturatingMatching X C M ∧ ¬ ∃ M', IsSaturatingMatching X C M' ∧ IsDirectImprovement C M M'

/-- Characterization of `PaperLib.Finset.IsGreedyMatching`. -/
@[grind =] theorem isGreedyMatching_iff [DecidableEq α] : IsGreedyMatching X C M ↔
    IsSaturatingMatching X C M ∧
      ¬ ∃ M', IsSaturatingMatching X C M' ∧ IsDirectImprovement C M M' := Iff.rfl

private theorem isGreedyMatching_congr [DecidableEq α] {M₁ M₂ : Finset α → Finset (α × Bool)}
    (heq : Set.EqOn M₁ M₂ C) : IsGreedyMatching X C M₁ ↔ IsGreedyMatching X C M₂ := by
  have sat : IsSaturatingMatching X C M₁ ↔ IsSaturatingMatching X C M₂ :=
    ⟨fun h ↦ ⟨fun c hc ↦ by simpa only [← heq hc] using h.1 c hc, h.2.congr heq⟩,
     fun h ↦ ⟨fun c hc ↦ by simpa only [heq hc] using h.1 c hc, h.2.congr heq.symm⟩⟩
  have imp : (∃ M', IsSaturatingMatching X C M' ∧ IsDirectImprovement C M₁ M') ↔
      (∃ M', IsSaturatingMatching X C M' ∧ IsDirectImprovement C M₂ M') :=
    ⟨fun ⟨M', hM', c₀, hc₀, hlt, hrest⟩ ↦ ⟨M', hM', c₀, hc₀, by rwa [← heq hc₀],
        fun c hc hne ↦ by rw [hrest c hc hne, heq hc]⟩,
      fun ⟨M', hM', c₀, hc₀, hlt, hrest⟩ ↦ ⟨M', hM', c₀, hc₀, by rwa [heq hc₀],
        fun c hc hne ↦ by rw [hrest c hc hne, ← heq hc]⟩⟩
  exact and_congr sat (not_congr imp)

section GreedyProcedure
variable [DecidableEq α]

/-- Sequential greedy procedure producing a matching from an ordered concept list `cs` and an
ordered candidate-sample list `ord`. -/
@[expose] def greedyMatchingList (cs : List (Finset α)) (ord : List (Finset (α × Bool))) :
    Finset α → Finset (α × Bool) :=
  (cs.foldl (fun (st : Finset (Finset (α × Bool)) × (Finset α → Finset (α × Bool))) c ↦
    let S := (ord.find? fun S ↦ decide (IsConsistent c S ∧ S ∉ st.1)).getD ∅
    (insert S st.1, Function.update st.2 c S)) (∅, fun _ ↦ ∅)).2

private def greedyAux (ord : List (Finset (α × Bool))) : Finset (Finset (α × Bool)) →
    (Finset α → Finset (α × Bool)) → List (Finset α) → Finset α → Finset (α × Bool)
  | _, M, [] => M
  | used, M, c :: cs => greedyAux ord
      (insert ((ord.find? fun S ↦ decide (IsConsistent c S ∧ S ∉ used)).getD ∅) used)
      (Function.update M c ((ord.find? fun S ↦ decide (IsConsistent c S ∧ S ∉ used)).getD ∅)) cs

private theorem greedyMatchingList_eq_aux (cs : List (Finset α)) (ord : List (Finset (α × Bool))) :
    greedyMatchingList cs ord = greedyAux ord ∅ (fun _ ↦ ∅) cs := by
  have h : ∀ used M (cs : List (Finset α)), (cs.foldl (fun st c ↦
      let S := (ord.find? fun S ↦ decide (IsConsistent c S ∧ S ∉ st.1)).getD ∅
      (insert S st.1, Function.update st.2 c S)) (used, M)).2 = greedyAux ord used M cs := by
    intro used M cs
    induction cs generalizing used M with | nil => rfl | cons _ _ ih => exact ih _ _
  exact h ∅ (fun _ ↦ ∅) cs

private theorem greedyAux_of_notMem (ord : List (Finset (α × Bool)))
    (used : Finset (Finset (α × Bool))) (M : Finset α → Finset (α × Bool))
    {cs : List (Finset α)} {x : Finset α} (hx : x ∉ cs) : greedyAux ord used M cs x = M x := by
  induction cs generalizing used M with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.mem_cons, not_or] at hx
      rw [greedyAux, ih _ _ hx.2, Function.update_of_ne hx.1]

private theorem exists_find?_of_mem {β : Type*} {p : β → Bool} {l : List β} {x : β}
    (hx : x ∈ l) (hpx : p x = true) : ∃ s ∈ l, l.find? p = some s ∧ p s = true := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      rw [List.find?_cons]; cases hpa : p a
      · rcases List.mem_cons.1 hx with rfl | hxl
        · rw [hpx] at hpa; cases hpa
        · obtain ⟨s, hsl, hfind, hps⟩ := ih hxl; exact ⟨s, List.mem_cons_of_mem a hsl, hfind, hps⟩
      · exact ⟨a, List.mem_cons_self, rfl, hpa⟩

private theorem find?_rel_of_pairwise {β : Type*} {r : β → β → Prop} {p : β → Bool}
    {l : List β} (hr : l.Pairwise r) (hrefl : ∀ x, r x x) {s t : β}
    (hfind : l.find? p = some s) (ht : t ∈ l) (hpt : p t = true) : r s t := by
  induction l with
  | nil => simp at hfind
  | cons a l ih =>
      rw [List.find?_cons] at hfind; cases hpa : p a <;> rw [hpa] at hfind
      · rcases List.mem_cons.1 ht with rfl | htl
        · rw [hpt] at hpa; cases hpa
        · exact ih hr.of_cons hfind htl
      · injection hfind with has; subst has; rcases List.mem_cons.1 ht with rfl | htl
        · exact hrefl _
        · exact List.rel_of_pairwise_cons hr htl

private theorem find?_eq_some_of_pairwise {β : Type*} {r : β → β → Prop} {p : β → Bool}
    {l : List β} (hr : l.Pairwise r) {x : β} (hx : x ∈ l) (hpx : p x = true)
    (hbefore : ∀ y ∈ l, y ≠ x → r y x → p y = false) : l.find? p = some x := by
  classical
  induction l with
  | nil => cases hx
  | cons a l ih =>
      rw [List.find?_cons]; by_cases hax : a = x
      · subst hax; simp [hpx]
      · have hxl : x ∈ l := (List.mem_cons.1 hx).resolve_left (Ne.symm hax)
        rw [hbefore a List.mem_cons_self hax (List.rel_of_pairwise_cons hr hxl)]
        exact ih hr.of_cons hxl fun y hy hne hryx ↦ hbefore y (List.mem_cons_of_mem a hy) hne hryx

private theorem isSaturatingMatching_update (hM : IsSaturatingMatching X C M) {c₀ : Finset α}
    {T : Finset (α × Bool)} (hT_lab : IsLabeledSample X T) (hT_cons : IsConsistent c₀ T)
    (hT_not_im : ∀ c ∈ C, M c ≠ T) : IsSaturatingMatching X C (Function.update M c₀ T) := by
  refine ⟨fun y hy ↦ ?_, fun y hy z hz hyz ↦ ?_⟩
  · by_cases hyc : y = c₀
    · subst hyc; rw [Function.update_self]; exact ⟨hT_lab, hT_cons⟩
    · rw [Function.update_of_ne hyc]; exact hM.1 y hy
  · by_cases hyc : y = c₀ <;> by_cases hzc : z = c₀
    · exact hyc.trans hzc.symm
    · subst hyc; rw [Function.update_self, Function.update_of_ne hzc] at hyz
      exact (hT_not_im z hz hyz.symm).elim
    · subst hzc; rw [Function.update_self, Function.update_of_ne hyc] at hyz
      exact (hT_not_im y hy hyz).elim
    · rw [Function.update_of_ne hyc, Function.update_of_ne hzc] at hyz; exact hM.2 hy hz hyz

private theorem greedyAux_spec (X : Finset α) (ord : List (Finset (α × Bool)))
    (hord : ord.toFinset = labeledSamples X) (hord_pw : ord.Pairwise fun S T ↦ #S ≤ #T)
    (used : Finset (Finset (α × Bool))) (M : Finset α → Finset (α × Bool))
    (cs : List (Finset α)) (hcs_nodup : cs.Nodup) (hcs_sub : ∀ c ∈ cs, c ∈ X.powerset)
    (hused : ∀ S ∈ used, ∃ c' ∈ X.powerset, c' ∉ cs ∧ IsConsistent c' S) :
    let G := greedyAux ord used M cs
    (∀ c ∈ cs, G c ∈ labeledSamples X ∧ IsConsistent c (G c) ∧ G c ∉ used) ∧
      Set.InjOn G cs.toFinset ∧ (∀ c₀ ∈ cs, ∀ T ∈ ord, IsConsistent c₀ T → T ∉ used →
        (∀ c' ∈ cs, c' ≠ c₀ → T ≠ G c') → #(G c₀) ≤ #T) := by
  induction cs generalizing used M with
  | nil => refine ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ by simp at h,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons c cs ih =>
      have hfm : fullSample X c ∈ ord := by
        rw [← List.mem_toFinset, hord, mem_labeledSamples]; exact isLabeledSample_fullSample X c
      have hfu : fullSample X c ∉ used := fun hmem ↦ by
        obtain ⟨c', hc'X, hc'cs, hc'cons⟩ := hused _ hmem
        exact not_fullSample_subset_of_ne (mem_powerset.1 (hcs_sub c List.mem_cons_self))
          (mem_powerset.1 hc'X) (fun h ↦ hc'cs (h ▸ List.mem_cons_self))
          ((isConsistent_iff_subset_fullSample fun _ hp ↦ (mem_fullSample.1 hp).1).1 hc'cons)
      let p : Finset (α × Bool) → Bool := fun S ↦ decide (IsConsistent c S ∧ S ∉ used)
      obtain ⟨S, hS_ord, hfind, hpS⟩ := exists_find?_of_mem hfm
        (show p (fullSample X c) = true from decide_eq_true ⟨isConsistent_fullSample X c, hfu⟩)
      have hS := of_decide_eq_true hpS; have hnd := List.nodup_cons.1 hcs_nodup
      have hused' : ∀ U ∈ insert S used, ∃ c' ∈ X.powerset, c' ∉ cs ∧ IsConsistent c' U := by
        intro U hU; rcases mem_insert.1 hU with rfl | hU
        · exact ⟨c, hcs_sub c List.mem_cons_self, hnd.1, hS.1⟩
        · obtain ⟨c', hc'X, hc'cs, hc'cons⟩ := hused U hU
          exact ⟨c', hc'X, fun hc' ↦ hc'cs (List.mem_cons_of_mem c hc'), hc'cons⟩
      obtain ⟨im, inj, mn⟩ := ih (insert S used) (Function.update M c S) hnd.2
        (fun c₁ hc₁ ↦ hcs_sub c₁ (List.mem_cons_of_mem c hc₁)) hused'
      have hGc : greedyAux ord (insert S used) (Function.update M c S) cs c = S := by
        rw [greedyAux_of_notMem ord _ _ hnd.1, Function.update_self]
      have hG : ∀ x, greedyAux ord used M (c :: cs) x =
          greedyAux ord (insert S used) (Function.update M c S) cs x :=
        fun _ ↦ by simp only [greedyAux, p, hfind, Option.getD_some]
      refine ⟨fun c₁ hc₁ ↦ ?_, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_, fun c₀ hc₀ T hT hTc hTu hTo ↦ ?_⟩
      · rw [hG]; rcases List.mem_cons.1 hc₁ with rfl | hc₁cs
        · rw [hGc]; exact ⟨hord ▸ List.mem_toFinset.2 hS_ord, hS.1, hS.2⟩
        · exact ⟨(im c₁ hc₁cs).1, (im c₁ hc₁cs).2.1,
            fun hm ↦ (im c₁ hc₁cs).2.2 (mem_insert_of_mem hm)⟩
      · rw [mem_coe, List.mem_toFinset] at hc₁ hc₂; rw [hG, hG] at hEq
        rcases List.mem_cons.1 hc₁ with rfl | h1 <;> rcases List.mem_cons.1 hc₂ with rfl | h2
        · rfl
        · exfalso; rw [hGc] at hEq; exact (im c₂ h2).2.2 (hEq ▸ mem_insert_self S used)
        · exfalso; rw [hGc] at hEq; exact (im c₁ h1).2.2 (hEq.symm ▸ mem_insert_self S used)
        · exact inj (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2) hEq
      · rw [hG]; rcases List.mem_cons.1 hc₀ with rfl | hc₀cs
        · rw [hGc]; exact find?_rel_of_pairwise hord_pw (fun _ ↦ le_rfl) hfind hT
            (show p T = true from decide_eq_true ⟨hTc, hTu⟩)
        · have hTcS : T ≠ S := by
            rw [← hGc, ← hG]; exact hTo c List.mem_cons_self fun h ↦ hnd.1 (h ▸ hc₀cs)
          refine mn c₀ hc₀cs T hT hTc (by simp [hTcS, hTu]) fun c' hc' hne' ↦ ?_
          rw [← hG]; exact hTo c' (List.mem_cons_of_mem c hc') hne'

/-- Any valid concept list `cs` and size-ordered sample list `ord` produce a greedy
`C`-saturating matching over `X` when `C ⊆ X.powerset`. -/
theorem isGreedyMatching_greedyMatchingList (hC : C ⊆ X.powerset) {cs : List (Finset α)}
    {ord : List (Finset (α × Bool))} (hcs_nodup : cs.Nodup) (hcs_set : cs.toFinset = C)
    (hord_set : ord.toFinset = labeledSamples X) (hord_pw : ord.Pairwise fun S T ↦ #S ≤ #T) :
    IsGreedyMatching X C (greedyMatchingList cs ord) := by
  obtain ⟨hmem, hinj, hmin⟩ := greedyAux_spec X ord hord_set hord_pw ∅ (fun _ ↦ ∅) cs hcs_nodup
    (fun c hc ↦ hC (hcs_set ▸ List.mem_toFinset.2 hc)) fun _ h ↦ (notMem_empty _ h).elim
  rw [greedyMatchingList_eq_aux]
  refine ⟨⟨fun c hc ↦ ?_, by simpa only [hcs_set] using hinj⟩, fun ⟨M', hM', c₀, hc₀, hlt, hr⟩ ↦ ?_⟩
  · obtain ⟨hl, hcons, _⟩ := hmem c (List.mem_toFinset.1 (hcs_set.symm ▸ hc))
    exact ⟨mem_labeledSamples.1 hl, hcons⟩
  · exact hlt.not_ge (hmin c₀ (List.mem_toFinset.1 (hcs_set.symm ▸ hc₀)) (M' c₀)
      (List.mem_toFinset.1 (hord_set.symm ▸ mem_labeledSamples.2 (hM'.isLabeledSample hc₀)))
      (hM'.isConsistent hc₀) (notMem_empty _) fun c' hc' hne hEq ↦ by
        have hc'C : c' ∈ C := hcs_set ▸ List.mem_toFinset.2 hc'
        rw [← hr c' hc'C hne] at hEq; exact hne (hM'.injOn hc₀ hc'C hEq).symm)

private theorem greedyAux_eq_of_isGreedy (hM : IsGreedyMatching X C M)
    (ord : List (Finset (α × Bool))) (hord_set : ord.toFinset = labeledSamples X)
    (cs : List (Finset α)) (hcs_nodup : cs.Nodup) (hcs_set : cs.toFinset = C)
    (hcs_pw : cs.Pairwise fun c₁ c₂ ↦ #(M c₁) ≤ #(M c₂))
    (hord_pw : ord.Pairwise fun S T ↦ #S < #T ∨ (#S = #T ∧ ∀ l₁ l₂ c,
      l₁ ++ c :: l₂ = cs → M c = T → ∃ c' ∈ l₁, M c' = S)) :
    ∀ l₂ l₁, l₁ ++ l₂ = cs → ∀ (M₀ : Finset α → Finset (α × Bool)),
      ∀ x ∈ l₂, greedyAux ord (l₁.map M).toFinset M₀ l₂ x = M x := by
  intro l₂; induction l₂ with
  | nil => intro _ _ _ _ hx; cases hx
  | cons c l₂ ih =>
      intro l₁ hl M₀ x hx
      have hnd := List.nodup_append.1 (hl ▸ hcs_nodup)
      have hcC : c ∈ C := hcs_set ▸ List.mem_toFinset.2 (hl ▸ by simp)
      let used := (l₁.map M).toFinset
      have hMc_used : M c ∉ used := by
        rw [List.mem_toFinset, List.mem_map]; rintro ⟨c', hc', hEq⟩
        exact hnd.2.2 c' hc' c List.mem_cons_self
          (hM.1.injOn (hcs_set ▸ List.mem_toFinset.2 (hl ▸ by simp [hc'])) hcC hEq)
      let p : Finset (α × Bool) → Bool := fun S ↦ decide (IsConsistent c S ∧ S ∉ used)
      have hbefore : ∀ T ∈ ord, T ≠ M c → (#T < #(M c) ∨ (#T = #(M c) ∧
          ∀ l₁' l₂' d, l₁' ++ d :: l₂' = cs → M d = M c → ∃ d' ∈ l₁', M d' = T)) →
          p T = false := by
        intro T hT_ord _ hrel; rw [decide_eq_false_iff_not]; rintro ⟨hT_cons, hT_used⟩
        rcases hrel with hlt | ⟨_, hprev⟩
        · have hT_not_im : ∀ c' ∈ C, M c' ≠ T := fun c' hc' hEq ↦ by
            have hm : c' ∈ l₁ ++ c :: l₂ := hl.symm ▸ List.mem_toFinset.1 (hcs_set.symm ▸ hc')
            rcases List.mem_append.1 hm with h1 | h2
            · exact hT_used (List.mem_toFinset.2 (List.mem_map.2 ⟨c', h1, hEq⟩))
            · have hle : #(M c) ≤ #(M c') := by
                rcases List.mem_cons.1 h2 with rfl | h2'
                · exact le_rfl
                · exact List.rel_of_pairwise_cons
                    (hcs_pw.sublist (hl ▸ List.sublist_append_right l₁ (c :: l₂))) h2'
              exact hlt.not_ge (hEq ▸ hle)
          exact hM.2 ⟨Function.update M c T,
            isSaturatingMatching_update hM.1
              (mem_labeledSamples.1 (hord_set ▸ List.mem_toFinset.2 hT_ord)) hT_cons hT_not_im,
            c, hcC, by simpa using hlt, fun y _ hne ↦ Function.update_of_ne hne T M⟩
        · obtain ⟨d', hd', hEq⟩ := hprev l₁ l₂ c hl rfl
          exact hT_used (List.mem_toFinset.2 (List.mem_map.2 ⟨d', hd', hEq⟩))
      have hfind : ord.find? p = some (M c) := find?_eq_some_of_pairwise hord_pw
        (List.mem_toFinset.1 (hord_set.symm ▸ mem_labeledSamples.2 (hM.1.isLabeledSample hcC)))
        (decide_eq_true ⟨hM.1.isConsistent hcC, hMc_used⟩) hbefore
      have hins : insert (M c) used = ((l₁ ++ [c]).map M).toFinset := by ext U; simp [used]
      have hstep : greedyAux ord used M₀ (c :: l₂) x =
          greedyAux ord ((l₁ ++ [c]).map M).toFinset (Function.update M₀ c (M c)) l₂ x := by
        rw [greedyAux]
        change greedyAux ord (insert ((ord.find? p).getD ∅) used)
            (Function.update M₀ c ((ord.find? p).getD ∅)) l₂ x = _
        rw [hfind, Option.getD_some, hins]
      rw [hstep]; rcases List.mem_cons.1 hx with rfl | hxl₂
      · rw [greedyAux_of_notMem _ _ _ (List.nodup_cons.1 hnd.2.1).1, Function.update_self]
      · exact ih (l₁ ++ [c]) (by simp [← hl]) (Function.update M₀ c (M c)) x hxl₂

private theorem rank_prop_of_injOn (cs : List (Finset α)) (hcs_nodup : cs.Nodup)
    (hcs_set : cs.toFinset = C) (hinj : Set.InjOn M C) (S T : Finset (α × Bool)) (hST : S ≠ T)
    (hle : (cs.findIdx? fun c ↦ decide (M c = S)).getD cs.length ≤
      (cs.findIdx? fun c ↦ decide (M c = T)).getD cs.length)
    {l₁ l₂ : List (Finset α)} {c : Finset α} (hl : l₁ ++ c :: l₂ = cs) (hMc : M c = T) :
    ∃ c' ∈ l₁, M c' = S := by
  subst hl; let cs := l₁ ++ c :: l₂
  let rank : Finset (α × Bool) → ℕ :=
    fun U ↦ (cs.findIdx? fun d ↦ decide (M d = U)).getD cs.length
  have hfindT : cs.findIdx? (fun d ↦ decide (M d = T)) = some l₁.length := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp [cs], decide_eq_true (by simp [cs, hMc]), fun k hk ↦ ?_⟩
    simp only [decide_eq_true_eq]; intro hMk
    have hklt : k < cs.length := by simp [cs]; omega
    have hkC : cs[k] ∈ C := by rw [← hcs_set, List.mem_toFinset]; exact List.getElem_mem hklt
    have hcC : c ∈ C := by rw [← hcs_set, List.mem_toFinset]; simp
    exact (List.nodup_append.1 hcs_nodup).2.2 c
      ((hinj hkC hcC (hMk.trans hMc.symm)) ▸ List.mem_iff_getElem.2
        ⟨k, hk, by simp [cs, List.getElem_append_left hk]⟩) c List.mem_cons_self rfl
  have hrankS_le : rank S ≤ l₁.length := (by simp [rank, hfindT] : rank T = l₁.length) ▸ hle
  cases hfindS : cs.findIdx? (fun d ↦ decide (M d = S)) with
  | none =>
      have hS_len : rank S = cs.length := by simp [rank, hfindS]
      have hlt : l₁.length < cs.length := by simp [cs]
      omega
  | some k =>
      have hk_eq : rank S = k := by simp [rank, hfindS]
      obtain ⟨hklt, hMk, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfindS
      have hMS : M cs[k] = S := of_decide_eq_true hMk
      have hne : k ≠ l₁.length := by
        rintro rfl; have hEq : cs[l₁.length] = c := by simp [cs]
        exact hST (hMS.symm.trans (hEq ▸ hMc))
      have hklt1 : k < l₁.length := lt_of_le_of_ne (hk_eq ▸ hrankS_le) hne
      exact ⟨l₁[k], List.getElem_mem hklt1, by
        rw [← hMS]; simp [cs, List.getElem_append_left hklt1]⟩

/-- **Characterization of greedy matchings**: when `C ⊆ X.powerset`, a matching `M` is a greedy
`C`-saturating matching over `X` if and only if it agrees on `C` with `greedyMatchingList cs ord`
for some concept ordering `cs` and size-nondecreasing sample ordering `ord`. -/
theorem isGreedyMatching_iff_exists_greedyMatchingList (hC : C ⊆ X.powerset) :
    IsGreedyMatching X C M ↔
      ∃ cs ord, cs.Nodup ∧ cs.toFinset = C ∧ ord.Nodup ∧ ord.toFinset = labeledSamples X ∧
        ord.Pairwise (fun S T ↦ #S ≤ #T) ∧ Set.EqOn M (greedyMatchingList cs ord) C := by
  classical
  refine ⟨fun hM ↦ ?_, fun ⟨cs, ord, hcs_nodup, hcs_set, _, hord_set, hord_pw, heq⟩ ↦
    (isGreedyMatching_congr heq).2
      (isGreedyMatching_greedyMatchingList hC hcs_nodup hcs_set hord_set hord_pw)⟩
  let rC : Finset α → Finset α → Prop := fun c₁ c₂ ↦ #(M c₁) ≤ #(M c₂)
  let cs : List (Finset α) := C.toList.insertionSort rC
  have hcs_perm : List.Perm cs C.toList := List.perm_insertionSort rC C.toList
  have hcs_nodup : cs.Nodup := hcs_perm.nodup_iff.2 C.nodup_toList
  have hcs_set : cs.toFinset = C := by ext x; simp [hcs_perm.mem_iff]
  let rank : Finset (α × Bool) → ℕ :=
    fun S ↦ (cs.findIdx? fun c ↦ decide (M c = S)).getD cs.length
  let rS : Finset (α × Bool) → Finset (α × Bool) → Prop :=
    fun S T ↦ #S < #T ∨ (#S = #T ∧ rank S ≤ rank T)
  have hrS_total : Std.Total rS := ⟨fun S T ↦ by
    rcases lt_trichotomy #S #T with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (rank S) (rank T) with hr | hr
      · exact Or.inl (Or.inr ⟨h, hr⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hr⟩)
    · exact Or.inr (Or.inl h)⟩
  have hrS_trans : IsTrans (Finset (α × Bool)) rS := ⟨fun S T U hST hTU ↦ by
    rcases hST with h1 | ⟨h1, h1'⟩ <;> rcases hTU with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩⟩
  let ord : List (Finset (α × Bool)) := (labeledSamples X).toList.insertionSort rS
  have hord_perm : List.Perm ord (labeledSamples X).toList := List.perm_insertionSort rS _
  have hord_nodup : ord.Nodup := hord_perm.nodup_iff.2 (labeledSamples X).nodup_toList
  have hord_set : ord.toFinset = labeledSamples X := by ext S; simp [hord_perm.mem_iff]
  have hord_pw_rS : ord.Pairwise rS := List.pairwise_insertionSort rS _
  refine ⟨cs, ord, hcs_nodup, hcs_set, hord_nodup, hord_set,
    hord_pw_rS.imp fun h ↦ by rcases h with h | ⟨h, _⟩ <;> [exact h.le; exact h.le],
    fun c hc ↦ ?_⟩
  have hord_pw' : ord.Pairwise fun S T ↦ #S < #T ∨ (#S = #T ∧ ∀ l₁ l₂ d,
      l₁ ++ d :: l₂ = cs → M d = T → ∃ d' ∈ l₁, M d' = S) := by
    refine List.pairwise_iff_forall_sublist.2 fun {a b} hsub ↦ ?_
    have hne : a ≠ b := by rintro rfl; have := hord_nodup.sublist hsub; simp at this
    rcases List.pairwise_iff_forall_sublist.1 hord_pw_rS hsub with hlt | ⟨heq, hrank⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun l₁ l₂ d hl hMd ↦
        rank_prop_of_injOn cs hcs_nodup hcs_set hM.1.injOn a b hne hrank hl hMd⟩
  rw [greedyMatchingList_eq_aux]
  exact (greedyAux_eq_of_isGreedy hM ord hord_set cs hcs_nodup hcs_set
    (List.pairwise_insertionSort rC C.toList) hord_pw' cs [] rfl (fun _ ↦ ∅) c
    (List.mem_toFinset.1 (hcs_set.symm ▸ hc))).symm

/-- Every concept class `C ⊆ X.powerset` admits a greedy `C`-saturating matching over `X`. -/
theorem exists_isGreedyMatching (hC : C ⊆ X.powerset) : ∃ M, IsGreedyMatching X C M := by
  classical
  let r : Finset (α × Bool) → Finset (α × Bool) → Prop := fun S T ↦ #S ≤ #T
  have hr_total : Std.Total r := ⟨fun S T ↦ le_total #S #T⟩
  have hr_trans : IsTrans (Finset (α × Bool)) r := ⟨fun _ _ _ ↦ le_trans⟩
  let ord := (labeledSamples X).toList.insertionSort r
  have hord_perm : List.Perm ord (labeledSamples X).toList := List.perm_insertionSort r _
  refine ⟨greedyMatchingList C.toList ord, isGreedyMatching_greedyMatchingList hC C.nodup_toList
    (by ext x; simp) ?_ (List.pairwise_insertionSort r _)⟩
  ext S; simp [hord_perm.mem_iff]

end GreedyProcedure
end Matchings

/-! ### Extensions, free combinations, and `[Nontrivial]` witnesses -/

section ExtensionsAndFreeCombine
variable {α : Type*} {X X' X₁ X₂ : Finset α} {C C' C₁ C₂ : Finset (Finset α)}
  {S : Finset (α × Bool)}

/-- `(X, C')` is a class extension of `(X, C)` if `C ⊆ C' ⊆ X.powerset`. -/
@[expose] def IsClassExtension (X : Finset α) (C C' : Finset (Finset α)) : Prop :=
  C ⊆ C' ∧ C' ⊆ X.powerset

/-- Definitional unfolding of `PaperLib.Finset.IsClassExtension`. -/
theorem isClassExtension_def (X : Finset α) (C C' : Finset (Finset α)) :
    IsClassExtension X C C' = (C ⊆ C' ∧ C' ⊆ X.powerset) := rfl

/-- Characterization of `PaperLib.Finset.IsClassExtension`. -/
@[grind =] theorem isClassExtension_iff :
    IsClassExtension X C C' ↔ C ⊆ C' ∧ C' ⊆ X.powerset := Iff.rfl

/-- Realizability is monotone under class extensions. -/
theorem IsClassExtension.realizable_mono [DecidableEq α] (h : IsClassExtension X C C')
    (hR : IsRealizable C S) : IsRealizable C' S := hR.mono h.1

/-- VC-dimension is monotone under class extensions. -/
theorem IsClassExtension.vcDim_le [DecidableEq α] (h : IsClassExtension X C C') :
    C.vcDim ≤ C'.vcDim := Finset.sup_mono (shatterer_mono h.1)

/-- `(X', C')` is a domain extension of `(X, C)` if `X ⊆ X'`, `C' ⊆ X'.powerset`, `C = C'.trace X`,
and `#C = #C'`. -/
@[expose] def IsDomainExtension [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (X' : Finset α) (C' : Finset (Finset α)) : Prop :=
  X ⊆ X' ∧ C' ⊆ X'.powerset ∧ C = C'.trace X ∧ #C = #C'

/-- Definitional unfolding of `PaperLib.Finset.IsDomainExtension`. -/
theorem isDomainExtension_def [DecidableEq α] (X : Finset α) (C : Finset (Finset α))
    (X' : Finset α) (C' : Finset (Finset α)) :
    IsDomainExtension X C X' C' = (X ⊆ X' ∧ C' ⊆ X'.powerset ∧ C = C'.trace X ∧ #C = #C') := rfl

/-- Characterization of `PaperLib.Finset.IsDomainExtension`. -/
@[grind =] theorem isDomainExtension_iff [DecidableEq α] :
    IsDomainExtension X C X' C' ↔ X ⊆ X' ∧ C' ⊆ X'.powerset ∧ C = C'.trace X ∧ #C = #C' := Iff.rfl

/-- In a domain extension `IsDomainExtension X C X' C'`, restriction `c' ↦ X ∩ c'` is injective on
`C'`. -/
theorem IsDomainExtension.injOn_inter [DecidableEq α] (h : IsDomainExtension X C X' C') :
    Set.InjOn (fun c' ↦ X ∩ c') C' := by
  have hcard : #(C'.image fun c' ↦ X ∩ c') = #C' := by rw [← trace_def, ← h.2.2.1, h.2.2.2]
  exact card_image_iff.1 hcard

/-- A labeled sample over `X` realizable by `C` remains realizable by `C'` under a domain
extension `IsDomainExtension X C X' C'`. -/
theorem IsDomainExtension.realizable_mono [DecidableEq α] (h : IsDomainExtension X C X' C')
    (hS : IsLabeledSample X S) (hR : IsRealizable C S) : IsRealizable C' S := by
  obtain ⟨c, hc, hcons⟩ := hR; rw [h.2.2.1, mem_trace] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨c', hc', fun p hp ↦ by simpa only [mem_inter, hS.1 p hp, true_and] using hcons p hp⟩

/-- VC-dimension is monotone under domain extensions. -/
theorem IsDomainExtension.vcDim_le [DecidableEq α] (h : IsDomainExtension X C X' C') :
    C.vcDim ≤ C'.vcDim := h.2.2.1 ▸ vcDim_trace_le C' X

/-- The free combination `{c₁ ∪ c₂ | c₁ ∈ C₁, c₂ ∈ C₂}` of two concept classes `C₁` and `C₂`. -/
@[expose] def freeCombine [DecidableEq α] (C₁ C₂ : Finset (Finset α)) : Finset (Finset α) :=
  (C₁ ×ˢ C₂).image fun p ↦ p.1 ∪ p.2

/-- Definitional unfolding of `PaperLib.Finset.freeCombine`. -/
theorem freeCombine_def [DecidableEq α] (C₁ C₂ : Finset (Finset α)) :
    freeCombine C₁ C₂ = (C₁ ×ˢ C₂).image fun p ↦ p.1 ∪ p.2 := rfl

/-- Membership characterization for `PaperLib.Finset.freeCombine`. -/
@[simp, grind =] theorem mem_freeCombine [DecidableEq α] {c : Finset α} :
    c ∈ freeCombine C₁ C₂ ↔ ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, c₁ ∪ c₂ = c := by
  rw [freeCombine, mem_image]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p.1, (mem_product.1 hp).1, p.2, (mem_product.1 hp).2, h⟩,
    fun ⟨c₁, h₁, c₂, h₂, h⟩ ↦ ⟨(c₁, c₂), mem_product.2 ⟨h₁, h₂⟩, h⟩⟩

/-- Nonemptiness characterization for `PaperLib.Finset.freeCombine`. -/
@[simp] theorem freeCombine_nonempty [DecidableEq α] :
    (freeCombine C₁ C₂).Nonempty ↔ C₁.Nonempty ∧ C₂.Nonempty := by
  simp [Finset.Nonempty, mem_freeCombine]

/-- If `C₁ ⊆ X₁.powerset` and `C₂ ⊆ X₂.powerset`, then `freeCombine C₁ C₂ ⊆ (X₁ ∪ X₂).powerset`. -/
theorem freeCombine_subset_powerset [DecidableEq α] (h₁ : C₁ ⊆ X₁.powerset)
    (h₂ : C₂ ⊆ X₂.powerset) : freeCombine C₁ C₂ ⊆ (X₁ ∪ X₂).powerset := by
  intro c hc; obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc
  exact mem_powerset.2 <| union_subset_union (mem_powerset.1 (h₁ hc₁)) (mem_powerset.1 (h₂ hc₂))

/-- Multiplicativity of cardinality for `freeCombine C₁ C₂` on disjoint domains `X₁` and `X₂`. -/
theorem card_freeCombine [DecidableEq α] (hdisj : Disjoint X₁ X₂) (h₁ : C₁ ⊆ X₁.powerset)
    (h₂ : C₂ ⊆ X₂.powerset) : #(freeCombine C₁ C₂) = #C₁ * #C₂ := by
  rw [freeCombine, card_image_of_injOn, card_product]
  rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hEq; rw [mem_coe, mem_product] at ha hb
  have hpart : ∀ (U V a₁ a₂ b₁ b₂ : Finset α), Disjoint U V → a₁ ⊆ U → b₁ ⊆ U → a₂ ⊆ V →
      b₂ ⊆ V → a₁ ∪ a₂ = b₁ ∪ b₂ → a₁ = b₁ := fun U V a₁ a₂ b₁ b₂ hUV ha₁ hb₁ ha₂ hb₂ h ↦ by
    have hX := congrArg (U ∩ ·) h
    rwa [inter_union_distrib_left, inter_union_distrib_left, inter_eq_right.2 ha₁,
      inter_eq_right.2 hb₁, disjoint_iff_inter_eq_empty.1 (hUV.mono_right ha₂),
      disjoint_iff_inter_eq_empty.1 (hUV.mono_right hb₂), union_empty, union_empty] at hX
  exact Prod.ext
    (hpart X₁ X₂ a₁ a₂ b₁ b₂ hdisj (mem_powerset.1 (h₁ ha.1)) (mem_powerset.1 (h₁ hb.1))
      (mem_powerset.1 (h₂ ha.2)) (mem_powerset.1 (h₂ hb.2)) hEq)
    (hpart X₂ X₁ a₂ a₁ b₂ b₁ hdisj.symm (mem_powerset.1 (h₂ ha.2)) (mem_powerset.1 (h₂ hb.2))
      (mem_powerset.1 (h₁ ha.1)) (mem_powerset.1 (h₁ hb.1))
      (by rw [union_comm a₂ a₁, union_comm b₂ b₁]; exact hEq))

/-- On disjoint domains `X₁` and `X₂`, `c₁ ∪ c₂` is consistent with `S₁ ∪ S₂` if and only if
`c₁` is consistent with `S₁` and `c₂` is consistent with `S₂`. -/
theorem isConsistent_union_iff [DecidableEq α] {c₁ c₂ : Finset α}
    {S₁ S₂ : Finset (α × Bool)} (hdisj : Disjoint X₁ X₂) (hc₁ : c₁ ⊆ X₁) (hc₂ : c₂ ⊆ X₂)
    (hS₁ : ∀ p ∈ S₁, p.1 ∈ X₁) (hS₂ : ∀ p ∈ S₂, p.1 ∈ X₂) :
    IsConsistent (c₁ ∪ c₂) (S₁ ∪ S₂) ↔ IsConsistent c₁ S₁ ∧ IsConsistent c₂ S₂ := by
  have hmem₁ : ∀ p ∈ S₁, (p.1 ∈ c₁ ∪ c₂ ↔ p.1 ∈ c₁) := fun p hp ↦ by
    rw [mem_union, or_iff_left fun h ↦ disjoint_left.1 hdisj (hS₁ p hp) (hc₂ h)]
  have hmem₂ : ∀ p ∈ S₂, (p.1 ∈ c₁ ∪ c₂ ↔ p.1 ∈ c₂) := fun p hp ↦ by
    rw [mem_union, or_iff_right fun h ↦ disjoint_left.1 hdisj (hc₁ h) (hS₂ p hp)]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨h₁, h₂⟩ p hp ↦ ?_⟩
  · simpa only [decide_eq_decide.2 (hmem₁ p hp)] using h p (mem_union_left S₂ hp)
  · simpa only [decide_eq_decide.2 (hmem₂ p hp)] using h p (mem_union_right S₁ hp)
  · rcases mem_union.1 hp with hp₁ | hp₂
    · simpa only [decide_eq_decide.2 (hmem₁ p hp₁)] using h₁ p hp₁
    · simpa only [decide_eq_decide.2 (hmem₂ p hp₂)] using h₂ p hp₂

/-- Shattering characterization for `freeCombine C₁ C₂` on disjoint domains `X₁` and `X₂`. -/
theorem shatters_freeCombine_iff [DecidableEq α] (hdisj : Disjoint X₁ X₂)
    (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) {S : Finset α} :
    (freeCombine C₁ C₂).Shatters S ↔
      S ⊆ X₁ ∪ X₂ ∧ C₁.Shatters (S ∩ X₁) ∧ C₂.Shatters (S ∩ X₂) := by
  refine ⟨fun hS ↦ ⟨?_, fun T₁ hT₁ ↦ ?_, fun T₂ hT₂ ↦ ?_⟩, fun ⟨hSX, hS₁, hS₂⟩ T hTS ↦ ?_⟩
  · obtain ⟨c, hc, hSc⟩ := hS.exists_superset
    exact hSc.trans (mem_powerset.1 (freeCombine_subset_powerset h₁ h₂ hc))
  · obtain ⟨c, hc, hSc⟩ := hS (hT₁.trans inter_subset_left)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc; refine ⟨c₁, hc₁, ?_⟩
    have hc₂X₁ := disjoint_iff_inter_eq_empty.1 (hdisj.mono_right (mem_powerset.1 (h₂ hc₂)))
    calc (S ∩ X₁) ∩ c₁ = S ∩ (X₁ ∩ (c₁ ∪ c₂)) := by
          rw [inter_union_distrib_left, hc₂X₁, union_empty, inter_assoc]
      _ = X₁ ∩ (S ∩ (c₁ ∪ c₂)) := inter_left_comm S X₁ _
      _ = T₁ := by rw [hSc, inter_eq_right.2 (hT₁.trans inter_subset_right)]
  · obtain ⟨c, hc, hSc⟩ := hS (hT₂.trans inter_subset_left)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_freeCombine.1 hc; refine ⟨c₂, hc₂, ?_⟩
    have hc₁X₂ := disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_right (mem_powerset.1 (h₁ hc₁)))
    calc (S ∩ X₂) ∩ c₂ = S ∩ (X₂ ∩ (c₁ ∪ c₂)) := by
          rw [inter_union_distrib_left, hc₁X₂, empty_union, inter_assoc]
      _ = X₂ ∩ (S ∩ (c₁ ∪ c₂)) := inter_left_comm S X₂ _
      _ = T₂ := by rw [hSc, inter_eq_right.2 (hT₂.trans inter_subset_right)]
  · obtain ⟨c₁, hc₁, hSc₁⟩ := hS₁ (inter_subset_inter hTS Subset.rfl)
    obtain ⟨c₂, hc₂, hSc₂⟩ := hS₂ (inter_subset_inter hTS Subset.rfl)
    refine ⟨c₁ ∪ c₂, mem_freeCombine.2 ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
    have hc₁' : S ∩ c₁ = T ∩ X₁ := by
      rw [← inter_eq_right.2 (mem_powerset.1 (h₁ hc₁)), ← inter_assoc, hSc₁]
    have hc₂' : S ∩ c₂ = T ∩ X₂ := by
      rw [← inter_eq_right.2 (mem_powerset.1 (h₂ hc₂)), ← inter_assoc, hSc₂]
    calc S ∩ (c₁ ∪ c₂) = (T ∩ X₁) ∪ (T ∩ X₂) := by rw [inter_union_distrib_left, hc₁', hc₂']
      _ = T ∩ (X₁ ∪ X₂) := (inter_union_distrib_left T X₁ X₂).symm
      _ = T := inter_eq_left.2 (hTS.trans hSX)

/-- Additivity of VC-dimension under free combination of nonempty concept classes on disjoint
domains. -/
theorem vcDim_freeCombine [DecidableEq α] (hdisj : Disjoint X₁ X₂) (hC₁ : C₁.Nonempty)
    (hC₂ : C₂.Nonempty) (h₁ : C₁ ⊆ X₁.powerset) (h₂ : C₂ ⊆ X₂.powerset) :
    (freeCombine C₁ C₂).vcDim = C₁.vcDim + C₂.vcDim := by
  apply le_antisymm
  · rw [vcDim]; refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨hSX, hS₁, hS₂⟩ := (shatters_freeCombine_iff hdisj h₁ h₂).1 (mem_shatterer.1 hS)
    have hcard : #S ≤ #(S ∩ X₁) + #(S ∩ X₂) := by
      calc #S = #(S ∩ X₁ ∪ S ∩ X₂) := by rw [← inter_union_distrib_left, inter_eq_left.2 hSX]
        _ ≤ #(S ∩ X₁) + #(S ∩ X₂) := card_union_le _ _
    exact hcard.trans (Nat.add_le_add hS₁.card_le_vcDim hS₂.card_le_vcDim)
  · obtain ⟨S₁, hS₁card, hS₁shat⟩ := exists_shatters_card_eq_vcDim hC₁
    obtain ⟨S₂, hS₂card, hS₂shat⟩ := exists_shatters_card_eq_vcDim hC₂
    obtain ⟨c₁, hc₁, hS₁c₁⟩ := hS₁shat.exists_superset
    obtain ⟨c₂, hc₂, hS₂c₂⟩ := hS₂shat.exists_superset
    have hS₁X₁ := hS₁c₁.trans (mem_powerset.1 (h₁ hc₁))
    have hS₂X₂ := hS₂c₂.trans (mem_powerset.1 (h₂ hc₂))
    have hSshat : (freeCombine C₁ C₂).Shatters (S₁ ∪ S₂) := by
      rw [shatters_freeCombine_iff hdisj h₁ h₂]
      refine ⟨union_subset_union hS₁X₁ hS₂X₂, ?_, ?_⟩
      · have hX₁ : (S₁ ∪ S₂) ∩ X₁ = S₁ := by
          rw [union_inter_distrib_right, inter_eq_left.2 hS₁X₁,
            disjoint_iff_inter_eq_empty.1 (hdisj.symm.mono_left hS₂X₂), union_empty]
        rwa [hX₁]
      · have hX₂ : (S₁ ∪ S₂) ∩ X₂ = S₂ := by
          rw [union_inter_distrib_right, inter_eq_left.2 hS₂X₂,
            disjoint_iff_inter_eq_empty.1 (hdisj.mono_left hS₁X₁), empty_union]
        rwa [hX₂]
    calc C₁.vcDim + C₂.vcDim = #S₁ + #S₂ := by rw [hS₁card, hS₂card]
      _ = #(S₁ ∪ S₂) := (card_union_of_disjoint (hdisj.mono hS₁X₁ hS₂X₂)).symm
      _ ≤ (freeCombine C₁ C₂).vcDim := hSshat.card_le_vcDim
end ExtensionsAndFreeCombine

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses
variable {α : Type*}

private def pairMatch [DecidableEq α] (x y : α) (s0 sx sy sxy : Finset (α × Bool))
    (c : Finset α) : Finset (α × Bool) :=
  if x ∈ c then (if y ∈ c then sxy else sx) else (if y ∈ c then sy else s0)

private theorem pairMatch_eqs [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (s0 sx sy sxy : Finset (α × Bool)) :
    pairMatch x y s0 sx sy sxy ∅ = s0 ∧ pairMatch x y s0 sx sy sxy {x} = sx ∧
      pairMatch x y s0 sx sy sxy {y} = sy ∧ pairMatch x y s0 sx sy sxy {x, y} = sxy :=
  ⟨by simp [pairMatch], by simp [pairMatch, hxy.symm], by simp [pairMatch, hxy],
    by simp [pairMatch]⟩

private theorem eq_cases_powerset_pair [DecidableEq α] {x y : α} {c : Finset α}
    (hc : c ∈ ({x, y} : Finset α).powerset) : c = ∅ ∨ c = {x} ∨ c = {y} ∨ c = {x, y} := by
  have hsub : c.erase x ⊆ {y} := subset_insert_iff.1 (mem_powerset.1 hc)
  rcases subset_singleton_iff.1 hsub with h | h
  · by_cases hx : x ∈ c
    · exact Or.inr (Or.inl (by rw [← insert_erase hx, h, insert_empty_eq]))
    · exact Or.inl (by rwa [erase_eq_self.2 hx] at h)
  · by_cases hx : x ∈ c
    · exact Or.inr (Or.inr (Or.inr (by rw [← insert_erase hx, h])))
    · exact Or.inr (Or.inr (Or.inl (by rwa [erase_eq_self.2 hx] at h)))

private theorem pairMatch_sat [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {s0 sx sy sxy : Finset (α × Bool)}
    (h0 : IsLabeledSample {x, y} s0 ∧ IsConsistent ∅ s0)
    (hx : IsLabeledSample {x, y} sx ∧ IsConsistent {x} sx)
    (hy : IsLabeledSample {x, y} sy ∧ IsConsistent {y} sy)
    (hxy_s : IsLabeledSample {x, y} sxy ∧ IsConsistent {x, y} sxy)
    (h0x : s0 ≠ sx) (h0y : s0 ≠ sy) (h0xy : s0 ≠ sxy)
    (hxy' : sx ≠ sy) (hxxy : sx ≠ sxy) (hyxy : sy ≠ sxy) :
    IsSaturatingMatching {x, y} ({x, y} : Finset α).powerset (pairMatch x y s0 sx sy sxy) := by
  obtain ⟨e0, ex, ey, exy⟩ := pairMatch_eqs hxy s0 sx sy sxy
  refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
  · rcases eq_cases_powerset_pair hc with rfl | rfl | rfl | rfl
    · rw [e0]; exact h0
    · rw [ex]; exact hx
    · rw [ey]; exact hy
    · rw [exy]; exact hxy_s
  · rcases eq_cases_powerset_pair hc₁ with rfl | rfl | rfl | rfl <;>
      rcases eq_cases_powerset_pair hc₂ with rfl | rfl | rfl | rfl <;>
      simp only [e0, ex, ey, exy] at hEq
    all_goals first
      | rfl | exact absurd hEq h0x | exact absurd hEq.symm h0x | exact absurd hEq h0y
      | exact absurd hEq.symm h0y | exact absurd hEq h0xy | exact absurd hEq.symm h0xy
      | exact absurd hEq hxy' | exact absurd hEq.symm hxy' | exact absurd hEq hxxy
      | exact absurd hEq.symm hxxy | exact absurd hEq hyxy | exact absurd hEq.symm hyxy

/-- Negative witness on any `[Nontrivial α]`: a sample over `{x, y}` with conflicting labels on
`x` is not a labeled sample. -/
theorem exists_not_isLabeledSample [Nontrivial α] :
    ∃ (X : Finset α) (S : Finset (α × Bool)), (∀ p ∈ S, p.1 ∈ X) ∧ ¬ IsLabeledSample X S := by
  classical
  obtain ⟨x, y, _⟩ := exists_pair_ne α
  refine ⟨{x, y}, {(x, true), (x, false)}, fun p hp ↦ ?_, fun h ↦ ?_⟩
  · simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> simp
  · have := h.2 x true false (by simp) (by simp); cases this

/- Positive and negative witnesses for greedy and antichain matchings on `[Nontrivial α]`: over
`X = {x, y}` (`x ≠ y`), `X.powerset` admits a greedy matching of cost `1` failing the antichain
property and an antichain matching of cost `1` that is not greedy. -/
example [Nontrivial α] [DecidableEq α] :
    ∃ (X : Finset α) (M₁ M₂ : Finset α → Finset (α × Bool)), #X = 2 ∧
      IsGreedyMatching X X.powerset M₁ ∧ matchingCost X.powerset M₁ = 1 ∧
        ¬ IsAntichainMatching X.powerset M₁ ∧ IsSaturatingMatching X X.powerset M₂ ∧
      IsAntichainMatching X.powerset M₂ ∧ matchingCost X.powerset M₂ = 1 ∧
        ¬ IsGreedyMatching X X.powerset M₂ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let X : Finset α := {x, y}
  let M₁ := pairMatch x y ∅ {(y, false)} {(y, true)} {(x, true)}
  let M₂ := pairMatch x y {(x, false)} {(y, false)} {(y, true)} {(x, true)}
  have hM₁_sat : IsSaturatingMatching X X.powerset M₁ :=
    pairMatch_sat hxy (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp [isLabeledSample_iff, isConsistent_iff, hxy.symm])
      (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp) (by simp) (by simp) (by simp) (by simp [hxy.symm]) (by simp [hxy.symm])
  have hM₂_sat : IsSaturatingMatching X X.powerset M₂ :=
    pairMatch_sat hxy (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp [isLabeledSample_iff, isConsistent_iff, hxy.symm])
      (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp [isLabeledSample_iff, isConsistent_iff])
      (by simp [hxy]) (by simp [hxy]) (by simp) (by simp) (by simp [hxy.symm]) (by simp [hxy.symm])
  obtain ⟨e10, e1x, e1y, e1xy⟩ := pairMatch_eqs hxy ∅ {(y, false)} {(y, true)} {(x, true)}
  have hx_mem : ({x} : Finset α) ∈ X.powerset :=
    mem_powerset.2 (singleton_subset_iff.2 (by simp [X]))
  have hM₁_greedy : IsGreedyMatching X X.powerset M₁ := by
    refine ⟨hM₁_sat, fun ⟨M', hM', c₀, hc₀, hlt, hrest⟩ ↦ ?_⟩
    have hle : #(M₁ c₀) ≤ 1 := by
      rcases eq_cases_powerset_pair hc₀ with rfl | rfl | rfl | rfl <;>
        simp [M₁, e10, e1x, e1y, e1xy]
    have hc₀ne : c₀ ≠ ∅ := by rintro rfl; simp [M₁, e10] at hlt
    exact hc₀ne (hM'.injOn hc₀ (empty_mem_powerset X) (by
      rw [card_eq_zero.1 (by omega : #(M' c₀) = 0), hrest ∅ (empty_mem_powerset X) hc₀ne.symm]
      dsimp only [M₁]; exact e10))
  have hM₁_cost : matchingCost X.powerset M₁ = 1 := le_antisymm
    (matchingCost_le_iff.2 fun c hc ↦ by
      rcases eq_cases_powerset_pair hc with rfl | rfl | rfl | rfl <;>
        simp [M₁, e10, e1x, e1y, e1xy])
    (by simpa [M₁, e1x] using card_le_matchingCost (C := X.powerset) (M := M₁) hx_mem)
  have hM₁_not_anti : ¬ IsAntichainMatching X.powerset M₁ := fun h ↦
    h ∅ (empty_mem_powerset X) {x} hx_mem (singleton_ne_empty x).symm (by simp [M₁, e10])
  have hM₂_card : ∀ c, #(M₂ c) = 1 := fun c ↦ by dsimp [M₂, pairMatch]; split_ifs <;> simp
  have hM₂_anti : IsAntichainMatching X.powerset M₂ := fun c₁ hc₁ c₂ hc₂ hne hsub ↦
    hne (hM₂_sat.injOn hc₁ hc₂ (eq_of_subset_of_card_le hsub (by rw [hM₂_card c₁, hM₂_card c₂])))
  have hM₂_cost : matchingCost X.powerset M₂ = 1 :=
    le_antisymm (matchingCost_le_iff.2 fun c _ ↦ (hM₂_card c).le)
      ((hM₂_card ∅).symm.le.trans (card_le_matchingCost (empty_mem_powerset X)))
  have hM₂_not_greedy : ¬ IsGreedyMatching X X.powerset M₂ := fun hg ↦ by
    let M' := Function.update M₂ ∅ ∅
    have hM'sat : IsSaturatingMatching X X.powerset M' :=
      isSaturatingMatching_update hM₂_sat (isLabeledSample_empty X) (isConsistent_empty ∅)
        fun c _ hEq ↦ by
          have hc : #(M₂ c) = 0 := by simpa using congrArg Finset.card hEq
          rw [hM₂_card c] at hc; cases hc
    refine hg.2 ⟨M', hM'sat, ∅, empty_mem_powerset X, ?_, fun c _ hc0 ↦
      Function.update_of_ne hc0 ∅ M₂⟩
    dsimp [M']; rw [Function.update_self, card_empty, hM₂_card ∅]; exact Nat.zero_lt_one
  exact ⟨X, M₁, M₂, card_pair hxy, hM₁_greedy, hM₁_cost, hM₁_not_anti,
    hM₂_sat, hM₂_anti, hM₂_cost, hM₂_not_greedy⟩

/- Positive and negative `[Nontrivial α]` witnesses for `vcDim_freeCombine`: when `X₁ = {x}` and
`X₂ = {y}` are disjoint (`x ≠ y`), `vcDim` adds (`1 + 1 = 2`), whereas when `X₁` and `X₂` coincide
and `C = {∅, {x}}`, `vcDim (freeCombine C C) = 1 ≠ 2 = vcDim C + vcDim C`. -/
example [Nontrivial α] [DecidableEq α] :
    (∃ (X₁ X₂ : Finset α) (C₁ C₂ : Finset (Finset α)),
      Disjoint X₁ X₂ ∧ C₁ ⊆ X₁.powerset ∧ C₂ ⊆ X₂.powerset ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
        (freeCombine C₁ C₂).vcDim = C₁.vcDim + C₂.vcDim ∧ (freeCombine C₁ C₂).vcDim = 2) ∧
    (∃ (X : Finset α) (C : Finset (Finset α)),
      C ⊆ X.powerset ∧ C.Nonempty ∧ (freeCombine C C).vcDim ≠ C.vcDim + C.vcDim) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hpow_single : ∀ z : α, ({∅, {z}} : Finset (Finset α)) = ({z} : Finset α).powerset :=
    fun z ↦ by ext c; simp [mem_powerset, subset_singleton_iff]
  have hvc_single : ∀ z : α, ({∅, {z}} : Finset (Finset α)).vcDim = 1 := fun z ↦ by
    rw [hpow_single z, ← powersetCardLe_eq_powerset_of_card_le (d := 1) (by simp),
      vcDim_powersetCardLe]; simp
  refine ⟨⟨{x}, {y}, {∅, {x}}, {∅, {y}}, disjoint_singleton.2 hxy,
      (hpow_single x).le, (hpow_single y).le, by simp, by simp, ?_⟩,
    ⟨{x, y}, {∅, {x}}, fun c hc ↦ ?_, by simp, ?_⟩⟩
  · have hfc := vcDim_freeCombine (disjoint_singleton.2 hxy)
      (by simp : ({∅, {x}} : Finset _).Nonempty)
      (by simp : ({∅, {y}} : Finset _).Nonempty) (hpow_single x).le (hpow_single y).le
    rw [hfc, hvc_single x, hvc_single y]; exact ⟨rfl, rfl⟩
  · simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> simp [mem_powerset]
  · have hfc : freeCombine ({∅, {x}} : Finset (Finset α)) {∅, {x}} = {∅, {x}} := by
      ext c; simp only [mem_freeCombine, mem_insert, mem_singleton]
      exact ⟨by rintro ⟨c₁, rfl | rfl, c₂, rfl | rfl, rfl⟩ <;> simp,
        by rintro (rfl | rfl); exacts [⟨∅, Or.inl rfl, ∅, Or.inl rfl, by simp⟩,
          ⟨{x}, Or.inr rfl, ∅, Or.inl rfl, by simp⟩]⟩
    rw [hfc, hvc_single x]; omega
end Witnesses

end PaperLib.Finset
