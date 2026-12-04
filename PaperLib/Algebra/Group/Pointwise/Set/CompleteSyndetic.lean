module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Completely Syndetic ($n$-Syndetic) and Left Thick Subsets in Groups

This module develops $n$-syndetic subsets (`Set.IsNSyndeticSet`,
`@[to_additive Set.IsAddNSyndeticSet]`), completely syndetic subsets
(`Set.IsCompleteSyndeticSet`, `@[to_additive Set.IsAddCompleteSyndeticSet]`), and left thick
subsets (`Set.IsLeftThickSet`, `@[to_additive Set.IsAddLeftThickSet]`) in multiplicative and
additive semigroups, monoids, and groups:

1. **Definitions and basic order/boundary laws**: $n$-syndeticity, complete syndeticity ($\CS$),
   and left thickness (alongside its coincidence with right thickness `Set.IsThickSet` in
   commutative semigroups), coincidence of $1$-syndeticity with `Set.IsSyndeticSet`, monotonicity
   in the subset, antitonicity in $n$, $\CS \implies \text{left thick}$, and boundary laws for
   `Set.univ` and `∅`.
2. **Group invariance and cofinite sets**: left-translation, preimage-translation, and
   right-translation invariance in general groups; inversion/negation invariance in commutative
   groups; and complete syndeticity of cofinite subsets of infinite groups.
3. **Quotient pullbacks, finite-index coset unions, and inductive criterion**: pullback along
   surjective group homomorphisms, transfer from a coset-covering (and finite-index) subgroup via
   `⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A`, and the finite-window inductive criterion proving
   complete syndeticity from uniform left absorption
   (`∀ M : Finset G, ∃ R : Finset G, ∀ u : G, ∃ h ∈ R, ∀ m ∈ M, m * (h * u) ∈ A`).
4. **`[Nontrivial]` separation witnesses** on `ℤ` and `Multiplicative ℤ` (`2ℤ` is additively
   syndetic yet not additively $2$-syndetic; `ℤ \ {0}` is additively $\CS$ and distinct from
   `Set.univ`).

## Main declarations

- `Set.IsNSyndeticSet`, `Set.IsAddNSyndeticSet`, `Set.IsCompleteSyndeticSet`,
  `Set.IsAddCompleteSyndeticSet`, `Set.IsLeftThickSet`, `Set.IsAddLeftThickSet`.
- `Set.isNSyndeticSet_one_iff_isSyndeticSet`, `Set.isAddNSyndeticSet_one_iff_isAddSyndeticSet`,
  `Set.IsCompleteSyndeticSet.isSyndeticSet`, `Set.IsAddCompleteSyndeticSet.isAddSyndeticSet`,
  `Set.IsCompleteSyndeticSet.isLeftThickSet`, `Set.IsAddCompleteSyndeticSet.isAddLeftThickSet`,
  `Set.isLeftThickSet_iff_isThickSet`, `Set.isAddLeftThickSet_iff_isAddThickSet`,
  `Set.IsCompleteSyndeticSet.isThickSet`, `Set.IsAddCompleteSyndeticSet.isAddThickSet`.
- `Set.isNSyndeticSet_smul_iff`, `Set.isCompleteSyndeticSet_smul_iff`,
  `Set.isNSyndeticSet_leftPreimageSet_iff`, `Set.isCompleteSyndeticSet_leftPreimageSet_iff`,
  `Set.isNSyndeticSet_mul_singleton_iff`, `Set.isCompleteSyndeticSet_mul_singleton_iff`,
  `Set.isNSyndeticSet_inv_iff`, `Set.isCompleteSyndeticSet_inv_iff`,
  `Set.isNSyndeticSet_of_finite_compl`, `Set.isCompleteSyndeticSet_of_finite_compl`.
- `Set.IsNSyndeticSet.preimage_of_surjective`, `Set.IsCompleteSyndeticSet.preimage_of_surjective`,
  `Set.IsNSyndeticSet.biUnion_coset`, `Set.IsCompleteSyndeticSet.biUnion_coset`,
  `Set.IsCompleteSyndeticSet.biUnion_finiteIndex_coset`,
  `Set.isCompleteSyndeticSet_of_forall_finset_exists_mul`.
- `Set.exists_nontrivial_completeSyndetic_witnesses`.
-/

@[expose] public section

namespace Set

open scoped Pointwise

/-! ### 1. Definitions and Basic Properties -/

section Defs

variable {G : Type*} [Mul G]

/-- A subset `A ⊆ G` is *$n$-syndetic* if there exists a finite subset `F : Finset G` such that
every finite subset `S : Finset G` of cardinality at most `n` satisfies `(S : Set G) ⊆ f • A` for
some `f ∈ F`. -/
@[to_additive IsAddNSyndeticSet
  /-- A subset `A ⊆ G` is *additively $n$-syndetic* if there exists a finite subset
  `F : Finset G` such that every finite subset `S : Finset G` of cardinality at most `n` satisfies
  `(S : Set G) ⊆ f +ᵥ A` for some `f ∈ F`. -/]
def IsNSyndeticSet (n : ℕ) (A : Set G) : Prop :=
  ∃ F : Finset G, ∀ S : Finset G, S.card ≤ n → ∃ f ∈ F, (S : Set G) ⊆ f • A

/-- Definitional unfolding of `Set.IsNSyndeticSet`. -/
@[to_additive isAddNSyndeticSet_def /-- Definitional unfolding of `Set.IsAddNSyndeticSet`. -/]
theorem isNSyndeticSet_def (n : ℕ) (A : Set G) :
    IsNSyndeticSet n A =
      (∃ F : Finset G, ∀ S : Finset G, S.card ≤ n → ∃ f ∈ F, (S : Set G) ⊆ f • A) := rfl

/-- Characterization of `Set.IsNSyndeticSet`. -/
@[to_additive (attr := simp, grind =) isAddNSyndeticSet_iff
  /-- Characterization of `Set.IsAddNSyndeticSet`. -/]
theorem isNSyndeticSet_iff {n : ℕ} {A : Set G} :
    IsNSyndeticSet n A ↔
      ∃ F : Finset G, ∀ S : Finset G, S.card ≤ n → ∃ f ∈ F, (S : Set G) ⊆ f • A := Iff.rfl

/-- A subset `A ⊆ G` is *completely syndetic* ($\CS$) if it is $n$-syndetic for all `n : ℕ`. -/
@[to_additive IsAddCompleteSyndeticSet
  /-- A subset `A ⊆ G` is *additively completely syndetic* if it is additively $n$-syndetic for
  all `n : ℕ`. -/]
def IsCompleteSyndeticSet (A : Set G) : Prop :=
  ∀ n : ℕ, IsNSyndeticSet n A

/-- Definitional unfolding of `Set.IsCompleteSyndeticSet`. -/
@[to_additive isAddCompleteSyndeticSet_def
  /-- Definitional unfolding of `Set.IsAddCompleteSyndeticSet`. -/]
theorem isCompleteSyndeticSet_def (A : Set G) :
    IsCompleteSyndeticSet A = (∀ n : ℕ, IsNSyndeticSet n A) := rfl

/-- Characterization of `Set.IsCompleteSyndeticSet`. -/
@[to_additive (attr := simp, grind =) isAddCompleteSyndeticSet_iff
  /-- Characterization of `Set.IsAddCompleteSyndeticSet`. -/]
theorem isCompleteSyndeticSet_iff {A : Set G} :
    IsCompleteSyndeticSet A ↔ ∀ n : ℕ, IsNSyndeticSet n A := Iff.rfl

/-- A subset `T ⊆ G` is *left thick* if for every finite subset `F : Finset G`, there exists
`g : G` such that `g • (F : Set G) ⊆ T`. -/
@[to_additive IsAddLeftThickSet
  /-- A subset `T ⊆ G` is *additively left thick* if for every finite subset `F : Finset G`,
  there exists `g : G` such that `g +ᵥ (F : Set G) ⊆ T`. -/]
def IsLeftThickSet (T : Set G) : Prop :=
  ∀ F : Finset G, ∃ g : G, g • (F : Set G) ⊆ T

/-- Definitional unfolding of `Set.IsLeftThickSet`. -/
@[to_additive isAddLeftThickSet_def /-- Definitional unfolding of `Set.IsAddLeftThickSet`. -/]
theorem isLeftThickSet_def (T : Set G) :
    IsLeftThickSet T = (∀ F : Finset G, ∃ g : G, g • (F : Set G) ⊆ T) := rfl

/-- Characterization of `Set.IsLeftThickSet`. -/
@[to_additive (attr := simp, grind =) isAddLeftThickSet_iff
  /-- Characterization of `Set.IsAddLeftThickSet`. -/]
theorem isLeftThickSet_iff {T : Set G} :
    IsLeftThickSet T ↔ ∀ F : Finset G, ∃ g : G, g • (F : Set G) ⊆ T := Iff.rfl

/-- Any superset of an $n$-syndetic subset is $n$-syndetic. -/
@[to_additive /-- Any superset of an additively $n$-syndetic subset is additively $n$-syndetic. -/]
theorem IsNSyndeticSet.mono {n : ℕ} {A B : Set G} (hA : IsNSyndeticSet n A) (hAB : A ⊆ B) :
    IsNSyndeticSet n B := by
  obtain ⟨F, hF⟩ := hA
  exact ⟨F, fun S hS ↦ let ⟨f, hfF, hfS⟩ := hF S hS; ⟨f, hfF, hfS.trans (smul_set_mono hAB)⟩⟩

/-- Any superset of a completely syndetic subset is completely syndetic. -/
@[to_additive /-- Any superset of an additively completely syndetic subset is additively completely
syndetic. -/]
theorem IsCompleteSyndeticSet.mono {A B : Set G} (hA : IsCompleteSyndeticSet A) (hAB : A ⊆ B) :
    IsCompleteSyndeticSet B := fun n ↦ (hA n).mono hAB

/-- If `m ≤ n`, then every $n$-syndetic subset is $m$-syndetic. -/
@[to_additive /-- If `m ≤ n`, then every additively $n$-syndetic subset is additively
$m$-syndetic. -/]
theorem IsNSyndeticSet.anti {m n : ℕ} {A : Set G} (hA : IsNSyndeticSet n A) (hmn : m ≤ n) :
    IsNSyndeticSet m A := by
  obtain ⟨F, hF⟩ := hA
  exact ⟨F, fun S hS ↦ hF S (hS.trans hmn)⟩

/-- Extract $n$-syndeticity from complete syndeticity. -/
@[to_additive /-- Extract additive $n$-syndeticity from additive complete syndeticity. -/]
theorem IsCompleteSyndeticSet.isNSyndeticSet {A : Set G} (hA : IsCompleteSyndeticSet A) (n : ℕ) :
    IsNSyndeticSet n A := hA n

/-- Any superset of a left thick subset is left thick. -/
@[to_additive /-- Any superset of an additively left thick subset is additively left thick. -/]
theorem IsLeftThickSet.mono {A B : Set G} (hA : IsLeftThickSet A) (hAB : A ⊆ B) :
    IsLeftThickSet B := fun F ↦ let ⟨g, hg⟩ := hA F; ⟨g, hg.trans hAB⟩

/-- Every subset of a nonempty multiplicative carrier is $0$-syndetic. -/
@[to_additive isAddNSyndeticSet_zero
  /-- Every subset of a nonempty additive carrier is additively $0$-syndetic. -/]
theorem isNSyndeticSet_zero [Nonempty G] (A : Set G) : IsNSyndeticSet 0 A := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine ⟨{g₀}, fun S hS ↦ ⟨g₀, Finset.mem_singleton_self g₀, ?_⟩⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS), Finset.coe_empty]
  exact Set.empty_subset _

/-- The empty set is not $n$-syndetic for any `n ≥ 1` on a nonempty carrier. -/
@[to_additive not_isAddNSyndeticSet_empty
  /-- The empty set is not additively $n$-syndetic for any `n ≥ 1` on a nonempty carrier. -/]
theorem not_isNSyndeticSet_empty [Nonempty G] {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsNSyndeticSet n (∅ : Set G) := by
  rintro ⟨F, hF⟩
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨f, _, hf⟩ := hF {g₀} (by simpa using hn)
  have hmem : g₀ ∈ (f • (∅ : Set G)) := hf (by simp)
  simp at hmem

/-- The empty set is not completely syndetic on a nonempty carrier. -/
@[to_additive not_isAddCompleteSyndeticSet_empty
  /-- The empty set is not additively completely syndetic on a nonempty carrier. -/]
theorem not_isCompleteSyndeticSet_empty [Nonempty G] : ¬ IsCompleteSyndeticSet (∅ : Set G) :=
  fun h ↦ not_isNSyndeticSet_empty le_rfl (h 1)

/-- In a nonempty carrier, `Set.univ` is left thick. -/
@[to_additive isAddLeftThickSet_univ
  /-- In a nonempty additive carrier, `Set.univ` is additively left thick. -/]
theorem isLeftThickSet_univ [Nonempty G] : IsLeftThickSet (Set.univ : Set G) :=
  let ⟨g₀⟩ := ‹Nonempty G›; fun _ ↦ ⟨g₀, Set.subset_univ _⟩

/-- In a nonempty carrier, `∅` is not left thick. -/
@[to_additive not_isAddLeftThickSet_empty
  /-- In a nonempty additive carrier, `∅` is not additively left thick. -/]
theorem not_isLeftThickSet_empty [Nonempty G] : ¬ IsLeftThickSet (∅ : Set G) := by
  intro h
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨f, hf⟩ := h {g₀}
  exact Set.notMem_empty (f * g₀) (hf ⟨g₀, by simp, rfl⟩)

end Defs

section MonoidAndCommSemigroup

/-- In any monoid, `Set.univ` is $n$-syndetic for every `n`. -/
@[to_additive isAddNSyndeticSet_univ /-- In any additive monoid, `Set.univ` is additively
$n$-syndetic for every `n`. -/]
theorem isNSyndeticSet_univ {M : Type*} [Monoid M] (n : ℕ) :
    IsNSyndeticSet n (Set.univ : Set M) :=
  ⟨{1}, fun _ _ ↦ ⟨1, Finset.mem_singleton_self 1, by simp⟩⟩

/-- In any monoid, `Set.univ` is completely syndetic. -/
@[to_additive isAddCompleteSyndeticSet_univ /-- In any additive monoid, `Set.univ` is additively
completely syndetic. -/]
theorem isCompleteSyndeticSet_univ {M : Type*} [Monoid M] :
    IsCompleteSyndeticSet (Set.univ : Set M) := fun n ↦ isNSyndeticSet_univ n

/-- In a commutative semigroup, left thickness coincides with `Set.IsThickSet`. -/
@[to_additive isAddLeftThickSet_iff_isAddThickSet
  /-- In an additive commutative semigroup, additive left thickness coincides with
  `Set.IsAddThickSet`. -/]
theorem isLeftThickSet_iff_isThickSet {S : Type*} [CommSemigroup S] {T : Set S} :
    IsLeftThickSet T ↔ IsThickSet T := by
  simp only [isLeftThickSet_iff, isThickSet_iff]
  constructor <;> intro h F <;> obtain ⟨g, hg⟩ := h F <;> refine ⟨g, fun t ht ↦ ?_⟩
  · exact hg ⟨t, ht, mul_comm g t⟩
  · rcases Set.mem_smul_set.mp ht with ⟨x, hx, rfl⟩
    rw [smul_eq_mul, mul_comm]
    exact hg x hx

end MonoidAndCommSemigroup

/-! ### 2. Group Relations, Invariance, and Cofinite Sets -/

section GroupBasic

variable {G : Type*} [Group G]

/-- In a group `G`, $1$-syndeticity (`IsNSyndeticSet 1`) coincides with `Set.IsSyndeticSet`. -/
@[to_additive isAddNSyndeticSet_one_iff_isAddSyndeticSet
  /-- In an additive group `G`, additive $1$-syndeticity (`IsAddNSyndeticSet 1`) coincides with
  `Set.IsAddSyndeticSet`. -/]
theorem isNSyndeticSet_one_iff_isSyndeticSet {A : Set G} :
    IsNSyndeticSet 1 A ↔ IsSyndeticSet A := by
  classical
  rw [isNSyndeticSet_iff, isSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.image Inv.inv, fun s ↦ ?_⟩
    obtain ⟨f, hfF, hfs⟩ := hF {s} (by simp)
    have hs : s ∈ f • A := hfs (by simp)
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hs
    exact ⟨f⁻¹, Finset.mem_image_of_mem _ hfF, hs⟩
  · rintro ⟨F, hF⟩
    refine ⟨F.image Inv.inv, fun S hS ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · by_cases hFne : F.Nonempty
      · obtain ⟨t, htF⟩ := hFne
        exact ⟨t⁻¹, Finset.mem_image_of_mem _ htF, by simp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        obtain ⟨_, ht, _⟩ := hF (1 : G)
        simp [hFne] at ht
    · have hcard : S.card = 1 :=
        le_antisymm hS (Finset.card_pos.mpr ⟨s, hs⟩)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨t, htF, htx⟩ := hF x
      refine ⟨t⁻¹, Finset.mem_image_of_mem _ htF, ?_⟩
      rintro y hy
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
      subst hy
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]
      exact htx

/-- Every completely syndetic subset of a group is syndetic (`Set.IsSyndeticSet`). -/
@[to_additive /-- Every additively completely syndetic subset of an additive group is additively
syndetic (`Set.IsAddSyndeticSet`). -/]
theorem IsCompleteSyndeticSet.isSyndeticSet {A : Set G} (hA : IsCompleteSyndeticSet A) :
    IsSyndeticSet A := isNSyndeticSet_one_iff_isSyndeticSet.mp (hA 1)

/-- Every completely syndetic subset of a group is left thick (`Set.IsLeftThickSet`). -/
@[to_additive /-- Every additively completely syndetic subset of an additive group is additively
left thick (`Set.IsAddLeftThickSet`). -/]
theorem IsCompleteSyndeticSet.isLeftThickSet {A : Set G} (hA : IsCompleteSyndeticSet A) :
    IsLeftThickSet A := fun F ↦ by
  obtain ⟨K, hK⟩ := hA F.card
  obtain ⟨f, _, hf⟩ := hK F le_rfl
  refine ⟨f⁻¹, fun y hy ↦ ?_⟩
  rcases Set.mem_smul_set.mp hy with ⟨s, hs, rfl⟩
  have hmem : s ∈ f • A := hf hs
  rwa [Set.mem_smul_set_iff_inv_smul_mem] at hmem

/-- Every completely syndetic subset of a commutative group is thick (`Set.IsThickSet`). -/
@[to_additive /-- Every additively completely syndetic subset of an additive commutative group is
additively thick (`Set.IsAddThickSet`). -/]
theorem IsCompleteSyndeticSet.isThickSet {C : Type*} [CommGroup C] {A : Set C}
    (hA : IsCompleteSyndeticSet A) : IsThickSet A :=
  isLeftThickSet_iff_isThickSet.mp hA.isLeftThickSet

/-- Left translation `g • A` preserves $n$-syndeticity in a group `G`. -/
@[to_additive /-- Left addition `g +ᵥ A` preserves additive $n$-syndeticity in an additive group
`G`. -/]
theorem isNSyndeticSet_smul_iff {n : ℕ} (g : G) {A : Set G} :
    IsNSyndeticSet n (g • A) ↔ IsNSyndeticSet n A := by
  classical
  have hfwd : ∀ (x : G) (B : Set G), IsNSyndeticSet n B → IsNSyndeticSet n (x • B) := by
    rintro x B ⟨F, hF⟩
    refine ⟨F.image (· * x⁻¹), fun S hS ↦ ?_⟩
    obtain ⟨f, hfF, hfS⟩ := hF S hS
    refine ⟨f * x⁻¹, Finset.mem_image_of_mem _ hfF, ?_⟩
    simpa [mul_smul, inv_smul_smul] using hfS
  exact ⟨fun h ↦ by simpa [inv_smul_smul] using hfwd g⁻¹ (g • A) h, hfwd g A⟩

/-- Left translation `g • A` preserves complete syndeticity in a group `G`. -/
@[to_additive /-- Left addition `g +ᵥ A` preserves additive complete syndeticity in an additive
group `G`. -/]
theorem isCompleteSyndeticSet_smul_iff (g : G) {A : Set G} :
    IsCompleteSyndeticSet (g • A) ↔ IsCompleteSyndeticSet A :=
  forall_congr' fun _ ↦ isNSyndeticSet_smul_iff g

/-- `Set.leftPreimageSet g A` is $n$-syndetic iff `A` is $n$-syndetic. -/
@[to_additive (attr := grind =) isAddNSyndeticSet_leftAddPreimageSet_iff
  /-- `Set.leftAddPreimageSet g A` is additively $n$-syndetic iff `A` is additively
  $n$-syndetic. -/]
theorem isNSyndeticSet_leftPreimageSet_iff {n : ℕ} (g : G) {A : Set G} :
    IsNSyndeticSet n (leftPreimageSet g A) ↔ IsNSyndeticSet n A := by
  rw [leftPreimageSet_eq_inv_smul, isNSyndeticSet_smul_iff]

/-- `Set.leftPreimageSet g A` is completely syndetic iff `A` is completely syndetic. -/
@[to_additive (attr := grind =) isAddCompleteSyndeticSet_leftAddPreimageSet_iff
  /-- `Set.leftAddPreimageSet g A` is additively completely syndetic iff `A` is additively
  completely syndetic. -/]
theorem isCompleteSyndeticSet_leftPreimageSet_iff (g : G) {A : Set G} :
    IsCompleteSyndeticSet (leftPreimageSet g A) ↔ IsCompleteSyndeticSet A :=
  forall_congr' fun _ ↦ isNSyndeticSet_leftPreimageSet_iff g

/-- Right translation `A * {g}` preserves $n$-syndeticity in a group `G`. -/
@[to_additive isAddNSyndeticSet_add_singleton_iff
  /-- Right addition `A + {g}` preserves additive $n$-syndeticity in an additive group `G`. -/]
theorem isNSyndeticSet_mul_singleton_iff {n : ℕ} (g : G) {A : Set G} :
    IsNSyndeticSet n (A * {g}) ↔ IsNSyndeticSet n A := by
  classical
  have hfwd : ∀ (x : G) (B : Set G), IsNSyndeticSet n B → IsNSyndeticSet n (B * {x}) := by
    rintro x B ⟨F, hF⟩
    refine ⟨F, fun S hS ↦ ?_⟩
    let S' : Finset G := S.image (· * x⁻¹)
    have hS' : S'.card ≤ n := Finset.card_image_le.trans hS
    obtain ⟨f, hfF, hfS⟩ := hF S' hS'
    refine ⟨f, hfF, fun s hs ↦ ?_⟩
    have hs' : s * x⁻¹ ∈ f • B := hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    rcases Set.mem_smul_set.mp hs' with ⟨b, hbB, hfb⟩
    rw [smul_eq_mul] at hfb
    refine ⟨b * x, Set.mul_mem_mul hbB (Set.mem_singleton x), ?_⟩
    simp only [smul_eq_mul, ← mul_assoc, hfb, inv_mul_cancel_right]
  refine ⟨fun h ↦ ?_, hfwd g A⟩
  have heq : (A * {g}) * {g⁻¹} = A := by
    ext x
    simp only [Set.mem_mul, Set.mem_singleton_iff]
    exact ⟨fun ⟨y, ⟨a, haA, _, rfl, hy⟩, _, rfl, hy2⟩ ↦ by simpa [← hy2, ← hy, mul_assoc] using haA,
      fun hxA ↦ ⟨x * g, ⟨x, hxA, g, rfl, rfl⟩, g⁻¹, rfl, by simp⟩⟩
  exact heq ▸ hfwd g⁻¹ (A * {g}) h

/-- Right translation `A * {g}` preserves complete syndeticity in a group `G`. -/
@[to_additive isAddCompleteSyndeticSet_add_singleton_iff
  /-- Right addition `A + {g}` preserves additive complete syndeticity in an additive group `G`. -/]
theorem isCompleteSyndeticSet_mul_singleton_iff (g : G) {A : Set G} :
    IsCompleteSyndeticSet (A * {g}) ↔ IsCompleteSyndeticSet A :=
  forall_congr' fun _ ↦ isNSyndeticSet_mul_singleton_iff g

/-- In a commutative group, inversion `A⁻¹` preserves $n$-syndeticity. -/
@[to_additive isAddNSyndeticSet_neg_iff
  /-- In an additive commutative group, negation `-A` preserves additive $n$-syndeticity. -/]
theorem isNSyndeticSet_inv_iff {C : Type*} [CommGroup C] {n : ℕ} {A : Set C} :
    IsNSyndeticSet n A⁻¹ ↔ IsNSyndeticSet n A := by
  classical
  have hfwd : ∀ B : Set C, IsNSyndeticSet n B → IsNSyndeticSet n B⁻¹ := by
    rintro B ⟨F, hF⟩
    refine ⟨F.image Inv.inv, fun S hS ↦ ?_⟩
    obtain ⟨f, hfF, hfS⟩ := hF (S.image Inv.inv) (Finset.card_image_le.trans hS)
    refine ⟨f⁻¹, Finset.mem_image_of_mem _ hfF, fun s hs ↦ ?_⟩
    have hs' : s⁻¹ ∈ f • B := hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    rcases Set.mem_smul_set.mp hs' with ⟨b, hbB, hfb⟩
    rw [smul_eq_mul] at hfb
    refine ⟨b⁻¹, Set.mem_inv.mpr (by simpa using hbB), ?_⟩
    calc f⁻¹ * b⁻¹ = (b * f)⁻¹ := (mul_inv_rev b f).symm
      _ = (f * b)⁻¹ := by rw [mul_comm]
      _ = (s⁻¹)⁻¹ := by rw [hfb]
      _ = s := inv_inv s
  exact ⟨fun h ↦ by simpa using hfwd A⁻¹ h, hfwd A⟩

/-- In a commutative group, inversion `A⁻¹` preserves complete syndeticity. -/
@[to_additive isAddCompleteSyndeticSet_neg_iff
  /-- In an additive commutative group, negation `-A` preserves additive complete
  syndeticity. -/]
theorem isCompleteSyndeticSet_inv_iff {C : Type*} [CommGroup C] {A : Set C} :
    IsCompleteSyndeticSet A⁻¹ ↔ IsCompleteSyndeticSet A :=
  forall_congr' fun _ ↦ isNSyndeticSet_inv_iff

/-- Every cofinite subset of an infinite group is $n$-syndetic for all `n : ℕ`. -/
@[to_additive isAddNSyndeticSet_of_finite_compl
  /-- Every cofinite subset of an infinite additive group is additively $n$-syndetic for all
  `n : ℕ`. -/]
theorem isNSyndeticSet_of_finite_compl [Infinite G] {n : ℕ} {A : Set G} (hfin : Aᶜ.Finite) :
    IsNSyndeticSet n A := by
  classical
  let K : Finset G := hfin.toFinset
  have hK_eq : (K : Set G) = Aᶜ := hfin.coe_toFinset
  obtain ⟨F, -, hFcard⟩ := (Set.infinite_univ : (Set.univ : Set G).Infinite).exists_subset_card_eq
    (n * K.card + 1)
  refine ⟨F, fun S hS ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  let bad : Finset G := S.biUnion fun s ↦ K.image fun k ↦ s * k⁻¹
  have hF_sub : F ⊆ bad := fun f hfF ↦ by
    obtain ⟨s, hsS, hsn⟩ := Set.not_subset.mp (hnone f hfF)
    have hns : f⁻¹ * s ∉ A := fun hmem ↦ hsn ⟨f⁻¹ * s, hmem, by simp⟩
    have hk : f⁻¹ * s ∈ K := by
      rw [← Finset.mem_coe, hK_eq]
      exact hns
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_coe.mp hsS,
      Finset.mem_image.mpr ⟨f⁻¹ * s, hk, by simp⟩⟩
  have hbad_card : bad.card ≤ n * K.card := by
    calc bad.card
        ≤ ∑ s ∈ S, (K.image fun k ↦ s * k⁻¹).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, K.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = S.card * K.card := Finset.sum_const _
      _ ≤ n * K.card := Nat.mul_le_mul_right K.card hS
  have hle : F.card ≤ bad.card := Finset.card_le_card hF_sub
  omega

/-- Every cofinite subset of an infinite group is completely syndetic. -/
@[to_additive isAddCompleteSyndeticSet_of_finite_compl
  /-- Every cofinite subset of an infinite additive group is additively completely syndetic. -/]
theorem isCompleteSyndeticSet_of_finite_compl [Infinite G] {A : Set G} (hfin : Aᶜ.Finite) :
    IsCompleteSyndeticSet A := fun _ ↦ isNSyndeticSet_of_finite_compl hfin

end GroupBasic

/-! ### 3. Quotients, Finite-Index Cosets, and the Finite-Window Inductive Criterion -/

section FunctorialAndInductive

/-- Preimage of an $n$-syndetic subset under a surjective group homomorphism is $n$-syndetic. -/
@[to_additive
  /-- Preimage of an additively $n$-syndetic subset under a surjective additive group homomorphism
  is additively $n$-syndetic. -/]
theorem IsNSyndeticSet.preimage_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hsurj : Function.Surjective φ) {n : ℕ} {A : Set H} (hA : IsNSyndeticSet n A) :
    IsNSyndeticSet n (φ ⁻¹' A) := by
  classical
  obtain ⟨F, hF⟩ := hA
  let lift : H → G := fun y ↦ (hsurj y).choose
  have hlift : ∀ y : H, φ (lift y) = y := fun y ↦ (hsurj y).choose_spec
  refine ⟨F.image lift, fun S hS ↦ ?_⟩
  obtain ⟨f, hfF, hfS⟩ := hF (S.image φ) (Finset.card_image_le.trans hS)
  refine ⟨lift f, Finset.mem_image_of_mem _ hfF, fun s hs ↦ ?_⟩
  have hmem : φ s ∈ f • A := hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hmem
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, smul_eq_mul, map_mul, map_inv, hlift]
  exact hmem

/-- Preimage of a completely syndetic subset under a surjective group homomorphism is completely
syndetic. -/
@[to_additive
  /-- Preimage of an additively completely syndetic subset under a surjective additive group
  homomorphism is additively completely syndetic. -/]
theorem IsCompleteSyndeticSet.preimage_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hsurj : Function.Surjective φ) {A : Set H} (hA : IsCompleteSyndeticSet A) :
    IsCompleteSyndeticSet (φ ⁻¹' A) := fun n ↦ (hA n).preimage_of_surjective φ hsurj

/-- Coset-union transfer for $n$-syndeticity: if `H ≤ G`, `R : Finset G` covers `G` by right
cosets `(H : Set G) * (R : Set G) = Set.univ`, and `A : Set H` is $n$-syndetic in `H`, then
`⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A` is $n$-syndetic in `G`. -/
@[to_additive
  /-- Coset-union transfer for additive $n$-syndeticity: if `H ≤ G`, `R : Finset G` covers `G`
  by cosets `(H : Set G) + (R : Set G) = Set.univ`, and `A : Set H` is additively $n$-syndetic in
  `H`, then `⋃ r ∈ R, (fun h : H ↦ (h : G) + r) '' A` is additively $n$-syndetic in `G`. -/]
theorem IsNSyndeticSet.biUnion_coset {G : Type*} [Group G] (H : Subgroup G) (R : Finset G)
    (hcov : (H : Set G) * (R : Set G) = Set.univ) {n : ℕ} {A : Set H}
    (hA : IsNSyndeticSet n A) :
    IsNSyndeticSet n (⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A) := by
  classical
  obtain ⟨F, hF⟩ := hA
  refine ⟨F.image Subtype.val, fun T hT ↦ ?_⟩
  have hdecomp : ∀ t : G, ∃ (h : H) (r : G), r ∈ R ∧ (h : G) * r = t := fun t ↦ by
    have ht : t ∈ (H : Set G) * (R : Set G) := hcov ▸ Set.mem_univ t
    rcases Set.mem_mul.mp ht with ⟨h, hh, r, hr, hhr⟩
    exact ⟨⟨h, hh⟩, r, Finset.mem_coe.mp hr, hhr⟩
  let fstH : G → H := fun t ↦ (hdecomp t).choose
  let sndR : G → G := fun t ↦ (hdecomp t).choose_spec.choose
  have hspec : ∀ t : G, sndR t ∈ R ∧ (fstH t : G) * sndR t = t := fun t ↦
    (hdecomp t).choose_spec.choose_spec
  let S : Finset H := T.image fstH
  have hS : S.card ≤ n := Finset.card_image_le.trans hT
  obtain ⟨f, hfF, hfS⟩ := hF S hS
  refine ⟨(f : G), Finset.mem_image_of_mem _ hfF, fun t htT ↦ ?_⟩
  have hf_mem : fstH t ∈ f • A := hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ htT))
  rcases Set.mem_smul_set.mp hf_mem with ⟨a, haA, hfa⟩
  rw [smul_eq_mul] at hfa
  refine ⟨(a : G) * sndR t, Set.mem_biUnion (hspec t).1 ⟨a, haA, rfl⟩, ?_⟩
  simp only [smul_eq_mul, ← mul_assoc, ← Subgroup.coe_mul, hfa, (hspec t).2]

/-- Coset-union transfer for complete syndeticity along a coset-covering finset `R : Finset G`. -/
@[to_additive
  /-- Coset-union transfer for additive complete syndeticity along a coset-covering finset
  `R : Finset G`. -/]
theorem IsCompleteSyndeticSet.biUnion_coset {G : Type*} [Group G] (H : Subgroup G) (R : Finset G)
    (hcov : (H : Set G) * (R : Set G) = Set.univ) {A : Set H}
    (hA : IsCompleteSyndeticSet A) :
    IsCompleteSyndeticSet (⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A) :=
  fun n ↦ (hA n).biUnion_coset H R hcov

/-- Finite-index subgroup existence transfer for complete syndeticity: if `[G : H] < ∞` and
`A : Set H` is completely syndetic in `H`, there exists a finite set `R : Finset G` covering `G` by
right cosets `H * R = Set.univ` such that `⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A` is
completely syndetic in `G`. -/
@[to_additive
  /-- Finite-index subgroup existence transfer for additive complete syndeticity. -/]
theorem IsCompleteSyndeticSet.biUnion_finiteIndex_coset {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {A : Set H} (hA : IsCompleteSyndeticSet A) :
    ∃ R : Finset G, (H : Set G) * (R : Set G) = Set.univ ∧
      IsCompleteSyndeticSet (⋃ r ∈ R, (fun h : H ↦ (h : G) * r) '' A) := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let R : Finset G := Finset.univ.image fun q : G ⧸ H ↦ (Quotient.out q)⁻¹
  have hcov : (H : Set G) * (R : Set G) = Set.univ := Set.eq_univ_of_forall fun g ↦ by
    let q : G ⧸ H := Quotient.mk'' g⁻¹
    have hq : Quotient.mk'' (Quotient.out q) = Quotient.mk'' g⁻¹ := Quotient.out_eq' q
    have hleft : (Quotient.out q)⁻¹ * g⁻¹ ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
    have hmem : g * Quotient.out q ∈ H := by
      have hinv := H.inv_mem hleft
      simpa only [mul_inv_rev, inv_inv] using hinv
    refine Set.mem_mul.mpr ⟨g * Quotient.out q, hmem, (Quotient.out q)⁻¹, ?_, by simp⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  exact ⟨R, hcov, hA.biUnion_coset H R hcov⟩

/-- **Finite-window inductive criterion for complete syndeticity**: if for every finite subset
`M : Finset G`, there exists a finite subset `R : Finset G` such that for every `u : G` there
exists `h ∈ R` satisfying `m * (h * u) ∈ A` for all `m ∈ M`, then `A` is completely syndetic. -/
@[to_additive
  /-- **Finite-window inductive criterion for additive complete syndeticity**: if for every finite
  subset `M : Finset G`, there exists a finite subset `R : Finset G` such that for every `u : G`
  there exists `h ∈ R` satisfying `m + (h + u) ∈ A` for all `m ∈ M`, then `A` is additively
  completely syndetic. -/]
theorem isCompleteSyndeticSet_of_forall_finset_exists_mul {G : Type*} [Group G] {A : Set G}
    (hwin : ∀ M : Finset G, ∃ R : Finset G, ∀ u : G, ∃ h ∈ R, ∀ m ∈ M, m * (h * u) ∈ A) :
    IsCompleteSyndeticSet A := by
  classical
  intro n
  induction n with
  | zero => exact isNSyndeticSet_zero A
  | succ n ih =>
    obtain ⟨Fn, hFn⟩ := ih
    obtain ⟨R, hR⟩ := hwin (Fn.image Inv.inv)
    let Fn1 : Finset G := (R.image Inv.inv).biUnion fun g ↦ Fn.image fun f ↦ g * f
    refine ⟨Fn1, fun S hS ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, huS⟩
    · obtain ⟨h₀, hh₀, _⟩ := hR (1 : G)
      obtain ⟨f₀, hf₀, _⟩ := hFn (∅ : Finset G) (Nat.zero_le n)
      refine ⟨h₀⁻¹ * f₀, Finset.mem_biUnion.mpr ⟨h₀⁻¹, Finset.mem_image_of_mem _ hh₀,
        Finset.mem_image_of_mem _ hf₀⟩, by simp⟩
    · let S' : Finset G := S.erase u
      have hS' : S'.card ≤ n := by
        have hlt : S'.card + 1 = S.card := Finset.card_erase_add_one huS
        omega
      obtain ⟨h, hhR, hhu⟩ := hR u
      obtain ⟨f, hfFn, hfS'⟩ := hFn (S'.image (h * ·)) (Finset.card_image_le.trans hS')
      refine ⟨h⁻¹ * f, Finset.mem_biUnion.mpr ⟨h⁻¹, Finset.mem_image_of_mem _ hhR,
        Finset.mem_image_of_mem _ hfFn⟩, fun s hsS ↦ ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, smul_eq_mul, mul_assoc]
      rcases eq_or_ne s u with rfl | hsu
      · exact hhu f⁻¹ (Finset.mem_image_of_mem _ hfFn)
      · have hs' : h * s ∈ f • A :=
          hfS' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hsu, hsS⟩)))
        rwa [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hs'

end FunctorialAndInductive

/-! ### 4. `[Nontrivial]` Separation Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive and negative witnesses for `IsAddSyndeticSet`, `IsAddNSyndeticSet`,
`IsAddCompleteSyndeticSet`, and `IsCompleteSyndeticSet`: on `ℤ`, `2ℤ` is additively syndetic
(`1`-syndetic) yet not additively $2$-syndetic, while `ℤ \ {0}` is additively completely
syndetic and distinct from `Set.univ` (and similarly `Multiplicative.toAdd ⁻¹' (ℤ \ {0})` in
`Multiplicative ℤ`). -/
theorem exists_nontrivial_completeSyndetic_witnesses :
    (IsAddSyndeticSet {z : ℤ | z % 2 = 0} ∧ ¬ IsAddNSyndeticSet 2 {z : ℤ | z % 2 = 0}) ∧
      (IsAddCompleteSyndeticSet ({(0 : ℤ)}ᶜ) ∧ ({(0 : ℤ)}ᶜ : Set ℤ) ≠ Set.univ) ∧
      (IsCompleteSyndeticSet (Multiplicative.toAdd ⁻¹' ({(0 : ℤ)}ᶜ)) ∧
        Multiplicative.toAdd ⁻¹' ({(0 : ℤ)}ᶜ : Set ℤ) ≠ Set.univ) := by
  have heven_syn : IsAddSyndeticSet {z : ℤ | z % 2 = 0} := ⟨{0, 1}, fun s ↦ by
    by_cases h : s % 2 = 0
    · exact ⟨0, by simp, by simpa using h⟩
    · refine ⟨1, by simp, ?_⟩
      simp only [Set.mem_ofPred_eq]
      omega⟩
  have heven_not2 : ¬ IsAddNSyndeticSet 2 {z : ℤ | z % 2 = 0} := by
    rintro ⟨F, hF⟩
    obtain ⟨f, _, hf⟩ := hF {0, 1} (by decide)
    have h0 : (0 : ℤ) ∈ f +ᵥ {z : ℤ | z % 2 = 0} := hf (by simp)
    have h1 : (1 : ℤ) ∈ f +ᵥ {z : ℤ | z % 2 = 0} := hf (by simp)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq] at h0 h1
    omega
  have hcofinZ : IsAddCompleteSyndeticSet ({(0 : ℤ)}ᶜ) :=
    isAddCompleteSyndeticSet_of_finite_compl (by simp)
  have hneZ : ({(0 : ℤ)}ᶜ : Set ℤ) ≠ Set.univ := fun h ↦
    (Set.eq_univ_iff_forall.mp h 0) rfl
  have hmulCS : IsCompleteSyndeticSet (Multiplicative.toAdd ⁻¹' ({(0 : ℤ)}ᶜ)) := by
    intro n
    obtain ⟨F, hF⟩ := hcofinZ n
    refine ⟨F.map Multiplicative.ofAdd.toEmbedding, fun S hS ↦ ?_⟩
    obtain ⟨f, hfF, hfS⟩ := hF (S.image Multiplicative.toAdd) (Finset.card_image_le.trans hS)
    refine ⟨Multiplicative.ofAdd f, Finset.mem_map.mpr ⟨f, hfF, rfl⟩, fun s hs ↦ ?_⟩
    have hmem : Multiplicative.toAdd s ∈ f +ᵥ ({(0 : ℤ)}ᶜ : Set ℤ) :=
      hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hmem
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, smul_eq_mul, toAdd_mul, toAdd_inv,
      toAdd_ofAdd]
    exact hmem
  have hneMul : Multiplicative.toAdd ⁻¹' ({(0 : ℤ)}ᶜ : Set ℤ) ≠ Set.univ := fun h ↦
    (Set.eq_univ_iff_forall.mp h 1) (by simp)
  exact ⟨⟨heven_syn, heven_not2⟩, ⟨hcofinZ, hneZ⟩, ⟨hmulCS, hneMul⟩⟩

end Witnesses

end Set
