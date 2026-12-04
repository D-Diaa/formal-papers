module

public import PaperLib.RingTheory.Groebner.WordReduction

import Mathlib.Tactic.NoncommRing

/-!
# Bergman's Diamond Lemma for Associative Algebras

This module formalizes the core ambiguity theory and Bergman's 4-way Diamond Lemma for associative
algebras over an arbitrary commutative ring `R`, building on the word-reduction and termination
infrastructure in `PaperLib.RingTheory.Groebner.WordReduction`:

1. **Overlap and inclusion ambiguities**: resolvability of overlap and inclusion ambiguities
   (`MonoidAlgebra.IsOverlapResolvable`, `MonoidAlgebra.IsInclusionResolvable`) and triviality
   modulo `ruleSubmoduleLT` (`MonoidAlgebra.IsOverlapTrivialModLT`,
   `MonoidAlgebra.IsInclusionTrivialModLT`), together with the forward implication `(1) ⇒ (2)`
   (`MonoidAlgebra.isOverlapTrivialModLT_of_resolvable`,
   `MonoidAlgebra.isInclusionTrivialModLT_of_resolvable`).
2. **Bergman's Diamond Lemma**: full 4-way `List.TFAE` equivalence
   (`MonoidAlgebra.bergman_diamond_tfae`) and pairwise equivalences between overlap/inclusion
   resolvability, triviality modulo `ruleSubmoduleLT`, universal reduction uniqueness
   `∀ a, IsReductionUnique w rhs a`, and direct-sum decomposition
   `IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs)` over any compatible well-founded
   semigroup partial order on `FreeMonoid X` (without requiring linearity of the order or
   nontriviality of `R`).

## Main declarations

- `MonoidAlgebra.IsOverlapResolvable`, `MonoidAlgebra.IsInclusionResolvable`,
  `MonoidAlgebra.IsOverlapTrivialModLT`, `MonoidAlgebra.IsInclusionTrivialModLT`: overlap and
  inclusion resolvability and triviality modulo `< W`.
- `MonoidAlgebra.isOverlapTrivialModLT_of_resolvable`,
  `MonoidAlgebra.isInclusionTrivialModLT_of_resolvable`,
  `MonoidAlgebra.isReductionUnique_of_trivialModLT`,
  `MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT`,
  `MonoidAlgebra.resolvable_of_forall_isReductionUnique`,
  `MonoidAlgebra.resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule`: individual
  implications of Bergman's Diamond Lemma.
- `MonoidAlgebra.bergman_diamond_tfae`, `MonoidAlgebra.resolvable_iff_trivialModLT`,
  `MonoidAlgebra.forall_isReductionUnique_iff_resolvable`,
  `MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_iff_resolvable`: Bergman's Diamond
  Lemma in `List.TFAE` and pairwise equivalence forms.
-/

public section

noncomputable section

namespace MonoidAlgebra

section AmbiguitiesSemiring

variable {R ι X : Type*} [CommSemiring R]

/-- Every overlap ambiguity $(i, j, A, B, C)$ ($A, B, C \neq 1$, $w_i = A B$, $w_j = B C$) of the
reduction system is resolvable: $\mathrm{rhs}_i \cdot C$ and $A \cdot \mathrm{rhs}_j$ reduce to a
common element. -/
def IsOverlapResolvable (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∀ (i j : ι) (A B C : FreeMonoid X),
    A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
      ∃ z : MonoidAlgebra R (FreeMonoid X),
        ReducesTo w rhs (rhs i * single C 1) z ∧ ReducesTo w rhs (single A 1 * rhs j) z

/-- Definitional unfolding of `MonoidAlgebra.IsOverlapResolvable`. -/
lemma isOverlapResolvable_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    IsOverlapResolvable w rhs =
      ∀ (i j : ι) (A B C : FreeMonoid X),
        A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
          ∃ z : MonoidAlgebra R (FreeMonoid X),
            ReducesTo w rhs (rhs i * single C 1) z ∧ ReducesTo w rhs (single A 1 * rhs j) z := by
  rfl

/-- Characterization of `MonoidAlgebra.IsOverlapResolvable` in terms of common reducts for every
overlap ambiguity. -/
@[grind =]
lemma isOverlapResolvable_iff {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} :
    IsOverlapResolvable w rhs ↔
      ∀ (i j : ι) (A B C : FreeMonoid X),
        A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
          ∃ z : MonoidAlgebra R (FreeMonoid X),
            ReducesTo w rhs (rhs i * single C 1) z ∧ ReducesTo w rhs (single A 1 * rhs j) z := by
  rfl

/-- Every inclusion ambiguity $(i, j, A, C)$ ($i \neq j$, $w_i = A w_j C$) of the reduction system
is resolvable: $\mathrm{rhs}_i$ and $A \cdot \mathrm{rhs}_j \cdot C$ reduce to a common element. -/
def IsInclusionResolvable (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∀ (i j : ι) (A C : FreeMonoid X),
    i ≠ j → w i = A * w j * C →
      ∃ z : MonoidAlgebra R (FreeMonoid X),
        ReducesTo w rhs (rhs i) z ∧ ReducesTo w rhs (single A 1 * rhs j * single C 1) z

/-- Definitional unfolding of `MonoidAlgebra.IsInclusionResolvable`. -/
lemma isInclusionResolvable_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    IsInclusionResolvable w rhs =
      ∀ (i j : ι) (A C : FreeMonoid X),
        i ≠ j → w i = A * w j * C →
          ∃ z : MonoidAlgebra R (FreeMonoid X),
            ReducesTo w rhs (rhs i) z ∧ ReducesTo w rhs (single A 1 * rhs j * single C 1) z := by
  rfl

/-- Characterization of `MonoidAlgebra.IsInclusionResolvable` in terms of common reducts for every
inclusion ambiguity. -/
@[grind =]
lemma isInclusionResolvable_iff {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} :
    IsInclusionResolvable w rhs ↔
      ∀ (i j : ι) (A C : FreeMonoid X),
        i ≠ j → w i = A * w j * C →
          ∃ z : MonoidAlgebra R (FreeMonoid X),
            ReducesTo w rhs (rhs i) z ∧ ReducesTo w rhs (single A 1 * rhs j * single C 1) z := by
  rfl

/-- An empty reduction system has no overlap ambiguities, so `IsOverlapResolvable` holds. -/
@[simp]
lemma isOverlapResolvable_of_isEmpty [IsEmpty ι] (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : IsOverlapResolvable w rhs :=
  fun i ↦ isEmptyElim i

/-- An empty reduction system has no inclusion ambiguities, so `IsInclusionResolvable` holds. -/
@[simp]
lemma isInclusionResolvable_of_isEmpty [IsEmpty ι] (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : IsInclusionResolvable w rhs :=
  fun i ↦ isEmptyElim i

end AmbiguitiesSemiring

section AmbiguitiesModLT

variable {R ι X : Type*} [CommRing R] [Preorder (FreeMonoid X)]

/-- Every overlap ambiguity $(i, j, A, B, C)$ ($A, B, C \neq 1$, $w_i = A B$, $w_j = B C$) is
trivial modulo $I_{< A B C}(S)$: $\mathrm{rhs}_i \cdot C - A \cdot \mathrm{rhs}_j \in
I_{< A B C}(S)$. -/
def IsOverlapTrivialModLT (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∀ (i j : ι) (A B C : FreeMonoid X),
    A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
      rhs i * single C 1 - single A 1 * rhs j ∈ ruleSubmoduleLT R w rhs (A * B * C)

/-- Definitional unfolding of `MonoidAlgebra.IsOverlapTrivialModLT`. -/
lemma isOverlapTrivialModLT_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    IsOverlapTrivialModLT w rhs =
      ∀ (i j : ι) (A B C : FreeMonoid X),
        A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
          rhs i * single C 1 - single A 1 * rhs j ∈ ruleSubmoduleLT R w rhs (A * B * C) := by
  rfl

/-- Characterization of `MonoidAlgebra.IsOverlapTrivialModLT` via membership of every overlap
difference in `ruleSubmoduleLT`. -/
@[grind =]
lemma isOverlapTrivialModLT_iff {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} :
    IsOverlapTrivialModLT w rhs ↔
      ∀ (i j : ι) (A B C : FreeMonoid X),
        A ≠ 1 → B ≠ 1 → C ≠ 1 → w i = A * B → w j = B * C →
          rhs i * single C 1 - single A 1 * rhs j ∈ ruleSubmoduleLT R w rhs (A * B * C) := by
  rfl

/-- Every inclusion ambiguity $(i, j, A, C)$ ($i \neq j$, $w_i = A w_j C$) is trivial modulo
$I_{< A w_j C}(S)$: $\mathrm{rhs}_i - A \cdot \mathrm{rhs}_j \cdot C \in I_{< A w_j C}(S)$. -/
def IsInclusionTrivialModLT (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∀ (i j : ι) (A C : FreeMonoid X),
    i ≠ j → w i = A * w j * C →
      rhs i - single A 1 * rhs j * single C 1 ∈ ruleSubmoduleLT R w rhs (A * w j * C)

/-- Definitional unfolding of `MonoidAlgebra.IsInclusionTrivialModLT`. -/
lemma isInclusionTrivialModLT_def (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    IsInclusionTrivialModLT w rhs =
      ∀ (i j : ι) (A C : FreeMonoid X),
        i ≠ j → w i = A * w j * C →
          rhs i - single A 1 * rhs j * single C 1 ∈ ruleSubmoduleLT R w rhs (A * w j * C) := by
  rfl

/-- Characterization of `MonoidAlgebra.IsInclusionTrivialModLT` via membership of every inclusion
difference in `ruleSubmoduleLT`. -/
@[grind =]
lemma isInclusionTrivialModLT_iff {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} :
    IsInclusionTrivialModLT w rhs ↔
      ∀ (i j : ι) (A C : FreeMonoid X),
        i ≠ j → w i = A * w j * C →
          rhs i - single A 1 * rhs j * single C 1 ∈ ruleSubmoduleLT R w rhs (A * w j * C) := by
  rfl

/-- An empty reduction system satisfies `IsOverlapTrivialModLT` vacuously. -/
@[simp]
lemma isOverlapTrivialModLT_of_isEmpty [IsEmpty ι] (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : IsOverlapTrivialModLT w rhs :=
  fun i ↦ isEmptyElim i

/-- An empty reduction system satisfies `IsInclusionTrivialModLT` vacuously. -/
@[simp]
lemma isInclusionTrivialModLT_of_isEmpty [IsEmpty ι] (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) : IsInclusionTrivialModLT w rhs :=
  fun i ↦ isEmptyElim i

end AmbiguitiesModLT

section DiamondLemma

private lemma mul_eq_mul_of_length_le_free {X : Type*} {u₁ v₁ u₂ v₂ : FreeMonoid X}
    (h : u₁ * v₁ = u₂ * v₂) (hlen : u₁.toList.length ≤ u₂.toList.length) :
    ∃ m : FreeMonoid X, u₂ = u₁ * m ∧ v₁ = m * v₂ := by
  have hlist : u₁.toList ++ v₁.toList = u₂.toList ++ v₂.toList :=
    congr_arg FreeMonoid.toList h
  rcases List.append_eq_append_iff.mp hlist with ⟨m, hm₁, hm₂⟩ | ⟨m, hm₁, hm₂⟩
  · exact ⟨FreeMonoid.ofList m, FreeMonoid.ext hm₁, FreeMonoid.ext hm₂⟩
  · have hlen' := congr_arg List.length hm₁
    rw [List.length_append] at hlen'
    have hm0 : m = [] := List.length_eq_zero_iff.mp (by omega)
    subst hm0
    rw [List.append_nil] at hm₁
    rw [List.nil_append] at hm₂
    exact ⟨1, FreeMonoid.ext (by simpa using hm₁.symm), FreeMonoid.ext (by simpa using hm₂.symm)⟩

section NfOperator

variable {R ι X : Type*} [CommRing R]

private def nfWord (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (U : FreeMonoid X) : MonoidAlgebra R (FreeMonoid X) :=
  let _ := Classical.propDecidable (IsReductionUnique w rhs (single U 1))
  if h : IsReductionUnique w rhs (single U 1) then
    (isReductionUnique_iff.mp h).choose
  else
    0

private def nfLinear (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    MonoidAlgebra R (FreeMonoid X) →ₗ[R] MonoidAlgebra R (FreeMonoid X) :=
  (Finsupp.linearCombination R (nfWord w rhs)).comp (coeffLinearEquiv R).toLinearMap

private lemma nfLinear_single (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (U : FreeMonoid X) (c : R) :
    nfLinear w rhs (single U c) = c • nfWord w rhs U := by
  simp [nfLinear]

private lemma nfWord_eq_of_isReductionUnique {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {U : FreeMonoid X}
    {b : MonoidAlgebra R (FreeMonoid X)} (hU : IsReductionUnique w rhs (single U 1))
    (hb : b ∈ irreducibleSubmodule R w) (hred : ReducesTo w rhs (single U 1) b) :
    nfWord w rhs U = b := by
  have hnf : nfWord w rhs U = (isReductionUnique_iff.mp hU).choose := by
    dsimp only [nfWord]
    exact dite_eq_left_of_eq_true (eq_true hU)
  rw [hnf]
  exact (isReductionUnique_iff.mp hU).unique
    (isReductionUnique_iff.mp hU).choose_spec.1 ⟨hb, hred⟩

private lemma nfLinear_eq_self_of_mem_irreducibleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {b : MonoidAlgebra R (FreeMonoid X)}
    (hb : b ∈ irreducibleSubmodule R w) : nfLinear w rhs b = b := by
  conv_lhs => rw [← b.sum_coeff_single, Finsupp.sum]
  conv_rhs => rw [← b.sum_coeff_single, Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hU_irr : FreeMonoid.IsIrreducibleWord w U := mem_irreducibleSubmodule_iff.mp hb U hU
  have h1_irr : single U (1 : R) ∈ irreducibleSubmodule R w :=
    single_mem_irreducibleSubmodule_of_isIrreducibleWord hU_irr 1
  have hU_uniq : IsReductionUnique w rhs (single U 1) :=
    isReductionUnique_of_mem_irreducibleSubmodule rhs h1_irr
  rw [nfLinear_single, nfWord_eq_of_isReductionUnique hU_uniq h1_irr (.refl _), smul_single',
    mul_one]

end NfOperator

variable {R ι X : Type*} [CommRing R] [PartialOrder (FreeMonoid X)]

variable (R) in
private def spanLT (W : FreeMonoid X) : Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  supported R R {U : FreeMonoid X | U < W}

private lemma mem_spanLT_iff {W : FreeMonoid X} {x : MonoidAlgebra R (FreeMonoid X)} :
    x ∈ spanLT R W ↔ ∀ U ∈ x.coeff.support, U < W := by
  rfl

private lemma mul_rhs_mul_mem_spanLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    {A C W : FreeMonoid X} {i : ι} (hAWC : A * w i * C ≤ W) :
    single A 1 * rhs i * single C 1 ∈ spanLT R W := by
  rw [mem_spanLT_iff]
  intro U hU
  exact (hcompat.lt_of_mem_support_mul_rhs_mul A i C hU).trans_le hAWC

private lemma elemReduce_mem_spanLT_and_sub_mem_ruleSubmoduleLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    {W : FreeMonoid X} {x : MonoidAlgebra R (FreeMonoid X)} (hx : x ∈ spanLT R W)
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) :
    elemReduce w rhs A i C x ∈ spanLT R W ∧
      x - elemReduce w rhs A i C x ∈ ruleSubmoduleLT R w rhs W := by
  by_cases hmem : A * w i * C ∈ x.coeff.support
  · have hlt : A * w i * C < W := mem_spanLT_iff.mp hx (A * w i * C) hmem
    refine ⟨?_, ?_⟩
    · rw [elemReduce_apply]
      refine add_mem ?_ (Submodule.smul_mem _ _ (mul_rhs_mul_mem_spanLT hcompat hlt.le))
      rw [mem_spanLT_iff]
      intro U hU
      have hU_ne : (x.erase (A * w i * C)).coeff U ≠ 0 := Finsupp.mem_support_iff.mp hU
      rw [coeff_erase] at hU_ne
      by_cases hUV : U = A * w i * C
      · simp [hUV] at hU_ne
      · rw [Finsupp.erase_ne hUV] at hU_ne
        exact mem_spanLT_iff.mp hx U (Finsupp.mem_support_iff.mpr hU_ne)
    · rw [sub_elemReduce_eq]
      exact Submodule.smul_mem _ _ (mul_rule_sub_rhs_mul_mem_ruleSubmoduleLT hlt)
  · rw [elemReduce_eq_self_of_notMem_support hmem, sub_self]
    exact ⟨hx, zero_mem _⟩

private lemma mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    {W : FreeMonoid X} {x z : MonoidAlgebra R (FreeMonoid X)} (hx : x ∈ spanLT R W)
    (hxz : ReducesTo w rhs x z) :
    z ∈ spanLT R W ∧ x - z ∈ ruleSubmoduleLT R w rhs W := by
  refine hxz.tail_induction ⟨hx, by simp⟩ fun u A i C _ ⟨hu, hxu⟩ ↦ ?_
  obtain ⟨hv, huv⟩ := elemReduce_mem_spanLT_and_sub_mem_ruleSubmoduleLT hcompat hu A i C
  refine ⟨hv, ?_⟩
  rw [← sub_add_sub_cancel x u (elemReduce w rhs A i C u)]
  exact add_mem hxu huv

/-- Bergman `(1) ⇒ (2)` for overlap ambiguities: under a compatible semigroup partial order,
resolvability of overlap ambiguities implies triviality modulo `ruleSubmoduleLT`. -/
theorem isOverlapTrivialModLT_of_resolvable {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapResolvable w rhs) : IsOverlapTrivialModLT w rhs := by
  rw [isOverlapTrivialModLT_iff]
  intro i j A B C hA hB hC hi hj
  rcases isOverlapResolvable_iff.mp hoverlap i j A B C hA hB hC hi hj with ⟨z, hz₁, hz₂⟩
  have h₁ : rhs i * single C 1 ∈ spanLT R (A * B * C) := by
    simpa [← one_def] using mul_rhs_mul_mem_spanLT hcompat (A := 1) (C := C) (i := i)
      (W := A * B * C) (by simp [hi, mul_assoc])
  have h₂ : single A 1 * rhs j ∈ spanLT R (A * B * C) := by
    simpa [← one_def] using mul_rhs_mul_mem_spanLT hcompat (A := A) (C := 1) (i := j)
      (W := A * B * C) (by simp [hj, mul_assoc])
  have hsub₁ := (mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo hcompat h₁ hz₁).2
  have hsub₂ := (mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo hcompat h₂ hz₂).2
  have heq : rhs i * single C 1 - single A 1 * rhs j =
      (rhs i * single C 1 - z) - (single A 1 * rhs j - z) := by abel
  rw [heq]
  exact sub_mem hsub₁ hsub₂

/-- Bergman `(1) ⇒ (2)` for inclusion ambiguities: under a compatible semigroup partial order,
resolvability of inclusion ambiguities implies triviality modulo `ruleSubmoduleLT`. -/
theorem isInclusionTrivialModLT_of_resolvable {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hincl : IsInclusionResolvable w rhs) : IsInclusionTrivialModLT w rhs := by
  rw [isInclusionTrivialModLT_iff]
  intro i j A C hij hwi
  rcases isInclusionResolvable_iff.mp hincl i j A C hij hwi with ⟨z, hz₁, hz₂⟩
  have h₁ : rhs i ∈ spanLT R (A * w j * C) := by
    simpa [← one_def] using mul_rhs_mul_mem_spanLT hcompat (A := 1) (C := 1) (i := i)
      (W := A * w j * C) (by simp [hwi])
  have h₂ : single A 1 * rhs j * single C 1 ∈ spanLT R (A * w j * C) :=
    mul_rhs_mul_mem_spanLT hcompat le_rfl
  have hsub₁ := (mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo hcompat h₁ hz₁).2
  have hsub₂ := (mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo hcompat h₂ hz₂).2
  have heq : rhs i - single A 1 * rhs j * single C 1 =
      (rhs i - z) - (single A 1 * rhs j * single C 1 - z) := by abel
  rw [heq]
  exact sub_mem hsub₁ hsub₂

private lemma disjoint_sub_mem_ruleSubmoduleLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (A₁ M C₂ : FreeMonoid X) (i j : ι) :
    single A₁ 1 * rhs i * single (M * w j * C₂) 1 -
        single (A₁ * w i * M) 1 * rhs j * single C₂ 1 ∈
      ruleSubmoduleLT R w rhs (A₁ * w i * M * w j * C₂) := by
  have hsplit :
      single A₁ 1 * rhs i * single (M * w j * C₂) 1 -
          single (A₁ * w i * M) 1 * rhs j * single C₂ 1 =
        single A₁ 1 * rhs i * single M 1 * (single (w j) 1 - rhs j) * single C₂ 1 -
          single A₁ 1 * (single (w i) 1 - rhs i) * single M 1 * rhs j * single C₂ 1 := by
    have hM1 : single (M * w j * C₂) (1 : R) = single M 1 * single (w j) 1 * single C₂ 1 := by
      simp [single_mul_single]
    have hM2 : single (A₁ * w i * M) (1 : R) = single A₁ 1 * single (w i) 1 * single M 1 := by
      simp [single_mul_single]
    rw [hM1, hM2]
    noncomm_ring
  rw [hsplit]
  refine sub_mem ?_ ?_
  · have hrhs_i : rhs i = ∑ U ∈ (rhs i).coeff.support, single U ((rhs i).coeff U) := by
      conv_lhs => rw [← (rhs i).sum_coeff_single, Finsupp.sum]
    nth_rw 1 [hrhs_i]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun U hU ↦ ?_
    have hU_lt : U < w i := hcompat.lt_rule_of_mem_support i hU
    have hterm : single A₁ 1 * single U ((rhs i).coeff U) * single M 1 *
          (single (w j) 1 - rhs j) * single C₂ 1 =
        (rhs i).coeff U •
          (single (A₁ * U * M) 1 * (single (w j) 1 - rhs j) * single C₂ 1) := by
      have hsc : single U ((rhs i).coeff U) = (rhs i).coeff U • single U (1 : R) := by simp
      rw [hsc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        single_mul_single, single_mul_single, one_mul, one_mul]
    rw [hterm]
    refine Submodule.smul_mem _ _ (mul_rule_sub_rhs_mul_mem_ruleSubmoduleLT ?_)
    simpa only [mul_assoc] using hcompat.mul_lt_mul A₁ (M * w j * C₂) hU_lt
  · have hrhs_j : rhs j = ∑ V ∈ (rhs j).coeff.support, single V ((rhs j).coeff V) := by
      conv_lhs => rw [← (rhs j).sum_coeff_single, Finsupp.sum]
    nth_rw 1 [hrhs_j]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun V hV ↦ ?_
    have hV_lt : V < w j := hcompat.lt_rule_of_mem_support j hV
    have hterm : single A₁ 1 * (single (w i) 1 - rhs i) * single M 1 *
          single V ((rhs j).coeff V) * single C₂ 1 =
        (rhs j).coeff V •
          (single A₁ 1 * (single (w i) 1 - rhs i) * single (M * V * C₂) 1) := by
      have hsc : single V ((rhs j).coeff V) = (rhs j).coeff V • single V (1 : R) := by simp
      rw [hsc, mul_smul_comm, smul_mul_assoc, mul_assoc (single A₁ 1 * (single (w i) 1 - rhs i)),
        mul_assoc (single A₁ 1 * (single (w i) 1 - rhs i)), single_mul_single, single_mul_single,
        one_mul, one_mul]
    rw [hterm]
    refine Submodule.smul_mem _ _ (mul_rule_sub_rhs_mul_mem_ruleSubmoduleLT ?_)
    simpa only [mul_assoc] using hcompat.mul_lt_mul (A₁ * w i * M) C₂ hV_lt

private lemma step_sub_mem_ruleSubmoduleLT_of_le {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    {W A₁ C₁ A₂ C₂ : FreeMonoid X} {i j : ι} (h₁ : W = A₁ * w i * C₁) (h₂ : W = A₂ * w j * C₂)
    (hlen : A₁.toList.length ≤ A₂.toList.length) :
    single A₁ 1 * rhs i * single C₁ 1 - single A₂ 1 * rhs j * single C₂ 1 ∈
      ruleSubmoduleLT R w rhs W := by
  have h12 : A₁ * (w i * C₁) = A₂ * (w j * C₂) := by simpa only [mul_assoc] using h₁.symm.trans h₂
  obtain ⟨P, rfl, hP⟩ := mul_eq_mul_of_length_le_free h12 hlen
  by_cases hwiP : (w i).toList.length ≤ P.toList.length
  · obtain ⟨M, rfl, rfl⟩ := mul_eq_mul_of_length_le_free hP hwiP
    have hW : W = A₁ * w i * M * w j * C₂ := by simpa only [mul_assoc] using h₁
    rw [hW]
    simpa only [mul_assoc] using disjoint_sub_mem_ruleSubmoduleLT hcompat A₁ M C₂ i j
  · push Not at hwiP
    by_cases hPwj : (P * w j).toList.length ≤ (w i).toList.length
    · have hP' : (P * w j) * C₂ = w i * C₁ := by simpa only [mul_assoc] using hP.symm
      obtain ⟨Q, hwi_eq, rfl⟩ := mul_eq_mul_of_length_le_free hP' hPwj
      by_cases hij : i = j
      · subst hij
        have hlen_wi := congr_arg (fun u : FreeMonoid X ↦ u.toList.length) hwi_eq
        simp only [FreeMonoid.toList_mul, List.length_append] at hlen_wi
        have hP0 : P = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
        have hQ0 : Q = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
        subst hP0 hQ0
        simp
      · rw [h₁]
        have hdiff : single A₁ 1 * rhs i * single C₁ 1 -
              single (A₁ * P) 1 * rhs j * single (Q * C₁) 1 =
            single A₁ 1 * (rhs i - single P 1 * rhs j * single Q 1) * single C₁ 1 := by
          have hAP : single (A₁ * P) (1 : R) = single A₁ 1 * single P 1 := by
            simp [single_mul_single]
          have hQC : single (Q * C₁) (1 : R) = single Q 1 * single C₁ 1 := by
            simp [single_mul_single]
          rw [hAP, hQC]
          noncomm_ring
        rw [hdiff, hwi_eq]
        exact mul_mem_ruleSubmoduleLT_of_compatible hcompat A₁ C₁
          (isInclusionTrivialModLT_iff.mp hincl i j P Q hij hwi_eq)
    · push Not at hPwj
      have hP_symm : P * (w j * C₂) = w i * C₁ := hP.symm
      obtain ⟨B, hwi_PB, hBC⟩ := mul_eq_mul_of_length_le_free hP_symm hwiP.le
      have hB_ne : B ≠ 1 := by
        rintro rfl
        rw [mul_one] at hwi_PB
        exact hwiP.ne (congr_arg (fun u : FreeMonoid X ↦ u.toList.length) hwi_PB.symm)
      have hB_lt_wj : B.toList.length < (w j).toList.length := by
        have h1 := congr_arg (fun u : FreeMonoid X ↦ u.toList.length) hwi_PB
        simp only [FreeMonoid.toList_mul, List.length_append] at h1 hPwj
        omega
      obtain ⟨Q, hwj_BQ, rfl⟩ := mul_eq_mul_of_length_le_free hBC.symm hB_lt_wj.le
      have hQ_ne : Q ≠ 1 := by
        rintro rfl
        rw [mul_one] at hwj_BQ
        exact hB_lt_wj.ne (congr_arg (fun u : FreeMonoid X ↦ u.toList.length) hwj_BQ.symm)
      by_cases hP1 : P = 1
      · subst hP1
        rw [one_mul] at hwi_PB
        subst hwi_PB
        have hji : j ≠ i := by
          rintro rfl
          exact hB_lt_wj.ne rfl
        have hwj_eq : w j = 1 * w i * Q := by simp [hwj_BQ]
        rw [h₂, mul_one]
        have hdiff : single A₁ 1 * rhs i * single (Q * C₂) 1 - single A₁ 1 * rhs j * single C₂ 1 =
            -(single A₁ 1 * (rhs j - single 1 1 * rhs i * single Q 1) * single C₂ 1) := by
          have hQC : single (Q * C₂) (1 : R) = single Q 1 * single C₂ 1 := by
            simp [single_mul_single]
          have h11 : single (1 : FreeMonoid X) (1 : R) * rhs i = rhs i := by simp [← one_def]
          rw [hQC, h11]
          noncomm_ring
        rw [hdiff]
        refine neg_mem ?_
        have hmem := mul_mem_ruleSubmoduleLT_of_compatible hcompat A₁ C₂
          (isInclusionTrivialModLT_iff.mp hincl j i 1 Q hji hwj_eq)
        rwa [← hwj_eq] at hmem
      · have hW : W = A₁ * (P * B * Q) * C₂ := by
          rw [h₁, hwi_PB]
          simp [mul_assoc]
        rw [hW]
        have hdiff : single A₁ 1 * rhs i * single (Q * C₂) 1 -
              single (A₁ * P) 1 * rhs j * single C₂ 1 =
            single A₁ 1 * (rhs i * single Q 1 - single P 1 * rhs j) * single C₂ 1 := by
          have hAP : single (A₁ * P) (1 : R) = single A₁ 1 * single P 1 := by
            simp [single_mul_single]
          have hQC : single (Q * C₂) (1 : R) = single Q 1 * single C₂ 1 := by
            simp [single_mul_single]
          rw [hAP, hQC]
          noncomm_ring
        rw [hdiff]
        exact mul_mem_ruleSubmoduleLT_of_compatible hcompat A₁ C₂
          (isOverlapTrivialModLT_iff.mp hoverlap i j P B Q hP1 hB_ne hQ_ne hwi_PB hwj_BQ)

private lemma step_sub_mem_ruleSubmoduleLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    {W A₁ C₁ A₂ C₂ : FreeMonoid X} {i j : ι} (h₁ : W = A₁ * w i * C₁) (h₂ : W = A₂ * w j * C₂) :
    single A₁ 1 * rhs i * single C₁ 1 - single A₂ 1 * rhs j * single C₂ 1 ∈
      ruleSubmoduleLT R w rhs W := by
  rcases le_total A₁.toList.length A₂.toList.length with hle | hle
  · exact step_sub_mem_ruleSubmoduleLT_of_le hcompat hoverlap hincl h₁ h₂ hle
  · rw [← neg_sub]
    exact neg_mem (step_sub_mem_ruleSubmoduleLT_of_le hcompat hoverlap hincl h₂ h₁ hle)

section WellFoundedDiamond

variable [WellFoundedLT (FreeMonoid X)]

private lemma nfWord_induction_step {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    (W : FreeMonoid X) :
    IsReductionUnique w rhs (single W 1) ∧
      ∀ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        W = A * w i * C → nfLinear w rhs (single A 1 * rhs i * single C 1) = nfWord w rhs W := by
  refine WellFoundedLT.induction
    (motive := fun W ↦ IsReductionUnique w rhs (single W 1) ∧
      ∀ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        W = A * w i * C → nfLinear w rhs (single A 1 * rhs i * single C 1) = nfWord w rhs W)
    W fun W ih ↦ ?_
  have h_inv_elem : ∀ {x : MonoidAlgebra R (FreeMonoid X)}, x ∈ spanLT R W →
      ∀ (A : FreeMonoid X) (i : ι) (C : FreeMonoid X),
        nfLinear w rhs (elemReduce w rhs A i C x) = nfLinear w rhs x := by
    intro x hx A i C
    conv_lhs => rw [← x.sum_coeff_single, Finsupp.sum]
    conv_rhs => rw [← x.sum_coeff_single, Finsupp.sum]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hVW : V < W := mem_spanLT_iff.mp hx V hV
    by_cases hEq : V = A * w i * C
    · subst hEq
      rw [elemReduce_single_eq, map_smul, nfLinear_single, (ih (A * w i * C) hVW).2 A i C rfl]
    · rw [elemReduce_single_ne w rhs A i C hEq]
  have h_inv_red : ∀ {x z : MonoidAlgebra R (FreeMonoid X)}, x ∈ spanLT R W →
      ReducesTo w rhs x z → nfLinear w rhs z = nfLinear w rhs x := by
    intro x z hx hxz
    refine hxz.tail_induction rfl fun u A i C hxu ih_red ↦ ?_
    have hu : u ∈ spanLT R W :=
      (mem_spanLT_and_sub_mem_ruleSubmoduleLT_of_reducesTo hcompat hx hxu).1
    rw [h_inv_elem hu A i C, ih_red]
  have h_spanLT_nf : ∀ {x : MonoidAlgebra R (FreeMonoid X)}, x ∈ spanLT R W →
      nfLinear w rhs x ∈ irreducibleSubmodule R w ∧ ReducesTo w rhs x (nfLinear w rhs x) := by
    intro x hx
    obtain ⟨b, hb_irr, hxb⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat x
    have hbeq : b = nfLinear w rhs x := by
      rw [← nfLinear_eq_self_of_mem_irreducibleSubmodule hb_irr, h_inv_red hx hxb]
    exact hbeq ▸ ⟨hb_irr, hxb⟩
  have h_vanish_ruleLT : ∀ {p : MonoidAlgebra R (FreeMonoid X)},
      p ∈ ruleSubmoduleLT R w rhs W → nfLinear w rhs p = 0 := by
    intro p hp
    refine ruleSubmoduleLT_induction (motive := fun q ↦ nfLinear w rhs q = 0)
      (fun A C i hlt ↦ ?_) (by simp)
      (fun x y hx hy ↦ by simp [hx, hy])
      (fun r x hx ↦ by simp [hx]) hp
    have hgen : single A (1 : R) * (single (w i) 1 - rhs i) * single C 1 =
        single (A * w i * C) 1 - single A 1 * rhs i * single C 1 := by
      rw [mul_sub, sub_mul, single_mul_single, single_mul_single, one_mul, one_mul]
    rw [hgen, map_sub, nfLinear_single, one_smul, (ih (A * w i * C) hlt).2 A i C rfl, sub_self]
  by_cases hWirr : FreeMonoid.IsIrreducibleWord w W
  · refine ⟨isReductionUnique_of_mem_irreducibleSubmodule rhs
      (single_mem_irreducibleSubmodule_of_isIrreducibleWord hWirr 1), ?_⟩
    intro A i C hEq
    exact (FreeMonoid.isIrreducibleWord_iff.mp hWirr A C i hEq).elim
  · rw [FreeMonoid.isIrreducibleWord_iff] at hWirr
    push Not at hWirr
    rcases hWirr with ⟨A₀, C₀, i₀, hW₀⟩
    set y₀ := single A₀ 1 * rhs i₀ * single C₀ 1
    have hy₀_lt : y₀ ∈ spanLT R W := mul_rhs_mul_mem_spanLT hcompat hW₀.symm.le
    obtain ⟨hz₀_irr, hy₀_red⟩ := h_spanLT_nf hy₀_lt
    have hW_to_y₀ : ReducesTo w rhs (single W 1) y₀ := by
      have hstep := ReducesTo.elemReduce w rhs A₀ i₀ C₀ (single (A₀ * w i₀ * C₀) 1)
      rwa [elemReduce_single_eq, one_smul, ← hW₀] at hstep
    have hW_uniq : IsReductionUnique w rhs (single W 1) := by
      rw [isReductionUnique_iff]
      refine ⟨nfLinear w rhs y₀, ⟨hz₀_irr, hW_to_y₀.trans hy₀_red⟩, ?_⟩
      rintro b ⟨hb_irr, hWb⟩
      rw [reducesTo_iff_reflTransGen_strictRedStep] at hWb
      rcases Relation.ReflTransGen.cases_head hWb with rfl | ⟨y₁, hstep₁, hy₁b⟩
      · have h10 : (1 : R) = 0 := by
          by_contra h1ne
          have hmem : W ∈ (single W (1 : R)).coeff.support := by
            classical exact Finsupp.mem_support_iff.mpr (by simp [h1ne])
          exact FreeMonoid.isIrreducibleWord_iff.mp
            (mem_irreducibleSubmodule_iff.mp hb_irr W hmem) A₀ C₀ i₀ hW₀
        let _ : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
        exact Subsingleton.elim _ _
      · rcases strictRedStep_iff.mp hstep₁ with ⟨A₁, i₁, C₁, hmem₁, rfl⟩
        have hW₁ : W = A₁ * w i₁ * C₁ :=
          (Finset.mem_singleton.mp (Finsupp.support_single_subset hmem₁)).symm
        have hy₁_eq : elemReduce w rhs A₁ i₁ C₁ (single W 1) =
            single A₁ 1 * rhs i₁ * single C₁ 1 := by
          rw [hW₁, elemReduce_single_eq, one_smul]
        rw [hy₁_eq] at hy₁b
        have hy₁_lt : single A₁ 1 * rhs i₁ * single C₁ 1 ∈ spanLT R W :=
          mul_rhs_mul_mem_spanLT hcompat hW₁.symm.le
        have hy₁b' : ReducesTo w rhs (single A₁ 1 * rhs i₁ * single C₁ 1) b :=
          reducesTo_iff_reflTransGen_strictRedStep.mpr hy₁b
        have hb_eq : b = nfLinear w rhs (single A₁ 1 * rhs i₁ * single C₁ 1) := by
          rw [← nfLinear_eq_self_of_mem_irreducibleSubmodule hb_irr, h_inv_red hy₁_lt hy₁b']
        have hdiff_mem : single A₁ 1 * rhs i₁ * single C₁ 1 - y₀ ∈ ruleSubmoduleLT R w rhs W :=
          step_sub_mem_ruleSubmoduleLT hcompat hoverlap hincl hW₁ hW₀
        have hnf_eq : nfLinear w rhs (single A₁ 1 * rhs i₁ * single C₁ 1) = nfLinear w rhs y₀ :=
          sub_eq_zero.mp (by rw [← map_sub]; exact h_vanish_ruleLT hdiff_mem)
        exact hb_eq.trans hnf_eq
    refine ⟨hW_uniq, fun A i C hEq ↦ ?_⟩
    have hnf_z₀ : nfWord w rhs W = nfLinear w rhs y₀ :=
      nfWord_eq_of_isReductionUnique hW_uniq hz₀_irr (hW_to_y₀.trans hy₀_red)
    have hdiff_mem : single A 1 * rhs i * single C 1 - y₀ ∈ ruleSubmoduleLT R w rhs W :=
      step_sub_mem_ruleSubmoduleLT hcompat hoverlap hincl hEq hW₀
    rw [hnf_z₀]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact h_vanish_ruleLT hdiff_mem)

private lemma nfLinear_elemReduce_eq {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    (A : FreeMonoid X) (i : ι) (C : FreeMonoid X) (x : MonoidAlgebra R (FreeMonoid X)) :
    nfLinear w rhs (elemReduce w rhs A i C x) = nfLinear w rhs x := by
  conv_lhs => rw [← x.sum_coeff_single, Finsupp.sum]
  conv_rhs => rw [← x.sum_coeff_single, Finsupp.sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  by_cases hEq : V = A * w i * C
  · subst hEq
    rw [elemReduce_single_eq, map_smul, nfLinear_single,
      (nfWord_induction_step hcompat hoverlap hincl (A * w i * C)).2 A i C rfl]
  · rw [elemReduce_single_ne w rhs A i C hEq]

private lemma nfLinear_eq_of_reducesTo {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    {a b : MonoidAlgebra R (FreeMonoid X)} (hab : ReducesTo w rhs a b) :
    nfLinear w rhs b = nfLinear w rhs a :=
  hab.tail_induction rfl fun u A i C _ ih ↦ by
    rw [nfLinear_elemReduce_eq hcompat hoverlap hincl A i C u, ih]

/-- Bergman `(2) ⇒ (3)`: under a compatible well-founded semigroup partial order, if every overlap
and inclusion ambiguity is trivial modulo `ruleSubmoduleLT`, then every element of
`MonoidAlgebra R (FreeMonoid X)` is reduction-unique. -/
theorem isReductionUnique_of_trivialModLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs)
    (a : MonoidAlgebra R (FreeMonoid X)) : IsReductionUnique w rhs a := by
  rw [isReductionUnique_iff]
  obtain ⟨b₀, hb₀_irr, hab₀⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat a
  refine ⟨b₀, ⟨hb₀_irr, hab₀⟩, ?_⟩
  rintro b ⟨hb_irr, hab⟩
  calc
    b = nfLinear w rhs b := (nfLinear_eq_self_of_mem_irreducibleSubmodule hb_irr).symm
    _ = nfLinear w rhs a := nfLinear_eq_of_reducesTo hcompat hoverlap hincl hab
    _ = nfLinear w rhs b₀ := (nfLinear_eq_of_reducesTo hcompat hoverlap hincl hab₀).symm
    _ = b₀ := nfLinear_eq_self_of_mem_irreducibleSubmodule hb₀_irr

/-- Bergman `(2) ⇒ (4)`: under a compatible well-founded semigroup partial order, if every overlap
and inclusion ambiguity is trivial modulo `ruleSubmoduleLT`, then
`MonoidAlgebra R (FreeMonoid X) = irreducibleSubmodule R w ⊕ ruleSubmodule R w rhs`. -/
theorem isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hoverlap : IsOverlapTrivialModLT w rhs) (hincl : IsInclusionTrivialModLT w rhs) :
    IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx_irr hx_rule
    have hzero : nfLinear w rhs x = 0 := by
      refine ruleSubmodule_induction (motive := fun q ↦ nfLinear w rhs q = 0)
        (fun A C i ↦ ?_) (by simp)
        (fun u v hu hv ↦ by simp [hu, hv])
        (fun r u hu ↦ by simp [hu]) hx_rule
      have hgen : single A (1 : R) * (single (w i) 1 - rhs i) * single C 1 =
          single (A * w i * C) 1 - single A 1 * rhs i * single C 1 := by
        rw [mul_sub, sub_mul, single_mul_single, single_mul_single, one_mul, one_mul]
      rw [hgen, map_sub, nfLinear_single, one_smul,
        (nfWord_induction_step hcompat hoverlap hincl (A * w i * C)).2 A i C rfl, sub_self]
    rw [← nfLinear_eq_self_of_mem_irreducibleSubmodule hx_irr, hzero]
  · rw [eq_top_iff]
    intro a _
    obtain ⟨b, hb_irr, hab⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat a
    have hsplit : a = b + (a - b) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hb_irr (sub_mem_ruleSubmodule_of_reducesTo hab)

/-- Bergman `(3) ⇒ (1)`: under a compatible well-founded semigroup partial order, universal
reduction uniqueness implies resolvability of all overlap and inclusion ambiguities. -/
theorem resolvable_of_forall_isReductionUnique {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (huniq : ∀ a : MonoidAlgebra R (FreeMonoid X), IsReductionUnique w rhs a) :
    IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs := by
  rw [isOverlapResolvable_iff, isInclusionResolvable_iff]
  refine ⟨fun i j A B C _ _ _ hi hj ↦ ?_, fun i j A C _ hwi ↦ ?_⟩
  · obtain ⟨z₁, hz₁_irr, hz₁⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (rhs i * single C 1)
    obtain ⟨z₂, hz₂_irr, hz₂⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (single A 1 * rhs j)
    have hstep₁ : ReducesTo w rhs (single (A * B * C) 1) (rhs i * single C 1) := by
      have h := ReducesTo.elemReduce w rhs 1 i C (single (1 * w i * C) 1)
      rw [elemReduce_single_eq, one_smul, ← one_def, one_mul, one_mul, hi] at h
      exact h
    have hstep₂ : ReducesTo w rhs (single (A * B * C) 1) (single A 1 * rhs j) := by
      have h := ReducesTo.elemReduce w rhs A j 1 (single (A * w j * 1) 1)
      rw [elemReduce_single_eq, one_smul, ← one_def, mul_one, mul_one, hj, ← mul_assoc] at h
      exact h
    have heq : z₁ = z₂ :=
      (isReductionUnique_iff.mp (huniq (single (A * B * C) 1))).unique
        ⟨hz₁_irr, hstep₁.trans hz₁⟩ ⟨hz₂_irr, hstep₂.trans hz₂⟩
    exact ⟨z₁, hz₁, heq ▸ hz₂⟩
  · obtain ⟨z₁, hz₁_irr, hz₁⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat (rhs i)
    obtain ⟨z₂, hz₂_irr, hz₂⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (single A 1 * rhs j * single C 1)
    have hstep₁ : ReducesTo w rhs (single (w i) 1) (rhs i) := by
      have h := ReducesTo.elemReduce w rhs 1 i 1 (single (1 * w i * 1) 1)
      rw [elemReduce_single_eq, one_smul, ← one_def, one_mul, mul_one, one_mul, mul_one] at h
      exact h
    have hstep₂ : ReducesTo w rhs (single (w i) 1) (single A 1 * rhs j * single C 1) := by
      have h := ReducesTo.elemReduce w rhs A j C (single (A * w j * C) 1)
      rw [elemReduce_single_eq, one_smul, ← hwi] at h
      exact h
    have heq : z₁ = z₂ :=
      (isReductionUnique_iff.mp (huniq (single (w i) 1))).unique
        ⟨hz₁_irr, hstep₁.trans hz₁⟩ ⟨hz₂_irr, hstep₂.trans hz₂⟩
    exact ⟨z₁, hz₁, heq ▸ hz₂⟩

/-- Bergman `(4) ⇒ (1)`: under a compatible well-founded semigroup partial order, disjointness of
`irreducibleSubmodule R w` and `ruleSubmodule R w rhs` (in particular `IsCompl`) implies
resolvability of all overlap and inclusion ambiguities. -/
theorem resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs)
    (hdisj : Disjoint (irreducibleSubmodule R w) (ruleSubmodule R w rhs)) :
    IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs := by
  rw [isOverlapResolvable_iff, isInclusionResolvable_iff]
  refine ⟨fun i j A B C _ _ _ hi hj ↦ ?_, fun i j A C _ hwi ↦ ?_⟩
  · obtain ⟨z₁, hz₁_irr, hz₁⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (rhs i * single C 1)
    obtain ⟨z₂, hz₂_irr, hz₂⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (single A 1 * rhs j)
    have hg₁ : single (A * B * C) 1 - rhs i * single C 1 ∈ ruleSubmodule R w rhs := by
      have h := mul_rule_sub_rhs_mul_mem_ruleSubmodule (R := R) (w := w) (rhs := rhs) 1 C i
      rw [← one_def, one_mul, sub_mul, single_mul_single, one_mul, hi] at h
      exact h
    have hg₂ : single (A * B * C) 1 - single A 1 * rhs j ∈ ruleSubmodule R w rhs := by
      have h := mul_rule_sub_rhs_mul_mem_ruleSubmodule (R := R) (w := w) (rhs := rhs) A 1 j
      rw [← one_def, mul_one, mul_sub, single_mul_single, one_mul, hj, ← mul_assoc] at h
      exact h
    have hz_rule : z₁ - z₂ ∈ ruleSubmodule R w rhs := by
      have hsplit : z₁ - z₂ =
          (single (A * B * C) 1 - single A 1 * rhs j) -
            (single (A * B * C) 1 - rhs i * single C 1) -
            (rhs i * single C 1 - z₁) + (single A 1 * rhs j - z₂) := by abel
      rw [hsplit]
      exact add_mem (sub_mem (sub_mem hg₂ hg₁) (sub_mem_ruleSubmodule_of_reducesTo hz₁))
        (sub_mem_ruleSubmodule_of_reducesTo hz₂)
    have hz_eq : z₁ = z₂ :=
      sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ (sub_mem hz₁_irr hz₂_irr) hz_rule)
    exact ⟨z₁, hz₁, hz_eq ▸ hz₂⟩
  · obtain ⟨z₁, hz₁_irr, hz₁⟩ := exists_mem_irreducibleSubmodule_reducesTo hcompat (rhs i)
    obtain ⟨z₂, hz₂_irr, hz₂⟩ :=
      exists_mem_irreducibleSubmodule_reducesTo hcompat (single A 1 * rhs j * single C 1)
    have hg₁ : single (w i) 1 - rhs i ∈ ruleSubmodule R w rhs := rule_sub_rhs_mem_ruleSubmodule i
    have hg₂ : single (w i) 1 - single A 1 * rhs j * single C 1 ∈ ruleSubmodule R w rhs := by
      have h := mul_rule_sub_rhs_mul_mem_ruleSubmodule (R := R) (w := w) (rhs := rhs) A C j
      rw [mul_sub, sub_mul, single_mul_single, single_mul_single, one_mul, one_mul, ← hwi] at h
      exact h
    have hz_rule : z₁ - z₂ ∈ ruleSubmodule R w rhs := by
      have hsplit : z₁ - z₂ =
          (single (w i) 1 - single A 1 * rhs j * single C 1) - (single (w i) 1 - rhs i) -
            (rhs i - z₁) + (single A 1 * rhs j * single C 1 - z₂) := by abel
      rw [hsplit]
      exact add_mem (sub_mem (sub_mem hg₂ hg₁) (sub_mem_ruleSubmodule_of_reducesTo hz₁))
        (sub_mem_ruleSubmodule_of_reducesTo hz₂)
    have hz_eq : z₁ = z₂ :=
      sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ (sub_mem hz₁_irr hz₂_irr) hz_rule)
    exact ⟨z₁, hz₁, hz_eq ▸ hz₂⟩

/-- **Bergman's Diamond Lemma for Associative Algebras (`List.TFAE` form)**: under a compatible
well-founded semigroup partial order on `FreeMonoid X` over any commutative ring `R`, the
following four conditions are equivalent:
1. every overlap and inclusion ambiguity is resolvable;
2. every overlap and inclusion ambiguity is trivial modulo `ruleSubmoduleLT`;
3. every element `a : MonoidAlgebra R (FreeMonoid X)` is reduction-unique;
4. `MonoidAlgebra R (FreeMonoid X)` decomposes as the internal direct sum
   `irreducibleSubmodule R w ⊕ ruleSubmodule R w rhs`. -/
theorem bergman_diamond_tfae {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs) :
    [IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs,
      IsOverlapTrivialModLT w rhs ∧ IsInclusionTrivialModLT w rhs,
      ∀ a : MonoidAlgebra R (FreeMonoid X), IsReductionUnique w rhs a,
      IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs)].TFAE := by
  tfae_have 1 → 2 := fun ⟨ho, hi⟩ ↦
    ⟨isOverlapTrivialModLT_of_resolvable hcompat ho,
      isInclusionTrivialModLT_of_resolvable hcompat hi⟩
  tfae_have 2 → 3 := fun ⟨ho, hi⟩ a ↦ isReductionUnique_of_trivialModLT hcompat ho hi a
  tfae_have 3 → 1 := resolvable_of_forall_isReductionUnique hcompat
  tfae_have 2 → 4 := fun ⟨ho, hi⟩ ↦
    isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT hcompat ho hi
  tfae_have 4 → 1 := fun h ↦
    resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule hcompat h.disjoint
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (2)` in Bergman's Diamond Lemma. -/
theorem resolvable_iff_trivialModLT {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs) :
    (IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs) ↔
      (IsOverlapTrivialModLT w rhs ∧ IsInclusionTrivialModLT w rhs) :=
  ⟨fun ⟨ho, hi⟩ ↦
    ⟨isOverlapTrivialModLT_of_resolvable hcompat ho,
      isInclusionTrivialModLT_of_resolvable hcompat hi⟩,
    fun ⟨ho, hi⟩ ↦
      resolvable_of_forall_isReductionUnique hcompat
        (isReductionUnique_of_trivialModLT hcompat ho hi)⟩

/-- Pairwise equivalence `(3) ↔ (1)` in Bergman's Diamond Lemma. -/
theorem forall_isReductionUnique_iff_resolvable {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs) :
    (∀ a : MonoidAlgebra R (FreeMonoid X), IsReductionUnique w rhs a) ↔
      (IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs) :=
  ⟨resolvable_of_forall_isReductionUnique hcompat,
    fun ⟨ho, hi⟩ ↦
      isReductionUnique_of_trivialModLT hcompat
        (isOverlapTrivialModLT_of_resolvable hcompat ho)
        (isInclusionTrivialModLT_of_resolvable hcompat hi)⟩

/-- Pairwise equivalence `(4) ↔ (1)` in Bergman's Diamond Lemma. -/
theorem isCompl_irreducibleSubmodule_ruleSubmodule_iff_resolvable {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} (hcompat : IsCompatibleSemigroupOrder w rhs) :
    IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs) ↔
      (IsOverlapResolvable w rhs ∧ IsInclusionResolvable w rhs) :=
  ⟨fun h ↦ resolvable_of_disjoint_irreducibleSubmodule_ruleSubmodule hcompat h.disjoint,
    fun ⟨ho, hi⟩ ↦
      isCompl_irreducibleSubmodule_ruleSubmodule_of_trivialModLT hcompat
        (isOverlapTrivialModLT_of_resolvable hcompat ho)
        (isInclusionTrivialModLT_of_resolvable hcompat hi)⟩

end WellFoundedDiamond

end DiamondLemma

end MonoidAlgebra

end
