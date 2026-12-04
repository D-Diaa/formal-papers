module

public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.LinearAlgebra.Matrix.BinaryRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# `L`-Cross-Intersecting Set Families, Intersection Matrices, and Sgall's Characterization

This module develops the general theory of `L`-cross-intersecting set families, intersection
cardinality matrices, Sgall's rectangle-partition realization and affine-Boolean rank reduction,
the canonical open Lovett--Singer--Sudan cross-intersecting conjecture, and concrete non-vacuity
and sharpness witnesses:

1. **`L`-cross-intersecting set families (`Set.IsCrossIntersectingOf`)**: pairwise
   intersection-cardinality containment `#(s ∩ t) ∈ L` across two families `𝒮, 𝒯 : Set (Finset α)`,
   symmetry, monotonicity, empty/singleton/pair characterizations, injective-map transfer, bridge
   to `Set.CrossIntersecting` at `L = {k | 1 ≤ k}`, and containment into `Set.IsIntersectingOf`.
2. **Intersection matrices (`Finset.interCardMatrix`) and Sgall's characterization**:
   `interCardMatrix S T R` with `(i, j)`-entry `(#(S i ∩ T j) : R)`, rank-one rectangle
   decomposition `interCardMatrix S T R = ∑ x : α, Matrix.rectMatrix {i | x ∈ S i} {j | x ∈ T j}`,
   rank bound `(interCardMatrix S T K).rank ≤ Fintype.card α`, converse Sgall realization
   `exists_sets_of_eq_sum_rectMatrix` (including row/column injectivity and `{a, b}`-valued
   cross-intersection), equivalence with `{0, 1}`-valued matrices of bounded `Matrix.binaryRank`,
   and the affine-Boolean decomposition of `{a, b}`-valued intersection matrices with rank
   comparison `|B.rank - (interCardMatrix S T K).rank| ≤ 1`.
3. **Canonical open conjecture (`Finset.CrossIntersectingConjecture`) and witnesses**: the Lovett
   (2021) and Singer--Sudan (2022) quasipolynomial monochromatic subrectangle conjecture, its
   `{k, k + 1}` specialization `Finset.CrossIntersectingConjectureConsec`, equivalence without upper
   bounds `a, b ≤ d`, arbitrary `[Fintype α]` transfer, `Fin 3` witnesses, characteristic-`p` rank
   sharpness over `ZMod 2`, and the impossibility of replacing the product `#𝒜 * #ℬ` by
   `min #𝒜 #ℬ`.

## Main declarations

- `Set.IsCrossIntersectingOf`, `Set.isCrossIntersectingOf_def`, `Set.isCrossIntersectingOf_iff`,
  `Set.IsCrossIntersectingOf.symm`, `Set.isCrossIntersectingOf_comm`,
  `Set.IsCrossIntersectingOf.mono`, `Set.IsCrossIntersectingOf.mono_left`,
  `Set.IsCrossIntersectingOf.mono_right`, `Set.isCrossIntersectingOf_empty_left`,
  `Set.isCrossIntersectingOf_empty_right`, `Set.isCrossIntersectingOf_singleton`,
  `Set.isCrossIntersectingOf_pair_iff`, `Set.isCrossIntersectingOf_singleton_iff`,
  `Set.IsCrossIntersectingOf.image_map`, `Set.IsCrossIntersectingOf.image_image_of_injective`,
  `Set.isCrossIntersectingOf_one_le_iff_crossIntersecting`: `L`-cross-intersecting families API.
- `Finset.interCardMatrix`, `Finset.interCardMatrix_eq_sum_rectMatrix`,
  `Finset.rank_interCardMatrix_le`, `Finset.exists_sets_of_eq_sum_rectMatrix`,
  `Finset.isZeroOne_and_binaryRank_le_iff_exists_interCardMatrix`: intersection matrices and
  Sgall's characterization.
- `Finset.interBoolMatrix`, `Finset.interCardMatrix_eq_smul_interBoolMatrix_add_allOnes`,
  `Finset.rank_interCardMatrix_le_rank_interBoolMatrix_add_one`,
  `Finset.rank_interBoolMatrix_le_rank_interCardMatrix_add_one`: affine-Boolean decomposition of
  `{a, b}`-valued intersection matrices.
- `Finset.CrossIntersectingConjecture`, `Finset.CrossIntersectingConjectureConsec`,
  `Finset.crossIntersectingConjecture_imp_consec`,
  `Finset.crossIntersectingConjecture_iff_no_size_bounds`,
  `Finset.crossIntersectingConjecture_iff_fintype`: open cross-intersecting conjecture and
  transfer lemmas.
- `Finset.exists_pair_isCrossIntersectingOf_fin_three`,
  `Finset.exists_min_card_counterexample_fin_three`,
  `Finset.not_crossIntersectingConjecture_min_card`,
  `Finset.exists_interCardMatrix_rank_eq_fin_three`,
  `Finset.exists_interBoolMatrix_rank_gt_interCardMatrix_rank_add_one_zmod2`: non-vacuity and
  sharpness witnesses.
-/

public section

open Finset
open scoped FinsetFamily Matrix

/-! ### 1. `L`-cross-intersecting set families (`Set.IsCrossIntersectingOf`) -/

namespace Set

section IsCrossIntersectingOf

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {L L₁ L₂ : Set ℕ} {𝒮 𝒮₁ 𝒮₂ 𝒯 𝒯₁ 𝒯₂ : Set (Finset α)}

/-- Two families `𝒮` and `𝒯` of finite subsets of `α` are *`L`-cross-intersecting* if
`#(s ∩ t) ∈ L` for every `s ∈ 𝒮` and `t ∈ 𝒯`. -/
def IsCrossIntersectingOf (L : Set ℕ) (𝒮 𝒯 : Set (Finset α)) : Prop :=
  ∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒯 → #(s ∩ t) ∈ L

/-- Definitional unfolding of `Set.IsCrossIntersectingOf`. -/
theorem isCrossIntersectingOf_def (L : Set ℕ) (𝒮 𝒯 : Set (Finset α)) :
    IsCrossIntersectingOf L 𝒮 𝒯 = (∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒯 → #(s ∩ t) ∈ L) := by rfl

/-- Explicit pairwise intersection-cardinality characterization of `Set.IsCrossIntersectingOf`. -/
@[simp, grind =]
theorem isCrossIntersectingOf_iff :
    IsCrossIntersectingOf L 𝒮 𝒯 ↔ ∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒯 → #(s ∩ t) ∈ L := Iff.rfl

/-- Symmetry of `Set.IsCrossIntersectingOf`. -/
theorem IsCrossIntersectingOf.symm (h : IsCrossIntersectingOf L 𝒮 𝒯) :
    IsCrossIntersectingOf L 𝒯 𝒮 :=
  fun t ht s hs ↦ Finset.inter_comm t s ▸ h hs ht

/-- Commutativity equivalence for `Set.IsCrossIntersectingOf`. -/
theorem isCrossIntersectingOf_comm :
    IsCrossIntersectingOf L 𝒮 𝒯 ↔ IsCrossIntersectingOf L 𝒯 𝒮 :=
  ⟨IsCrossIntersectingOf.symm, IsCrossIntersectingOf.symm⟩

/-- Covariance of `Set.IsCrossIntersectingOf` in the allowed intersection-size set `L`. -/
@[gcongr]
theorem IsCrossIntersectingOf.mono_inter (hL : L₁ ⊆ L₂) (h : IsCrossIntersectingOf L₁ 𝒮 𝒯) :
    IsCrossIntersectingOf L₂ 𝒮 𝒯 :=
  fun _s hs _t ht ↦ hL (h hs ht)

/-- Simultaneous downward monotonicity of `Set.IsCrossIntersectingOf` in both families. -/
theorem IsCrossIntersectingOf.mono (hs : 𝒮₁ ⊆ 𝒮₂) (ht : 𝒯₁ ⊆ 𝒯₂)
    (h : IsCrossIntersectingOf L 𝒮₂ 𝒯₂) : IsCrossIntersectingOf L 𝒮₁ 𝒯₁ :=
  fun _s hmem _t htmem ↦ h (hs hmem) (ht htmem)

/-- Left downward monotonicity of `Set.IsCrossIntersectingOf`. -/
theorem IsCrossIntersectingOf.mono_left (hs : 𝒮₁ ⊆ 𝒮₂) (h : IsCrossIntersectingOf L 𝒮₂ 𝒯) :
    IsCrossIntersectingOf L 𝒮₁ 𝒯 :=
  h.mono hs Subset.rfl

/-- Right downward monotonicity of `Set.IsCrossIntersectingOf`. -/
theorem IsCrossIntersectingOf.mono_right (ht : 𝒯₁ ⊆ 𝒯₂) (h : IsCrossIntersectingOf L 𝒮 𝒯₂) :
    IsCrossIntersectingOf L 𝒮 𝒯₁ :=
  h.mono Subset.rfl ht

/-- The empty family on the left is vacuously `L`-cross-intersecting with any family `𝒯`. -/
@[simp high]
theorem isCrossIntersectingOf_empty_left (L : Set ℕ) (𝒯 : Set (Finset α)) :
    IsCrossIntersectingOf L ∅ 𝒯 :=
  fun _ ↦ False.elim

/-- The empty family on the right is vacuously `L`-cross-intersecting with any family `𝒮`. -/
@[simp high]
theorem isCrossIntersectingOf_empty_right (L : Set ℕ) (𝒮 : Set (Finset α)) :
    IsCrossIntersectingOf L 𝒮 ∅ :=
  fun _ _ _ ↦ False.elim

/-- Singleton families `{s}` and `{t}` are `L`-cross-intersecting iff `#(s ∩ t) ∈ L`. -/
theorem isCrossIntersectingOf_singleton (L : Set ℕ) (s t : Finset α) :
    IsCrossIntersectingOf L ({s} : Set (Finset α)) ({t} : Set (Finset α)) ↔ #(s ∩ t) ∈ L := by
  simp

/-- Characterization of `{a, b}`-cross-intersecting families. -/
theorem isCrossIntersectingOf_pair_iff {a b : ℕ} :
    IsCrossIntersectingOf {a, b} 𝒮 𝒯 ↔
      ∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒯 → #(s ∩ t) = a ∨ #(s ∩ t) = b := by
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Characterization of `{k}`-cross-intersecting families. -/
theorem isCrossIntersectingOf_singleton_iff {k : ℕ} :
    IsCrossIntersectingOf {k} 𝒮 𝒯 ↔ ∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒯 → #(s ∩ t) = k := by
  simp [Set.mem_singleton_iff]

/-- Self `L`-cross-intersection implies `Set.IsIntersectingOf` (which only constrains distinct
members of a single family). -/
theorem IsCrossIntersectingOf.isIntersectingOf {𝒜 : Set (Finset α)}
    (h : IsCrossIntersectingOf L 𝒜 𝒜) : IsIntersectingOf L 𝒜 :=
  fun _s hs _t ht _ ↦ h hs ht

/-- Mapping both set families along a ground embedding preserves `Set.IsCrossIntersectingOf`. -/
theorem IsCrossIntersectingOf.image_map (f : α ↪ β) (h : IsCrossIntersectingOf L 𝒮 𝒯) :
    IsCrossIntersectingOf L ((fun s : Finset α ↦ s.map f) '' 𝒮)
      ((fun t : Finset α ↦ t.map f) '' 𝒯) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [← Finset.map_inter, Finset.card_map]
  exact h hs ht

/-- Mapping both set families along a ground embedding preserves and reflects
`Set.IsCrossIntersectingOf`. -/
theorem isCrossIntersectingOf_image_map_iff (f : α ↪ β) :
    IsCrossIntersectingOf L ((fun s : Finset α ↦ s.map f) '' 𝒮)
      ((fun t : Finset α ↦ t.map f) '' 𝒯) ↔ IsCrossIntersectingOf L 𝒮 𝒯 := by
  refine ⟨fun h s hs t ht ↦ ?_, fun h ↦ h.image_map f⟩
  have hmem := h ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  rwa [← Finset.map_inter, Finset.card_map] at hmem

/-- Mapping both set families along an injective map preserves `Set.IsCrossIntersectingOf`. -/
theorem IsCrossIntersectingOf.image_image_of_injective {f : α → β} (hf : Function.Injective f)
    (h : IsCrossIntersectingOf L 𝒮 𝒯) :
    IsCrossIntersectingOf L ((fun s : Finset α ↦ s.image f) '' 𝒮)
      ((fun t : Finset α ↦ t.image f) '' 𝒯) := by
  have heq : (fun s : Finset α ↦ s.image f) = (fun s : Finset α ↦ s.map ⟨f, hf⟩) := by
    ext; simp
  exact heq ▸ h.image_map ⟨f, hf⟩

/-- `{k | 1 ≤ k}`-cross-intersection coincides with `Set.CrossIntersecting` on `Set (Finset α)`. -/
theorem isCrossIntersectingOf_one_le_iff_crossIntersecting :
    IsCrossIntersectingOf {k | 1 ≤ k} 𝒮 𝒯 ↔ CrossIntersecting 𝒮 𝒯 := by
  rw [isCrossIntersectingOf_iff, crossIntersecting_iff]
  refine forall₂_congr fun s _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [Set.mem_ofPred_eq, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  exact Finset.not_disjoint_iff_nonempty_inter.symm

/-- Indexed-range characterization of `Set.IsCrossIntersectingOf`. -/
theorem isCrossIntersectingOf_range_iff {ι κ : Type*} {S : ι → Finset α} {T : κ → Finset α} :
    IsCrossIntersectingOf L (Set.range S) (Set.range T) ↔ ∀ i j, #(S i ∩ T j) ∈ L := by
  simp only [isCrossIntersectingOf_iff, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end IsCrossIntersectingOf

end Set

/-! ### 2. Intersection matrices, Sgall's characterization, and affine-Boolean decomposition -/

namespace Finset

section InterCardMatrix

variable {ι κ α : Type*} [DecidableEq α]

/-- The intersection cardinality matrix of two indexed finite set families `S : ι → Finset α` and
`T : κ → Finset α` over `R`, with `(i, j)`-entry `(#(S i ∩ T j) : R)`. -/
def interCardMatrix (S : ι → Finset α) (T : κ → Finset α) (R : Type*)
    [AddCommMonoidWithOne R] : Matrix ι κ R :=
  Matrix.of fun i j ↦ (#(S i ∩ T j) : R)

/-- Definitional unfolding of `Finset.interCardMatrix`. -/
theorem interCardMatrix_def (S : ι → Finset α) (T : κ → Finset α) (R : Type*)
    [AddCommMonoidWithOne R] :
    interCardMatrix S T R = Matrix.of fun i j ↦ (#(S i ∩ T j) : R) := by rfl

/-- Entrywise evaluation of `Finset.interCardMatrix`. -/
@[simp, grind =]
theorem interCardMatrix_apply (S : ι → Finset α) (T : κ → Finset α) (R : Type*)
    [AddCommMonoidWithOne R] (i : ι) (j : κ) :
    interCardMatrix S T R i j = (#(S i ∩ T j) : R) := by rfl

/-- Transposing `interCardMatrix S T R` swaps the two indexed families. -/
@[simp]
theorem interCardMatrix_transpose (S : ι → Finset α) (T : κ → Finset α) (R : Type*)
    [AddCommMonoidWithOne R] :
    (interCardMatrix S T R)ᵀ = interCardMatrix T S R := by
  ext j i
  simp [Finset.inter_comm]

/-- Rank-one rectangle decomposition of the intersection cardinality matrix:
`interCardMatrix S T R = ∑ x : α, Matrix.rectMatrix {i | x ∈ S i} {j | x ∈ T j}`. -/
theorem interCardMatrix_eq_sum_rectMatrix [Fintype α] (S : ι → Finset α) (T : κ → Finset α)
    (R : Type*) [AddCommMonoidWithOne R] :
    interCardMatrix S T R = ∑ x : α, Matrix.rectMatrix {i | x ∈ S i} {j | x ∈ T j} := by
  classical
  ext i j
  rw [interCardMatrix_apply, Matrix.sum_apply]
  have hterm : ∀ x : α,
      Matrix.rectMatrix (R := R) {i | x ∈ S i} {j | x ∈ T j} i j =
        if x ∈ S i ∩ T j then 1 else 0 := fun x ↦ by
    by_cases hx : x ∈ S i ∩ T j
    · obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
      rw [Matrix.rectMatrix_apply_of_mem (A := {i | x ∈ S i}) (B := {j | x ∈ T j}) hxi hxj]
      simp [hx]
    · rw [Matrix.rectMatrix_apply_of_not_mem (A := {i | x ∈ S i}) (B := {j | x ∈ T j})
        (fun h ↦ hx (Finset.mem_inter.mpr h))]
      simp [hx]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]

private lemma rank_rectMatrix_le {K : Type*} [Fintype κ] [Field K] (A : Set ι) (B : Set κ) :
    (Matrix.rectMatrix (R := K) A B).rank ≤ 1 := by
  classical
  have hvec : Matrix.rectMatrix (R := K) A B =
      Matrix.vecMulVec (fun i ↦ if i ∈ A then (1 : K) else 0)
        (fun j ↦ if j ∈ B then (1 : K) else 0) := by
    ext i j
    rw [Matrix.vecMulVec_apply]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ B
    · simp [hi, hj]
    · simp [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hj h.2), hi, hj]
    · simp [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi h.1), hi, hj]
    · simp [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi h.1), hi, hj]
  rw [hvec]
  exact Matrix.rank_vecMulVec_le _ _

private lemma rank_sum_le {ι' K : Type*} [Fintype κ] [Field K] (s : Finset ι')
    (f : ι' → Matrix ι κ K) : (∑ x ∈ s, f x).rank ≤ ∑ x ∈ s, (f x).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Intersection matrix rank upper bound**: over any field `K` and finite ground type `α`,
`(interCardMatrix S T K).rank ≤ Fintype.card α`. -/
theorem rank_interCardMatrix_le [Fintype α] [Fintype κ] {K : Type*} [Field K]
    (S : ι → Finset α) (T : κ → Finset α) :
    (interCardMatrix S T K).rank ≤ Fintype.card α := by
  rw [interCardMatrix_eq_sum_rectMatrix]
  calc (∑ x : α, Matrix.rectMatrix (R := K) {i | x ∈ S i} {j | x ∈ T j}).rank
      ≤ ∑ x : α, (Matrix.rectMatrix (R := K) {i | x ∈ S i} {j | x ∈ T j}).rank :=
        rank_sum_le Finset.univ _
    _ ≤ ∑ _x : α, 1 := Finset.sum_le_sum fun x _ ↦ rank_rectMatrix_le _ _
    _ = Fintype.card α := by simp

end InterCardMatrix

section SgallRealization

private lemma interCardMatrix_filter_eq_sum_rectMatrix {ι κ R : Type*} [AddCommMonoidWithOne R]
    {M : Matrix ι κ R} {d : ℕ} {A : Fin d → Set ι} {B : Fin d → Set κ}
    (hM : M = ∑ k : Fin d, Matrix.rectMatrix (A k) (B k)) :
    let S : ι → Finset (Fin d) := by classical exact fun i ↦ Finset.univ.filter fun k ↦ i ∈ A k
    let T : κ → Finset (Fin d) := by classical exact fun j ↦ Finset.univ.filter fun k ↦ j ∈ B k
    interCardMatrix S T R = M := by
  classical
  intro S T
  rw [interCardMatrix_eq_sum_rectMatrix, hM]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hA : {i | k ∈ S i} = A k := by ext i; simp [S]
  have hB : {j | k ∈ T j} = B k := by ext j; simp [T]
  rw [hA, hB]

/-- **Converse Sgall realization**: any matrix `M = ∑ k : Fin d, Matrix.rectMatrix (A k) (B k)`
over a characteristic-zero additive commutative monoid with one `R` is realized as
`interCardMatrix S T R` for families `S : ι → Finset (Fin d)` and `T : κ → Finset (Fin d)`.
Moreover, row/column injectivity of `M` yields injectivity of `S`/`T`, and if all entries of `M`
lie in `{(a : R), (b : R)}`, then `Set.range S` and `Set.range T` are `{a, b}`-cross-intersecting.
-/
theorem exists_sets_of_eq_sum_rectMatrix {ι κ R : Type*} [AddCommMonoidWithOne R] [CharZero R]
    {M : Matrix ι κ R} {d : ℕ} {A : Fin d → Set ι} {B : Fin d → Set κ}
    (hM : M = ∑ k : Fin d, Matrix.rectMatrix (A k) (B k)) :
    ∃ (S : ι → Finset (Fin d)) (T : κ → Finset (Fin d)),
      interCardMatrix S T R = M ∧
      (Function.Injective M.row → Function.Injective S) ∧
      (Function.Injective M.col → Function.Injective T) ∧
      (∀ a b : ℕ, (∀ i j, M i j = (a : R) ∨ M i j = (b : R)) →
        Set.IsCrossIntersectingOf {a, b} (Set.range S) (Set.range T)) := by
  classical
  let S : ι → Finset (Fin d) := fun i ↦ Finset.univ.filter fun k ↦ i ∈ A k
  let T : κ → Finset (Fin d) := fun j ↦ Finset.univ.filter fun k ↦ j ∈ B k
  have hST : interCardMatrix S T R = M := interCardMatrix_filter_eq_sum_rectMatrix hM
  refine ⟨S, T, hST, fun hrow i₁ i₂ hSeq ↦ ?_, fun hcol j₁ j₂ hTeq ↦ ?_, fun a b hMab ↦ ?_⟩
  · apply hrow
    ext j
    change M i₁ j = M i₂ j
    rw [hM, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi : i₁ ∈ A k ↔ i₂ ∈ A k := by
      have hk := Finset.ext_iff.mp hSeq k
      simpa [S] using hk
    by_cases hj : j ∈ B k
    · by_cases hi₁ : i₁ ∈ A k
      · rw [Matrix.rectMatrix_apply_of_mem hi₁ hj, Matrix.rectMatrix_apply_of_mem (hi.mp hi₁) hj]
      · rw [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi₁ h.1),
          Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi₁ (hi.mpr h.1))]
    · rw [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hj h.2),
        Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hj h.2)]
  · apply hcol
    ext i
    change M i j₁ = M i j₂
    rw [hM, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : j₁ ∈ B k ↔ j₂ ∈ B k := by
      have hk := Finset.ext_iff.mp hTeq k
      simpa [T] using hk
    by_cases hi : i ∈ A k
    · by_cases hj₁ : j₁ ∈ B k
      · rw [Matrix.rectMatrix_apply_of_mem hi hj₁, Matrix.rectMatrix_apply_of_mem hi (hj.mp hj₁)]
      · rw [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hj₁ h.2),
          Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hj₁ (hj.mpr h.2))]
    · rw [Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi h.1),
        Matrix.rectMatrix_apply_of_not_mem (fun h ↦ hi h.1)]
  · rw [Set.isCrossIntersectingOf_range_iff]
    intro i j
    have hcast : (#(S i ∩ T j) : R) = (a : R) ∨ (#(S i ∩ T j) : R) = (b : R) := by
      rw [← interCardMatrix_apply S T R i j, hST]
      exact hMab i j
    rcases hcast with ha | hb
    · exact Set.mem_insert_iff.mpr (Or.inl (Nat.cast_injective ha))
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Nat.cast_injective hb)))

/-- **Sgall's binary-rank characterization**: over a finite matrix index set and a
characteristic-zero additive commutative monoid with one `R`, a matrix `M : Matrix ι κ R` is
`{0, 1}`-valued with `M.binaryRank ≤ d` if and only if `M = interCardMatrix S T R` for
`{0, 1}`-cross-intersecting families `S : ι → Finset (Fin d)` and `T : κ → Finset (Fin d)`. -/
theorem isZeroOne_and_binaryRank_le_iff_exists_interCardMatrix {ι κ R : Type*}
    [Fintype ι] [Fintype κ] [AddCommMonoidWithOne R] [CharZero R]
    (M : Matrix ι κ R) (d : ℕ) :
    M.IsZeroOne ∧ M.binaryRank ≤ d ↔
      ∃ (S : ι → Finset (Fin d)) (T : κ → Finset (Fin d)),
        interCardMatrix S T R = M ∧
        Set.IsCrossIntersectingOf {0, 1} (Set.range S) (Set.range T) := by
  constructor
  · rintro ⟨hMzo, hrank⟩
    obtain ⟨A, B, hP⟩ := (Matrix.binaryRank_le_iff_exists_isOnesRectPartition M d).mp hrank
    have hsum : M = ∑ k : Fin d, Matrix.rectMatrix (A k) (B k) := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases h1 : M i j = 1
      · obtain ⟨k₀, hk₀⟩ := hP.exists_mem h1
        rw [h1, Finset.sum_eq_single k₀]
        · exact (Matrix.rectMatrix_apply_of_mem hk₀.1 hk₀.2).symm
        · exact fun k _ hk ↦ Matrix.rectMatrix_apply_of_not_mem fun h ↦
            hk (hP.eq_of_mem h.1 h.2 hk₀.1 hk₀.2)
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [(Matrix.isZeroOne_iff.mp hMzo i j).resolve_right h1, eq_comm]
        exact Finset.sum_eq_zero fun k _ ↦
          Matrix.rectMatrix_apply_of_not_mem (hP.not_mem_of_ne_one h1 k)
    obtain ⟨S, T, hST, -, -, hcross⟩ := exists_sets_of_eq_sum_rectMatrix hsum
    refine ⟨S, T, hST, hcross 0 1 fun i j ↦ ?_⟩
    simpa using Matrix.isZeroOne_iff.mp hMzo i j
  · rintro ⟨S, T, rfl, hcross⟩
    rw [Set.isCrossIntersectingOf_range_iff] at hcross
    have h01 : ∀ i j, #(S i ∩ T j) = 0 ∨ #(S i ∩ T j) = 1 := fun i j ↦ by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcross i j
    have hzo : (interCardMatrix S T R).IsZeroOne := Matrix.isZeroOne_iff.mpr fun i j ↦ by
      rcases h01 i j with h0 | h1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h1])
    refine ⟨hzo, (Matrix.binaryRank_le_iff_exists_isOnesRectPartition _ d).mpr
      ⟨fun k ↦ {i | k ∈ S i}, fun k ↦ {j | k ∈ T j},
        (Matrix.isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩⟩
    · intro k i j hi hj
      change k ∈ S i at hi
      change k ∈ T j at hj
      have hpos : 1 ≤ #(S i ∩ T j) := Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr ⟨hi, hj⟩⟩
      have hcard1 : #(S i ∩ T j) = 1 := (h01 i j).resolve_left (by omega)
      simp [hcard1]
    · intro k₁ k₂ i j hi₁ hj₁ hi₂ hj₂
      change k₁ ∈ S i at hi₁
      change k₁ ∈ T j at hj₁
      change k₂ ∈ S i at hi₂
      change k₂ ∈ T j at hj₂
      have hle : #(S i ∩ T j) ≤ 1 := by
        rcases h01 i j with h0 | h1 <;> omega
      exact Finset.card_le_one.mp hle k₁ (Finset.mem_inter.mpr ⟨hi₁, hj₁⟩)
        k₂ (Finset.mem_inter.mpr ⟨hi₂, hj₂⟩)
    · intro i j hij
      rw [interCardMatrix_apply, ← Nat.cast_one] at hij
      have hcard1 : #(S i ∩ T j) = 1 := Nat.cast_injective hij
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < #(S i ∩ T j))
      exact ⟨k, (Finset.mem_inter.mp hk).1, (Finset.mem_inter.mp hk).2⟩

end SgallRealization

section AffineBooleanDecomposition

variable {ι κ α : Type*} [DecidableEq α]

/-- The `{0, 1}`-valued indicator matrix recording pairs `(i, j)` with `#(S i ∩ T j) = b`. -/
def interBoolMatrix (S : ι → Finset α) (T : κ → Finset α) (b : ℕ) (R : Type*)
    [Zero R] [One R] : Matrix ι κ R :=
  Matrix.of fun i j ↦ if #(S i ∩ T j) = b then 1 else 0

/-- Definitional unfolding of `Finset.interBoolMatrix`. -/
theorem interBoolMatrix_def (S : ι → Finset α) (T : κ → Finset α) (b : ℕ) (R : Type*)
    [Zero R] [One R] :
    interBoolMatrix S T b R = Matrix.of fun i j ↦ if #(S i ∩ T j) = b then 1 else 0 := by rfl

/-- Entrywise evaluation of `Finset.interBoolMatrix`. -/
@[simp, grind =]
theorem interBoolMatrix_apply (S : ι → Finset α) (T : κ → Finset α) (b : ℕ) (R : Type*)
    [Zero R] [One R] (i : ι) (j : κ) :
    interBoolMatrix S T b R i j = if #(S i ∩ T j) = b then 1 else 0 := by rfl

/-- Every `interBoolMatrix S T b R` is a `{0, 1}`-matrix. -/
theorem isZeroOne_interBoolMatrix (S : ι → Finset α) (T : κ → Finset α) (b : ℕ) (R : Type*)
    [Zero R] [One R] :
    (interBoolMatrix S T b R).IsZeroOne := by
  rw [Matrix.isZeroOne_iff]
  intro i j
  rw [interBoolMatrix_apply]
  split_ifs <;> simp

/-- **Affine-Boolean identity**: whenever `(Set.range S, Set.range T)` is
`{a, b}`-cross-intersecting, `interCardMatrix S T R` decomposes as
`((b : R) - (a : R)) • interBoolMatrix S T b R + (a : R) • Matrix.of (fun _ _ ↦ (1 : R))`. -/
theorem interCardMatrix_eq_smul_interBoolMatrix_add_allOnes {R : Type*} [Ring R]
    {S : ι → Finset α} {T : κ → Finset α} {a b : ℕ}
    (h : Set.IsCrossIntersectingOf {a, b} (Set.range S) (Set.range T)) :
    interCardMatrix S T R =
      (b - a : R) • interBoolMatrix S T b R + (a : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  rw [Set.isCrossIntersectingOf_range_iff] at h
  ext i j
  simp only [interCardMatrix_apply, Matrix.add_apply, Matrix.smul_apply, interBoolMatrix_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  rcases h i j with ha | hb
  · rw [ha]
    split_ifs with hab <;> simp [hab]
  · rw [Set.mem_singleton_iff] at hb
    simp [hb]

private lemma rank_smul_le {K : Type*} [Fintype κ] [Field K] (c : K) (A : Matrix ι κ K) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

private lemma rank_allOnes_le_one {K : Type*} [Fintype κ] [Field K] :
    (Matrix.of (fun (_ : ι) (_ : κ) ↦ (1 : K))).rank ≤ 1 := by
  have h : Matrix.of (fun (_ : ι) (_ : κ) ↦ (1 : K)) =
      Matrix.vecMulVec (fun _ : ι ↦ (1 : K)) (fun _ : κ ↦ (1 : K)) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

/-- For `{a, b}`-cross-intersecting families, the linear rank of `interCardMatrix S T K` exceeds
the rank of its `{0, 1}`-indicator `interBoolMatrix S T b K` by at most `1`. -/
theorem rank_interCardMatrix_le_rank_interBoolMatrix_add_one [Fintype κ] {K : Type*} [Field K]
    {S : ι → Finset α} {T : κ → Finset α} {a b : ℕ}
    (h : Set.IsCrossIntersectingOf {a, b} (Set.range S) (Set.range T)) :
    (interCardMatrix S T K).rank ≤ (interBoolMatrix S T b K).rank + 1 := by
  rw [interCardMatrix_eq_smul_interBoolMatrix_add_allOnes h]
  calc ((b - a : K) • interBoolMatrix S T b K + (a : K) • Matrix.of (fun _ _ ↦ (1 : K))).rank
      ≤ ((b - a : K) • interBoolMatrix S T b K).rank +
          ((a : K) • Matrix.of (fun _ _ ↦ (1 : K))).rank := Matrix.rank_add_le _ _
    _ ≤ (interBoolMatrix S T b K).rank + 1 :=
        Nat.add_le_add (rank_smul_le _ _) ((rank_smul_le _ _).trans rank_allOnes_le_one)

/-- For `{a, b}`-cross-intersecting families with `a < b` over a field `K` in which
`((b - a : ℕ) : K) ≠ 0`, the rank of `interBoolMatrix S T b K` exceeds that of
`interCardMatrix S T K` by at most `1`. -/
theorem rank_interBoolMatrix_le_rank_interCardMatrix_add_one [Fintype κ] {K : Type*} [Field K]
    {S : ι → Finset α} {T : κ → Finset α} {a b : ℕ} (hab : a < b)
    [NeZero ((b - a : ℕ) : K)]
    (h : Set.IsCrossIntersectingOf {a, b} (Set.range S) (Set.range T)) :
    (interBoolMatrix S T b K).rank ≤ (interCardMatrix S T K).rank + 1 := by
  have hne : ((b - a : ℕ) : K) ≠ 0 := NeZero.ne _
  have hB : interBoolMatrix S T b K =
      ((b - a : ℕ) : K)⁻¹ •
        (interCardMatrix S T K + (-(a : K)) • Matrix.of (fun _ _ ↦ (1 : K))) := by
    rw [interCardMatrix_eq_smul_interBoolMatrix_add_allOnes (R := K) h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← Nat.cast_sub hab.le]
    have hmul : ((b - a : ℕ) : K) * interBoolMatrix S T b K i j + (a : K) + -(a : K) =
        ((b - a : ℕ) : K) * interBoolMatrix S T b K i j := by ring
    rw [hmul, inv_mul_cancel_left₀ hne]
  rw [hB, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hne))]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add_left ((rank_smul_le _ _).trans rank_allOnes_le_one) _)

/-- Characteristic-zero specialization of `rank_interBoolMatrix_le_rank_interCardMatrix_add_one`:
over any `[CharZero K]` field, `a < b` automatically yields
`(interBoolMatrix S T b K).rank ≤ (interCardMatrix S T K).rank + 1`. -/
theorem rank_interBoolMatrix_le_rank_interCardMatrix_add_one_of_charZero [Fintype κ]
    {K : Type*} [Field K] [CharZero K] {S : ι → Finset α} {T : κ → Finset α}
    {a b : ℕ} (hab : a < b) (h : Set.IsCrossIntersectingOf {a, b} (Set.range S) (Set.range T)) :
    (interBoolMatrix S T b K).rank ≤ (interCardMatrix S T K).rank + 1 := by
  have : NeZero ((b - a : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  exact rank_interBoolMatrix_le_rank_interCardMatrix_add_one hab h

end AffineBooleanDecomposition

/-! ### 3. Canonical open cross-intersecting conjecture and witnesses -/

section OpenConjecture

/-- **Cross-Intersecting Conjecture** (Lovett 2021; Singer--Sudan 2022): there exist absolute
constants `C, c > 0` such that for all `d, a, b : ℕ` with `a, b ≤ d` and every
`{a, b}`-cross-intersecting pair of families `𝒮, 𝒯 : Finset (Finset (Fin d))`, there exist
subfamilies `𝒜 ⊆ 𝒮` and `ℬ ⊆ 𝒯` that are either `{a}`-cross-intersecting or
`{b}`-cross-intersecting and satisfy
`(2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) * ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤
(𝒜.card : ℝ) * (ℬ.card : ℝ)`. -/
def CrossIntersectingConjecture : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d a b : ℕ), a ≤ d → b ≤ d →
    ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
      Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d))) (𝒯 : Set (Finset (Fin d))) →
      ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
        (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d))) (ℬ : Set (Finset (Fin d))) ∨
          Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d))) (ℬ : Set (Finset (Fin d)))) ∧
        (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
          ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ)

/-- Definitional unfolding of `Finset.CrossIntersectingConjecture`. -/
theorem crossIntersectingConjecture_def :
    CrossIntersectingConjecture =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d a b : ℕ), a ≤ d → b ≤ d →
        ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
          Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d)))
            (𝒯 : Set (Finset (Fin d))) →
          ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
            (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d))) ∨
              Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d)))) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
              ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ)) := by rfl

/-- Logical equivalence unfolding `Finset.CrossIntersectingConjecture`. -/
@[simp]
theorem crossIntersectingConjecture_iff :
    CrossIntersectingConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d a b : ℕ), a ≤ d → b ≤ d →
        ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
          Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d)))
            (𝒯 : Set (Finset (Fin d))) →
          ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
            (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d))) ∨
              Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d)))) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
              ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := Iff.rfl

private lemma rpow_neg_mul_logb_le_one {C : ℝ} (c : ℝ) (hC : 0 < C) (d : ℕ) :
    (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) ≤ 1 := by
  have hlog_ge : 1 ≤ Real.logb 2 (max d 2 : ℝ) := by
    have h2le : (2 : ℝ) ≤ (max d 2 : ℝ) := by exact_mod_cast le_max_right d 2
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (max d 2 : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  have hpow_nonneg : 0 ≤ (Real.logb 2 (max d 2 : ℝ)) ^ c :=
    Real.rpow_nonneg (zero_le_one.trans hlog_ge) c
  have hexp_nonpos : -C * (Real.logb 2 (max d 2 : ℝ)) ^ c ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) hpow_nonneg
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos

/-- Equivalence of `Finset.CrossIntersectingConjecture` with the variant omitting the upper bounds
`a ≤ d` and `b ≤ d`. -/
theorem crossIntersectingConjecture_iff_no_size_bounds :
    CrossIntersectingConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d a b : ℕ),
        ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
          Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d)))
            (𝒯 : Set (Finset (Fin d))) →
          ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
            (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d))) ∨
              Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d)))) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
              ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
  refine ⟨fun ⟨C, hC, c, hc, hmain⟩ ↦ ⟨C, hC, c, hc, fun d a b 𝒮 𝒯 hST ↦ ?_⟩,
    fun ⟨C, hC, c, hc, hmain⟩ ↦ ⟨C, hC, c, hc, fun d a b _ _ 𝒮 𝒯 hST ↦ hmain d a b 𝒮 𝒯 hST⟩⟩
  have hle_d : ∀ s t : Finset (Fin d), #(s ∩ t) ≤ d := fun s t ↦
    (Finset.card_le_univ (s ∩ t)).trans_eq (Fintype.card_fin d)
  have hscale : (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
      ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒮.card : ℝ) * (𝒯.card : ℝ) :=
    mul_le_of_le_one_left (by positivity) (rpow_neg_mul_logb_le_one c hC d)
  by_cases ha : a ≤ d
  · by_cases hb : b ≤ d
    · exact hmain d a b ha hb 𝒮 𝒯 hST
    · refine ⟨𝒮, Subset.rfl, 𝒯, Subset.rfl, Or.inl ?_, hscale⟩
      rw [Set.isCrossIntersectingOf_singleton_iff]
      intro s hs t ht
      rcases Set.isCrossIntersectingOf_pair_iff.mp hST hs ht with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ hle_d s t) hb
  · by_cases hb : b ≤ d
    · refine ⟨𝒮, Subset.rfl, 𝒯, Subset.rfl, Or.inr ?_, hscale⟩
      rw [Set.isCrossIntersectingOf_singleton_iff]
      intro s hs t ht
      rcases Set.isCrossIntersectingOf_pair_iff.mp hST hs ht with h1 | h2
      · exact absurd (h1 ▸ hle_d s t) ha
      · exact h2
    · by_cases h𝒮 : 𝒮 = ∅
      · subst h𝒮
        exact ⟨∅, Subset.rfl, 𝒯, Subset.rfl, Or.inl (by simp), by simp⟩
      · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒮
        have h𝒯 : 𝒯 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          rcases Set.isCrossIntersectingOf_pair_iff.mp hST hs ht with h1 | h2
          · exact ha (h1 ▸ hle_d s t)
          · exact hb (h2 ▸ hle_d s t)
        subst h𝒯
        exact ⟨𝒮, Subset.rfl, ∅, Subset.rfl, Or.inl (by simp), by simp⟩

/-- Arbitrary finite ground-type characterization of `Finset.CrossIntersectingConjecture` in any
universe `u`. -/
theorem crossIntersectingConjecture_iff_fintype.{u} :
    CrossIntersectingConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ {α : Type u} [Fintype α] [DecidableEq α] (a b : ℕ),
          a ≤ Fintype.card α → b ≤ Fintype.card α →
          ∀ (𝒮 𝒯 : Finset (Finset α)),
            Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset α)) (𝒯 : Set (Finset α)) →
            ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
              (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)) ∨
                Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) ∧
              (2 : ℝ) ^ (-C * (Real.logb 2 (max (Fintype.card α) 2 : ℝ)) ^ c) *
                ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
  constructor
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun {α} _ _ a b ha hb 𝒮 𝒯 hST ↦ ?_⟩
    set d := Fintype.card α
    let e : α ≃ Fin d := Fintype.equivFin α
    let 𝒮' : Finset (Finset (Fin d)) := 𝒮.image (Finset.map e.toEmbedding)
    let 𝒯' : Finset (Finset (Fin d)) := 𝒯.image (Finset.map e.toEmbedding)
    have hST' : Set.IsCrossIntersectingOf {a, b} (𝒮' : Set (Finset (Fin d)))
        (𝒯' : Set (Finset (Fin d))) := by
      simpa [𝒮', 𝒯', Finset.coe_image] using hST.image_map e.toEmbedding
    obtain ⟨𝒜', h𝒜'sub, ℬ', hℬ'sub, hAB', hcard'⟩ := hmain d a b ha hb 𝒮' 𝒯' hST'
    let 𝒜 : Finset (Finset α) := 𝒜'.image (Finset.map e.symm.toEmbedding)
    let ℬ : Finset (Finset α) := ℬ'.image (Finset.map e.symm.toEmbedding)
    have hinv : ∀ s : Finset α, (s.map e.toEmbedding).map e.symm.toEmbedding = s := fun s ↦ by
      ext x; simp
    have h𝒜sub : 𝒜 ⊆ 𝒮 := by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (h𝒜'sub hs')
      simpa [hinv t] using ht
    have hℬsub : ℬ ⊆ 𝒯 := by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hℬ'sub hs')
      simpa [hinv t] using ht
    have hAB : Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)) ∨
        Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)) := by
      rcases hAB' with hA | hB
      · exact Or.inl (by simpa [𝒜, ℬ, Finset.coe_image] using hA.image_map e.symm.toEmbedding)
      · exact Or.inr (by simpa [𝒜, ℬ, Finset.coe_image] using hB.image_map e.symm.toEmbedding)
    have h𝒮card : 𝒮'.card = 𝒮.card :=
      Finset.card_image_of_injective 𝒮 (Finset.map_injective e.toEmbedding)
    have h𝒯card : 𝒯'.card = 𝒯.card :=
      Finset.card_image_of_injective 𝒯 (Finset.map_injective e.toEmbedding)
    have h𝒜card : 𝒜.card = 𝒜'.card :=
      Finset.card_image_of_injective 𝒜' (Finset.map_injective e.symm.toEmbedding)
    have hℬcard : ℬ.card = ℬ'.card :=
      Finset.card_image_of_injective ℬ' (Finset.map_injective e.symm.toEmbedding)
    refine ⟨𝒜, h𝒜sub, ℬ, hℬsub, hAB, ?_⟩
    simpa [d, h𝒮card, h𝒯card, h𝒜card, hℬcard] using hcard'
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun d a b ha hb 𝒮 𝒯 hST ↦ ?_⟩
    let e : Fin d ≃ ULift.{u} (Fin d) := Equiv.ulift.symm
    let 𝒮' : Finset (Finset (ULift.{u} (Fin d))) := 𝒮.image (Finset.map e.toEmbedding)
    let 𝒯' : Finset (Finset (ULift.{u} (Fin d))) := 𝒯.image (Finset.map e.toEmbedding)
    have hcard_ulift : Fintype.card (ULift.{u} (Fin d)) = d := by simp
    have hST' : Set.IsCrossIntersectingOf {a, b} (𝒮' : Set (Finset (ULift.{u} (Fin d))))
        (𝒯' : Set (Finset (ULift.{u} (Fin d)))) := by
      simpa [𝒮', 𝒯', Finset.coe_image] using hST.image_map e.toEmbedding
    obtain ⟨𝒜', h𝒜'sub, ℬ', hℬ'sub, hAB', hcard'⟩ :=
      hmain a b (hcard_ulift.symm ▸ ha) (hcard_ulift.symm ▸ hb) 𝒮' 𝒯' hST'
    let 𝒜 : Finset (Finset (Fin d)) := 𝒜'.image (Finset.map e.symm.toEmbedding)
    let ℬ : Finset (Finset (Fin d)) := ℬ'.image (Finset.map e.symm.toEmbedding)
    have hinv : ∀ s : Finset (Fin d), (s.map e.toEmbedding).map e.symm.toEmbedding = s :=
      fun s ↦ by ext x; simp
    have h𝒜sub : 𝒜 ⊆ 𝒮 := by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (h𝒜'sub hs')
      simpa [hinv t] using ht
    have hℬsub : ℬ ⊆ 𝒯 := by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hℬ'sub hs')
      simpa [hinv t] using ht
    have hAB : Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) ∨
        Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
          (ℬ : Set (Finset (Fin d))) := by
      rcases hAB' with hA | hB
      · exact Or.inl (by simpa [𝒜, ℬ, Finset.coe_image] using hA.image_map e.symm.toEmbedding)
      · exact Or.inr (by simpa [𝒜, ℬ, Finset.coe_image] using hB.image_map e.symm.toEmbedding)
    have h𝒮card : 𝒮'.card = 𝒮.card :=
      Finset.card_image_of_injective 𝒮 (Finset.map_injective e.toEmbedding)
    have h𝒯card : 𝒯'.card = 𝒯.card :=
      Finset.card_image_of_injective 𝒯 (Finset.map_injective e.toEmbedding)
    have h𝒜card : 𝒜.card = 𝒜'.card :=
      Finset.card_image_of_injective 𝒜' (Finset.map_injective e.symm.toEmbedding)
    have hℬcard : ℬ.card = ℬ'.card :=
      Finset.card_image_of_injective ℬ' (Finset.map_injective e.symm.toEmbedding)
    refine ⟨𝒜, h𝒜sub, ℬ, hℬsub, hAB, ?_⟩
    simpa [hcard_ulift, h𝒮card, h𝒯card, h𝒜card, hℬcard] using hcard'

/-- Consecutive-value `{k, k + 1}` specialization of `Finset.CrossIntersectingConjecture`. -/
def CrossIntersectingConjectureConsec : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d k : ℕ), k + 1 ≤ d →
    ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
      Set.IsCrossIntersectingOf {k, k + 1} (𝒮 : Set (Finset (Fin d)))
        (𝒯 : Set (Finset (Fin d))) →
      ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
        (Set.IsCrossIntersectingOf {k} (𝒜 : Set (Finset (Fin d))) (ℬ : Set (Finset (Fin d))) ∨
          Set.IsCrossIntersectingOf {k + 1} (𝒜 : Set (Finset (Fin d)))
            (ℬ : Set (Finset (Fin d)))) ∧
        (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
          ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ)

/-- Definitional unfolding of `Finset.CrossIntersectingConjectureConsec`. -/
theorem crossIntersectingConjectureConsec_def :
    CrossIntersectingConjectureConsec =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d k : ℕ), k + 1 ≤ d →
        ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
          Set.IsCrossIntersectingOf {k, k + 1} (𝒮 : Set (Finset (Fin d)))
            (𝒯 : Set (Finset (Fin d))) →
          ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
            (Set.IsCrossIntersectingOf {k} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d))) ∨
              Set.IsCrossIntersectingOf {k + 1} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d)))) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
              ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ)) := by rfl

/-- Logical equivalence unfolding `Finset.CrossIntersectingConjectureConsec`. -/
@[simp]
theorem crossIntersectingConjectureConsec_iff :
    CrossIntersectingConjectureConsec ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d k : ℕ), k + 1 ≤ d →
        ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
          Set.IsCrossIntersectingOf {k, k + 1} (𝒮 : Set (Finset (Fin d)))
            (𝒯 : Set (Finset (Fin d))) →
          ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
            (Set.IsCrossIntersectingOf {k} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d))) ∨
              Set.IsCrossIntersectingOf {k + 1} (𝒜 : Set (Finset (Fin d)))
                (ℬ : Set (Finset (Fin d)))) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
              ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := Iff.rfl

/-- `Finset.CrossIntersectingConjecture` implies its consecutive `{k, k + 1}` specialization
`Finset.CrossIntersectingConjectureConsec`. -/
theorem crossIntersectingConjecture_imp_consec :
    CrossIntersectingConjecture → CrossIntersectingConjectureConsec := by
  rintro ⟨C, hC, c, hc, hmain⟩
  exact ⟨C, hC, c, hc, fun d k hk 𝒮 𝒯 hST ↦ hmain d k (k + 1) (by omega) hk 𝒮 𝒯 hST⟩

end OpenConjecture

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness: the `2`-uniform family `𝒮 = {{0, 1}, {0, 2}, {1, 2}}` paired with
itself is `{1, 2}`-cross-intersecting, is neither `{1}`- nor `{2}`-cross-intersecting globally,
yet contains a `{1}`-cross-intersecting subpair `(𝒜, ℬ)` with `#𝒜 * #ℬ = 2` (out of `#𝒮 * #𝒯 = 9`).
-/
theorem exists_pair_isCrossIntersectingOf_fin_three :
    ∃ (𝒮 𝒯 : Finset (Finset (Fin 3))),
      Set.IsCrossIntersectingOf {1, 2} (𝒮 : Set (Finset (Fin 3))) (𝒯 : Set (Finset (Fin 3))) ∧
      ¬ Set.IsCrossIntersectingOf {1} (𝒮 : Set (Finset (Fin 3))) (𝒯 : Set (Finset (Fin 3))) ∧
      ¬ Set.IsCrossIntersectingOf {2} (𝒮 : Set (Finset (Fin 3))) (𝒯 : Set (Finset (Fin 3))) ∧
      ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
        Set.IsCrossIntersectingOf {1} (𝒜 : Set (Finset (Fin 3))) (ℬ : Set (Finset (Fin 3))) ∧
        #𝒜 * #ℬ = 2 ∧ #𝒮 * #𝒯 = 9 := by
  let s₀₁ : Finset (Fin 3) := {0, 1}
  let s₀₂ : Finset (Fin 3) := {0, 2}
  let s₁₂ : Finset (Fin 3) := {1, 2}
  let 𝒮 : Finset (Finset (Fin 3)) := {s₀₁, s₀₂, s₁₂}
  refine ⟨𝒮, 𝒮, ?_, ?_, ?_, {s₀₁, s₀₂}, ?_, {s₁₂}, ?_, ?_, by decide, by decide⟩
  · rw [Set.isCrossIntersectingOf_pair_iff]
    intro s hs t ht
    rw [Finset.mem_coe] at hs ht
    simp only [𝒮, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide
  · intro h
    have h2 : #(s₀₁ ∩ s₀₁) = 1 := Set.isCrossIntersectingOf_singleton_iff.mp h (by simp [𝒮])
      (by simp [𝒮])
    revert h2; decide
  · intro h
    have h1 : #(s₀₁ ∩ s₀₂) = 2 := Set.isCrossIntersectingOf_singleton_iff.mp h (by simp [𝒮])
      (by simp [𝒮])
    revert h1; decide
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [𝒮]
  · simp [𝒮]
  · rw [Set.isCrossIntersectingOf_singleton_iff]
    intro s hs t ht
    rw [Finset.mem_coe] at hs ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rw [ht] <;> decide

/-- Concrete `Fin 3` counterexample showing why a naive individual-cardinality bound
`min #𝒜 #ℬ ≥ (1 / 4) * #𝒮 * #𝒯` fails: for `𝒮 = Finset.univ` (`#𝒮 = 8`) and `𝒯 = {{0}}`
(`#𝒯 = 1`), `(𝒮, 𝒯)` is `{0, 1}`-cross-intersecting, and every `{0}`- or `{1}`-cross-intersecting
subpair `(𝒜, ℬ)` satisfies `min #𝒜 #ℬ ≤ 1 < (1 / 4) * (#𝒮 * #𝒯) = 2`. -/
theorem exists_min_card_counterexample_fin_three :
    ∃ (𝒮 𝒯 : Finset (Finset (Fin 3))),
      Set.IsCrossIntersectingOf {0, 1} (𝒮 : Set (Finset (Fin 3))) (𝒯 : Set (Finset (Fin 3))) ∧
      (∀ 𝒜 ⊆ 𝒮, ∀ ℬ ⊆ 𝒯,
        (Set.IsCrossIntersectingOf {0} (𝒜 : Set (Finset (Fin 3))) (ℬ : Set (Finset (Fin 3))) ∨
          Set.IsCrossIntersectingOf {1} (𝒜 : Set (Finset (Fin 3))) (ℬ : Set (Finset (Fin 3)))) →
        min (#𝒜 : ℝ) (#ℬ : ℝ) ≤ 1 ∧
        min (#𝒜 : ℝ) (#ℬ : ℝ) < (1 / 4 : ℝ) * ((𝒮.card : ℝ) * (𝒯.card : ℝ))) := by
  let 𝒮 : Finset (Finset (Fin 3)) := Finset.univ
  let 𝒯 : Finset (Finset (Fin 3)) := {({0} : Finset (Fin 3))}
  refine ⟨𝒮, 𝒯, ?_, fun 𝒜 _ ℬ hℬ _ ↦ ?_⟩
  · rw [Set.isCrossIntersectingOf_pair_iff]
    intro s _ t ht
    rw [Finset.mem_coe, Finset.mem_singleton] at ht
    subst ht
    have hsub : s ∩ {0} ⊆ ({0} : Finset (Fin 3)) := Finset.inter_subset_right
    have hle : #(s ∩ {0}) ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  · have hℬ_le : #ℬ ≤ 1 := (Finset.card_le_card hℬ).trans_eq (Finset.card_singleton _)
    have hmin_le : min (#𝒜 : ℝ) (#ℬ : ℝ) ≤ 1 :=
      (min_le_right _ _).trans (by exact_mod_cast hℬ_le)
    have h𝒮card : (𝒮.card : ℝ) = 8 := by
      have : 𝒮.card = 8 := by simp [𝒮]
      exact_mod_cast this
    have h𝒯card : (𝒯.card : ℝ) = 1 := by
      have : 𝒯.card = 1 := Finset.card_singleton _
      exact_mod_cast this
    refine ⟨hmin_le, ?_⟩
    rw [h𝒮card, h𝒯card]
    linarith

private lemma isCrossIntersectingOf_univ_singleton_zero (d : ℕ) [NeZero d] :
    Set.IsCrossIntersectingOf {0, 1}
      ((Finset.univ : Finset (Finset (Fin d))) : Set (Finset (Fin d)))
      (({({(0 : Fin d)} : Finset (Fin d))} : Finset (Finset (Fin d))) :
        Set (Finset (Fin d))) := by
  rw [Set.isCrossIntersectingOf_pair_iff]
  intro s _ t ht
  rw [Finset.mem_coe, Finset.mem_singleton] at ht
  subst ht
  have hle : #(s ∩ {(0 : Fin d)}) ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton _)
  omega

/-- No positive constant `c > 0` makes `c * (#𝒮 * #𝒯) ≤ min #𝒜 #ℬ` hold uniformly across all
`{a, b}`-cross-intersecting families. -/
theorem not_constant_min_card_crossIntersecting :
    ¬ ∃ c > (0 : ℝ), ∀ (d a b : ℕ), a ≤ d → b ≤ d →
      ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
        Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d))) (𝒯 : Set (Finset (Fin d))) →
        ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
          (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d))) (ℬ : Set (Finset (Fin d))) ∨
            Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
              (ℬ : Set (Finset (Fin d)))) ∧
          c * ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ min (𝒜.card : ℝ) (ℬ.card : ℝ) := by
  rintro ⟨c, hc, hmain⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (c⁻¹)
  have hd_pos : 1 ≤ d := by
    have h0 : (0 : ℝ) < d := lt_trans (inv_pos.mpr hc) hd
    exact_mod_cast (by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h0 : (0 : ℕ) < d))
  have : NeZero d := ⟨by omega⟩
  let 𝒮 : Finset (Finset (Fin d)) := Finset.univ
  let 𝒯 : Finset (Finset (Fin d)) := {({(0 : Fin d)} : Finset (Fin d))}
  obtain ⟨𝒜, _, ℬ, hℬsub, _, hmin⟩ :=
    hmain d 0 1 (Nat.zero_le d) hd_pos 𝒮 𝒯 (isCrossIntersectingOf_univ_singleton_zero d)
  have hℬ_le : #ℬ ≤ 1 := (Finset.card_le_card hℬsub).trans_eq (Finset.card_singleton _)
  have hmin_le : min (𝒜.card : ℝ) (ℬ.card : ℝ) ≤ 1 :=
    (min_le_right _ _).trans (by exact_mod_cast hℬ_le)
  have h𝒮card : (𝒮.card : ℝ) = (2 : ℝ) ^ d := by
    have : 𝒮.card = 2 ^ d := by simp [𝒮]
    exact_mod_cast this
  have h𝒯card : (𝒯.card : ℝ) = 1 := by
    have : 𝒯.card = 1 := Finset.card_singleton _
    exact_mod_cast this
  have hd_pow : (d : ℝ) < (2 : ℝ) ^ d := by
    exact_mod_cast Nat.lt_pow_self (a := 2) (by decide) (n := d)
  have hlt : 1 < c * ((𝒮.card : ℝ) * (𝒯.card : ℝ)) := by
    rw [h𝒮card, h𝒯card, mul_one]
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < c * (d : ℝ) := mul_lt_mul_of_pos_left hd hc
      _ < c * (2 : ℝ) ^ d := mul_lt_mul_of_pos_left hd_pow hc
  linarith

/-- Replacing the product `#𝒜 * #ℬ` by `min #𝒜 #ℬ` in `Finset.CrossIntersectingConjecture`
is false even with a quasipolynomial loss `2 ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c)`. -/
theorem not_crossIntersectingConjecture_min_card :
    ¬ ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (d a b : ℕ), a ≤ d → b ≤ d →
      ∀ (𝒮 𝒯 : Finset (Finset (Fin d))),
        Set.IsCrossIntersectingOf {a, b} (𝒮 : Set (Finset (Fin d))) (𝒯 : Set (Finset (Fin d))) →
        ∃ 𝒜 ⊆ 𝒮, ∃ ℬ ⊆ 𝒯,
          (Set.IsCrossIntersectingOf {a} (𝒜 : Set (Finset (Fin d))) (ℬ : Set (Finset (Fin d))) ∨
            Set.IsCrossIntersectingOf {b} (𝒜 : Set (Finset (Fin d)))
              (ℬ : Set (Finset (Fin d)))) ∧
          (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
            ((𝒮.card : ℝ) * (𝒯.card : ℝ)) ≤ min (𝒜.card : ℝ) (ℬ.card : ℝ) := by
  rintro ⟨C, hC, c, hc, hmain⟩
  obtain ⟨m, hm⟩ := exists_nat_ge c
  have htend := Filter.Tendsto.comp
    (tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1 : ℝ) < 2))
    tendsto_natCast_atTop_atTop
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hC))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let k : ℕ := max N 1
  have hk_ge_N : N ≤ k := le_max_left N 1
  have hk_ge_one : 1 ≤ k := le_max_right N 1
  have hfrac : (k : ℝ) ^ m / (2 : ℝ) ^ k < C⁻¹ := hN k hk_ge_N
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hC_bound : C * (k : ℝ) ^ m < (2 : ℝ) ^ k := by
    have h1 : (k : ℝ) ^ m < C⁻¹ * (2 : ℝ) ^ k := (div_lt_iff₀ h2k_pos).mp hfrac
    calc C * (k : ℝ) ^ m < C * (C⁻¹ * (2 : ℝ) ^ k) := mul_lt_mul_of_pos_left h1 hC
      _ = (2 : ℝ) ^ k := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  let d : ℕ := 2 ^ k
  have hd_ge_two : 2 ≤ d := by
    change 2 ≤ 2 ^ k
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge_one
  have : NeZero d := ⟨by omega⟩
  let 𝒮 : Finset (Finset (Fin d)) := Finset.univ
  let 𝒯 : Finset (Finset (Fin d)) := {({(0 : Fin d)} : Finset (Fin d))}
  obtain ⟨𝒜, _, ℬ, hℬsub, _, hmin⟩ :=
    hmain d 0 1 (Nat.zero_le d) (by omega) 𝒮 𝒯 (isCrossIntersectingOf_univ_singleton_zero d)
  have hℬ_le : #ℬ ≤ 1 := (Finset.card_le_card hℬsub).trans_eq (Finset.card_singleton _)
  have hmin_le : min (𝒜.card : ℝ) (ℬ.card : ℝ) ≤ 1 :=
    (min_le_right _ _).trans (by exact_mod_cast hℬ_le)
  have hmax : max (d : ℝ) 2 = (d : ℝ) := max_eq_left (by exact_mod_cast hd_ge_two)
  have hlog : Real.logb 2 (max (d : ℝ) 2) = (k : ℝ) := by
    rw [hmax]
    have hd_real : (d : ℝ) = (2 : ℝ) ^ k := by
      have : d = 2 ^ k := rfl
      exact_mod_cast this
    rw [hd_real, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hk_ge_one_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_one
  have hrpow_le : (k : ℝ) ^ c ≤ (k : ℝ) ^ m := by
    rw [← Real.rpow_natCast (k : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge_one_real hm
  have hexp_pos : 0 < (d : ℝ) - C * (Real.logb 2 (max d 2 : ℝ)) ^ c := by
    rw [show (max d 2 : ℝ) = max (d : ℝ) 2 by norm_cast, hlog]
    have hd_real : (d : ℝ) = (2 : ℝ) ^ k := by
      have : d = 2 ^ k := rfl
      exact_mod_cast this
    rw [hd_real]
    have hmul : C * (k : ℝ) ^ c ≤ C * (k : ℝ) ^ m := mul_le_mul_of_nonneg_left hrpow_le hC.le
    linarith
  have h𝒮card : (𝒮.card : ℝ) = (2 : ℝ) ^ (d : ℝ) := by
    have : 𝒮.card = 2 ^ d := by simp [𝒮]
    rw [this]
    norm_cast
  have h𝒯card : (𝒯.card : ℝ) = 1 := by
    have : 𝒯.card = 1 := Finset.card_singleton _
    exact_mod_cast this
  have hgt_one : 1 < (2 : ℝ) ^ (-C * (Real.logb 2 (max d 2 : ℝ)) ^ c) *
      ((𝒮.card : ℝ) * (𝒯.card : ℝ)) := by
    rw [h𝒮card, h𝒯card, mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show -C * (Real.logb 2 (max d 2 : ℝ)) ^ c + (d : ℝ) =
        (d : ℝ) - C * (Real.logb 2 (max d 2 : ℝ)) ^ c by ring]
    exact Real.one_lt_rpow (by norm_num) hexp_pos
  linarith

/-- Sharpness witness on `Fin 3` over `ℚ`: the `2`-subsets `S = T = ![{0, 1}, {0, 2}, {1, 2}]`
attain equality `(interCardMatrix S T ℚ).rank = 3 = Fintype.card (Fin 3)` in
`rank_interCardMatrix_le`, and `interBoolMatrix S T 2 ℚ = 1`. -/
theorem exists_interCardMatrix_rank_eq_fin_three :
    let S : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
    Set.IsCrossIntersectingOf {1, 2} (Set.range S) (Set.range S) ∧
      interBoolMatrix S S 2 ℚ = 1 ∧
      (interCardMatrix S S ℚ).rank = Fintype.card (Fin 3) := by
  intro S
  have hcross : Set.IsCrossIntersectingOf {1, 2} (Set.range S) (Set.range S) := by
    rw [Set.isCrossIntersectingOf_range_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [S]; rw [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  have hB : interBoolMatrix S S 2 ℚ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [S]; rw [interBoolMatrix_apply, Matrix.one_apply]; decide)
  have hrow_li : LinearIndependent ℚ (interCardMatrix S S ℚ).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have hS2 : S 2 = {1, 2} := rfl
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.row_apply, interCardMatrix_apply, S, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 h2
    rw [show (![{0, 1}, {0, 2}, {1, 2}] : Fin 3 → Finset (Fin 3)) 2 = {1, 2} from hS2] at h0 h1 h2
    have c0 : (#(({0, 1} : Finset (Fin 3)) ∩ {0, 1}) : ℚ) = 2 := by decide
    have c1 : (#(({0, 1} : Finset (Fin 3)) ∩ {0, 2}) : ℚ) = 1 := by decide
    have c2 : (#(({0, 1} : Finset (Fin 3)) ∩ {1, 2}) : ℚ) = 1 := by decide
    have c3 : (#(({0, 2} : Finset (Fin 3)) ∩ {0, 1}) : ℚ) = 1 := by decide
    have c4 : (#(({0, 2} : Finset (Fin 3)) ∩ {0, 2}) : ℚ) = 2 := by decide
    have c5 : (#(({0, 2} : Finset (Fin 3)) ∩ {1, 2}) : ℚ) = 1 := by decide
    have c6 : (#(({1, 2} : Finset (Fin 3)) ∩ {0, 1}) : ℚ) = 1 := by decide
    have c7 : (#(({1, 2} : Finset (Fin 3)) ∩ {0, 2}) : ℚ) = 1 := by decide
    have c8 : (#(({1, 2} : Finset (Fin 3)) ∩ {1, 2}) : ℚ) = 2 := by decide
    rw [c0, c3, c6] at h0
    rw [c1, c4, c7] at h1
    rw [c2, c5, c8] at h2
    intro i
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
  exact ⟨hcross, hB, hrow_li.rank_matrix⟩

/-- Sharpness of `[NeZero ((b - a : ℕ) : K)]` in
`rank_interBoolMatrix_le_rank_interCardMatrix_add_one`: over `ZMod 2`, taking `a = 0, b = 2` and
disjoint `2`-sets `S 0 = {0, 1}, S 1 = {2, 3}` on `Fin 4` makes `interCardMatrix S S (ZMod 2) = 0`
(rank `0`), whereas `interBoolMatrix S S 2 (ZMod 2) = 1` has rank `2 > 0 + 1`. -/
theorem exists_interBoolMatrix_rank_gt_interCardMatrix_rank_add_one_zmod2 :
    let S : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    Set.IsCrossIntersectingOf {0, 2} (Set.range S) (Set.range S) ∧
      (interCardMatrix S S (ZMod 2)).rank = 0 ∧
      (interBoolMatrix S S 2 (ZMod 2)).rank = 2 ∧
      (interCardMatrix S S (ZMod 2)).rank + 1 < (interBoolMatrix S S 2 (ZMod 2)).rank := by
  intro S
  have hcross : Set.IsCrossIntersectingOf {0, 2} (Set.range S) (Set.range S) := by
    rw [Set.isCrossIntersectingOf_range_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [S]; rw [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  have hM : interCardMatrix S S (ZMod 2) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [S]; rw [interCardMatrix_apply, Matrix.zero_apply]; decide)
  have hB : interBoolMatrix S S 2 (ZMod 2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [S]; rw [interBoolMatrix_apply, Matrix.one_apply]; decide)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hcross, ?_, ?_, ?_⟩
  · rw [hM, Matrix.rank_zero]
  · rw [hB, Matrix.rank_one, Fintype.card_fin]
  · rw [hM, hB, Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin]
    decide

end Witnesses

end Finset
