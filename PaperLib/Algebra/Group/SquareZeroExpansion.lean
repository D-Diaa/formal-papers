/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.Algebra.DualNumber

/-!
# Square-Zero Multilinear Expansions, Repeated-Slot Vanishing, and Binomial Gluing Positivity

This module develops exact combinatorial expansion identities for symmetric multilinear maps that
vanish on repeated inputs, commutative-semiring power expansions of sums of square-zero elements,
and binomial gluing positivity, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Repeated-slot vanishing and scaling criterion**:
   The predicate `MultilinearMap.VanishesOnRepeated` for multilinear maps vanishing on every
   non-injective indexing `T ∘ f`, algebraic and functorial closure rules, the strict fiber-product
   inequality `Finset.prod_image_lt_prod_univ_of_not_injective`, and the rational scaling
   vanishing criterion `MultilinearMap.apply_eq_zero_of_scaling_not_injective`.
2. **Subset evaluation and exact factorial subset expansion**:
   Totalized subset evaluation `MultilinearMap.applySubset` on `m`-element finsets, symmetry
   invariance across enumerations (`MultilinearMap.IsSymmetric.applySubset_eq_apply_of_equiv`),
   the exact factorial subset expansion
   `MultilinearMap.IsSymmetric.evalDiag_sum_of_vanishesOnRepeated`, and top-degree and degree-excess
   specializations (`MultilinearMap.IsSymmetric.evalDiag_sum_of_card_eq`,
   `MultilinearMap.IsSymmetric.evalDiag_sum_eq_zero_of_card_lt`).
3. **Square-zero power expansions and disjoint-block multinomial identities**:
   For elements `x i` satisfying `x i * x i = 0` in a commutative semiring, the exact subset-product
   power formula `Finset.sum_pow_of_sq_eq_zero`, the full-cardinality and vanishing specializations
   (`Finset.sum_pow_card_of_sq_eq_zero`, `Finset.sum_pow_eq_zero_of_card_lt`), and the
   disjoint-block multinomial identities `Finset.block_sum_pow_of_sq_eq_zero` and
   `Finset.block_sum_pow_of_sq_eq_zero_rat`.
4. **Multilinear binomial expansion, gluing positivity, and concrete witnesses**:
   The symmetric multilinear binomial expansion `MultilinearMap.IsSymmetric.evalDiag_add`,
   nonnegativity and strict positivity criteria (`MultilinearMap.IsSymmetric.evalDiag_add_nonneg`,
   `MultilinearMap.IsSymmetric.evalDiag_add_pos`, `add_pow_pos_of_nonneg_of_term_pos`), and
   nontrivial positive and negative witnesses over `DualNumber (DualNumber R)` and `ℚ`.

## Main definitions

* `MultilinearMap.VanishesOnRepeated`: predicate asserting that `B (T ∘ f) = 0` for every
  non-injective indexing `f : ι → κ`.
* `MultilinearMap.applySubset`: totalized subset evaluation of an `m`-multilinear map on
  `m`-element finsets `J : Finset κ` (returning `0` when `J.card ≠ m`).

## Main results

* `Finset.prod_image_lt_prod_univ_of_not_injective`,
  `MultilinearMap.apply_eq_zero_of_scaling_not_injective`,
  `MultilinearMap.vanishesOnRepeated_of_scaling`: strict fiber-product inequality and rational
  scaling criterion for repeated-slot vanishing.
* `MultilinearMap.IsSymmetric.applySubset_eq_apply_of_equiv`,
  `MultilinearMap.IsSymmetric.applySubset_eq_apply_of_image`,
  `MultilinearMap.IsSymmetric.evalDiag_sum_of_vanishesOnRepeated_on`,
  `MultilinearMap.IsSymmetric.evalDiag_sum_of_vanishesOnRepeated`,
  `MultilinearMap.IsSymmetric.evalDiag_sum_of_card_eq`,
  `MultilinearMap.IsSymmetric.evalDiag_sum_eq_zero_of_card_lt`: enumeration invariance and exact
  factorial subset expansion for symmetric multilinear maps.
* `Finset.sum_pow_of_sq_eq_zero`, `Finset.sum_pow_card_of_sq_eq_zero`,
  `Finset.sum_pow_eq_zero_of_card_lt`, `Finset.block_sum_pow_of_sq_eq_zero`,
  `Finset.block_sum_pow_of_sq_eq_zero_rat`: commutative-semiring square-zero power expansions and
  disjoint-block multinomial identities.
* `MultilinearMap.IsSymmetric.evalDiag_add`, `MultilinearMap.IsSymmetric.evalDiag_add_nonneg`,
  `MultilinearMap.IsSymmetric.evalDiag_add_pos`, `add_pow_pos_of_nonneg_of_term_pos`: multilinear
  binomial expansion and binomial gluing positivity criteria.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, `ISBN 3-540-64243-9`.
* N. Bourbaki, *Algebra. II. Chapters 4–7*, Springer-Verlag, Berlin, 1990, `ISBN 3-540-19375-8`.
* S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* D. Ž. Djoković, *A representation theorem for $(X_1 - 1)(X_2 - 1)\dots(X_n - 1)$ and its
  applications*, Ann. Polon. Math. **22** (1969), 189–198, `doi:10.4064/ap-22-2-189-198`.
* M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, 2nd ed.,
  Birkhäuser, Basel, 2009, `doi:10.1007/978-3-7643-8749-5`.

## Tags

multilinear map, symmetric multilinear map, square-zero element, binomial expansion, group
polynomial
-/

public section

section ScalingInequality

open Finset

/-- If `d j > 1` for every `j : κ` and `f : ι → κ` is not injective on a finite domain `ι`, then
the product of `d` over the image of `f` is strictly smaller than the product of `d ∘ f` over all
of `ι`. -/
theorem Finset.prod_image_lt_prod_univ_of_not_injective {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {f : ι → κ} {d : κ → ℕ} (hd : ∀ j, 1 < d j) (hninj : ¬ Function.Injective f) :
    ∏ j ∈ univ.image f, d j < ∏ k : ι, d (f k) := by
  classical
  -- Step 1: Group the product over `ι` fiberwise over `univ.image f`.
  have hfib : ∏ k : ι, d (f k) =
      ∏ j ∈ univ.image f, d j ^ (univ.filter fun k ↦ f k = j).card := by
    rw [← prod_fiberwise_of_maps_to (t := univ.image f)
      (fun k _ ↦ mem_image_of_mem f (mem_univ k)) (fun k ↦ d (f k))]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [prod_congr rfl fun k hk ↦ by rw [(mem_filter.mp hk).2], prod_const]
  rw [hfib]
  -- Step 2: Every fiber has size ≥ 1, and non-injectivity provides a fiber `j₀` of size ≥ 2.
  have hle : ∀ j ∈ univ.image f, d j ≤ d j ^ (univ.filter fun k ↦ f k = j).card := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    have hcard : 1 ≤ (univ.filter fun x ↦ f x = f k).card :=
      card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, rfl⟩⟩
    exact le_self_pow₀ (le_of_lt (hd (f k))) (Nat.one_le_iff_ne_zero.mp hcard)
  have hex : ∃ j₀ ∈ univ.image f, d j₀ < d j₀ ^ (univ.filter fun k ↦ f k = j₀).card := by
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨k₁, k₂, hfeq, hne⟩ := hninj
    refine ⟨f k₁, mem_image_of_mem f (mem_univ k₁), ?_⟩
    have hsub : ({k₁, k₂} : Finset ι) ⊆ univ.filter fun k ↦ f k = f k₁ := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk2
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · rw [mem_singleton.mp hk2]
        exact mem_filter.mpr ⟨mem_univ _, hfeq.symm⟩
    have hcard2 : 2 ≤ (univ.filter fun k ↦ f k = f k₁).card := by
      rw [← card_pair hne]
      exact card_le_card hsub
    exact lt_self_pow₀ (hd (f k₁)) (Nat.lt_of_lt_of_le Nat.one_lt_two hcard2)
  -- Step 3: Split off the strict inequality at `j₀` from the remaining positive factors.
  obtain ⟨j₀, hj₀, hlt⟩ := hex
  rw [← mul_prod_erase _ _ hj₀, ← mul_prod_erase _ _ hj₀]
  have hrest_le : ∏ j ∈ (univ.image f).erase j₀, d j ≤
      ∏ j ∈ (univ.image f).erase j₀, d j ^ (univ.filter fun k ↦ f k = j).card :=
    prod_le_prod fun j hj ↦ hle j (mem_of_mem_erase hj)
  have hrest_pos : 0 < ∏ j ∈ (univ.image f).erase j₀, d j :=
    prod_pos fun j _ ↦ lt_trans Nat.zero_lt_one (hd j)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hrest_pos) (Nat.mul_le_mul_left _ hrest_le)

end ScalingInequality

section VanishesOnRepeated

open Finset

namespace MultilinearMap

section Semiring

variable {R ι κ M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- A multilinear map `B : M^ι → N` vanishes on repeated inputs along a family `T : κ → M` if
`B (T ∘ f) = 0` for every non-injective indexing `f : ι → κ`. -/
@[expose]
def VanishesOnRepeated (B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (T : κ → M) : Prop :=
  ∀ (f : ι → κ), ¬ Function.Injective f → B (T ∘ f) = 0

/-- Explicit definition of `MultilinearMap.VanishesOnRepeated`. -/
theorem vanishesOnRepeated_def (B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (T : κ → M) :
    B.VanishesOnRepeated T = (∀ (f : ι → κ), ¬ Function.Injective f → B (T ∘ f) = 0) := rfl

/-- Characterization of `MultilinearMap.VanishesOnRepeated`. -/
@[simp, grind =]
theorem vanishesOnRepeated_iff {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M} :
    B.VanishesOnRepeated T ↔ ∀ (f : ι → κ), ¬ Function.Injective f → B (T ∘ f) = 0 := Iff.rfl

/-- Applying a multilinear map with repeated-slot vanishing along `T` to any non-injective
indexing `f` yields `0`. -/
theorem VanishesOnRepeated.apply_eq_zero
    {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M}
    (hB : B.VanishesOnRepeated T) {f : ι → κ} (hninj : ¬ Function.Injective f) : B (T ∘ f) = 0 :=
  hB f hninj

/-- Repeated-slot vanishing is preserved under reindexing slots along an equivalence. -/
theorem VanishesOnRepeated.domDomCongr {ι' : Type*}
    {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    {T : κ → M} (hB : B.VanishesOnRepeated T) (e : ι ≃ ι') :
    (B.domDomCongr e).VanishesOnRepeated T := fun f hninj ↦ by
  have hninj' : ¬ Function.Injective (f ∘ e) := fun hinj ↦
    hninj (by simpa [Function.comp_assoc] using hinj.comp e.symm.injective)
  simpa [domDomCongr_apply, Function.comp_def] using hB (f ∘ e) hninj'

/-- Repeated-slot vanishing is preserved under precomposing the family `T` with any map `g`. -/
theorem VanishesOnRepeated.comp {κ' : Type*} {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    {T : κ → M} (hB : B.VanishesOnRepeated T) (g : κ' → κ) :
    B.VanishesOnRepeated (T ∘ g) := fun f hninj ↦ by
  have hninj' : ¬ Function.Injective (g ∘ f) := fun hinj ↦ hninj (Function.Injective.of_comp hinj)
  rw [Function.comp_assoc]
  exact hB (g ∘ f) hninj'

/-- The zero multilinear map vanishes on repeated inputs along any family `T`. -/
theorem VanishesOnRepeated.zero (T : κ → M) :
    (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N).VanishesOnRepeated T := fun _ _ ↦ rfl

/-- The sum of two multilinear maps vanishing on repeated inputs along `T` also vanishes on
repeated inputs along `T`. -/
theorem VanishesOnRepeated.add {B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M}
    (hB₁ : B₁.VanishesOnRepeated T) (hB₂ : B₂.VanishesOnRepeated T) :
    (B₁ + B₂).VanishesOnRepeated T := fun f hninj ↦ by
  simp only [add_apply, hB₁ f hninj, hB₂ f hninj, add_zero]

/-- Commuting scalar multiples preserve repeated-slot vanishing along `T`. -/
theorem VanishesOnRepeated.smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M} (c : S)
    (hB : B.VanishesOnRepeated T) : (c • B).VanishesOnRepeated T := fun f hninj ↦ by
  simp only [smul_apply, hB f hninj, smul_zero]

/-- Finite sums preserve repeated-slot vanishing along `T`. -/
theorem VanishesOnRepeated.sum {α : Type*} (s : Finset α)
    {F : α → MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M}
    (hF : ∀ a ∈ s, (F a).VanishesOnRepeated T) : (∑ a ∈ s, F a).VanishesOnRepeated T := by
  classical
  induction s using Finset.induction with
  | empty => exact VanishesOnRepeated.zero T
  | insert a s has ih =>
    rw [sum_insert has]
    exact (hF a (mem_insert_self a s)).add (ih fun b hb ↦ hF b (mem_insert_of_mem hb))

end Semiring

section GroupOps

variable {R ι κ M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Negation preserves repeated-slot vanishing along `T`. -/
theorem VanishesOnRepeated.neg {B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M}
    (hB : B.VanishesOnRepeated T) : (-B).VanishesOnRepeated T := fun f hninj ↦ by
  simp only [neg_apply, hB f hninj, neg_zero]

/-- Subtraction preserves repeated-slot vanishing along `T`. -/
theorem VanishesOnRepeated.sub {B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} {T : κ → M}
    (hB₁ : B₁.VanishesOnRepeated T) (hB₂ : B₂.VanishesOnRepeated T) :
    (B₁ - B₂).VanishesOnRepeated T := fun f hninj ↦ by
  simp only [sub_apply, hB₁ f hninj, hB₂ f hninj, sub_zero]

/-- **Scaling criterion for repeated-slot vanishing**: in a `ℚ`-module `N`, if `B (T ∘ f)` is
scaled identically by `∏ k, d (f k)` and `∏ j ∈ univ.image f, d j` with all `d j > 1` and `f`
non-injective, then `B (T ∘ f) = 0`. -/
theorem apply_eq_zero_of_scaling_not_injective [Fintype ι] [DecidableEq κ] [Module ℚ N]
    (B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (T : κ → M) {f : ι → κ} {d : κ → ℕ}
    (hd : ∀ j, 1 < d j) (hninj : ¬ Function.Injective f)
    (hscale : (∏ k : ι, d (f k)) • B (T ∘ f) = (∏ j ∈ univ.image f, d j) • B (T ∘ f)) :
    B (T ∘ f) = 0 := by
  have hlt := Finset.prod_image_lt_prod_univ_of_not_injective hd hninj
  have hsub : (((∏ k : ι, d (f k) : ℕ) : ℚ) - ((∏ j ∈ univ.image f, d j : ℕ) : ℚ)) •
      B (T ∘ f) = 0 := by
    rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hscale, sub_self]
  have hne : (((∏ k : ι, d (f k) : ℕ) : ℚ) - ((∏ j ∈ univ.image f, d j : ℕ) : ℚ)) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_gt hlt))
  exact (smul_eq_zero.mp hsub).resolve_left hne

/-- If every evaluation `B (T ∘ f)` in a `ℚ`-module `N` satisfies the scaling identity
`(∏ k, d (f k)) • B (T ∘ f) = (∏ j ∈ univ.image f, d j) • B (T ∘ f)` with `d j > 1`, then `B`
vanishes on repeated inputs along `T`. -/
theorem vanishesOnRepeated_of_scaling [Fintype ι] [DecidableEq κ] [Module ℚ N]
    (B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (T : κ → M) {d : κ → ℕ}
    (hd : ∀ j, 1 < d j)
    (hscale : ∀ f : ι → κ,
      (∏ k : ι, d (f k)) • B (T ∘ f) = (∏ j ∈ univ.image f, d j) • B (T ∘ f)) :
    B.VanishesOnRepeated T :=
  fun f hninj ↦ B.apply_eq_zero_of_scaling_not_injective T hd hninj (hscale f)

end GroupOps

end MultilinearMap

end VanishesOnRepeated

section SubsetExpansion

open Finset

namespace MultilinearMap

section ApplySubset

variable {R κ M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Evaluate an `m`-multilinear map `B : M^m → N` on the elements of a finset `J : Finset κ`
indexed by `T : κ → M` when `J.card = m`, and return `0` when `J.card ≠ m`. For symmetric `B`,
this value is independent of the enumeration of `J`. -/
@[expose]
noncomputable def applySubset {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) (J : Finset κ) : N :=
  if hJ : J.card = m then B (fun k ↦ T ((J.equivFinOfCardEq hJ).symm k)) else 0

/-- Explicit definition of `MultilinearMap.applySubset`. -/
theorem applySubset_def {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) (J : Finset κ) :
    B.applySubset T J =
      if hJ : J.card = m then B (fun k ↦ T ((J.equivFinOfCardEq hJ).symm k)) else 0 := rfl

/-- `MultilinearMap.applySubset` returns `0` whenever `J.card ≠ m`. -/
@[simp, grind =]
theorem applySubset_of_ne {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) {J : Finset κ} (hJ : J.card ≠ m) : B.applySubset T J = 0 := by
  rw [applySubset_def, dite_eq_right_iff.mpr fun h ↦ False.elim (hJ h)]

/-- `MultilinearMap.applySubset` of the zero multilinear map is `0`. -/
@[simp, grind =]
theorem applySubset_zero_map {m : ℕ} (T : κ → M) (J : Finset κ) :
    (0 : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N).applySubset T J = 0 := by
  rw [applySubset_def]
  split_ifs <;> rfl

/-- `MultilinearMap.applySubset` is additive in the multilinear map. -/
@[simp, grind =]
theorem applySubset_add {m : ℕ} (B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) (J : Finset κ) :
    (B₁ + B₂).applySubset T J = B₁.applySubset T J + B₂.applySubset T J := by
  rw [applySubset_def, applySubset_def, applySubset_def]
  split_ifs <;> simp only [add_apply, zero_add]

/-- `MultilinearMap.applySubset` commutes with commuting scalar multiplication. -/
@[simp, grind =]
theorem applySubset_smul {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]
    {m : ℕ} (c : S) (B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N) (T : κ → M)
    (J : Finset κ) :
    (c • B).applySubset T J = c • B.applySubset T J := by
  rw [applySubset_def, applySubset_def]
  split_ifs <;> simp only [smul_apply, smul_zero]

/-- For a symmetric `m`-multilinear map `B`, `B.applySubset T J` agrees with `B (fun k ↦ T (e k))`
for every equivalence `e : Fin m ≃ J`. -/
theorem IsSymmetric.applySubset_eq_apply_of_equiv {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    (T : κ → M) {J : Finset κ} (e : Fin m ≃ J) :
    B.applySubset T J = B (fun k ↦ T (e k)) := by
  have hJ : J.card = m := by simpa using Fintype.card_congr e.symm
  rw [applySubset_def, dite_eq_left_of_eq_true (eq_true hJ)]
  let σ : Equiv.Perm (Fin m) := e.trans (J.equivFinOfCardEq hJ)
  have hcomp : (fun k ↦ T ((J.equivFinOfCardEq hJ).symm k)) ∘ σ = fun k ↦ T (e k) := by
    ext k
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← hcomp, hB.apply_comp]

private noncomputable def equivImageOfInjective {κ : Type*} [DecidableEq κ] {m : ℕ}
    {f : Fin m → κ} (hf : Function.Injective f) : Fin m ≃ univ.image f :=
  Equiv.ofBijective (fun k ↦ ⟨f k, mem_image_of_mem f (mem_univ k)⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact ⟨k, rfl⟩⟩

/-- For a symmetric `m`-multilinear map `B` and an injective indexing `f : Fin m → κ`,
`B.applySubset T (univ.image f) = B (T ∘ f)`. -/
theorem IsSymmetric.applySubset_eq_apply_of_image [DecidableEq κ] {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    (T : κ → M) {f : Fin m → κ} (hf : Function.Injective f) :
    B.applySubset T (univ.image f) = B (T ∘ f) :=
  hB.applySubset_eq_apply_of_equiv T (equivImageOfInjective hf)

private lemma card_injective_image_eq_factorial {κ : Type*} [DecidableEq κ] {m : ℕ}
    {s J : Finset κ} (hsubJ : J ⊆ s) (hcardJ : J.card = m) :
    (((Fintype.piFinset fun _ : Fin m ↦ s).filter Function.Injective).filter
      (fun f ↦ univ.image f = J)).card = m.factorial := by
  have hbij : (((Fintype.piFinset fun _ : Fin m ↦ s).filter Function.Injective).filter
      (fun f ↦ univ.image f = J)).card = (univ : Finset (Equiv.Perm (Fin m))).card :=
    card_bij'
      (fun f hf ↦ (Equiv.ofBijective
        (fun k ↦ (⟨f k, by
          rw [mem_filter] at hf
          rw [← hf.2]
          exact mem_image_of_mem f (mem_univ k)⟩ : J))
        ⟨fun _ _ h ↦ by
          rw [mem_filter, mem_filter] at hf
          exact hf.1.2 (congrArg Subtype.val h),
         fun ⟨_, hy⟩ ↦ by
          rw [mem_filter] at hf
          rw [← hf.2] at hy
          obtain ⟨k, _, rfl⟩ := mem_image.mp hy
          exact ⟨k, rfl⟩⟩).trans (J.equivFinOfCardEq hcardJ))
      (fun σ _ k ↦ ((J.equivFinOfCardEq hcardJ).symm (σ k) : κ))
      (fun _ _ ↦ mem_univ _)
      (fun σ _ ↦ by
        rw [mem_filter, mem_filter, Fintype.mem_piFinset]
        refine ⟨⟨fun k ↦ hsubJ ((J.equivFinOfCardEq hcardJ).symm (σ k)).2,
          fun _ _ h ↦ σ.injective ((J.equivFinOfCardEq hcardJ).symm.injective (Subtype.ext h))⟩,
          ?_⟩
        ext y
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((J.equivFinOfCardEq hcardJ).symm (σ k)).2,
          fun hy ↦ ⟨σ.symm (J.equivFinOfCardEq hcardJ ⟨y, hy⟩), by simp⟩⟩)
      (fun _ _ ↦ by ext k; simp; rfl)
      (fun _ _ ↦ by ext k; simp)
  rw [hbij, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Localized exact factorial subset expansion**: if a symmetric `m`-multilinear map `B` vanishes
on every non-injective tuple taking values in `s`, then
`B.evalDiag (∑ j ∈ s, T j) = m! • ∑ J ∈ s.powersetCard m, B.applySubset T J`. -/
theorem IsSymmetric.evalDiag_sum_of_vanishesOnRepeated_on {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    {T : κ → M} {s : Finset κ}
    (hvan : ∀ f : Fin m → κ, (∀ k, f k ∈ s) → ¬ Function.Injective f → B (T ∘ f) = 0) :
    B.evalDiag (∑ j ∈ s, T j) = m.factorial • ∑ J ∈ s.powersetCard m, B.applySubset T J := by
  classical
  -- Step 1: Expand by multilinearity and drop vanishing non-injective tuples.
  have hexpand : B.evalDiag (∑ j ∈ s, T j) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ s), B (T ∘ f) := by
    simpa [evalDiag_apply, Function.comp_def] using
      B.map_sum_finset (fun (_ : Fin m) j ↦ T j) (fun _ ↦ s)
  have hfilter : ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ s), B (T ∘ f) =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin m ↦ s)).filter Function.Injective, B (T ∘ f) := by
    rw [← sum_filter_add_sum_filter_not (Fintype.piFinset fun _ : Fin m ↦ s) Function.Injective]
    have hzero :
        ∑ f ∈ (Fintype.piFinset (fun _ : Fin m ↦ s)).filter (fun f ↦ ¬ Function.Injective f),
          B (T ∘ f) = 0 := sum_eq_zero fun f hf ↦ by
      rw [mem_filter, Fintype.mem_piFinset] at hf
      exact hvan f hf.1 hf.2
    rw [hzero, add_zero]
  -- Step 2: Group injective tuples fiberwise by their `m`-element image `J ⊆ s`.
  rw [hexpand, hfilter, smul_sum,
    ← sum_fiberwise_of_maps_to (t := s.powersetCard m) (g := fun f ↦ univ.image f)]
  · refine sum_congr rfl fun J hJ ↦ ?_
    obtain ⟨hsubJ, hcardJ⟩ := mem_powersetCard.mp hJ
    have hconst : ∀ f ∈ ((Fintype.piFinset fun _ : Fin m ↦ s).filter Function.Injective).filter
        (fun f ↦ univ.image f = J), B (T ∘ f) = B.applySubset T J := fun f hf ↦ by
      rw [mem_filter, mem_filter] at hf
      rw [← hf.2, hB.applySubset_eq_apply_of_image T hf.1.2]
    -- Step 3: Each fiber is constant equal to `B.applySubset T J` and has cardinality `m!`.
    rw [sum_congr rfl hconst, sum_const, card_injective_image_eq_factorial hsubJ hcardJ]
  · intro f hf
    rw [mem_filter, Fintype.mem_piFinset] at hf
    rw [mem_powersetCard]
    exact ⟨fun _ hy ↦ by obtain ⟨k, _, rfl⟩ := mem_image.mp hy; exact hf.1 k,
      by rw [card_image_of_injective _ hf.2, card_univ, Fintype.card_fin]⟩

/-- **Exact factorial subset expansion**: for a symmetric `m`-multilinear map `B` with
repeated-slot vanishing along `T : κ → M` and any finset `s : Finset κ`,
`B.evalDiag (∑ j ∈ s, T j) = m! • ∑ J ∈ s.powersetCard m, B.applySubset T J`. -/
theorem IsSymmetric.evalDiag_sum_of_vanishesOnRepeated {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    {T : κ → M} (hvan : B.VanishesOnRepeated T) (s : Finset κ) :
    B.evalDiag (∑ j ∈ s, T j) = m.factorial • ∑ J ∈ s.powersetCard m, B.applySubset T J :=
  hB.evalDiag_sum_of_vanishesOnRepeated_on fun f _ hninj ↦ hvan f hninj

/-- Top-degree specialization of `MultilinearMap.IsSymmetric.evalDiag_sum_of_vanishesOnRepeated`:
when `s.card = m`, `B.evalDiag (∑ j ∈ s, T j) = m! • B.applySubset T s`. -/
theorem IsSymmetric.evalDiag_sum_of_card_eq {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    {T : κ → M} (hvan : B.VanishesOnRepeated T) {s : Finset κ} (hs : s.card = m) :
    B.evalDiag (∑ j ∈ s, T j) = m.factorial • B.applySubset T s := by
  subst hs
  rw [hB.evalDiag_sum_of_vanishesOnRepeated hvan s, powersetCard_self, sum_singleton]

/-- Degree-excess vanishing specialization of
`MultilinearMap.IsSymmetric.evalDiag_sum_of_vanishesOnRepeated`: when `s.card < m`,
`B.evalDiag (∑ j ∈ s, T j) = 0`. -/
theorem IsSymmetric.evalDiag_sum_eq_zero_of_card_lt {m : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N} (hB : B.IsSymmetric)
    {T : κ → M} (hvan : B.VanishesOnRepeated T) {s : Finset κ} (hs : s.card < m) :
    B.evalDiag (∑ j ∈ s, T j) = 0 := by
  rw [hB.evalDiag_sum_of_vanishesOnRepeated hvan s, powersetCard_eq_empty.mpr hs, sum_empty,
    smul_zero]

end ApplySubset

section ApplySubsetGroup

variable {R κ M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- `MultilinearMap.applySubset` commutes with negation of multilinear maps. -/
@[simp, grind =]
theorem applySubset_neg {m : ℕ} (B : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) (J : Finset κ) : (-B).applySubset T J = -B.applySubset T J := by
  rw [applySubset_def, applySubset_def]
  split_ifs <;> simp only [neg_apply, neg_zero]

/-- `MultilinearMap.applySubset` commutes with subtraction of multilinear maps. -/
@[simp, grind =]
theorem applySubset_sub {m : ℕ} (B₁ B₂ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ M) N)
    (T : κ → M) (J : Finset κ) :
    (B₁ - B₂).applySubset T J = B₁.applySubset T J - B₂.applySubset T J := by
  rw [applySubset_def, applySubset_def, applySubset_def]
  split_ifs <;> simp only [sub_apply, sub_zero]

end ApplySubsetGroup

end MultilinearMap

end SubsetExpansion

section SquareZeroPowers

open Finset

namespace Finset

/-- **Square-zero power expansion**: in any commutative semiring `A`, if `x i * x i = 0` for all
`i ∈ s`, then `(∑ i ∈ s, x i) ^ m = m! * ∑ J ∈ s.powersetCard m, ∏ j ∈ J, x j`. -/
theorem sum_pow_of_sq_eq_zero {κ A : Type*} [CommSemiring A] (s : Finset κ) (x : κ → A)
    (hx : ∀ i ∈ s, x i * x i = 0) (m : ℕ) :
    (∑ i ∈ s, x i) ^ m = (m.factorial : A) * ∑ J ∈ s.powersetCard m, ∏ j ∈ J, x j := by
  let B : MultilinearMap (RingHom.id A) (fun _ : Fin m ↦ A) A :=
    MultilinearMap.mkPiAlgebra A (Fin m) A
  -- Step 1: Non-injective indexings into `s` vanish because `x (f k₂) * x (f k₂) = 0`.
  have hvan : ∀ f : Fin m → κ, (∀ k, f k ∈ s) → ¬ Function.Injective f → B (x ∘ f) = 0 := by
    intro f hf hninj
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨k₁, k₂, hfeq, hne⟩ := hninj
    have hprod : B (x ∘ f) =
        (x (f k₁) * x (f k₂)) * ∏ k ∈ (univ.erase k₁).erase k₂, x (f k) := by
      change ∏ k : Fin m, x (f k) = _
      rw [← mul_prod_erase univ (fun k ↦ x (f k)) (mem_univ k₁),
        ← mul_prod_erase (univ.erase k₁) (fun k ↦ x (f k))
          (mem_erase.mpr ⟨hne.symm, mem_univ k₂⟩), mul_assoc]
    rw [hprod, hfeq, hx (f k₂) (hf k₂), zero_mul]
  -- Step 2: Apply symmetric factorial subset expansion to `mkPiAlgebra`.
  have hsymm : B.IsSymmetric := MultilinearMap.isSymmetric_mkPiAlgebra
  have hexp := hsymm.evalDiag_sum_of_vanishesOnRepeated_on hvan
  have hlhs : B.evalDiag (∑ i ∈ s, x i) = (∑ i ∈ s, x i) ^ m := by
    simp only [B, MultilinearMap.evalDiag_apply, MultilinearMap.mkPiAlgebra_apply, prod_const,
      card_univ, Fintype.card_fin]
  -- Step 3: Identify `B.applySubset x J` with `∏ j ∈ J, x j` for each `m`-element subset `J`.
  rw [hlhs, nsmul_eq_mul] at hexp
  rw [hexp]
  congr 1
  refine sum_congr rfl fun J hJ ↦ ?_
  have hcard : J.card = m := (mem_powersetCard.mp hJ).2
  rw [MultilinearMap.applySubset_def, dite_eq_left_of_eq_true (eq_true hcard)]
  change ∏ k : Fin m, x ((J.equivFinOfCardEq hcard).symm k) = ∏ j ∈ J, x j
  rw [Fintype.prod_equiv (J.equivFinOfCardEq hcard).symm
    (fun k ↦ x ((J.equivFinOfCardEq hcard).symm k)) (fun j : J ↦ x j.1) (fun _ ↦ rfl)]
  exact prod_coe_sort J x

/-- Top-degree square-zero power formula: if `x i * x i = 0` for all `i ∈ s`, then
`(∑ i ∈ s, x i) ^ s.card = s.card! * ∏ j ∈ s, x j`. -/
theorem sum_pow_card_of_sq_eq_zero {κ A : Type*} [CommSemiring A] (s : Finset κ) (x : κ → A)
    (hx : ∀ i ∈ s, x i * x i = 0) :
    (∑ i ∈ s, x i) ^ s.card = (s.card.factorial : A) * ∏ j ∈ s, x j := by
  rw [sum_pow_of_sq_eq_zero s x hx s.card, powersetCard_self, sum_singleton]

/-- Degree-excess vanishing for sums of square-zero elements: if `x i * x i = 0` for all `i ∈ s`
and `s.card < m`, then `(∑ i ∈ s, x i) ^ m = 0`. -/
theorem sum_pow_eq_zero_of_card_lt {κ A : Type*} [CommSemiring A] {s : Finset κ} {m : ℕ}
    (hcard : s.card < m) (x : κ → A) (hx : ∀ i ∈ s, x i * x i = 0) :
    (∑ i ∈ s, x i) ^ m = 0 := by
  rw [sum_pow_of_sq_eq_zero s x hx m, powersetCard_eq_empty.mpr hcard, sum_empty, mul_zero]

/-- **Disjoint-block square-zero multinomial identity**: for pairwise disjoint finsets
`E : Fin l → Finset κ` and elements `x : κ → A` satisfying `x j * x j = 0` on every block `E i`,
`(∏ i, (E i).card!) * (∑ i, ∑ j ∈ E i, x j) ^ (∑ i, (E i).card) =
  (∑ i, (E i).card)! * ∏ i, (∑ j ∈ E i, x j) ^ (E i).card`. -/
theorem block_sum_pow_of_sq_eq_zero {κ A : Type*} [CommSemiring A] {l : ℕ}
    (E : Fin l → Finset κ) (hdisj : Pairwise (Function.onFun Disjoint E))
    (x : κ → A) (hx : ∀ i : Fin l, ∀ j ∈ E i, x j * x j = 0) :
    ((∏ i : Fin l, ((E i).card).factorial : ℕ) : A) *
        (∑ i : Fin l, ∑ j ∈ E i, x j) ^ (∑ i : Fin l, (E i).card) =
      (((∑ i : Fin l, (E i).card).factorial : ℕ) : A) *
        ∏ i : Fin l, (∑ j ∈ E i, x j) ^ (E i).card := by
  let U : Finset κ := univ.disjiUnion E (fun _ _ _ _ h ↦ hdisj h)
  have hxU : ∀ j ∈ U, x j * x j = 0 := fun j hj ↦ by
    obtain ⟨i, _, hji⟩ := mem_disjiUnion.mp hj
    exact hx i j hji
  have htotal : (∑ i : Fin l, ∑ j ∈ E i, x j) ^ (∑ i : Fin l, (E i).card) =
      (((∑ i : Fin l, (E i).card).factorial : ℕ) : A) * ∏ i : Fin l, ∏ j ∈ E i, x j := by
    rw [← sum_disjiUnion univ E _, ← card_disjiUnion univ E _, ← prod_disjiUnion univ E _]
    exact sum_pow_card_of_sq_eq_zero U x hxU
  have hblocks : ∏ i : Fin l, (∑ j ∈ E i, x j) ^ (E i).card =
      ((∏ i : Fin l, ((E i).card).factorial : ℕ) : A) * ∏ i : Fin l, ∏ j ∈ E i, x j := by
    rw [prod_congr rfl fun i _ ↦ sum_pow_card_of_sq_eq_zero (E i) x (hx i), prod_mul_distrib,
      Nat.cast_prod]
  rw [htotal, hblocks, ← mul_assoc, ← mul_assoc,
    mul_comm ((∏ i : Fin l, ((E i).card).factorial : ℕ) : A)]

/-- Rational multinomial form of `Finset.block_sum_pow_of_sq_eq_zero` in any commutative
`ℚ`-algebra `A`. -/
theorem block_sum_pow_of_sq_eq_zero_rat {κ A : Type*} [CommRing A] [Algebra ℚ A] {l : ℕ}
    (E : Fin l → Finset κ) (hdisj : Pairwise (Function.onFun Disjoint E))
    (x : κ → A) (hx : ∀ i : Fin l, ∀ j ∈ E i, x j * x j = 0) :
    (∑ i : Fin l, ∑ j ∈ E i, x j) ^ (∑ i : Fin l, (E i).card) =
      ((((∑ i : Fin l, (E i).card).factorial : ℕ) : ℚ) /
          ((∏ i : Fin l, ((E i).card).factorial : ℕ) : ℚ)) •
        ∏ i : Fin l, (∑ j ∈ E i, x j) ^ (E i).card := by
  set d : ℕ := ∏ i : Fin l, ((E i).card).factorial
  set n : ℕ := ∑ i : Fin l, (E i).card
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (E i).card)
  have hsmul : (d : ℚ) • (∑ i : Fin l, ∑ j ∈ E i, x j) ^ n =
      (n.factorial : ℚ) • ∏ i : Fin l, (∑ j ∈ E i, x j) ^ (E i).card := by
    simpa [d, n, Algebra.smul_def, map_natCast] using block_sum_pow_of_sq_eq_zero E hdisj x hx
  rw [← inv_smul_smul₀ hd0 ((∑ i : Fin l, ∑ j ∈ E i, x j) ^ n), hsmul, smul_smul, div_eq_inv_mul]

end Finset

end SquareZeroPowers

section BinomialGluingPositivity

open Finset

namespace MultilinearMap

private lemma exists_perm_mem_iff_lt_card {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, σ k ∈ S ↔ k.1 < S.card := by
  classical
  let I : Finset (Fin n) := univ.filter fun k : Fin n ↦ k.1 < S.card
  have hcardS : S.card ≤ n := by simpa [Fintype.card_fin] using S.card_le_univ
  have hcardI : I.card = S.card := by
    have hbij : I.card = (univ : Finset (Fin S.card)).card :=
      card_bij' (fun k hk ↦ ⟨k.1, (mem_filter.mp hk).2⟩)
        (fun i _ ↦ ⟨i.1, lt_of_lt_of_le i.2 hcardS⟩)
        (fun _ _ ↦ mem_univ _) (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩)
        (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)
    simpa using hbij
  have hcardIc : Iᶜ.card = Sᶜ.card := by rw [card_compl, card_compl, hcardI]
  let e₁ : {k : Fin n // k ∈ I} ≃ {k : Fin n // k ∈ S} :=
    (I.equivFinOfCardEq hcardI).trans (S.equivFinOfCardEq rfl).symm
  let e₂ : {k : Fin n // k ∉ I} ≃ {k : Fin n // k ∉ S} :=
    ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans
      ((Iᶜ.equivFinOfCardEq hcardIc).trans (Sᶜ.equivFinOfCardEq rfl).symm)).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ I)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, fun k ↦ ?_⟩
  by_cases hk : k ∈ I
  · exact ⟨fun _ ↦ (mem_filter.mp hk).2, fun _ ↦ by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hk]⟩
  · have hknlt : ¬ k.1 < S.card := fun h ↦ hk (mem_filter.mpr ⟨mem_univ k, h⟩)
    have hnmem : σ k ∉ S := by
      simpa [σ, Equiv.sumCompl_symm_apply_of_neg hk] using (e₂ ⟨k, hk⟩).2
    exact ⟨fun h ↦ False.elim (hnmem h), fun h ↦ False.elim (hknlt h)⟩

/-- **Symmetric multilinear binomial expansion**: for any symmetric `n`-multilinear map
`B : M^n → N` and elements `x, y : M`, `B.evalDiag (x + y)` expands as
`∑ j ∈ Finset.range (n + 1), n.choose j • B (fun k ↦ if k.1 < j then x else y)`. -/
theorem IsSymmetric.evalDiag_add {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) N} (hB : B.IsSymmetric) (x y : M) :
    B.evalDiag (x + y) =
      ∑ j ∈ Finset.range (n + 1), n.choose j • B (fun k : Fin n ↦ if k.1 < j then x else y) := by
  -- Step 1: Expand `B.evalDiag (x + y)` over `Bool`-valued tuples and reindex to subsets `S`.
  have hbool : x + y = ∑ b : Bool, if b then x else y := by simp
  have hexpand : B.evalDiag (x + y) = ∑ f : Fin n → Bool, B (fun k ↦ if f k then x else y) := by
    rw [evalDiag_apply, hbool, B.map_sum_finset (fun (_ : Fin n) (b : Bool) ↦ if b then x else y)
      (fun _ ↦ (univ : Finset Bool)), Fintype.piFinset_univ]
  have hsets : ∑ f : Fin n → Bool, B (fun k ↦ if f k then x else y) =
      ∑ S : Finset (Fin n), B (fun k ↦ if k ∈ S then x else y) :=
    sum_bij' (fun f _ ↦ univ.filter fun k ↦ f k = true) (fun S _ k ↦ decide (k ∈ S))
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
      (fun _ _ ↦ by ext k; simp) (fun _ _ ↦ by ext k; simp)
      (fun _ _ ↦ by congr 1; ext k; simp)
  -- Step 2: By symmetry, each subset term depends only on `S.card`.
  have hperm : ∀ S : Finset (Fin n),
      B (fun k ↦ if k ∈ S then x else y) = B (fun k : Fin n ↦ if k.1 < S.card then x else y) := by
    intro S
    obtain ⟨σ, hσ⟩ := exists_perm_mem_iff_lt_card S
    have hcomp : (fun k ↦ if k ∈ S then x else y) ∘ σ =
        fun k : Fin n ↦ if k.1 < S.card then x else y := by
      ext k
      simp [hσ k]
    rw [← hB.apply_comp σ, hcomp]
  -- Step 3: Group subsets fiberwise by cardinality `j ≤ n` to obtain `n.choose j` multiplicity.
  rw [hexpand, hsets, sum_congr rfl fun S _ ↦ hperm S, ← sum_fiberwise_of_maps_to
    (t := Finset.range (n + 1)) (g := Finset.card) (fun S _ ↦ by
      rw [mem_range, Nat.lt_succ_iff]
      simpa [Fintype.card_fin] using S.card_le_univ)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2], sum_const]
  have hfilt : (univ.filter (fun S : Finset (Fin n) ↦ S.card = j)) =
      (univ : Finset (Fin n)).powersetCard j := by ext S; simp
  rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin]

/-- Nonnegativity criterion for the diagonal of a symmetric `n`-multilinear map on a sum `x + y`:
if all mixed evaluations `B (fun k ↦ if k.1 < j then x else y)` for `j ≤ n` are nonnegative, then
`0 ≤ B.evalDiag (x + y)`. -/
theorem IsSymmetric.evalDiag_add_nonneg {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N]
    [Module R M] [Module R N] {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) N} (hB : B.IsSymmetric) {x y : M}
    (hnonneg : ∀ j ≤ n, 0 ≤ B (fun k : Fin n ↦ if k.1 < j then x else y)) :
    0 ≤ B.evalDiag (x + y) := by
  rw [hB.evalDiag_add x y]
  exact sum_nonneg fun j hj ↦ nsmul_nonneg (hnonneg j (Nat.lt_succ_iff.mp (mem_range.mp hj))) _

/-- **Multilinear binomial gluing positivity**: for a symmetric `n`-multilinear map `B` into an
ordered cancellative additive commutative monoid `N`, if all mixed evaluations
`B (fun k ↦ if k.1 < j then x else y)` for `j ≤ n` are nonnegative and at least one mixed
evaluation at `j₀ ≤ n` is strictly positive, then `0 < B.evalDiag (x + y)`. -/
theorem IsSymmetric.evalDiag_add_pos {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
    [Module R M] [Module R N] {n : ℕ}
    {B : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) N} (hB : B.IsSymmetric) {x y : M}
    (hnonneg : ∀ j ≤ n, 0 ≤ B (fun k : Fin n ↦ if k.1 < j then x else y))
    {j₀ : ℕ} (hj₀ : j₀ ≤ n)
    (hpos : 0 < B (fun k : Fin n ↦ if k.1 < j₀ then x else y)) :
    0 < B.evalDiag (x + y) := by
  rw [hB.evalDiag_add x y]
  refine sum_pos' (fun j hj ↦ nsmul_nonneg (hnonneg j (Nat.lt_succ_iff.mp (mem_range.mp hj))) _)
    ⟨j₀, mem_range.mpr (Nat.lt_succ_of_le hj₀), nsmul_pos hpos (Nat.choose_pos hj₀).ne'⟩

end MultilinearMap

/-- **Binomial gluing positivity in commutative semirings**: if `0 ≤ a ^ j * b ^ (n - j)` for all
`j ≤ n` and `0 < a ^ j₀ * b ^ (n - j₀)` for some `j₀ ≤ n`, then `0 < (a + b) ^ n`. -/
theorem add_pow_pos_of_nonneg_of_term_pos {A : Type*} [CommSemiring A] [PartialOrder A]
    [IsOrderedCancelAddMonoid A] {a b : A} {n : ℕ}
    (hnonneg : ∀ j ≤ n, 0 ≤ a ^ j * b ^ (n - j))
    {j₀ : ℕ} (hj₀ : j₀ ≤ n) (hpos : 0 < a ^ j₀ * b ^ (n - j₀)) :
    0 < (a + b) ^ n := by
  rw [add_pow]
  refine sum_pos' (fun j hj ↦ ?_) ⟨j₀, mem_range.mpr (Nat.lt_succ_of_le hj₀), ?_⟩
  · rw [← nsmul_eq_mul']
    exact nsmul_nonneg (hnonneg j (Nat.lt_succ_iff.mp (mem_range.mp hj))) _
  · rw [← nsmul_eq_mul']
    exact nsmul_pos hpos (Nat.choose_pos hj₀).ne'

end BinomialGluingPositivity

section Witnesses

open Finset

namespace MultilinearMap

/-- Positive witness for `MultilinearMap.VanishesOnRepeated`: over any commutative semiring `R`,
the `2`-fold multiplication map on `DualNumber (DualNumber R)` vanishes on repeated entries along
the two square-zero generators `![TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps]`. -/
theorem vanishesOnRepeated_mkPiAlgebra_dualNumber (R : Type*) [CommSemiring R] :
    (MultilinearMap.mkPiAlgebra (DualNumber (DualNumber R)) (Fin 2)
      (DualNumber (DualNumber R))).VanishesOnRepeated
        (![TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps] :
          Fin 2 → DualNumber (DualNumber R)) := by
  intro f hninj
  have heq : f 0 = f 1 := by
    by_contra hne
    apply hninj
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · rfl
  simp only [mkPiAlgebra_apply, Function.comp_apply, Fin.prod_univ_two, heq]
  generalize f 1 = i
  fin_cases i
  · simp [← TrivSqZeroExt.inl_mul]
  · simp

/-- Negative witness for `MultilinearMap.VanishesOnRepeated`: over any nontrivial commutative
semiring `R`, the `2`-fold multiplication map on `R` does not vanish on repeated entries along the
constant family `fun _ : Fin 2 ↦ (1 : R)`. -/
theorem not_vanishesOnRepeated_mkPiAlgebra_const_one (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ (MultilinearMap.mkPiAlgebra R (Fin 2) R).VanishesOnRepeated (fun _ : Fin 2 ↦ (1 : R)) := by
  intro hvan
  have hninj : ¬ Function.Injective (fun _ : Fin 2 ↦ (0 : Fin 2)) := fun hinj ↦
    Fin.zero_ne_one (hinj rfl)
  have h0 := hvan (fun _ : Fin 2 ↦ (0 : Fin 2)) hninj
  simp only [mkPiAlgebra_apply, Function.comp_apply, Fin.prod_univ_two, mul_one,
    one_ne_zero] at h0

/-- Active witness for `MultilinearMap.IsSymmetric.evalDiag_add_pos` on `ℚ` with a single strictly
positive mixed evaluation (`x = 1`, `y = 0`, `n = 2`, `j₀ = 2`). -/
theorem evalDiag_add_pos_rat_witness :
    0 < (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).evalDiag ((1 : ℚ) + 0) := by
  refine (MultilinearMap.isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 2)).evalDiag_add_pos
    (j₀ := 2) (fun j hj ↦ ?_) le_rfl (by simp [Fin.prod_univ_two])
  match j with
  | 0 => simp
  | 1 => simp [Fin.prod_univ_two]
  | 2 => simp
  | j + 3 => omega

end MultilinearMap

/-- Active nontrivial witness for `Finset.sum_pow_card_of_sq_eq_zero` on
`DualNumber (DualNumber ℚ)`: the square of the sum of the two commuting square-zero generators
equals `2` times their nonzero product. -/
theorem Finset.sum_pow_card_dualNumber_witness :
    let x : Fin 2 → DualNumber (DualNumber ℚ) := ![TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps]
    (∑ i : Fin 2, x i) ^ 2 = (2 : DualNumber (DualNumber ℚ)) * (x 0 * x 1) ∧
      (∑ i : Fin 2, x i) ^ 2 ≠ 0 := by
  intro x
  have hsq : ∀ i ∈ (univ : Finset (Fin 2)), x i * x i = 0 := by
    intro i _
    fin_cases i
    · simp [x, ← TrivSqZeroExt.inl_mul]
    · simp [x]
  have hpow : (∑ i : Fin 2, x i) ^ 2 = (2 : DualNumber (DualNumber ℚ)) * (x 0 * x 1) := by
    simpa [Fin.prod_univ_two] using sum_pow_card_of_sq_eq_zero univ x hsq
  refine ⟨hpow, ?_⟩
  intro hzero
  rw [hpow] at hzero
  have h2 : (2 : DualNumber (DualNumber ℚ)) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2] at hzero
  have hsnd := congrArg
    (fun z : DualNumber (DualNumber ℚ) ↦ TrivSqZeroExt.snd (TrivSqZeroExt.snd z)) hzero
  simp [x] at hsnd

end Witnesses
