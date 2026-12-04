module

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Combinatorics.Additive.RuzsaGenus
public import PaperLib.Combinatorics.Additive.Sidon

import Mathlib.Tactic.Positivity

/-!
# Linear-Equation Avoidance Over Modules and Finite Fields

This module develops general infrastructure for avoiding nontrivial solutions to single linear
equations and finite families of linear equations over modules and finite fields, coordinate
flattening, zero-block extended product constructions, bridges to cap sets and integer Ruzsa-genus
equations, a concrete Sidon product counterexample, and the open conjecture of Hametner and Tyrrell
on beating product constructions for nondegenerate genus-one families over finite fields:

1. **Single linear equations over modules (`IsTranslationInvariantForm`, `IsGenusOneForm`,
   `IsFormFree`)**: translation invariance (`∑ i, c i = 0`), Ruzsa's genus-one condition over
   additive commutative monoids, nonvanishing of individual coefficients (`s ≥ 2`) and pairwise
   coefficient sums (`s ≥ 3`), avoidance of nonconstant solutions in `R`-modules, and permanence
   under translations, injective linear maps, linear equivalences, injective affine maps, binary
   products, and finite Cartesian products.
2. **Coordinate-flattening equivalences and zero-block extended products
   (`finTwoMulLinearEquiv`, `finBlockLinearEquiv`, `finBlockRightLinearEquiv`, `zeroBlockSlice`,
   `zeroBlockUnion`)**: canonical `R`-linear coordinate flattenings between product/block spaces
   and flat `Fin`-indexed spaces, together with zero-block slices `A₁^{j-1} × {0} × A₂^{r-j}`,
   their cardinalities `N ^ (r - 1)`, pairwise disjointness when `0 ∉ A₁` and `0 ∉ A₂`, slice
   freeness, and union cardinality `r * N ^ (r - 1)`.
3. **Bridges to cap sets, integer equations, and the Sidon product counterexample**:
   characterization of cap sets in `Fin n → ZMod 3` via `IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3))`,
   `ThreeAPFree`, and `addRothNumber`, exact bridges to `Additive.IsGenusOneEq` and
   `Additive.AvoidsLinearEq` over `ℤ`, non-genus-one witness `![1, 1, -1, -1] : Fin 4 → ℤ`, and
   failure of direct-product permanence for `Set.IsAddSidon` on `({0, 1} : Set (ZMod 3))`.
4. **Finite families of linear equations and beating product bounds (`IsTranslationInvariantFamily`,
   `IsGenusOneFamily`, `IsNondegenerateFamily`, `IsFamilyFree`, `HametnerTyrrellConjectureAt`,
   `HametnerTyrrellConjecture`)**: finite families of linear forms, permanence properties,
   characterization of degeneracy via `C`-freeness of `Finset.univ`, automatic nondegeneracy of
   single genus-one equations in `s ≥ 3` variables over commutative rings, the canonical open
   conjecture `HametnerTyrrellConjecture`, base-sign and root-rate equivalences, and sharpness of
   the nondegeneracy hypothesis.

## Main declarations

* `Additive.IsTranslationInvariantForm`, `Additive.IsGenusOneForm`, `Additive.IsFormFree`:
  translation invariance, genus-one condition, and form-freeness over modules.
* `Additive.IsGenusOneForm.coeff_ne_zero`, `Additive.IsGenusOneForm.add_coeff_ne_zero`,
  `Additive.isFormFree_map_addRight_iff`, `Additive.isFormFree_map_linearMap_iff`,
  `Additive.isFormFree_map_linearEquiv_iff`, `Additive.IsFormFree.product`,
  `Additive.IsFormFree.piFinset`: coefficient nonvanishing and permanence laws.
* `Additive.finTwoMulLinearEquiv`, `Additive.finBlockLinearEquiv`,
  `Additive.finBlockRightLinearEquiv`: coordinate-flattening `R`-linear equivalences.
* `Additive.zeroBlockSlice`, `Additive.zeroBlockUnion`, `Additive.card_zeroBlockSlice`,
  `Additive.disjoint_zeroBlockSlice`, `Additive.IsFormFree.zeroBlockSlice`,
  `Additive.card_zeroBlockUnion`: zero-block extended product slices and their disjoint union.
* `Additive.isGenusOneForm_ones_zmod_three`, `Additive.isFormFree_ones_zmod_three_iff`,
  `Finset.isCapSet_iff_threeAPFree_coe`, `Finset.IsCapSet.card_le_addRothNumber_univ`,
  `Finset.addRothNumber_univ_zmod_three_spec`, `Additive.isGenusOneForm_int_iff`,
  `Additive.isFormFree_int_iff`, `Additive.isTranslationInvariantForm_sidon_int`,
  `Additive.not_isGenusOneForm_sidon_int`, `Additive.isAddSidon_zero_one_zmod_three`,
  `Additive.not_isAddSidon_prod_zero_one_zmod_three`: bridges and Sidon product counterexample.
* `Additive.IsTranslationInvariantFamily`, `Additive.IsGenusOneFamily`,
  `Additive.IsNondegenerateFamily`, `Additive.IsFamilyFree`,
  `Additive.isFamilyFree_univ_iff_not_isNondegenerateFamily`,
  `Additive.IsGenusOneForm.isNondegenerateFamily_singleton`: finite families and degeneracy theory.
* `Additive.HametnerTyrrellConjectureAt`, `Additive.HametnerTyrrellConjecture`,
  `Additive.hametnerTyrrellConjectureAt_iff_nonneg`,
  `Additive.hametnerTyrrellConjecture_iff_nonneg`,
  `Additive.hametnerTyrrellConjectureAt_iff_rpow`,
  `Additive.not_exists_familyFree_card_gt_pow_of_not_isNondegenerateFamily`: open conjecture on
  beating product constructions for genus-one families, equivalent formulations, and sharpness.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive

/-! ### 1. Single Linear Equations Over Modules -/

section SingleForm

/-- A linear form with coefficient tuple `c : Fin s → R` in an additive commutative monoid `R` is
*translation-invariant* if `∑ i : Fin s, c i = 0`. -/
def IsTranslationInvariantForm {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) : Prop :=
  ∑ i : Fin s, c i = 0

theorem isTranslationInvariantForm_def {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) :
    IsTranslationInvariantForm c = (∑ i : Fin s, c i = 0) :=
  rfl

@[simp, grind =]
theorem isTranslationInvariantForm_iff {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) :
    IsTranslationInvariantForm c ↔ ∑ i : Fin s, c i = 0 :=
  Iff.rfl

/-- Following Ruzsa (1993) over `ℤ` and Mimura–Tokushige (2021) over finite fields, a linear form
with coefficients `c : Fin s → R` has *genus one* if `∑ i : Fin s, c i = 0` and no nonempty proper
subset `I ⊂ Finset.univ` has vanishing coefficient sum `∑ i ∈ I, c i = 0`. -/
def IsGenusOneForm {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) : Prop :=
  (∑ i : Fin s, c i = 0) ∧
    ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, c i ≠ 0

theorem isGenusOneForm_def {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) :
    IsGenusOneForm c =
      ((∑ i : Fin s, c i = 0) ∧
        ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, c i ≠ 0) :=
  rfl

@[simp, grind =]
theorem isGenusOneForm_iff {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) :
    IsGenusOneForm c ↔
      (∑ i : Fin s, c i = 0) ∧
        ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, c i ≠ 0 :=
  Iff.rfl

/-- Every genus-one linear form is translation-invariant. -/
theorem IsGenusOneForm.isTranslationInvariantForm {s : ℕ} {R : Type*} [AddCommMonoid R]
    {c : Fin s → R} (hc : IsGenusOneForm c) : IsTranslationInvariantForm c :=
  hc.1

/-- For a genus-one form `c`, every nonempty proper subset `I` has nonzero coefficient sum. -/
theorem IsGenusOneForm.sum_ne_zero {s : ℕ} {R : Type*} [AddCommMonoid R] {c : Fin s → R}
    (hc : IsGenusOneForm c) {I : Finset (Fin s)} (hI : I.Nonempty) (hIu : I ≠ Finset.univ) :
    ∑ i ∈ I, c i ≠ 0 :=
  hc.2 I hI hIu

/-- For a genus-one form `c : Fin s → R`, every nonempty subset `I` of cardinality `#I < s` has
nonzero coefficient sum. -/
theorem IsGenusOneForm.sum_ne_zero_of_card_lt {s : ℕ} {R : Type*} [AddCommMonoid R]
    {c : Fin s → R} (hc : IsGenusOneForm c) {I : Finset (Fin s)} (hI : I.Nonempty)
    (hcard : #I < s) : ∑ i ∈ I, c i ≠ 0 := by
  refine hc.sum_ne_zero hI fun hIu ↦ ?_
  rw [hIu, Finset.card_univ, Fintype.card_fin] at hcard
  exact lt_irrefl s hcard

/-- For a genus-one form `c : Fin s → R` in `s ≥ 2` variables, every coefficient `c i` is
nonzero. -/
theorem IsGenusOneForm.coeff_ne_zero {s : ℕ} {R : Type*} [AddCommMonoid R] {c : Fin s → R}
    (hc : IsGenusOneForm c) (hs : 2 ≤ s) (i : Fin s) : c i ≠ 0 := by
  simpa using hc.sum_ne_zero_of_card_lt (Finset.singleton_nonempty i) (by simp; omega)

/-- For a genus-one form `c : Fin s → R` in `s ≥ 3` variables, `c ℓ + c m ≠ 0` for all distinct
indices `ℓ ≠ m`. -/
theorem IsGenusOneForm.add_coeff_ne_zero {s : ℕ} {R : Type*} [AddCommMonoid R] {c : Fin s → R}
    (hc : IsGenusOneForm c) (hs : 3 ≤ s) {ℓ m : Fin s} (hℓm : ℓ ≠ m) : c ℓ + c m ≠ 0 := by
  have hcard : #({ℓ, m} : Finset (Fin s)) < s := by
    rw [Finset.card_pair hℓm]
    omega
  simpa [Finset.sum_pair hℓm] using
    hc.sum_ne_zero_of_card_lt (Finset.insert_nonempty ℓ {m}) hcard

/-- A finite subset `A` of an `R`-module `M` is *`c`-free* (`IsFormFree c A`) if every solution
`x : Fin s → M` in `A` to `∑ i : Fin s, c i • x i = 0` is constant (`∀ i j, x i = x j`). -/
def IsFormFree {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : Fin s → R) (A : Finset M) : Prop :=
  ∀ x : Fin s → M, (∀ i, x i ∈ A) → ∑ i : Fin s, c i • x i = 0 → ∀ i j, x i = x j

theorem isFormFree_def {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : Fin s → R) (A : Finset M) :
    IsFormFree c A =
      (∀ x : Fin s → M, (∀ i, x i ∈ A) → ∑ i : Fin s, c i • x i = 0 → ∀ i j, x i = x j) :=
  rfl

@[simp, grind =]
theorem isFormFree_iff {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : Fin s → R) (A : Finset M) :
    IsFormFree c A ↔
      ∀ x : Fin s → M, (∀ i, x i ∈ A) → ∑ i : Fin s, c i • x i = 0 → ∀ i j, x i = x j :=
  Iff.rfl

/-- Every subset of a `c`-free set is `c`-free. -/
theorem IsFormFree.subset {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {c : Fin s → R} {A B : Finset M} (hB : IsFormFree c B) (hAB : A ⊆ B) : IsFormFree c A :=
  fun x hx hsum ↦ hB x (fun i ↦ hAB (hx i)) hsum

/-- The empty finset is `c`-free for every coefficient tuple `c`. -/
theorem isFormFree_empty {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : Fin s → R) : IsFormFree c (∅ : Finset M) :=
  fun x hx _ i _ ↦ absurd (hx i) (Finset.notMem_empty (x i))

/-- Every singleton finset `{a}` is `c`-free. -/
theorem isFormFree_singleton {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : Fin s → R) (a : M) : IsFormFree c ({a} : Finset M) := by
  intro x hx _ i j
  rw [Finset.mem_singleton.mp (hx i), Finset.mem_singleton.mp (hx j)]

/-- Every finset of cardinality at most `1` is `c`-free. -/
theorem isFormFree_of_card_le_one {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Finset M} (hA : #A ≤ 1) (c : Fin s → R) : IsFormFree c A :=
  fun x hx _ i j ↦ Finset.card_le_one.mp hA (x i) (hx i) (x j) (hx j)

/-- Every finset is `c`-free for any form `c : Fin s → R` in at most `1` variable (`s ≤ 1`). -/
theorem isFormFree_of_le_one {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (hs : s ≤ 1) (c : Fin s → R) (A : Finset M) : IsFormFree c A :=
  fun x _ _ i j ↦ congrArg x (Fin.ext (by omega))

end SingleForm

section Permanence

/-- Right translation by `v : M` preserves `IsFormFree c` whenever `c` is translation-invariant. -/
theorem IsFormFree.map_addRight {s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {c : Fin s → R} (hc : IsTranslationInvariantForm c) {A : Finset M} (hA : IsFormFree c A)
    (v : M) : IsFormFree c (A.map (Equiv.addRight v).toEmbedding) := by
  intro y hy hsum i j
  have hx : ∀ k, y k - v ∈ A := fun k ↦ by
    rcases Finset.mem_map.mp (hy k) with ⟨a, ha, hay⟩
    rw [← hay]
    simpa using ha
  have hsum' : ∑ k : Fin s, c k • (y k - v) = 0 := by
    have h1 : ∑ k : Fin s, c k • (y k - v) =
        (∑ k : Fin s, c k • y k) - (∑ k : Fin s, c k) • v := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h1, hsum, hc, zero_smul, sub_zero]
  exact sub_left_inj.mp (hA (fun k ↦ y k - v) hx hsum' i j)

/-- A translate `A.map (Equiv.addRight v).toEmbedding` is `c`-free if and only if `A` is `c`-free,
provided `c` is translation-invariant. -/
theorem isFormFree_map_addRight_iff {s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {c : Fin s → R} (hc : IsTranslationInvariantForm c) (A : Finset M) (v : M) :
    IsFormFree c (A.map (Equiv.addRight v).toEmbedding) ↔ IsFormFree c A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addRight hc v⟩
  have heq : (A.map (Equiv.addRight v).toEmbedding).map (Equiv.addRight (-v)).toEmbedding = A := by
    ext x
    simp
  rw [← heq]
  exact h.map_addRight hc (-v)

/-- Image under `(· + v)` preserves `IsFormFree c` when `c` is translation-invariant. -/
theorem IsFormFree.image_add_right {s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [DecidableEq M] {c : Fin s → R} (hc : IsTranslationInvariantForm c) {A : Finset M}
    (hA : IsFormFree c A) (v : M) : IsFormFree c (A.image (· + v)) := by
  have heq : A.image (· + v) = A.map (Equiv.addRight v).toEmbedding := by
    ext x
    simp [Equiv.addRight]
  rw [heq]
  exact hA.map_addRight hc v

/-- `A.image (· + v)` is `c`-free if and only if `A` is `c`-free, provided `c` is
translation-invariant. -/
theorem isFormFree_image_add_right_iff {s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [DecidableEq M] {c : Fin s → R} (hc : IsTranslationInvariantForm c)
    (A : Finset M) (v : M) :
    IsFormFree c (A.image (· + v)) ↔ IsFormFree c A := by
  have heq : A.image (· + v) = A.map (Equiv.addRight v).toEmbedding := by
    ext x
    simp [Equiv.addRight]
  rw [heq, isFormFree_map_addRight_iff hc]

/-- Mapping a finset through an injective `R`-linear map `f : M →ₗ[R] N` preserves and reflects
`IsFormFree c`. -/
theorem isFormFree_map_linearMap_iff {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (c : Fin s → R) (A : Finset M)
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    IsFormFree c (A.map ⟨f, hf⟩) ↔ IsFormFree c A := by
  refine ⟨fun h x hx hsum i j ↦ ?_, fun h y hy hsum i j ↦ ?_⟩
  · have hy : ∀ k, f (x k) ∈ A.map ⟨f, hf⟩ := fun k ↦ Finset.mem_map_of_mem ⟨f, hf⟩ (hx k)
    have hsumf : ∑ k : Fin s, c k • f (x k) = 0 := by
      simp_rw [← map_smul]
      rw [← map_sum, hsum, map_zero]
    exact hf (h (fun k ↦ f (x k)) hy hsumf i j)
  · choose x hx hfx using fun k ↦ Finset.mem_map.mp (hy k)
    have hsumx : ∑ k : Fin s, c k • x k = 0 := hf <| by
      rw [map_sum, map_zero]
      simp_rw [map_smul, Function.Embedding.coeFn_mk] at hfx ⊢
      simpa only [hfx] using hsum
    simp only [Function.Embedding.coeFn_mk] at hfx
    rw [← hfx i, ← hfx j, h x hx hsumx i j]

/-- Mapping a `c`-free finset through an injective `R`-linear map yields a `c`-free finset. -/
theorem IsFormFree.map_linearMap {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {c : Fin s → R} {A : Finset M}
    (hA : IsFormFree c A) {f : M →ₗ[R] N} (hf : Function.Injective f) :
    IsFormFree c (A.map ⟨f, hf⟩) :=
  (isFormFree_map_linearMap_iff c A hf).mpr hA

/-- `A.image f` is `c`-free if and only if `A` is `c`-free for any injective `R`-linear map `f`. -/
theorem isFormFree_image_linearMap_iff {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [DecidableEq N] (c : Fin s → R) (A : Finset M)
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    IsFormFree c (A.image f) ↔ IsFormFree c A := by
  have heq : A.image f = A.map ⟨f, hf⟩ := (Finset.map_eq_image ⟨f, hf⟩ A).symm
  rw [heq, isFormFree_map_linearMap_iff c A hf]

/-- Taking the finset image under an injective `R`-linear map preserves `IsFormFree c`. -/
theorem IsFormFree.image_linearMap {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [DecidableEq N] {c : Fin s → R} {A : Finset M}
    (hA : IsFormFree c A) {f : M →ₗ[R] N} (hf : Function.Injective f) :
    IsFormFree c (A.image f) :=
  (isFormFree_image_linearMap_iff c A hf).mpr hA

/-- Mapping a finset through an `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects
`IsFormFree c`. -/
theorem isFormFree_map_linearEquiv_iff {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (c : Fin s → R) (A : Finset M)
    (e : M ≃ₗ[R] N) :
    IsFormFree c (A.map e.toEquiv.toEmbedding) ↔ IsFormFree c A :=
  isFormFree_map_linearMap_iff c A e.injective

/-- Mapping a `c`-free finset through an `R`-linear equivalence yields a `c`-free finset. -/
theorem IsFormFree.map_linearEquiv {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {c : Fin s → R} {A : Finset M}
    (hA : IsFormFree c A) (e : M ≃ₗ[R] N) :
    IsFormFree c (A.map e.toEquiv.toEmbedding) :=
  (isFormFree_map_linearEquiv_iff c A e).mpr hA

/-- `A.image e` is `c`-free if and only if `A` is `c`-free for any `R`-linear equivalence `e`. -/
theorem isFormFree_image_linearEquiv_iff {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [DecidableEq N] (c : Fin s → R) (A : Finset M)
    (e : M ≃ₗ[R] N) :
    IsFormFree c (A.image e) ↔ IsFormFree c A :=
  isFormFree_image_linearMap_iff c A e.injective

/-- Injective affine maps `x ↦ f x + v` preserve and reflect `IsFormFree c` whenever `c` is
translation-invariant. -/
theorem isFormFree_image_linearMap_add_right_iff {s : ℕ} {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N] [DecidableEq N]
    {c : Fin s → R} (hc : IsTranslationInvariantForm c) (A : Finset M)
    {f : M →ₗ[R] N} (hf : Function.Injective f) (v : N) :
    IsFormFree c (A.image fun x ↦ f x + v) ↔ IsFormFree c A := by
  have hcomp : (A.image fun x ↦ f x + v) = (A.image f).image (· + v) := by
    rw [Finset.image_image]
    rfl
  rw [hcomp, isFormFree_image_add_right_iff hc, isFormFree_image_linearMap_iff c A hf]

/-- The Cartesian product `A ×ˢ B` of two `c`-free finsets is `c`-free. -/
theorem IsFormFree.product {s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {c : Fin s → R} {A : Finset M} {B : Finset N}
    (hA : IsFormFree c A) (hB : IsFormFree c B) : IsFormFree c (A ×ˢ B) := by
  intro x hx hsum i j
  have hxA : ∀ k, (x k).1 ∈ A := fun k ↦ (Finset.mem_product.mp (hx k)).1
  have hxB : ∀ k, (x k).2 ∈ B := fun k ↦ (Finset.mem_product.mp (hx k)).2
  have hsum1 : ∑ k : Fin s, c k • (x k).1 = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hsum
  have hsum2 : ∑ k : Fin s, c k • (x k).2 = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  exact Prod.ext (hA (fun k ↦ (x k).1) hxA hsum1 i j) (hB (fun k ↦ (x k).2) hxB hsum2 i j)

/-- The finite Pi product `Fintype.piFinset S` of `c`-free finsets `S j` is `c`-free. -/
theorem IsFormFree.piFinset {s : ℕ} {R : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [Semiring R] [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    {c : Fin s → R} {S : ∀ j : ι, Finset (M j)} (hS : ∀ j : ι, IsFormFree c (S j)) :
    IsFormFree c (Fintype.piFinset S) := by
  intro x hx hsum i₁ i₂
  funext j
  have hxj : ∀ k, x k j ∈ S j := fun k ↦ Fintype.mem_piFinset.mp (hx k) j
  have hsumj : ∑ k : Fin s, c k • x k j = 0 := by
    simpa [Finset.sum_apply] using congrFun hsum j
  exact hS j (fun k ↦ x k j) hxj hsumj i₁ i₂

end Permanence

/-! ### 2. Coordinate-Flattening Equivalences and Zero-Block Extended Products -/

section CoordinateFlattening

/-- Canonical `R`-linear coordinate-flattening equivalence between `(Fin n → α) × (Fin n → α)` and
`Fin (2 * n) → α`, built from `finSumFinEquiv` and `finCongr (Nat.two_mul n).symm`. -/
def finTwoMulLinearEquiv (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (n : ℕ) :
    ((Fin n → α) × (Fin n → α)) ≃ₗ[R] (Fin (2 * n) → α) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.cast (Nat.two_mul n) k))
  invFun v :=
    (fun i ↦ v (Fin.cast (Nat.two_mul n).symm (Fin.castAdd n i)),
     fun i ↦ v (Fin.cast (Nat.two_mul n).symm (Fin.natAdd n i)))
  left_inv p := by
    ext i
    · change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd n i)) = p.1 i
      rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    · change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd n i)) = p.2 i
      rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  right_inv v := by
    ext k
    dsimp only
    rcases h : finSumFinEquiv.symm (Fin.cast (Nat.two_mul n) k) with i | i
    · have hk : finSumFinEquiv (Sum.inl i) = Fin.cast (Nat.two_mul n) k :=
        finSumFinEquiv.eq_symm_apply.mp h.symm
      rw [Sum.elim_inl]
      change v (Fin.cast (Nat.two_mul n).symm (finSumFinEquiv (Sum.inl i))) = v k
      rw [hk]
      rfl
    · have hk : finSumFinEquiv (Sum.inr i) = Fin.cast (Nat.two_mul n) k :=
        finSumFinEquiv.eq_symm_apply.mp h.symm
      rw [Sum.elim_inr]
      change v (Fin.cast (Nat.two_mul n).symm (finSumFinEquiv (Sum.inr i))) = v k
      rw [hk]
      rfl
  map_add' _ _ := by
    ext k
    dsimp only [Pi.add_apply]
    rcases finSumFinEquiv.symm (Fin.cast (Nat.two_mul n) k) <;> rfl
  map_smul' _ _ := by
    ext k
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rcases finSumFinEquiv.symm (Fin.cast (Nat.two_mul n) k) <;> rfl

theorem finTwoMulLinearEquiv_def (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α]
    (n : ℕ) (p : (Fin n → α) × (Fin n → α)) (k : Fin (2 * n)) :
    finTwoMulLinearEquiv R α n p k =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.cast (Nat.two_mul n) k)) :=
  rfl

@[simp]
theorem finTwoMulLinearEquiv_apply_castAdd {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {n : ℕ} (p : (Fin n → α) × (Fin n → α)) (i : Fin n) :
    finTwoMulLinearEquiv R α n p (Fin.cast (Nat.two_mul n).symm (Fin.castAdd n i)) = p.1 i := by
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd n i)) = p.1 i
  rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

@[simp]
theorem finTwoMulLinearEquiv_apply_addNat {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {n : ℕ} (p : (Fin n → α) × (Fin n → α)) (i : Fin n) :
    finTwoMulLinearEquiv R α n p (Fin.cast (Nat.two_mul n).symm (i.addNat n)) = p.2 i := by
  rw [← Fin.natAdd_eq_addNat]
  change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.natAdd n i)) = p.2 i
  rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

theorem finTwoMulLinearEquiv_apply_natAdd {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {n : ℕ} (p : (Fin n → α) × (Fin n → α)) (i : Fin n) :
    finTwoMulLinearEquiv R α n p (Fin.cast (Nat.two_mul n).symm (Fin.natAdd n i)) = p.2 i := by
  simp

@[simp]
theorem finTwoMulLinearEquiv_symm_apply_fst {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {n : ℕ} (v : Fin (2 * n) → α) (i : Fin n) :
    ((finTwoMulLinearEquiv R α n).symm v).1 i =
      v (Fin.cast (Nat.two_mul n).symm (Fin.castAdd n i)) :=
  rfl

@[simp]
theorem finTwoMulLinearEquiv_symm_apply_snd {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {n : ℕ} (v : Fin (2 * n) → α) (i : Fin n) :
    ((finTwoMulLinearEquiv R α n).symm v).2 i =
      v (Fin.cast (Nat.two_mul n).symm (Fin.natAdd n i)) :=
  rfl

/-- Canonical `R`-linear block-flattening equivalence
`(Fin k → (Fin n → α)) ≃ₗ[R] (Fin (k * n) → α)` built via `finProdFinEquiv`. -/
def finBlockLinearEquiv (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (k n : ℕ) :
    (Fin k → (Fin n → α)) ≃ₗ[R] (Fin (k * n) → α) where
  toFun u idx := u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v j i := v (finProdFinEquiv (j, i))
  left_inv u := funext fun j ↦ funext fun i ↦ by
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv v := funext fun idx ↦ by
    dsimp only
    exact congrArg v (finProdFinEquiv.apply_symm_apply idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finBlockLinearEquiv_def (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α]
    (k n : ℕ) (u : Fin k → (Fin n → α)) (idx : Fin (k * n)) :
    finBlockLinearEquiv R α k n u idx =
      u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

@[simp, grind =]
theorem finBlockLinearEquiv_apply {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    {k n : ℕ} (u : Fin k → (Fin n → α)) (idx : Fin (k * n)) :
    finBlockLinearEquiv R α k n u idx =
      u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

@[simp, grind =]
theorem finBlockLinearEquiv_symm_apply {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    {k n : ℕ} (v : Fin (k * n) → α) (j : Fin k) (i : Fin n) :
    (finBlockLinearEquiv R α k n).symm v j i = v (finProdFinEquiv (j, i)) :=
  rfl

/-- Canonical `R`-linear block-flattening equivalence
`(Fin r → (Fin m → α)) ≃ₗ[R] (Fin (m * r) → α)` whose ambient dimension is ordered as `m * r`,
built via `finProdFinEquiv` and `Nat.mul_comm`. -/
def finBlockRightLinearEquiv (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α] (m r : ℕ) :
    (Fin r → (Fin m → α)) ≃ₗ[R] (Fin (m * r) → α) where
  toFun u idx :=
    u (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).1
      (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).2
  invFun v j i := v (Fin.cast (Nat.mul_comm r m) (finProdFinEquiv (j, i)))
  left_inv u := funext fun j ↦ funext fun i ↦ by
    change u (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = u j i
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv v := funext fun idx ↦ by
    dsimp only
    rw [finProdFinEquiv.apply_symm_apply]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finBlockRightLinearEquiv_def (R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α]
    (m r : ℕ) (u : Fin r → (Fin m → α)) (idx : Fin (m * r)) :
    finBlockRightLinearEquiv R α m r u idx =
      u (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).1
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).2 :=
  rfl

@[simp, grind =]
theorem finBlockRightLinearEquiv_apply {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    {m r : ℕ} (u : Fin r → (Fin m → α)) (idx : Fin (m * r)) :
    finBlockRightLinearEquiv R α m r u idx =
      u (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).1
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m r) idx)).2 :=
  rfl

@[simp, grind =]
theorem finBlockRightLinearEquiv_symm_apply {R α : Type*} [Semiring R] [AddCommMonoid α]
    [Module R α] {m r : ℕ} (v : Fin (m * r) → α) (j : Fin r) (i : Fin m) :
    (finBlockRightLinearEquiv R α m r).symm v j i =
      v (Fin.cast (Nat.mul_comm r m) (finProdFinEquiv (j, i))) :=
  rfl

end CoordinateFlattening

section ZeroBlockProduct

/-- The `j`-th zero-block product slice `A₁^{j-1} × {0} × A₂^{r-j}` inside `Fin r → M`, assigning
coordinates strictly below `j` to `A₁`, coordinate `j` to `{0}`, and coordinates strictly above `j`
to `A₂`. -/
def zeroBlockSlice {M : Type*} [Zero M] (A₁ A₂ : Finset M) {r : ℕ} (j : Fin r) :
    Finset (Fin r → M) :=
  Fintype.piFinset fun t : Fin r ↦ if t < j then A₁ else if t = j then {0} else A₂

theorem zeroBlockSlice_def {M : Type*} [Zero M] (A₁ A₂ : Finset M) {r : ℕ} (j : Fin r) :
    zeroBlockSlice A₁ A₂ j =
      Fintype.piFinset fun t : Fin r ↦ if t < j then A₁ else if t = j then {0} else A₂ :=
  rfl

@[simp, grind =]
theorem mem_zeroBlockSlice_iff {M : Type*} [Zero M] {A₁ A₂ : Finset M} {r : ℕ} {j : Fin r}
    {u : Fin r → M} :
    u ∈ zeroBlockSlice A₁ A₂ j ↔
      u j = 0 ∧ (∀ t : Fin r, t < j → u t ∈ A₁) ∧ (∀ t : Fin r, j < t → u t ∈ A₂) := by
  rw [zeroBlockSlice_def, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨?_, fun t hlt ↦ ?_, fun t hgt ↦ ?_⟩, fun ⟨h0, hlt, hgt⟩ t ↦ ?_⟩
  · have hj := h j
    simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton] at hj
    exact hj
  · have ht := h t
    simpa [hlt] using ht
  · have ht := h t
    have hnotlt : ¬ t < j := lt_asymm hgt
    have hne : t ≠ j := ne_of_gt hgt
    simpa [hnotlt, hne] using ht
  · rcases lt_trichotomy t j with h | rfl | h
    · simp [h, hlt t h]
    · simp [h0]
    · have hnotlt : ¬ t < j := lt_asymm h
      have hne : t ≠ j := ne_of_gt h
      simp [hnotlt, hne, hgt t h]

/-- If `#A₁ = N` and `#A₂ = N`, then `#(zeroBlockSlice A₁ A₂ j) = N ^ (r - 1)`. -/
theorem card_zeroBlockSlice {M : Type*} [Zero M] {A₁ A₂ : Finset M} {N r : ℕ}
    (h₁ : #A₁ = N) (h₂ : #A₂ = N) (j : Fin r) :
    #(zeroBlockSlice A₁ A₂ j) = N ^ (r - 1) := by
  rw [zeroBlockSlice_def, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : #(if j < j then A₁ else if j = j then ({0} : Finset M) else A₂) = 1 := by simp
  have hrest : ∀ t ∈ Finset.univ.erase j,
      #(if t < j then A₁ else if t = j then ({0} : Finset M) else A₂) = N := fun t ht ↦ by
    have hne : t ≠ j := Finset.ne_of_mem_erase ht
    by_cases hlt : t < j
    · simp [hlt, h₁]
    · simp [hlt, hne, h₂]
  rw [hj, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- Whenever `0 ∉ A₁` and `0 ∉ A₂`, distinct zero-block slices `zeroBlockSlice A₁ A₂ i` and
`zeroBlockSlice A₁ A₂ j` (`i ≠ j`) are disjoint. -/
theorem disjoint_zeroBlockSlice {M : Type*} [Zero M] {A₁ A₂ : Finset M}
    (h0₁ : (0 : M) ∉ A₁) (h0₂ : (0 : M) ∉ A₂) {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (zeroBlockSlice A₁ A₂ i) (zeroBlockSlice A₁ A₂ j) := by
  refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
  rw [mem_zeroBlockSlice_iff] at hui huj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have huA₁ : u i ∈ A₁ := huj.2.1 i hlt
    rw [hui.1] at huA₁
    exact h0₁ huA₁
  · have huA₂ : u i ∈ A₂ := huj.2.2 i hgt
    rw [hui.1] at huA₂
    exact h0₂ huA₂

/-- If `A₁` and `A₂` are `c`-free in an `R`-module `M`, then every slice `zeroBlockSlice A₁ A₂ j`
is `c`-free. -/
theorem IsFormFree.zeroBlockSlice {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {c : Fin s → R} {A₁ A₂ : Finset M}
    (h₁ : IsFormFree c A₁) (h₂ : IsFormFree c A₂) {r : ℕ} (j : Fin r) :
    IsFormFree c (zeroBlockSlice A₁ A₂ j) := by
  rw [zeroBlockSlice_def]
  refine IsFormFree.piFinset fun t ↦ ?_
  split_ifs
  · exact h₁
  · exact isFormFree_singleton c 0
  · exact h₂

/-- The union `⋃ j : Fin r, zeroBlockSlice A₁ A₂ j` of all `r` zero-block slices in `Fin r → M`. -/
def zeroBlockUnion {M : Type*} [Zero M] [DecidableEq M] (A₁ A₂ : Finset M) (r : ℕ) :
    Finset (Fin r → M) :=
  Finset.univ.biUnion (zeroBlockSlice A₁ A₂)

theorem zeroBlockUnion_def {M : Type*} [Zero M] [DecidableEq M] (A₁ A₂ : Finset M) (r : ℕ) :
    zeroBlockUnion A₁ A₂ r = Finset.univ.biUnion (zeroBlockSlice A₁ A₂) :=
  rfl

@[simp, grind =]
theorem mem_zeroBlockUnion_iff {M : Type*} [Zero M] [DecidableEq M] {A₁ A₂ : Finset M} {r : ℕ}
    {u : Fin r → M} :
    u ∈ zeroBlockUnion A₁ A₂ r ↔ ∃ j : Fin r, u ∈ zeroBlockSlice A₁ A₂ j := by
  simp [zeroBlockUnion_def]

/-- When `0 ∉ A₁`, `0 ∉ A₂`, `#A₁ = N`, and `#A₂ = N`, the disjoint union `zeroBlockUnion A₁ A₂ r`
has cardinality `r * N ^ (r - 1)`. -/
theorem card_zeroBlockUnion {M : Type*} [Zero M] [DecidableEq M] {A₁ A₂ : Finset M} {N : ℕ}
    (h0₁ : (0 : M) ∉ A₁) (h0₂ : (0 : M) ∉ A₂) (h₁ : #A₁ = N) (h₂ : #A₂ = N) (r : ℕ) :
    #(zeroBlockUnion A₁ A₂ r) = r * N ^ (r - 1) := by
  rw [zeroBlockUnion_def,
    Finset.card_biUnion fun i _ j _ hij ↦ disjoint_zeroBlockSlice h0₁ h0₂ hij,
    Finset.sum_congr rfl fun j _ ↦ card_zeroBlockSlice h₁ h₂ j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ZeroBlockProduct

end Additive

/-! ### 3. Bridges to Cap Sets, Integer Equations, and the Sidon Product Counterexample -/

namespace Finset

/-- A finite subset `A ⊆ Fin n → ZMod 3` is a cap set if and only if `(A : Set (Fin n → ZMod 3))`
is `ThreeAPFree`. -/
theorem isCapSet_iff_threeAPFree_coe {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    A.IsCapSet ↔ ThreeAPFree (A : Set (Fin n → ZMod 3)) := by
  rw [isCapSet_iff_threeAPFree]
  refine ⟨fun h x hx y hy z hz hxz ↦ ?_, fun h x hx y hy z hz hxz ↦ ?_⟩
  · exact (h x hx y hy z hz (hxz.trans (two_nsmul y).symm)).1
  · have hxy : x = y := h hx hy hz (hxz.trans (two_nsmul y))
    subst hxy
    have hyz : x = z := add_left_cancel (two_nsmul x ▸ hxz.symm)
    exact ⟨rfl, hyz⟩

/-- Every cap set `A ⊆ Fin n → ZMod 3` has cardinality at most
`addRothNumber (Finset.univ : Finset (Fin n → ZMod 3))`. -/
theorem IsCapSet.card_le_addRothNumber_univ {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : A.IsCapSet) :
    #A ≤ addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) :=
  ((isCapSet_iff_threeAPFree_coe A).mp hA).le_addRothNumber (Finset.subset_univ A)

/-- There exists a cap set `A ⊆ Fin n → ZMod 3` attaining the extremal cardinality
`addRothNumber (Finset.univ : Finset (Fin n → ZMod 3))`. -/
theorem addRothNumber_univ_zmod_three_spec (n : ℕ) :
    ∃ A : Finset (Fin n → ZMod 3),
      #A = addRothNumber (Finset.univ : Finset (Fin n → ZMod 3)) ∧ A.IsCapSet := by
  obtain ⟨A, _, hcard, hfree⟩ := addRothNumber_spec (Finset.univ : Finset (Fin n → ZMod 3))
  exact ⟨A, hcard, (isCapSet_iff_threeAPFree_coe A).mpr hfree⟩

end Finset

namespace Additive

section BridgesAndCounterexamples

/-- Over `ZMod 3`, the three-variable all-ones form `fun _ : Fin 3 ↦ (1 : ZMod 3)` has genus
one. -/
theorem isGenusOneForm_ones_zmod_three : IsGenusOneForm (fun _ : Fin 3 ↦ (1 : ZMod 3)) := by
  rw [isGenusOneForm_iff]
  decide

/-- A finite subset `A ⊆ Fin n → ZMod 3` is `(1, 1, 1)`-free if and only if `A` is a cap set. -/
theorem isFormFree_ones_zmod_three_iff {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    IsFormFree (fun _ : Fin 3 ↦ (1 : ZMod 3)) A ↔ A.IsCapSet := by
  rw [isFormFree_iff, Finset.isCapSet_iff]
  refine ⟨fun h x hx y hy z hz hxyz ↦ ?_, fun h x hx hsum i j ↦ ?_⟩
  · have hmem : ∀ i : Fin 3, (![x, y, z] : Fin 3 → Fin n → ZMod 3) i ∈ A := fun i ↦ by
      fin_cases i <;> assumption
    have hsum : ∑ i : Fin 3, (1 : ZMod 3) • (![x, y, z] : Fin 3 → Fin n → ZMod 3) i = 0 := by
      simp [Fin.sum_univ_three, hxyz]
    exact ⟨h ![x, y, z] hmem hsum 0 1, h ![x, y, z] hmem hsum 1 2⟩
  · rw [Fin.sum_univ_three] at hsum
    simp only [one_smul] at hsum
    rcases h (x 0) (hx 0) (x 1) (hx 1) (x 2) (hx 2) hsum with ⟨h01, h12⟩
    fin_cases i <;> fin_cases j <;> simp_all

/-- Over `ℤ`, `Additive.IsTranslationInvariantForm` agrees with
`Additive.IsTranslationInvariantEq`. -/
theorem isTranslationInvariantForm_int_iff {k : ℕ} (a : Fin k → ℤ) :
    IsTranslationInvariantForm a ↔ IsTranslationInvariantEq a :=
  Iff.rfl

/-- Over `ℤ`, `Additive.IsGenusOneForm` agrees with `Additive.IsGenusOneEq`. -/
theorem isGenusOneForm_int_iff {k : ℕ} (a : Fin k → ℤ) :
    IsGenusOneForm a ↔ IsGenusOneEq a :=
  Iff.rfl

/-- Over `ℤ`, `Additive.IsFormFree a R` agrees with `Additive.AvoidsLinearEq R a`. -/
theorem isFormFree_int_iff {k : ℕ} (a : Fin k → ℤ) (R : Finset ℤ) :
    IsFormFree a R ↔ AvoidsLinearEq R a := by
  simp only [isFormFree_iff, avoidsLinearEq_iff, isNontrivialEqSolution_iff,
    satisfiesLinearEq_iff, smul_eq_mul]
  push Not
  rfl

/-- The Sidon linear form `![1, 1, -1, -1] : Fin 4 → ℤ` is translation-invariant. -/
theorem isTranslationInvariantForm_sidon_int :
    IsTranslationInvariantForm (![1, 1, -1, -1] : Fin 4 → ℤ) := by
  rw [isTranslationInvariantForm_iff]
  decide

/-- The Sidon linear form `![1, 1, -1, -1] : Fin 4 → ℤ` does not have genus one, since the proper
subset `{0, 2}` has vanishing coefficient sum `1 + (-1) = 0`. -/
theorem not_isGenusOneForm_sidon_int :
    ¬ IsGenusOneForm (![1, 1, -1, -1] : Fin 4 → ℤ) := by
  rw [isGenusOneForm_iff]
  push Not
  intro _
  refine ⟨{0, 2}, Finset.insert_nonempty 0 {2}, by decide, by decide⟩

/-- In `ZMod 3`, the two-element set `{0, 1}` is an additive Sidon set (`Set.IsAddSidon`). -/
theorem isAddSidon_zero_one_zmod_three : ({0, 1} : Set (ZMod 3)).IsAddSidon :=
  Set.isAddSidon_pair_iff.mpr (by decide)

/-- Direct products fail to preserve `Set.IsAddSidon`: `{0, 1}` is Sidon in `ZMod 3`, whereas
`({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))` is not Sidon because
`(1, 0) + (0, 1) = (0, 0) + (1, 1)`. -/
theorem not_isAddSidon_prod_zero_one_zmod_three :
    ¬ (({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))).IsAddSidon := by
  rw [Set.isAddSidon_iff]
  intro h
  have h10 : ((1 : ZMod 3), (0 : ZMod 3)) ∈
      (({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))) := by simp
  have h01 : ((0 : ZMod 3), (1 : ZMod 3)) ∈
      (({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))) := by simp
  have h00 : ((0 : ZMod 3), (0 : ZMod 3)) ∈
      (({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))) := by simp
  have h11 : ((1 : ZMod 3), (1 : ZMod 3)) ∈
      (({0, 1} : Set (ZMod 3)) ×ˢ ({0, 1} : Set (ZMod 3))) := by simp
  rcases h h10 h01 h00 h11 (by decide) with ⟨heq1, _⟩ | ⟨heq2, _⟩
  · exact absurd (congrArg Prod.fst heq1) (by decide)
  · exact absurd (congrArg Prod.snd heq2) (by decide)

end BridgesAndCounterexamples

/-! ### 4. Finite Families of Linear Equations and Beating Product Bounds -/

section Families

/-- A finite family of `t` linear forms in `s` variables `C : Fin t → Fin s → R` is
*translation-invariant* if every row `C j` is a translation-invariant form. -/
def IsTranslationInvariantFamily {t s : ℕ} {R : Type*} [AddCommMonoid R]
    (C : Fin t → Fin s → R) : Prop :=
  ∀ j : Fin t, IsTranslationInvariantForm (C j)

theorem isTranslationInvariantFamily_def {t s : ℕ} {R : Type*} [AddCommMonoid R]
    (C : Fin t → Fin s → R) :
    IsTranslationInvariantFamily C = ∀ j : Fin t, IsTranslationInvariantForm (C j) :=
  rfl

@[simp, grind =]
theorem isTranslationInvariantFamily_iff {t s : ℕ} {R : Type*} [AddCommMonoid R]
    (C : Fin t → Fin s → R) :
    IsTranslationInvariantFamily C ↔ ∀ j : Fin t, ∑ i : Fin s, C j i = 0 :=
  Iff.rfl

/-- A singleton family `fun _ : Fin 1 ↦ c` is translation-invariant if and only if `c` is. -/
theorem isTranslationInvariantFamily_singleton_iff {s : ℕ} {R : Type*} [AddCommMonoid R]
    (c : Fin s → R) :
    IsTranslationInvariantFamily (fun _ : Fin 1 ↦ c) ↔ IsTranslationInvariantForm c := by
  simp [isTranslationInvariantFamily_iff, isTranslationInvariantForm_iff]

/-- A finite family of linear forms `C : Fin t → Fin s → R` has *genus one* if every form `C j` is
translation-invariant and for every nonempty proper subset `I ⊂ Finset.univ`, at least one form
`C j` has nonzero coefficient sum over `I`. -/
def IsGenusOneFamily {t s : ℕ} {R : Type*} [AddCommMonoid R] (C : Fin t → Fin s → R) : Prop :=
  (∀ j : Fin t, ∑ i : Fin s, C j i = 0) ∧
    ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∃ j : Fin t, ∑ i ∈ I, C j i ≠ 0

theorem isGenusOneFamily_def {t s : ℕ} {R : Type*} [AddCommMonoid R] (C : Fin t → Fin s → R) :
    IsGenusOneFamily C =
      ((∀ j : Fin t, ∑ i : Fin s, C j i = 0) ∧
        ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∃ j : Fin t, ∑ i ∈ I, C j i ≠ 0) :=
  rfl

@[simp, grind =]
theorem isGenusOneFamily_iff {t s : ℕ} {R : Type*} [AddCommMonoid R] (C : Fin t → Fin s → R) :
    IsGenusOneFamily C ↔
      (∀ j : Fin t, ∑ i : Fin s, C j i = 0) ∧
        ∀ I : Finset (Fin s), I.Nonempty → I ≠ Finset.univ → ∃ j : Fin t, ∑ i ∈ I, C j i ≠ 0 :=
  Iff.rfl

/-- Every genus-one family of linear forms is translation-invariant. -/
theorem IsGenusOneFamily.isTranslationInvariantFamily {t s : ℕ} {R : Type*} [AddCommMonoid R]
    {C : Fin t → Fin s → R} (hC : IsGenusOneFamily C) : IsTranslationInvariantFamily C :=
  hC.1

/-- Equivalence of `IsGenusOneFamily C` with translation invariance together with nonexistence of a
nonempty proper variable subset on which all forms in `C` have zero coefficient sum. -/
theorem isGenusOneFamily_iff_not_exists {t s : ℕ} {R : Type*} [AddCommMonoid R]
    (C : Fin t → Fin s → R) :
    IsGenusOneFamily C ↔
      IsTranslationInvariantFamily C ∧
        ¬ ∃ I : Finset (Fin s), I.Nonempty ∧ I ≠ Finset.univ ∧ ∀ j : Fin t, ∑ i ∈ I, C j i = 0 := by
  rw [isGenusOneFamily_iff, isTranslationInvariantFamily_iff]
  push Not
  rfl

/-- A singleton family `fun _ : Fin 1 ↦ c` has genus one if and only if `c` has genus one. -/
theorem isGenusOneFamily_singleton_iff {s : ℕ} {R : Type*} [AddCommMonoid R] (c : Fin s → R) :
    IsGenusOneFamily (fun _ : Fin 1 ↦ c) ↔ IsGenusOneForm c := by
  simp [isGenusOneFamily_iff, isGenusOneForm_iff]

/-- A finite family of linear forms `C : Fin t → Fin s → R` over a semiring `R` is *nondegenerate*
if `C` admits a nonconstant solution `z : Fin s → R` (`∃ a b, z a ≠ z b`). -/
def IsNondegenerateFamily {t s : ℕ} {R : Type*} [Semiring R] (C : Fin t → Fin s → R) : Prop :=
  ∃ z : Fin s → R, (∀ j : Fin t, ∑ i : Fin s, C j i * z i = 0) ∧ ∃ a b : Fin s, z a ≠ z b

theorem isNondegenerateFamily_def {t s : ℕ} {R : Type*} [Semiring R] (C : Fin t → Fin s → R) :
    IsNondegenerateFamily C =
      (∃ z : Fin s → R, (∀ j : Fin t, ∑ i : Fin s, C j i * z i = 0) ∧ ∃ a b : Fin s, z a ≠ z b) :=
  rfl

@[simp, grind =]
theorem isNondegenerateFamily_iff {t s : ℕ} {R : Type*} [Semiring R] (C : Fin t → Fin s → R) :
    IsNondegenerateFamily C ↔
      ∃ z : Fin s → R, (∀ j : Fin t, ∑ i : Fin s, C j i * z i = 0) ∧ ∃ a b : Fin s, z a ≠ z b :=
  Iff.rfl

/-- A finite subset `A` of an `R`-module `M` is *`C`-free* (`IsFamilyFree C A`) if every tuple
`x : Fin s → M` in `A` satisfying `∑ i : Fin s, C j i • x i = 0` for all `j : Fin t` is constant
(`∀ a b, x a = x b`). -/
def IsFamilyFree {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Fin t → Fin s → R) (A : Finset M) : Prop :=
  ∀ x : Fin s → M, (∀ i, x i ∈ A) → (∀ j : Fin t, ∑ i : Fin s, C j i • x i = 0) →
    ∀ a b, x a = x b

theorem isFamilyFree_def {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Fin t → Fin s → R) (A : Finset M) :
    IsFamilyFree C A =
      (∀ x : Fin s → M, (∀ i, x i ∈ A) → (∀ j : Fin t, ∑ i : Fin s, C j i • x i = 0) →
        ∀ a b, x a = x b) :=
  rfl

@[simp, grind =]
theorem isFamilyFree_iff {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Fin t → Fin s → R) (A : Finset M) :
    IsFamilyFree C A ↔
      ∀ x : Fin s → M, (∀ i, x i ∈ A) → (∀ j : Fin t, ∑ i : Fin s, C j i • x i = 0) →
        ∀ a b, x a = x b :=
  Iff.rfl

/-- A singleton family `fun _ : Fin 1 ↦ c` has `IsFamilyFree` equivalent to `IsFormFree c`. -/
theorem isFamilyFree_singleton_iff {s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (c : Fin s → R) (A : Finset M) :
    IsFamilyFree (fun _ : Fin 1 ↦ c) A ↔ IsFormFree c A := by
  simp [isFamilyFree_iff, isFormFree_iff]

/-- If `A` avoids a single constituent form `C j` of `C`, then `A` is `C`-free. -/
theorem IsFamilyFree.of_isFormFree {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {C : Fin t → Fin s → R} {A : Finset M} (j : Fin t) (hj : IsFormFree (C j) A) :
    IsFamilyFree C A :=
  fun x hx hsum ↦ hj x hx (hsum j)

/-- Subset monotonicity for `IsFamilyFree`. -/
theorem IsFamilyFree.subset {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Fin t → Fin s → R} {A B : Finset M} (hB : IsFamilyFree C B) (hAB : A ⊆ B) :
    IsFamilyFree C A :=
  fun x hx hsum ↦ hB x (fun i ↦ hAB (hx i)) hsum

/-- The empty finset is `C`-free for every family `C`. -/
theorem isFamilyFree_empty {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Fin t → Fin s → R) : IsFamilyFree C (∅ : Finset M) :=
  fun x hx _ a _ ↦ absurd (hx a) (Finset.notMem_empty (x a))

/-- Every singleton finset `{v}` is `C`-free. -/
theorem isFamilyFree_singleton {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Fin t → Fin s → R) (v : M) : IsFamilyFree C ({v} : Finset M) := by
  intro x hx _ a b
  rw [Finset.mem_singleton.mp (hx a), Finset.mem_singleton.mp (hx b)]

/-- Every finset of cardinality at most `1` is `C`-free. -/
theorem isFamilyFree_of_card_le_one {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {A : Finset M} (hA : #A ≤ 1) (C : Fin t → Fin s → R) : IsFamilyFree C A :=
  fun x hx _ a b ↦ Finset.card_le_one.mp hA (x a) (hx a) (x b) (hx b)

/-- Every finset is `C`-free for any family `C : Fin t → Fin s → R` in `s ≤ 1` variables. -/
theorem isFamilyFree_of_le_one {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (hs : s ≤ 1) (C : Fin t → Fin s → R) (A : Finset M) : IsFamilyFree C A :=
  fun x _ _ a b ↦ congrArg x (Fin.ext (by omega))

/-- Right translation preserves `IsFamilyFree C` when `C` is translation-invariant. -/
theorem IsFamilyFree.map_addRight {t s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {C : Fin t → Fin s → R} (hC : IsTranslationInvariantFamily C) {A : Finset M}
    (hA : IsFamilyFree C A) (v : M) :
    IsFamilyFree C (A.map (Equiv.addRight v).toEmbedding) := by
  intro y hy hsum a b
  have hx : ∀ k, y k - v ∈ A := fun k ↦ by
    rcases Finset.mem_map.mp (hy k) with ⟨u, hu, huy⟩
    rw [← huy]
    simpa using hu
  have hsum' : ∀ j : Fin t, ∑ k : Fin s, C j k • (y k - v) = 0 := fun j ↦ by
    have h1 : ∑ k : Fin s, C j k • (y k - v) =
        (∑ k : Fin s, C j k • y k) - (∑ k : Fin s, C j k) • v := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h1, hsum j, hC j, zero_smul, sub_zero]
  exact sub_left_inj.mp (hA (fun k ↦ y k - v) hx hsum' a b)

/-- Translation invariance of `IsFamilyFree C` under `Equiv.addRight v`. -/
theorem isFamilyFree_map_addRight_iff {t s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {C : Fin t → Fin s → R} (hC : IsTranslationInvariantFamily C) (A : Finset M)
    (v : M) :
    IsFamilyFree C (A.map (Equiv.addRight v).toEmbedding) ↔ IsFamilyFree C A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addRight hC v⟩
  have heq : (A.map (Equiv.addRight v).toEmbedding).map (Equiv.addRight (-v)).toEmbedding = A := by
    ext x
    simp
  rw [← heq]
  exact h.map_addRight hC (-v)

/-- Translation invariance of `IsFamilyFree C` under `Finset.image (· + v)`. -/
theorem isFamilyFree_image_add_right_iff {t s : ℕ} {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [DecidableEq M] {C : Fin t → Fin s → R} (hC : IsTranslationInvariantFamily C)
    (A : Finset M) (v : M) :
    IsFamilyFree C (A.image (· + v)) ↔ IsFamilyFree C A := by
  have heq : A.image (· + v) = A.map (Equiv.addRight v).toEmbedding := by
    ext x
    simp [Equiv.addRight]
  rw [heq, isFamilyFree_map_addRight_iff hC]

/-- Injective `R`-linear maps preserve and reflect `IsFamilyFree C`. -/
theorem isFamilyFree_map_linearMap_iff {t s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (C : Fin t → Fin s → R) (A : Finset M)
    {f : M →ₗ[R] N} (hf : Function.Injective f) :
    IsFamilyFree C (A.map ⟨f, hf⟩) ↔ IsFamilyFree C A := by
  refine ⟨fun h x hx hsum a b ↦ ?_, fun h y hy hsum a b ↦ ?_⟩
  · have hy : ∀ k, f (x k) ∈ A.map ⟨f, hf⟩ := fun k ↦ Finset.mem_map_of_mem ⟨f, hf⟩ (hx k)
    have hsumf : ∀ j : Fin t, ∑ k : Fin s, C j k • f (x k) = 0 := fun j ↦ by
      simp_rw [← map_smul]
      rw [← map_sum, hsum j, map_zero]
    exact hf (h (fun k ↦ f (x k)) hy hsumf a b)
  · choose x hx hfx using fun k ↦ Finset.mem_map.mp (hy k)
    have hsumx : ∀ j : Fin t, ∑ k : Fin s, C j k • x k = 0 := fun j ↦ hf <| by
      rw [map_sum, map_zero]
      simp_rw [map_smul, Function.Embedding.coeFn_mk] at hfx ⊢
      simpa only [hfx] using hsum j
    simp only [Function.Embedding.coeFn_mk] at hfx
    rw [← hfx a, ← hfx b, h x hx hsumx a b]

/-- `R`-linear equivalences preserve and reflect `IsFamilyFree C` via `Finset.map`. -/
theorem isFamilyFree_map_linearEquiv_iff {t s : ℕ} {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] (C : Fin t → Fin s → R)
    (A : Finset M) (e : M ≃ₗ[R] N) :
    IsFamilyFree C (A.map e.toEquiv.toEmbedding) ↔ IsFamilyFree C A :=
  isFamilyFree_map_linearMap_iff C A e.injective

/-- `R`-linear equivalences preserve and reflect `IsFamilyFree C` via `Finset.image`. -/
theorem isFamilyFree_image_linearEquiv_iff {t s : ℕ} {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [DecidableEq N]
    (C : Fin t → Fin s → R) (A : Finset M) (e : M ≃ₗ[R] N) :
    IsFamilyFree C (A.image e) ↔ IsFamilyFree C A := by
  have heq : A.image (e : M → N) = A.map e.toEquiv.toEmbedding :=
    (Finset.map_eq_image e.toEquiv.toEmbedding A).symm
  rw [heq, isFamilyFree_map_linearEquiv_iff C A e]

/-- Binary Cartesian products preserve `IsFamilyFree C`. -/
theorem IsFamilyFree.product {t s : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {C : Fin t → Fin s → R} {A : Finset M}
    {B : Finset N} (hA : IsFamilyFree C A) (hB : IsFamilyFree C B) :
    IsFamilyFree C (A ×ˢ B) := by
  intro x hx hsum a b
  have hxA : ∀ k, (x k).1 ∈ A := fun k ↦ (Finset.mem_product.mp (hx k)).1
  have hxB : ∀ k, (x k).2 ∈ B := fun k ↦ (Finset.mem_product.mp (hx k)).2
  have hsum1 : ∀ j : Fin t, ∑ k : Fin s, C j k • (x k).1 = 0 := fun j ↦ by
    simpa [Prod.fst_sum] using congrArg Prod.fst (hsum j)
  have hsum2 : ∀ j : Fin t, ∑ k : Fin s, C j k • (x k).2 = 0 := fun j ↦ by
    simpa [Prod.snd_sum] using congrArg Prod.snd (hsum j)
  exact Prod.ext (hA (fun k ↦ (x k).1) hxA hsum1 a b) (hB (fun k ↦ (x k).2) hxB hsum2 a b)

/-- Finite Pi products `Fintype.piFinset S` preserve `IsFamilyFree C`. -/
theorem IsFamilyFree.piFinset {t s : ℕ} {R : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [Semiring R] [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    {C : Fin t → Fin s → R} {S : ∀ j : ι, Finset (M j)}
    (hS : ∀ j : ι, IsFamilyFree C (S j)) :
    IsFamilyFree C (Fintype.piFinset S) := by
  intro x hx hsum a b
  funext j
  have hxj : ∀ k, x k j ∈ S j := fun k ↦ Fintype.mem_piFinset.mp (hx k) j
  have hsumj : ∀ l : Fin t, ∑ k : Fin s, C l k • x k j = 0 := fun l ↦ by
    simpa [Finset.sum_apply] using congrFun (hsum l) j
  exact hS j (fun k ↦ x k j) hxj hsumj a b

/-- Zero-block slices `zeroBlockSlice A₁ A₂ j` preserve `IsFamilyFree C`. -/
theorem IsFamilyFree.zeroBlockSlice {t s : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {C : Fin t → Fin s → R} {A₁ A₂ : Finset M}
    (h₁ : IsFamilyFree C A₁) (h₂ : IsFamilyFree C A₂) {r : ℕ} (j : Fin r) :
    IsFamilyFree C (zeroBlockSlice A₁ A₂ j) := by
  rw [zeroBlockSlice_def]
  refine IsFamilyFree.piFinset fun k ↦ ?_
  split_ifs
  · exact h₁
  · exact isFamilyFree_singleton C 0
  · exact h₂

/-- Over `ℤ`, `Additive.IsGenusOneFamily` agrees with `Additive.IsGenusOneSystem`. -/
theorem isGenusOneFamily_int_iff {t s : ℕ} (S : Fin t → Fin s → ℤ) :
    IsGenusOneFamily S ↔ IsGenusOneSystem S :=
  Iff.rfl

/-- Over `ℤ`, `Additive.IsFamilyFree S R` agrees with `Additive.AvoidsLinearSystem R S`. -/
theorem isFamilyFree_int_iff {t s : ℕ} (S : Fin t → Fin s → ℤ) (R : Finset ℤ) :
    IsFamilyFree S R ↔ AvoidsLinearSystem R S := by
  simp only [isFamilyFree_iff, avoidsLinearSystem_iff, isNontrivialSystemSolution_iff,
    satisfiesLinearSystem_iff, smul_eq_mul]
  push Not
  rfl

end Families

section NondegeneracyAndConjecture

/-- Over any finite semiring `R` (in particular any finite field) and any positive dimension
`1 ≤ n`, the full ambient space `(Finset.univ : Finset (Fin n → R))` is `C`-free if and only if
`C` is degenerate (`¬ IsNondegenerateFamily C`). -/
theorem isFamilyFree_univ_iff_not_isNondegenerateFamily {t s n : ℕ} {R : Type*} [Semiring R]
    [Fintype R] (hn : 1 ≤ n) (C : Fin t → Fin s → R) :
    IsFamilyFree C (Finset.univ : Finset (Fin n → R)) ↔ ¬ IsNondegenerateFamily C := by
  rw [isFamilyFree_iff, isNondegenerateFamily_iff]
  refine ⟨fun h ⟨z, hz, a, b, hab⟩ ↦ ?_, fun hdeg x _ hsum a b ↦ ?_⟩
  · let x : Fin s → (Fin n → R) := fun i _ ↦ z i
    have hx_sum : ∀ j : Fin t, ∑ i : Fin s, C j i • x i = 0 := fun j ↦ by
      ext k
      simpa [x, Finset.sum_apply, smul_eq_mul] using hz j
    have heq := h x (fun _ ↦ Finset.mem_univ _) hx_sum a b
    exact hab (congrFun heq ⟨0, hn⟩)
  · by_contra hab
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hab
    refine hdeg ⟨fun i ↦ x i k, fun j ↦ ?_, a, b, hk⟩
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun (hsum j) k

/-- Over any commutative ring `R` (in particular any field), every single genus-one form
`c : Fin s → R` in `s ≥ 3` variables gives a nondegenerate singleton family `fun _ : Fin 1 ↦ c`. -/
theorem IsGenusOneForm.isNondegenerateFamily_singleton {s : ℕ} {R : Type*} [CommRing R]
    {c : Fin s → R} (hc : IsGenusOneForm c) (hs : 3 ≤ s) :
    IsNondegenerateFamily (fun _ : Fin 1 ↦ c) := by
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h20 : i₂ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₂, i₀])
  have h21 : i₂ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₂, i₁])
  let z : Fin s → R := fun i ↦ if i = i₀ then c i₁ else if i = i₁ then -c i₀ else 0
  refine ⟨z, fun _ ↦ ?_, i₀, i₂, ?_⟩
  · rw [Finset.sum_eq_add i₀ i₁ h01
      (fun i _ ⟨hi0, hi1⟩ ↦ by simp [z, hi0, hi1])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
      (fun h ↦ absurd (Finset.mem_univ i₁) h)]
    simp only [z, ↓reduceIte, h01.symm]
    ring
  · simp only [z, ↓reduceIte, h20, h21]
    exact hc.coeff_ne_zero (by omega) i₁

/-- Over `ZMod 2`, the two-variable form `![1, 1] : Fin 2 → ZMod 2` has genus one, illustrating
that `3 ≤ s` in `IsGenusOneForm.isNondegenerateFamily_singleton` cannot be weakened to `2 ≤ s`. -/
theorem isGenusOneForm_ones_zmod_two : IsGenusOneForm (![1, 1] : Fin 2 → ZMod 2) := by
  rw [isGenusOneForm_iff]
  decide

/-- Over `ZMod 2`, the genus-one two-variable singleton family `fun _ : Fin 1 ↦ ![1, 1]` is
degenerate because `z 0 + z 1 = 0` in `ZMod 2` forces `z 0 = z 1`. -/
theorem not_isNondegenerateFamily_singleton_ones_zmod_two :
    ¬ IsNondegenerateFamily (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ZMod 2)) := by
  rw [isNondegenerateFamily_iff]
  decide

/-- **Hametner–Tyrrell Conjecture over a field `F`** (Paul Hametner and Fred Tyrrell,
"Beating product constructions for linear equations over finite fields", `arXiv:2606.12194v1`
(2026), Conjecture 4.4; building on Imre Z. Ruzsa (1993) and Masato Mimura and Norihide Tokushige
(2021)): for every dimension `n ≥ 1`, every nondegenerate genus-one family `C : Fin t → Fin s → F`,
and every `C`-free finite subset `A ⊆ Fin n → F` of cardinality `(#A : ℝ) = α ^ n`, there exist a
higher dimension `m > n` and a `C`-free finite subset `B ⊆ Fin m → F` satisfying `(#B : ℝ) > α ^ m`
(posed over finite fields `F`, as quantified in `HametnerTyrrellConjecture`). -/
def HametnerTyrrellConjectureAt (F : Type*) [Field F] : Prop :=
  ∀ ⦃t s n : ℕ⦄, 1 ≤ n → ∀ (C : Fin t → Fin s → F),
    IsGenusOneFamily C → IsNondegenerateFamily C →
    ∀ (A : Finset (Fin n → F)) (α : ℝ),
      IsFamilyFree C A → (#A : ℝ) = α ^ n →
      ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m

theorem hametnerTyrrellConjectureAt_def (F : Type*) [Field F] :
    HametnerTyrrellConjectureAt F =
      (∀ ⦃t s n : ℕ⦄, 1 ≤ n → ∀ (C : Fin t → Fin s → F),
        IsGenusOneFamily C → IsNondegenerateFamily C →
        ∀ (A : Finset (Fin n → F)) (α : ℝ),
          IsFamilyFree C A → (#A : ℝ) = α ^ n →
          ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m) :=
  rfl

/-- **Hametner–Tyrrell Conjecture** (Paul Hametner and Fred Tyrrell, "Beating product constructions
for linear equations over finite fields", `arXiv:2606.12194v1` (2026), Conjecture 4.4; building on
Imre Z. Ruzsa (1993) and Masato Mimura and Norihide Tokushige (2021)): for every finite field `F`,
no fixed `C`-free set in `Fin n → F` (`n ≥ 1`) for a nondegenerate genus-one family `C` achieves an
unbeatable exponential base `α` via direct products alone (`HametnerTyrrellConjectureAt F`). -/
def HametnerTyrrellConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], HametnerTyrrellConjectureAt F

theorem hametnerTyrrellConjecture_def :
    HametnerTyrrellConjecture =
      ∀ (F : Type) [Field F] [Fintype F], HametnerTyrrellConjectureAt F :=
  rfl

/-- Restricting the exponential base `α : ℝ` to `0 ≤ α` in `HametnerTyrrellConjectureAt F` yields
an equivalent statement, since `|α| ^ n = |α ^ n| = #A` and `α ^ m ≤ |α| ^ m`. -/
theorem hametnerTyrrellConjectureAt_iff_nonneg (F : Type*) [Field F] :
    HametnerTyrrellConjectureAt F ↔
      ∀ ⦃t s n : ℕ⦄, 1 ≤ n → ∀ (C : Fin t → Fin s → F),
        IsGenusOneFamily C → IsNondegenerateFamily C →
        ∀ (A : Finset (Fin n → F)) (α : ℝ),
          0 ≤ α → IsFamilyFree C A → (#A : ℝ) = α ^ n →
          ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m := by
  refine ⟨fun h t s n hn C hgen hnondeg A α _ hA hcard ↦ h hn C hgen hnondeg A α hA hcard,
    fun h t s n hn C hgen hnondeg A α hA hcard ↦ ?_⟩
  have habs_card : (#A : ℝ) = |α| ^ n := by
    rw [← abs_pow, ← hcard, abs_of_nonneg (Nat.cast_nonneg #A)]
  obtain ⟨m, hmn, B, hB, hBcard⟩ := h hn C hgen hnondeg A |α| (abs_nonneg α) hA habs_card
  refine ⟨m, hmn, B, hB, lt_of_le_of_lt ?_ hBcard⟩
  rw [← abs_pow]
  exact le_abs_self (α ^ m)

/-- Universal base-sign equivalence for `HametnerTyrrellConjecture`. -/
theorem hametnerTyrrellConjecture_iff_nonneg :
    HametnerTyrrellConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] ⦃t s n : ℕ⦄, 1 ≤ n → ∀ (C : Fin t → Fin s → F),
        IsGenusOneFamily C → IsNondegenerateFamily C →
        ∀ (A : Finset (Fin n → F)) (α : ℝ),
          0 ≤ α → IsFamilyFree C A → (#A : ℝ) = α ^ n →
          ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m := by
  simp_rw [hametnerTyrrellConjecture_def, hametnerTyrrellConjectureAt_iff_nonneg]

/-- Equivalence of `HametnerTyrrellConjectureAt F` with the root-rate inequality
`(#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ))`. -/
theorem hametnerTyrrellConjectureAt_iff_rpow (F : Type*) [Field F] :
    HametnerTyrrellConjectureAt F ↔
      ∀ ⦃t s n : ℕ⦄, 1 ≤ n → ∀ (C : Fin t → Fin s → F),
        IsGenusOneFamily C → IsNondegenerateFamily C →
        ∀ (A : Finset (Fin n → F)), IsFamilyFree C A →
          ∃ m > n, ∃ B : Finset (Fin m → F),
            IsFamilyFree C B ∧ (#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ)) := by
  rw [hametnerTyrrellConjectureAt_iff_nonneg]
  refine ⟨fun h t s n hn C hgen hnondeg A hA ↦ ?_,
    fun h t s n hn C hgen hnondeg A α hα hA hcard ↦ ?_⟩
  · let α : ℝ := (#A : ℝ) ^ (1 / (n : ℝ))
    have hα_nonneg : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg #A) _
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hcard : (#A : ℝ) = α ^ n := by
      dsimp only [α]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #A), one_div_mul_cancel hn_ne,
        Real.rpow_one]
    obtain ⟨m, hmn, B, hB, hBgt⟩ := h hn C hgen hnondeg A α hα_nonneg hA hcard
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_trans hn hmn
    refine ⟨m, hmn, B, hB, ?_⟩
    have hrpow : (α ^ m) ^ (1 / (m : ℝ)) < (#B : ℝ) ^ (1 / (m : ℝ)) :=
      Real.rpow_lt_rpow (pow_nonneg hα_nonneg m) hBgt (one_div_pos.mpr hm_pos)
    have hαm : (α ^ m) ^ (1 / (m : ℝ)) = α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_nonneg, mul_one_div_cancel hm_pos.ne',
        Real.rpow_one]
    rwa [hαm] at hrpow
  · obtain ⟨m, hmn, B, hB, hBrpow⟩ := h hn C hgen hnondeg A hA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_trans hn hmn
    have hArpow : (#A : ℝ) ^ (1 / (n : ℝ)) = α := by
      rw [hcard, ← Real.rpow_natCast, ← Real.rpow_mul hα, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    rw [hArpow] at hBrpow
    refine ⟨m, hmn, B, hB, ?_⟩
    have hpow := Real.rpow_lt_rpow hα hBrpow hm_pos
    rwa [← Real.rpow_mul (Nat.cast_nonneg #B), one_div_mul_cancel hm_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow

/-- Sharpness of `IsNondegenerateFamily` in `HametnerTyrrellConjectureAt`: when `1 ≤ n` and `C` is
degenerate (`¬ IsNondegenerateFamily C`), the full space `A = Finset.univ` is `C`-free of size
`(Fintype.card F : ℝ) ^ n`, yet no `m > n` and `B : Finset (Fin m → F)` can satisfy
`(#B : ℝ) > (Fintype.card F : ℝ) ^ m`. -/
theorem not_exists_familyFree_card_gt_pow_of_not_isNondegenerateFamily
    {t s n : ℕ} {F : Type*} [Field F] [Fintype F] (hn : 1 ≤ n)
    {C : Fin t → Fin s → F} (hdeg : ¬ IsNondegenerateFamily C) :
    IsFamilyFree C (Finset.univ : Finset (Fin n → F)) ∧
      (#(Finset.univ : Finset (Fin n → F)) : ℝ) = (Fintype.card F : ℝ) ^ n ∧
      ¬ ∃ m > n, ∃ B : Finset (Fin m → F),
        IsFamilyFree C B ∧ (#B : ℝ) > (Fintype.card F : ℝ) ^ m := by
  refine ⟨(isFamilyFree_univ_iff_not_isNondegenerateFamily hn C).mpr hdeg, ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  · rintro ⟨m, _, B, _, hBgt⟩
    have hBle : #B ≤ Fintype.card F ^ m :=
      (Finset.card_le_univ B).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin])
    have hBleR : (#B : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by exact_mod_cast hBle
    linarith

end NondegeneracyAndConjecture

end Additive
