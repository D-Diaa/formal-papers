module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact Tuple Factorizations of Monoids and Groups by Subsets

This module develops exact ordered `k`-fold subset factorizations of monoids and groups, outer
translation invariance and identity normalization (Sands–Szabó and Bergman), and Bergman's
difference-closure subgroup identities and order-divisibility obstructions:

1. **Ordered tuple multiplication and exact `k`-fold subset factorizations**: `Set.tupleMulMap`,
   `Set.IsTupleFactorization`, range `(List.ofFn A).prod`, cardinality product formulas, finite
   characterization, isomorphism transport, `k = 1` and `k = 2` (`Subgroup.IsComplement`) bridges,
   head/tail binary complement splittings, and interior-product collision obstructions.
2. **Outer translation invariance and identity normalization**: `Set.tupleLeftTranslate`,
   `Set.tupleRightTranslate`, `Set.tupleOuterTranslate`, cardinality preservation, factorization
   invariance, and identity normalization (`1 ∈ A' 0` and `1 ∈ A' (k - 1)` for `0 < k`).
3. **Bergman's difference-closure identities and order divisibility**: difference-closure subgroup
   identities, unconditional isomorphism `Subgroup.closureInvMulEquivClosureMulInv`, constructive
   binary complement fiber bijections, and finite-group divisibility of `Nat.card S` into
   `Nat.card ↥(Subgroup.closure (S⁻¹ * S))` (including `2 ∣ orderOf a` for `{1, a}`).
4. **Domain-authentic witnesses**: an explicit non-subgroup `3`-fold subset factorization of
   `DihedralGroup 4` (`8 = 2 * 2 * 2`) and a `4`-element subset of `DihedralGroup 6` (`4 ∣ 12`)
   obstructed by `Nat.card ↥(Subgroup.closure (S⁻¹ * S)) = 6`.

## Main declarations

- **Ordered tuple factorizations**: `Set.tupleMulMap`, `Set.tupleAddMap`, `Set.range_tupleMulMap`,
  `Set.surjective_tupleMulMap_iff`, `Set.IsTupleFactorization`, `Set.IsAddTupleFactorization`,
  `Set.IsTupleFactorization.equiv`, `Set.IsTupleFactorization.prod_eq_univ`,
  `Set.IsTupleFactorization.nonempty`, `Set.IsTupleFactorization.card_prod_eq`,
  `Set.IsTupleFactorization.finset_prod_card_eq`,
  `Set.isTupleFactorization_iff_prod_eq_univ_and_card_eq`, `Set.isTupleFactorization_one_iff`,
  `Set.isTupleFactorization_two_iff_isComplement`, `Set.IsTupleFactorization.isComplement_first`,
  `Set.IsTupleFactorization.isComplement_last`, `Set.tupleInteriorProd`,
  `Set.prod_ofFn_eq_first_mul_tupleInteriorProd_mul_last`,
  `Set.not_injective_tupleMulMap_of_mul_interior_mul_eq`,
  `Set.not_isTupleFactorization_of_mul_interior_mul_eq`, `Set.IsTupleFactorization.image_mulEquiv`,
  `Set.isTupleFactorization_image_mulEquiv_iff`.
- **Outer translations and normalization**: `Set.tupleLeftTranslate`, `Set.tupleRightTranslate`,
  `Set.tupleOuterTranslate`, `Set.isTupleFactorization_tupleLeftTranslate_iff`,
  `Set.isTupleFactorization_tupleRightTranslate_iff`,
  `Set.isTupleFactorization_tupleOuterTranslate_iff`,
  `Set.IsTupleFactorization.exists_one_mem_first_and_last`,
  `Set.IsTupleFactorization.exists_one_mem_first_and_last_of_card_eq`.
- **Bergman difference-closure and divisibility**: `Subgroup.closure_inv_mul_self_eq`,
  `Subgroup.closure_mul_inv_self_eq`, `Subgroup.closure_inv_mul_pair_one`,
  `Subgroup.closure_mul_inv_pair_one`, `Subgroup.map_conj_closure_inv_mul_self`,
  `Subgroup.closureInvMulEquivClosureMulInv`,
  `Subgroup.card_closure_inv_mul_eq_card_closure_mul_inv`,
  `Subgroup.IsComplement.closureMulInvEquiv`, `Subgroup.IsComplement.closureInvMulEquiv`,
  `Subgroup.IsComplement.card_left_dvd_card_closure_mul_inv`,
  `Subgroup.IsComplement.card_left_dvd_card_closure_inv_mul`,
  `Subgroup.IsComplement.card_right_dvd_card_closure_inv_mul`,
  `Subgroup.IsComplement.card_right_dvd_card_closure_mul_inv`,
  `Set.IsTupleFactorization.card_first_dvd_card_closure_inv_mul`,
  `Set.IsTupleFactorization.card_first_dvd_card_closure_mul_inv`,
  `Set.IsTupleFactorization.card_last_dvd_card_closure_inv_mul`,
  `Set.IsTupleFactorization.card_last_dvd_card_closure_mul_inv`,
  `Set.IsTupleFactorization.two_dvd_orderOf_of_first_eq_pair`,
  `Set.IsTupleFactorization.two_dvd_orderOf_of_last_eq_pair`.
- **Domain-authentic witnesses**: `Set.dihedralGroup_four_three_tupleFactorization_witness`,
  `Set.dihedralGroup_six_four_subset_not_complement_witness`.
-/

public section

open scoped Pointwise

namespace Set

/-! ### 1. Ordered Tuple Multiplication Map and Exact `k`-Fold Subset Factorizations -/

section Monoid

variable {M N : Type*} [Monoid M] [Monoid N] {k : ℕ}

/-- Ordered product map `(x₀, …, x_{k-1}) ↦ x₀ * ⋯ * x_{k-1}` on `A : Fin k → Set M`. -/
@[to_additive /-- Ordered sum map `(x₀, …, x_{k-1}) ↦ x₀ + ⋯ + x_{k-1}` on `A : Fin k → Set M`. -/]
def tupleMulMap (A : Fin k → Set M) (x : (i : Fin k) → A i) : M :=
  (List.ofFn fun i ↦ (x i : M)).prod

/-- Explicit `List.ofFn` formula for `Set.tupleMulMap`. -/
@[to_additive] theorem tupleMulMap_def (A : Fin k → Set M) (x : (i : Fin k) → A i) :
    tupleMulMap A x = (List.ofFn fun i ↦ (x i : M)).prod := by rw [tupleMulMap]

@[to_additive (attr := simp, grind =)]
theorem tupleMulMap_zero (A : Fin 0 → Set M) (x : (i : Fin 0) → A i) :
    tupleMulMap A x = 1 := by simp [tupleMulMap]

@[to_additive (attr := simp, grind =) tupleAddMap_one]
theorem tupleMulMap_one (A : Fin 1 → Set M) (x : (i : Fin 1) → A i) :
    tupleMulMap A x = x 0 := by simp [tupleMulMap]

@[to_additive (attr := simp, grind =)]
theorem tupleMulMap_two (A : Fin 2 → Set M) (x : (i : Fin 2) → A i) :
    tupleMulMap A x = (x 0 : M) * x 1 := by simp [tupleMulMap]

@[to_additive (attr := simp, grind =)]
theorem tupleMulMap_three (A : Fin 3 → Set M) (x : (i : Fin 3) → A i) :
    tupleMulMap A x = (x 0 : M) * x 1 * x 2 := by simp [tupleMulMap, mul_assoc]

@[to_additive] private theorem tupleMulMap_cons (A : Fin (k + 1) → Set M) (a : A 0)
    (y : (j : Fin k) → A j.succ) :
    tupleMulMap A (Fin.cons a y) = (a : M) * tupleMulMap (fun j ↦ A j.succ) y := by
  rw [tupleMulMap_def, List.ofFn_succ, List.prod_cons]; simp [tupleMulMap_def]

@[to_additive] private theorem tupleMulMap_snoc (A : Fin (k + 1) → Set M)
    (y : (j : Fin k) → A j.castSucc) (b : A (Fin.last k)) :
    tupleMulMap A (Fin.snoc y b) = tupleMulMap (fun j ↦ A j.castSucc) y * (b : M) := by
  rw [tupleMulMap_def, List.ofFn_succ', List.prod_concat]; simp [tupleMulMap_def]

/-- The range of `Set.tupleMulMap A` equals the ordered pointwise product `(List.ofFn A).prod`. -/
@[to_additive (attr := simp, grind =)]
theorem range_tupleMulMap (A : Fin k → Set M) :
    Set.range (tupleMulMap A) = (List.ofFn A).prod := by
  induction k with
  | zero => ext m; simp [Set.mem_one, eq_comm]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← ih (fun j ↦ A j.succ)]
    ext m; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; rw [(Fin.cons_self_tail x).symm, tupleMulMap_cons]
      exact ⟨(x 0).1, (x 0).2, _, ⟨fun j ↦ x j.succ, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩; exact ⟨Fin.cons ⟨a, ha⟩ y, tupleMulMap_cons A ⟨a, ha⟩ y⟩

@[to_additive] theorem surjective_tupleMulMap_iff (A : Fin k → Set M) :
    Function.Surjective (tupleMulMap A) ↔ (List.ofFn A).prod = Set.univ := by
  rw [← Set.range_eq_univ, range_tupleMulMap]

/-- `A : Fin k → Set M` forms an *exact tuple factorization* of `M` if `Set.tupleMulMap A` is
bijective. -/
@[to_additive IsAddTupleFactorization
  /-- `A : Fin k → Set M` forms an *exact additive tuple factorization* of `M` if
  `Set.tupleAddMap A` is bijective. -/]
def IsTupleFactorization (A : Fin k → Set M) : Prop := Function.Bijective (tupleMulMap A)

/-- Defining bijectivity characterization of `Set.IsTupleFactorization`. -/
@[to_additive isAddTupleFactorization_def]
theorem isTupleFactorization_def (A : Fin k → Set M) :
    IsTupleFactorization A ↔ Function.Bijective (tupleMulMap A) := by rw [IsTupleFactorization]

@[to_additive isAddTupleFactorization_iff]
theorem isTupleFactorization_iff (A : Fin k → Set M) :
    IsTupleFactorization A ↔ ∀ m : M, ∃! x : (i : Fin k) → A i, tupleMulMap A x = m := by
  rw [isTupleFactorization_def, Function.bijective_iff_existsUnique]

/-- An exact tuple factorization has bijective ordered multiplication map. -/
@[to_additive] theorem IsTupleFactorization.bijective {A : Fin k → Set M}
    (h : IsTupleFactorization A) : Function.Bijective (tupleMulMap A) := h

/-- An exact tuple factorization has injective ordered multiplication map. -/
@[to_additive] theorem IsTupleFactorization.injective {A : Fin k → Set M}
    (h : IsTupleFactorization A) : Function.Injective (tupleMulMap A) := h.1

/-- An exact tuple factorization has surjective ordered multiplication map. -/
@[to_additive] theorem IsTupleFactorization.surjective {A : Fin k → Set M}
    (h : IsTupleFactorization A) : Function.Surjective (tupleMulMap A) := h.2

/-- Every element of `M` admits a unique tuple representation under `Set.IsTupleFactorization`. -/
@[to_additive] theorem IsTupleFactorization.existsUnique {A : Fin k → Set M}
    (h : IsTupleFactorization A) (m : M) :
    ∃! x : (i : Fin k) → A i, tupleMulMap A x = m := (isTupleFactorization_iff A).mp h m

/-- Bundled equivalence `((i : Fin k) → A i) ≃ M` induced by an exact tuple factorization. -/
@[to_additive /-- Bundled equivalence `((i : Fin k) → A i) ≃ M` from `IsAddTupleFactorization`. -/]
noncomputable def IsTupleFactorization.equiv {A : Fin k → Set M}
    (h : IsTupleFactorization A) : ((i : Fin k) → A i) ≃ M :=
  Equiv.ofBijective (tupleMulMap A) h.bijective

@[to_additive (attr := simp, grind =)]
theorem IsTupleFactorization.equiv_apply {A : Fin k → Set M} (h : IsTupleFactorization A)
    (x : (i : Fin k) → A i) : h.equiv x = tupleMulMap A x := by rw [equiv, Equiv.ofBijective_apply]

@[to_additive (attr := simp, grind =)]
theorem IsTupleFactorization.tupleMulMap_equiv_symm {A : Fin k → Set M}
    (h : IsTupleFactorization A) (m : M) :
    tupleMulMap A (h.equiv.symm m) = m := h.equiv.apply_symm_apply m

/-- The pointwise product `(List.ofFn A).prod` of an exact tuple factorization covers `M`. -/
@[to_additive] theorem IsTupleFactorization.prod_eq_univ {A : Fin k → Set M}
    (h : IsTupleFactorization A) : (List.ofFn A).prod = Set.univ :=
  (surjective_tupleMulMap_iff A).mp h.surjective

/-- Every factor `A i` in an exact tuple factorization of a monoid is nonempty. -/
@[to_additive] theorem IsTupleFactorization.nonempty {A : Fin k → Set M}
    (h : IsTupleFactorization A) (i : Fin k) : (A i).Nonempty := by
  obtain ⟨x, -⟩ := h.surjective 1; exact ⟨(x i).1, (x i).2⟩

/-- In an exact tuple factorization, `∏ i, Nat.card (A i) = Nat.card M`. -/
@[to_additive IsAddTupleFactorization.finset_prod_card_eq]
theorem IsTupleFactorization.finset_prod_card_eq {A : Fin k → Set M}
    (h : IsTupleFactorization A) : (∏ i : Fin k, Nat.card (A i)) = Nat.card M := by
  rw [← Nat.card_pi]; exact Nat.card_congr h.equiv

/-- In an exact tuple factorization, `(List.ofFn fun i ↦ Nat.card (A i)).prod = Nat.card M`. -/
@[to_additive IsAddTupleFactorization.card_prod_eq]
theorem IsTupleFactorization.card_prod_eq {A : Fin k → Set M} (h : IsTupleFactorization A) :
    (List.ofFn fun i ↦ Nat.card (A i)).prod = Nat.card M := by
  rw [Fin.prod_ofFn, h.finset_prod_card_eq]

section FiniteMonoid
variable {M' : Type*} [Monoid M'] [Finite M']
/-- **Finite-monoid characterization**: on a finite monoid `M'`, `A : Fin k' → Set M'` is an exact
tuple factorization iff `(List.ofFn A).prod = Set.univ` and
`(List.ofFn fun i ↦ Nat.card (A i)).prod = Nat.card M'`. -/
@[to_additive isAddTupleFactorization_iff_sum_eq_univ_and_card_eq]
theorem isTupleFactorization_iff_prod_eq_univ_and_card_eq {k' : ℕ} (A : Fin k' → Set M') :
    IsTupleFactorization A ↔
      (List.ofFn A).prod = Set.univ ∧ (List.ofFn fun i ↦ Nat.card (A i)).prod = Nat.card M' := by
  rw [isTupleFactorization_def, Nat.bijective_iff_surjective_and_card,
    surjective_tupleMulMap_iff, Nat.card_pi, ← Fin.prod_ofFn]
end FiniteMonoid

@[to_additive (attr := simp, grind =) isAddTupleFactorization_one_iff]
theorem isTupleFactorization_one_iff (A : Fin 1 → Set M) :
    IsTupleFactorization A ↔ A 0 = Set.univ := by
  rw [isTupleFactorization_def, Function.Bijective, surjective_tupleMulMap_iff]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun x y hxy ↦ funext fun i ↦ ?_, h⟩⟩
  rw [Fin.eq_zero i]; exact Subtype.ext (by simpa only [tupleMulMap_one] using hxy)

/-- Ordered interior pointwise product `A₁ * ⋯ * A_{k-2}` of `A : Fin k → Set M` (`2 ≤ k`). -/
@[to_additive /-- Ordered interior pointwise sum `A₁ + ⋯ + A_{k-2}` (`2 ≤ k`). -/]
def tupleInteriorProd (hk : 2 ≤ k) (A : Fin k → Set M) : Set M :=
  (List.ofFn fun j : Fin (k - 2) ↦ A ⟨j.1 + 1, by omega⟩).prod

/-- Explicit `List.ofFn` formula for `Set.tupleInteriorProd`. -/
@[to_additive] theorem tupleInteriorProd_def (hk : 2 ≤ k) (A : Fin k → Set M) :
    tupleInteriorProd hk A = (List.ofFn fun j : Fin (k - 2) ↦ A ⟨j.1 + 1, by omega⟩).prod := by
  rw [tupleInteriorProd]

@[to_additive (attr := simp, grind =)]
theorem tupleInteriorProd_two (hk : 2 ≤ 2) (A : Fin 2 → Set M) :
    tupleInteriorProd hk A = 1 := by simp [tupleInteriorProd]

@[to_additive (attr := simp, grind =)]
theorem tupleInteriorProd_three (hk : 2 ≤ 3) (A : Fin 3 → Set M) :
    tupleInteriorProd hk A = A 1 := by simp [tupleInteriorProd]

/-- **Three-way decomposition**: for `2 ≤ k`, `(List.ofFn A).prod` equals
`A 0 * tupleInteriorProd hk A * A (k - 1)`. -/
@[to_additive] theorem prod_ofFn_eq_first_mul_tupleInteriorProd_mul_last (hk : 2 ≤ k)
    (A : Fin k → Set M) :
    (List.ofFn A).prod = A ⟨0, by omega⟩ * tupleInteriorProd hk A * A ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.prod_concat, ← mul_assoc,
    tupleInteriorProd_def]; rfl

/-- **Interior collision obstruction (injectivity)**: for `2 ≤ k`, if `1` and `x ≠ 1` lie in
`A 0`, `1` and `y` lie in `A (k - 1)`, and `g ∈ tupleInteriorProd hk A` satisfies `x * g * y = g`,
then `Set.tupleMulMap A` is not injective. -/
@[to_additive] theorem not_injective_tupleMulMap_of_mul_interior_mul_eq (hk : 2 ≤ k)
    {A : Fin k → Set M} (h1_first : (1 : M) ∈ A ⟨0, by omega⟩)
    {x : M} (hx : x ∈ A ⟨0, by omega⟩) (hx1 : x ≠ 1)
    (h1_last : (1 : M) ∈ A ⟨k - 1, by omega⟩) {y : M} (hy : y ∈ A ⟨k - 1, by omega⟩)
    {g : M} (hg : g ∈ tupleInteriorProd hk A) (heq : x * g * y = g) :
    ¬ Function.Injective (tupleMulMap A) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [tupleInteriorProd_def, ← range_tupleMulMap] at hg; obtain ⟨z, rfl⟩ := hg
  let u : (i : Fin (m + 2)) → A i := Fin.cons ⟨1, h1_first⟩ (Fin.snoc z ⟨1, h1_last⟩)
  let v : (i : Fin (m + 2)) → A i := Fin.cons ⟨x, hx⟩ (Fin.snoc z ⟨y, hy⟩)
  intro hinj
  have huv : tupleMulMap A v = tupleMulMap A u := by
    rw [tupleMulMap_cons, tupleMulMap_snoc, tupleMulMap_cons, tupleMulMap_snoc]
    change x * (tupleMulMap _ z * y) = 1 * (tupleMulMap _ z * 1)
    rw [← mul_assoc, heq, mul_one, one_mul]
  exact hx1 (congrArg (fun w : (i : Fin (m + 2)) → A i ↦ (w 0 : M)) (hinj huv))

/-- **Interior collision obstruction (factorization)**: under the hypotheses of
`Set.not_injective_tupleMulMap_of_mul_interior_mul_eq`, `A` is not an exact tuple factorization. -/
@[to_additive not_isAddTupleFactorization_of_add_interior_add_eq]
theorem not_isTupleFactorization_of_mul_interior_mul_eq (hk : 2 ≤ k) {A : Fin k → Set M}
    (h1_first : (1 : M) ∈ A ⟨0, by omega⟩) {x : M} (hx : x ∈ A ⟨0, by omega⟩) (hx1 : x ≠ 1)
    (h1_last : (1 : M) ∈ A ⟨k - 1, by omega⟩) {y : M} (hy : y ∈ A ⟨k - 1, by omega⟩)
    {g : M} (hg : g ∈ tupleInteriorProd hk A) (heq : x * g * y = g) :
    ¬ IsTupleFactorization A :=
  fun hA ↦ not_injective_tupleMulMap_of_mul_interior_mul_eq
    hk h1_first hx hx1 h1_last hy hg heq hA.injective

/-- Transport an exact tuple factorization along a monoid isomorphism `e : M ≃* N`. -/
@[to_additive] theorem IsTupleFactorization.image_mulEquiv {A : Fin k → Set M}
    (h : IsTupleFactorization A) (e : M ≃* N) : IsTupleFactorization (fun i ↦ e '' A i) := by
  let p : ((i : Fin k) → A i) ≃ ((i : Fin k) → e '' A i) :=
    Equiv.piCongrRight fun i ↦ e.toEquiv.image (A i)
  have hcomp : tupleMulMap (fun i ↦ e '' A i) ∘ p = e ∘ tupleMulMap A := by
    funext x; change (List.ofFn fun i ↦ e (x i : M)).prod = e (List.ofFn fun i ↦ (x i : M)).prod
    rw [map_list_prod]; exact congrArg List.prod List.map_ofFn.symm
  rw [isTupleFactorization_def, ← p.bijective_comp, hcomp]; exact e.bijective.comp h.bijective

@[to_additive (attr := simp) isAddTupleFactorization_image_addEquiv_iff]
theorem isTupleFactorization_image_mulEquiv_iff (e : M ≃* N) (A : Fin k → Set M) :
    IsTupleFactorization (fun i ↦ e '' A i) ↔ IsTupleFactorization A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_mulEquiv e⟩
  have himg : (fun i ↦ e.symm '' (e '' A i)) = A :=
    funext fun i ↦ (Set.image_image e.symm e (A i)).trans (by simp)
  exact himg ▸ h.image_mulEquiv e.symm

end Monoid

section GroupComplementBridges

variable {G : Type*} [Group G] {k : ℕ}

@[to_additive isAddTupleFactorization_two_iff_isComplement]
theorem isTupleFactorization_two_iff_isComplement (A : Fin 2 → Set G) :
    IsTupleFactorization A ↔ Subgroup.IsComplement (A 0) (A 1) := by
  let e : A 0 × A 1 ≃ ((i : Fin 2) → A i) := (piFinTwoEquiv fun i ↦ ↥(A i)).symm
  have heq : tupleMulMap A ∘ e = fun p : A 0 × A 1 ↦ (p.1 : G) * p.2 :=
    funext fun p ↦ by simp [e, tupleMulMap_two]
  rw [isTupleFactorization_def, Subgroup.IsComplement, ← e.bijective_comp, heq]

/-- **Head binary complement splitting**: in an exact `k`-fold subset factorization (`0 < k`),
`A 0` and the suffix product `A₁ * ⋯ * A_{k-1}` form an exact binary complement pair in `G`. -/
@[to_additive] theorem IsTupleFactorization.isComplement_first (hk : 0 < k) {A : Fin k → Set G}
    (hA : IsTupleFactorization A) :
    Subgroup.IsComplement (A ⟨0, hk⟩)
      ((List.ofFn fun j : Fin (k - 1) ↦ A ⟨j.1 + 1, by omega⟩).prod) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  let B : Fin m → Set G := fun j ↦ A j.succ
  let c : A 0 × ((j : Fin m) → B j) ≃ ((i : Fin (m + 1)) → A i) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun x ↦ (x 0, fun j ↦ x j.succ)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun x ↦ Fin.cons_self_tail x }
  have hbij : Function.Bijective (fun p : A 0 × ((j : Fin m) → B j) ↦
      (p.1 : G) * tupleMulMap B p.2) := by
    have hcomp : (fun p : A 0 × ((j : Fin m) → B j) ↦ (p.1 : G) * tupleMulMap B p.2) =
        tupleMulMap A ∘ c := funext fun p ↦ (tupleMulMap_cons A p.1 p.2).symm
    rw [hcomp, c.bijective_comp]; exact hA.bijective
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨a₁, t₁, ht₁⟩ ⟨a₂, t₂, ht₂⟩ heq
    rw [← range_tupleMulMap] at ht₁ ht₂; obtain ⟨y₁, rfl⟩ := ht₁; obtain ⟨y₂, rfl⟩ := ht₂
    obtain ⟨ha, hy⟩ := Prod.ext_iff.mp (hbij.1 (a₁ := (a₁, y₁)) (a₂ := (a₂, y₂)) heq)
    exact Prod.ext ha (Subtype.ext (congrArg (tupleMulMap B) hy))
  · obtain ⟨⟨a, y⟩, rfl⟩ := hbij.2 g
    exact ⟨(a, ⟨tupleMulMap B y, range_tupleMulMap B ▸ ⟨y, rfl⟩⟩), rfl⟩

/-- **Tail binary complement splitting**: in an exact `k`-fold subset factorization (`0 < k`),
the prefix product `A₀ * ⋯ * A_{k-2}` and `A (k - 1)` form an exact binary complement pair. -/
@[to_additive] theorem IsTupleFactorization.isComplement_last (hk : 0 < k) {A : Fin k → Set G}
    (hA : IsTupleFactorization A) :
    Subgroup.IsComplement ((List.ofFn fun j : Fin (k - 1) ↦ A ⟨j.1, by omega⟩).prod)
      (A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  let B : Fin m → Set G := fun j ↦ A j.castSucc
  let c : ((j : Fin m) → B j) × A (Fin.last m) ≃ ((i : Fin (m + 1)) → A i) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun x ↦ (fun j ↦ x j.castSucc, x (Fin.last m))
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun x ↦ Fin.snoc_init_self x }
  have hbij : Function.Bijective (fun p : ((j : Fin m) → B j) × A (Fin.last m) ↦
      tupleMulMap B p.1 * (p.2 : G)) := by
    have hcomp : (fun p : ((j : Fin m) → B j) × A (Fin.last m) ↦ tupleMulMap B p.1 * (p.2 : G)) =
        tupleMulMap A ∘ c := funext fun p ↦ (tupleMulMap_snoc A p.1 p.2).symm
    rw [hcomp, c.bijective_comp]; exact hA.bijective
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨⟨s₁, hs₁⟩, b₁⟩ ⟨⟨s₂, hs₂⟩, b₂⟩ heq
    rw [← range_tupleMulMap] at hs₁ hs₂; obtain ⟨y₁, rfl⟩ := hs₁; obtain ⟨y₂, rfl⟩ := hs₂
    obtain ⟨hy, hb⟩ := Prod.ext_iff.mp (hbij.1 (a₁ := (y₁, b₁)) (a₂ := (y₂, b₂)) heq)
    exact Prod.ext (Subtype.ext (congrArg (tupleMulMap B) hy)) hb
  · obtain ⟨⟨y, b⟩, rfl⟩ := hbij.2 g
    exact ⟨(⟨tupleMulMap B y, range_tupleMulMap B ▸ ⟨y, rfl⟩⟩, b), rfl⟩

end GroupComplementBridges

/-! ### 2. Szabó–Sands / Bergman Outer Translation Invariance and Identity Normalization -/

section OuterTranslation

variable {G : Type*} [Group G] {k : ℕ}

/-- Left-translate the first factor (`i = 0`) of `A : Fin k → Set G` by `{g}`. -/
@[to_additive tupleLeftAddTranslate
  /-- Left-translate the first factor (`i = 0`) of `A : Fin k → Set G` by `{g}` additively. -/]
def tupleLeftTranslate (g : G) (A : Fin k → Set G) : Fin k → Set G :=
  fun i ↦ if (i : ℕ) = 0 then {g} * A i else A i

/-- Right-translate the last factor (`i + 1 = k`) of `A : Fin k → Set G` by `{h}`. -/
@[to_additive tupleRightAddTranslate
  /-- Right-translate the last factor (`i + 1 = k`) of `A : Fin k → Set G` by `{h}` additively. -/]
def tupleRightTranslate (h : G) (A : Fin k → Set G) : Fin k → Set G :=
  fun i ↦ if (i : ℕ) + 1 = k then A i * {h} else A i

/-- Simultaneously left-translate `A 0` by `{g}` and right-translate `A (k - 1)` by `{h}`. -/
@[to_additive tupleOuterAddTranslate
  /-- Simultaneously left-translate `A 0` and right-translate `A (k - 1)` additively. -/]
def tupleOuterTranslate (g h : G) (A : Fin k → Set G) : Fin k → Set G :=
  tupleRightTranslate h (tupleLeftTranslate g A)

/-- Defining formula for `Set.tupleLeftTranslate`. -/
@[to_additive tupleLeftAddTranslate_def]
theorem tupleLeftTranslate_def (g : G) (A : Fin k → Set G) :
    tupleLeftTranslate g A = fun i : Fin k ↦ if (i : ℕ) = 0 then {g} * A i else A i := by
  funext i; rw [tupleLeftTranslate]

/-- Defining formula for `Set.tupleRightTranslate`. -/
@[to_additive tupleRightAddTranslate_def]
theorem tupleRightTranslate_def (h : G) (A : Fin k → Set G) :
    tupleRightTranslate h A = fun i : Fin k ↦ if (i : ℕ) + 1 = k then A i * {h} else A i := by
  funext i; rw [tupleRightTranslate]

/-- Defining formula for `Set.tupleOuterTranslate`. -/
@[to_additive tupleOuterAddTranslate_def]
theorem tupleOuterTranslate_def (g h : G) (A : Fin k → Set G) :
    tupleOuterTranslate g h A = tupleRightTranslate h (tupleLeftTranslate g A) := by
  rw [tupleOuterTranslate]

@[to_additive tupleLeftAddTranslate_apply]
theorem tupleLeftTranslate_apply (g : G) (A : Fin k → Set G) (i : Fin k) :
    tupleLeftTranslate g A i = if (i : ℕ) = 0 then {g} * A i else A i := by rw [tupleLeftTranslate]

@[to_additive tupleRightAddTranslate_apply]
theorem tupleRightTranslate_apply (h : G) (A : Fin k → Set G) (i : Fin k) :
    tupleRightTranslate h A i = if (i : ℕ) + 1 = k then A i * {h} else A i := by
  rw [tupleRightTranslate]

@[to_additive (attr := simp, grind =) tupleLeftAddTranslate_first]
theorem tupleLeftTranslate_first (hk : 0 < k) (g : G) (A : Fin k → Set G) :
    tupleLeftTranslate g A ⟨0, hk⟩ = {g} * A ⟨0, hk⟩ := by simp only [tupleLeftTranslate, ite_true]

/-- At any nonzero index, `Set.tupleLeftTranslate` leaves `A i` unchanged. -/
@[to_additive tupleLeftAddTranslate_of_ne_zero]
theorem tupleLeftTranslate_of_ne_zero (g : G) (A : Fin k → Set G) {i : Fin k} (hi : (i : ℕ) ≠ 0) :
    tupleLeftTranslate g A i = A i := by simp only [tupleLeftTranslate, hi, ↓reduceIte]

@[to_additive (attr := simp, grind =) tupleRightAddTranslate_last]
theorem tupleRightTranslate_last (hk : 0 < k) (h : G) (A : Fin k → Set G) :
    tupleRightTranslate h A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =
      A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * {h} := by
  rw [tupleRightTranslate_apply]; dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; simp only [↓reduceIte]

/-- Below the last index, `Set.tupleRightTranslate` leaves `A i` unchanged. -/
@[to_additive tupleRightAddTranslate_of_succ_ne]
theorem tupleRightTranslate_of_succ_ne (h : G) (A : Fin k → Set G) {i : Fin k}
    (hi : (i : ℕ) + 1 ≠ k) : tupleRightTranslate h A i = A i := by
  simp only [tupleRightTranslate, hi, ↓reduceIte]

/-- For `2 ≤ k`, `Set.tupleOuterTranslate g h A` at index `0` equals `{g} * A 0`. -/
@[to_additive tupleOuterAddTranslate_first]
theorem tupleOuterTranslate_first (hk : 2 ≤ k) (g h : G) (A : Fin k → Set G) :
    tupleOuterTranslate g h A ⟨0, by omega⟩ = {g} * A ⟨0, by omega⟩ := by
  rw [tupleOuterTranslate_def, tupleRightTranslate_of_succ_ne _ _ (by simp; omega),
    tupleLeftTranslate_first]

/-- For `2 ≤ k`, `Set.tupleOuterTranslate g h A` at index `k - 1` equals `A (k - 1) * {h}`. -/
@[to_additive tupleOuterAddTranslate_last]
theorem tupleOuterTranslate_last (hk : 2 ≤ k) (g h : G) (A : Fin k → Set G) :
    tupleOuterTranslate g h A ⟨k - 1, by omega⟩ = A ⟨k - 1, by omega⟩ * {h} := by
  have hk0 : 0 < k := by omega
  have hlast : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ := rfl
  rw [tupleOuterTranslate_def, hlast, tupleRightTranslate_last hk0,
    tupleLeftTranslate_of_ne_zero _ _ (by simp; omega)]

/-- At any interior index (`i ≠ 0` and `i + 1 ≠ k`), `Set.tupleOuterTranslate` fixes `A i`. -/
@[to_additive tupleOuterAddTranslate_interior]
theorem tupleOuterTranslate_interior (g h : G) (A : Fin k → Set G) {i : Fin k}
    (hi0 : (i : ℕ) ≠ 0) (hik : (i : ℕ) + 1 ≠ k) : tupleOuterTranslate g h A i = A i := by
  rw [tupleOuterTranslate_def, tupleRightTranslate_of_succ_ne _ _ hik,
    tupleLeftTranslate_of_ne_zero _ _ hi0]

@[to_additive (attr := simp, grind =)]
theorem tupleInteriorProd_tupleLeftTranslate (hk : 2 ≤ k) (g : G) (A : Fin k → Set G) :
    tupleInteriorProd hk (tupleLeftTranslate g A) = tupleInteriorProd hk A := by
  simp [tupleInteriorProd, tupleLeftTranslate]

@[to_additive (attr := simp, grind =)]
theorem tupleInteriorProd_tupleRightTranslate (hk : 2 ≤ k) (h : G) (A : Fin k → Set G) :
    tupleInteriorProd hk (tupleRightTranslate h A) = tupleInteriorProd hk A := by
  rw [tupleInteriorProd_def, tupleInteriorProd_def]
  exact congrArg List.prod (congrArg List.ofFn
    (funext fun j ↦ tupleRightTranslate_of_succ_ne h A (by simp; omega)))

@[to_additive (attr := simp, grind =)]
theorem tupleInteriorProd_tupleOuterTranslate (hk : 2 ≤ k) (g h : G) (A : Fin k → Set G) :
    tupleInteriorProd hk (tupleOuterTranslate g h A) = tupleInteriorProd hk A := by
  rw [tupleOuterTranslate_def, tupleInteriorProd_tupleRightTranslate,
    tupleInteriorProd_tupleLeftTranslate]

@[to_additive tupleLeftAddTranslateFactorEquiv]
private def tupleLeftTranslateFactorEquiv (g : G) (A : Fin k → Set G) (i : Fin k) :
    A i ≃ ↥(tupleLeftTranslate g A i) where
  toFun s := ⟨if (i : ℕ) = 0 then g * s.1 else s.1, by
    by_cases hi : (i : ℕ) = 0 <;> simp only [tupleLeftTranslate_apply, hi, ↓reduceIte]
    exacts [⟨g, rfl, s.1, s.2, rfl⟩, s.2]⟩
  invFun x := ⟨if (i : ℕ) = 0 then g⁻¹ * x.1 else x.1, by
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]
      have hx : x.1 ∈ {g} * A i := by
        simpa only [tupleLeftTranslate_apply, hi, ↓reduceIte] using x.2
      rcases hx with ⟨u, hu, s, hs, heq⟩; change u * s = x.1 at heq
      rw [Set.mem_singleton_iff.mp hu] at heq; rwa [← heq, inv_mul_cancel_left]
    · simpa only [tupleLeftTranslate_apply, hi, ↓reduceIte] using x.2⟩
  left_inv s := by apply Subtype.ext; by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  right_inv x := by apply Subtype.ext; by_cases hi : (i : ℕ) = 0 <;> simp [hi]

@[to_additive tupleRightAddTranslateFactorEquiv]
private def tupleRightTranslateFactorEquiv (h : G) (A : Fin k → Set G) (i : Fin k) :
    A i ≃ ↥(tupleRightTranslate h A i) where
  toFun s := ⟨if (i : ℕ) + 1 = k then s.1 * h else s.1, by
    by_cases hi : (i : ℕ) + 1 = k <;> simp only [tupleRightTranslate_apply, hi, ↓reduceIte]
    exacts [⟨s.1, s.2, h, rfl, rfl⟩, s.2]⟩
  invFun x := ⟨if (i : ℕ) + 1 = k then x.1 * h⁻¹ else x.1, by
    by_cases hi : (i : ℕ) + 1 = k
    · simp only [hi, ↓reduceIte]
      have hx : x.1 ∈ A i * {h} := by
        simpa only [tupleRightTranslate_apply, hi, ↓reduceIte] using x.2
      rcases hx with ⟨s, hs, v, hv, heq⟩; change s * v = x.1 at heq
      rw [Set.mem_singleton_iff.mp hv] at heq; rwa [← heq, mul_inv_cancel_right]
    · simpa only [tupleRightTranslate_apply, hi, ↓reduceIte] using x.2⟩
  left_inv s := by apply Subtype.ext; by_cases hi : (i : ℕ) + 1 = k <;> simp [hi]
  right_inv x := by apply Subtype.ext; by_cases hi : (i : ℕ) + 1 = k <;> simp [hi]

@[to_additive (attr := simp, grind =) cardinal_mk_tupleLeftAddTranslate]
theorem cardinal_mk_tupleLeftTranslate (g : G) (A : Fin k → Set G) (i : Fin k) :
    Cardinal.mk ↥(tupleLeftTranslate g A i) = Cardinal.mk ↥(A i) :=
  Cardinal.mk_congr (tupleLeftTranslateFactorEquiv g A i).symm

/-- Left outer translation preserves `Nat.card` at every index. -/
@[to_additive (attr := grind =) card_tupleLeftAddTranslate]
theorem card_tupleLeftTranslate (g : G) (A : Fin k → Set G) (i : Fin k) :
    Nat.card ↥(tupleLeftTranslate g A i) = Nat.card ↥(A i) :=
  Nat.card_congr (tupleLeftTranslateFactorEquiv g A i).symm

@[to_additive (attr := simp, grind =) ncard_tupleLeftAddTranslate]
theorem ncard_tupleLeftTranslate (g : G) (A : Fin k → Set G) (i : Fin k) :
    (tupleLeftTranslate g A i).ncard = (A i).ncard := by
  simp only [← Nat.card_coe_set_eq, card_tupleLeftTranslate]

@[to_additive (attr := simp, grind =) cardinal_mk_tupleRightAddTranslate]
theorem cardinal_mk_tupleRightTranslate (h : G) (A : Fin k → Set G) (i : Fin k) :
    Cardinal.mk ↥(tupleRightTranslate h A i) = Cardinal.mk ↥(A i) :=
  Cardinal.mk_congr (tupleRightTranslateFactorEquiv h A i).symm

/-- Right outer translation preserves `Nat.card` at every index. -/
@[to_additive (attr := grind =) card_tupleRightAddTranslate]
theorem card_tupleRightTranslate (h : G) (A : Fin k → Set G) (i : Fin k) :
    Nat.card ↥(tupleRightTranslate h A i) = Nat.card ↥(A i) :=
  Nat.card_congr (tupleRightTranslateFactorEquiv h A i).symm

@[to_additive (attr := simp, grind =) ncard_tupleRightAddTranslate]
theorem ncard_tupleRightTranslate (h : G) (A : Fin k → Set G) (i : Fin k) :
    (tupleRightTranslate h A i).ncard = (A i).ncard := by
  simp only [← Nat.card_coe_set_eq, card_tupleRightTranslate]

@[to_additive (attr := simp, grind =) cardinal_mk_tupleOuterAddTranslate]
theorem cardinal_mk_tupleOuterTranslate (g h : G) (A : Fin k → Set G) (i : Fin k) :
    Cardinal.mk ↥(tupleOuterTranslate g h A i) = Cardinal.mk ↥(A i) := by
  rw [tupleOuterTranslate_def, cardinal_mk_tupleRightTranslate, cardinal_mk_tupleLeftTranslate]

/-- Two-sided outer translation preserves `Nat.card` at every index. -/
@[to_additive (attr := grind =) card_tupleOuterAddTranslate]
theorem card_tupleOuterTranslate (g h : G) (A : Fin k → Set G) (i : Fin k) :
    Nat.card ↥(tupleOuterTranslate g h A i) = Nat.card ↥(A i) := by
  rw [tupleOuterTranslate_def, card_tupleRightTranslate, card_tupleLeftTranslate]

@[to_additive (attr := simp, grind =) ncard_tupleOuterAddTranslate]
theorem ncard_tupleOuterTranslate (g h : G) (A : Fin k → Set G) (i : Fin k) :
    (tupleOuterTranslate g h A i).ncard = (A i).ncard := by
  rw [tupleOuterTranslate_def, ncard_tupleRightTranslate, ncard_tupleLeftTranslate]

@[to_additive (attr := simp, grind =) isAddTupleFactorization_tupleLeftAddTranslate_iff]
theorem isTupleFactorization_tupleLeftTranslate_iff (g : G) (A : Fin k → Set G) :
    IsTupleFactorization (tupleLeftTranslate g A) ↔ IsTupleFactorization A := by
  cases k with
  | zero => rw [show tupleLeftTranslate g A = A from funext fun i ↦ i.elim0]
  | succ m =>
    let e := Equiv.piCongrRight (tupleLeftTranslateFactorEquiv g A)
    have hcomp : tupleMulMap (tupleLeftTranslate g A) ∘ e = Equiv.mulLeft g ∘ tupleMulMap A := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, (Fin.cons_self_tail (e x)).symm,
        tupleMulMap_cons]
      conv_rhs => rw [(Fin.cons_self_tail x).symm, tupleMulMap_cons]
      have h0 : ((e x 0 : tupleLeftTranslate g A 0) : G) = g * (x 0 : G) := by
        simp [e, tupleLeftTranslateFactorEquiv]
      have htail : tupleMulMap (fun j ↦ tupleLeftTranslate g A j.succ) (Fin.tail (e x)) =
          tupleMulMap (fun j ↦ A j.succ) (Fin.tail x) := by
        rw [tupleMulMap_def, tupleMulMap_def]
        exact congrArg List.prod (congrArg List.ofFn
          (funext fun j ↦ by simp [e, Fin.tail, tupleLeftTranslateFactorEquiv]))
      rw [h0, htail, Equiv.coe_mulLeft]; dsimp only; rw [mul_assoc]
    rw [isTupleFactorization_def, isTupleFactorization_def, ← e.bijective_comp, hcomp,
      (Equiv.mulLeft g).comp_bijective]

@[to_additive (attr := simp, grind =) isAddTupleFactorization_tupleRightAddTranslate_iff]
theorem isTupleFactorization_tupleRightTranslate_iff (h : G) (A : Fin k → Set G) :
    IsTupleFactorization (tupleRightTranslate h A) ↔ IsTupleFactorization A := by
  cases k with
  | zero => rw [show tupleRightTranslate h A = A from funext fun i ↦ i.elim0]
  | succ m =>
    let e := Equiv.piCongrRight (tupleRightTranslateFactorEquiv h A)
    have hcomp : tupleMulMap (tupleRightTranslate h A) ∘ e = Equiv.mulRight h ∘ tupleMulMap A := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, (Fin.snoc_init_self (e x)).symm,
        tupleMulMap_snoc]
      conv_rhs => rw [(Fin.snoc_init_self x).symm, tupleMulMap_snoc]
      have hlast : ((e x (Fin.last m) : tupleRightTranslate h A (Fin.last m)) : G) =
          (x (Fin.last m) : G) * h := by simp [e, tupleRightTranslateFactorEquiv]
      have hinit : tupleMulMap (fun j ↦ tupleRightTranslate h A j.castSucc) (Fin.init (e x)) =
          tupleMulMap (fun j ↦ A j.castSucc) (Fin.init x) := by
        rw [tupleMulMap_def, tupleMulMap_def]
        exact congrArg List.prod (congrArg List.ofFn
          (funext fun j ↦ by simp [e, Fin.init, tupleRightTranslateFactorEquiv, j.isLt.ne]))
      rw [hlast, hinit, Equiv.coe_mulRight]; dsimp only; rw [mul_assoc]
    rw [isTupleFactorization_def, isTupleFactorization_def, ← e.bijective_comp, hcomp,
      (Equiv.mulRight h).comp_bijective]

@[to_additive (attr := simp, grind =) isAddTupleFactorization_tupleOuterAddTranslate_iff]
theorem isTupleFactorization_tupleOuterTranslate_iff (g h : G) (A : Fin k → Set G) :
    IsTupleFactorization (tupleOuterTranslate g h A) ↔ IsTupleFactorization A := by
  rw [tupleOuterTranslate_def, isTupleFactorization_tupleRightTranslate_iff,
    isTupleFactorization_tupleLeftTranslate_iff]

/-- **Identity normalization (Sands–Szabó / Bergman)**: for any exact `k`-fold subset factorization
`A : Fin k → Set G` with `0 < k`, outer translation produces an exact `k`-fold subset factorization
`A'` preserving `Cardinal.mk`, `Nat.card`, and `Set.ncard` at every index such that `1 ∈ A' 0` and
`1 ∈ A' (k - 1)`. -/
@[to_additive] theorem IsTupleFactorization.exists_one_mem_first_and_last (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) :
    ∃ A' : Fin k → Set G, IsTupleFactorization A' ∧
      (∀ i, Cardinal.mk ↥(A' i) = Cardinal.mk ↥(A i)) ∧
      (∀ i, Nat.card ↥(A' i) = Nat.card ↥(A i)) ∧ (∀ i, (A' i).ncard = (A i).ncard) ∧
      (1 : G) ∈ A' ⟨0, hk⟩ ∧ (1 : G) ∈ A' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty ⟨0, hk⟩
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : (1 : G) ∈ tupleLeftTranslate a₀⁻¹ A ⟨0, hk⟩ := by
      rw [tupleLeftTranslate_first]; exact ⟨a₀⁻¹, rfl, a₀, ha₀, inv_mul_cancel a₀⟩
    exact ⟨tupleLeftTranslate a₀⁻¹ A,
      (isTupleFactorization_tupleLeftTranslate_iff a₀⁻¹ A).mpr hA,
      cardinal_mk_tupleLeftTranslate a₀⁻¹ A, card_tupleLeftTranslate a₀⁻¹ A,
      ncard_tupleLeftTranslate a₀⁻¹ A, h1, h1⟩
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨b₀, hb₀⟩ := hA.nonempty ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    refine ⟨tupleOuterTranslate a₀⁻¹ b₀⁻¹ A,
      (isTupleFactorization_tupleOuterTranslate_iff a₀⁻¹ b₀⁻¹ A).mpr hA,
      cardinal_mk_tupleOuterTranslate a₀⁻¹ b₀⁻¹ A, card_tupleOuterTranslate a₀⁻¹ b₀⁻¹ A,
      ncard_tupleOuterTranslate a₀⁻¹ b₀⁻¹ A, ?_, ?_⟩
    · rw [tupleOuterTranslate_first hk2]; exact ⟨a₀⁻¹, rfl, a₀, ha₀, inv_mul_cancel a₀⟩
    · change (1 : G) ∈ tupleOuterTranslate a₀⁻¹ b₀⁻¹ A ⟨k - 1, by omega⟩
      rw [tupleOuterTranslate_last hk2]; exact ⟨b₀, hb₀, b₀⁻¹, rfl, mul_inv_cancel b₀⟩

/-- Prescribed-cardinality wrapper for `Set.IsTupleFactorization.exists_one_mem_first_and_last`. -/
@[to_additive] theorem IsTupleFactorization.exists_one_mem_first_and_last_of_card_eq (hk : 0 < k)
    {A : Fin k → Set G} {n : Fin k → ℕ} (hA : IsTupleFactorization A)
    (hn : ∀ i, Nat.card ↥(A i) = n i) :
    ∃ A' : Fin k → Set G, IsTupleFactorization A' ∧ (∀ i, Nat.card ↥(A' i) = n i) ∧
      (1 : G) ∈ A' ⟨0, hk⟩ ∧ (1 : G) ∈ A' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  obtain ⟨A', hA', -, hcard, -, h1_first, h1_last⟩ := hA.exists_one_mem_first_and_last hk
  exact ⟨A', hA', fun i ↦ (hcard i).trans (hn i), h1_first, h1_last⟩

end OuterTranslation

end Set

/-! ### 3. Bergman's Difference-Closure Subgroup Identities and Order Divisibility -/

namespace Subgroup

section DifferenceClosure

variable {G : Type*} [Group G]

/-- **Bergman's left difference-closure identity**: for `g ∈ S`,
`Subgroup.closure (S⁻¹ * S) = Subgroup.closure ({g⁻¹} * S)`. -/
@[to_additive] theorem closure_inv_mul_self_eq {S : Set G} {g : G} (hg : g ∈ S) :
    closure (S⁻¹ * S) = closure ({g⁻¹} * S) := by
  refine le_antisymm ((closure_le _).mpr ?_)
    (closure_mono (Set.mul_subset_mul
      (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hg)) Set.Subset.rfl))
  rintro _ ⟨u, hu, y, hy, rfl⟩
  have hu' : g⁻¹ * u⁻¹ ∈ closure ({g⁻¹} * S) :=
    subset_closure ⟨g⁻¹, rfl, u⁻¹, Set.mem_inv.mp hu, rfl⟩
  have hy' : g⁻¹ * y ∈ closure ({g⁻¹} * S) := subset_closure ⟨g⁻¹, rfl, y, hy, rfl⟩
  simpa [mul_assoc] using mul_mem (inv_mem hu') hy'

/-- **Bergman's right difference-closure identity**: for `g ∈ S`,
`Subgroup.closure (S * S⁻¹) = Subgroup.closure (S * {g⁻¹})`. -/
@[to_additive] theorem closure_mul_inv_self_eq {S : Set G} {g : G} (hg : g ∈ S) :
    closure (S * S⁻¹) = closure (S * {g⁻¹}) := by
  refine le_antisymm ((closure_le _).mpr ?_)
    (closure_mono (Set.mul_subset_mul Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hg))))
  rintro _ ⟨x, hx, u, hu, rfl⟩
  have hx' : x * g⁻¹ ∈ closure (S * {g⁻¹}) := subset_closure ⟨x, hx, g⁻¹, rfl, rfl⟩
  have hu' : u⁻¹ * g⁻¹ ∈ closure (S * {g⁻¹}) :=
    subset_closure ⟨u⁻¹, Set.mem_inv.mp hu, g⁻¹, rfl, rfl⟩
  simpa [mul_assoc] using mul_mem hx' (inv_mem hu')

/-- For `{1, a} : Set G`, `Subgroup.closure ({1, a}⁻¹ * {1, a}) = Subgroup.zpowers a`. -/
@[to_additive] theorem closure_inv_mul_pair_one (a : G) :
    closure (({1, a} : Set G)⁻¹ * {1, a}) = zpowers a := by
  rw [closure_inv_mul_self_eq (Set.mem_insert 1 {a})]
  have hset : ({(1 : G)⁻¹} : Set G) * {1, a} = {1, a} := by simp
  rw [hset, zpowers_eq_closure]
  refine le_antisymm ((closure_le _).mpr fun x hx ↦ ?_) (closure_mono (Set.subset_insert 1 {a}))
  rcases hx with rfl | rfl; exacts [one_mem _, subset_closure (Set.mem_singleton x)]

/-- For `{1, a} : Set G`, `Subgroup.closure ({1, a} * {1, a}⁻¹) = Subgroup.zpowers a`. -/
@[to_additive] theorem closure_mul_inv_pair_one (a : G) :
    closure (({1, a} : Set G) * ({1, a} : Set G)⁻¹) = zpowers a := by
  rw [closure_mul_inv_self_eq (Set.mem_insert 1 {a})]
  have hset : ({1, a} : Set G) * {(1 : G)⁻¹} = {1, a} := by simp
  rw [hset, zpowers_eq_closure]
  refine le_antisymm ((closure_le _).mpr fun x hx ↦ ?_) (closure_mono (Set.subset_insert 1 {a}))
  rcases hx with rfl | rfl; exacts [one_mem _, subset_closure (Set.mem_singleton x)]

@[to_additive] private def conjEquiv (g : G) : G ≃* G where
  toFun x := g * x * g⁻¹
  invFun x := g⁻¹ * x * g
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]

@[to_additive] private theorem map_conjEquiv_closure_inv_mul_self {S : Set G} {g : G} (hg : g ∈ S) :
    map (conjEquiv g).toMonoidHom (closure (S⁻¹ * S)) = closure (S * S⁻¹) := by
  rw [closure_inv_mul_self_eq hg, closure_mul_inv_self_eq hg, MonoidHom.map_closure]
  congr 1; ext x
  exact ⟨by rintro ⟨_, ⟨_, rfl, s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, g⁻¹, rfl, by simp [conjEquiv]⟩,
    by rintro ⟨s, hs, _, rfl, rfl⟩; exact ⟨g⁻¹ * s, ⟨g⁻¹, rfl, s, hs, rfl⟩, by simp [conjEquiv]⟩⟩

/-- Conjugation by `g ∈ S` maps `Subgroup.closure (S⁻¹ * S)` onto `Subgroup.closure (S * S⁻¹)`. -/
theorem map_conj_closure_inv_mul_self {S : Set G} {g : G} (hg : g ∈ S) :
    map (MulAut.conj g).toMonoidHom (closure (S⁻¹ * S)) = closure (S * S⁻¹) :=
  map_conjEquiv_closure_inv_mul_self hg

/-- **Unconditional difference-closure isomorphism**: for every subset `S : Set G` (empty, finite,
or infinite), `Subgroup.closure (S⁻¹ * S) ≃* Subgroup.closure (S * S⁻¹)`. -/
@[to_additive /-- **Unconditional additive difference-closure isomorphism** for `S : Set G`. -/]
noncomputable def closureInvMulEquivClosureMulInv (S : Set G) :
    closure (S⁻¹ * S) ≃* closure (S * S⁻¹) := by
  classical
  by_cases hS : S.Nonempty
  · exact ((closure (S⁻¹ * S)).equivMapOfInjective (conjEquiv hS.some).toMonoidHom
      (conjEquiv hS.some).injective).trans
      (MulEquiv.subgroupCongr (map_conjEquiv_closure_inv_mul_self hS.some_mem))
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]; exact MulEquiv.subgroupCongr (by simp)

/-- Unconditional `Cardinal` equality between `Subgroup.closure (S⁻¹ * S)` and
`Subgroup.closure (S * S⁻¹)`. -/
@[to_additive] theorem cardinal_mk_closure_inv_mul_eq_cardinal_mk_closure_mul_inv (S : Set G) :
    Cardinal.mk ↥(closure (S⁻¹ * S)) = Cardinal.mk ↥(closure (S * S⁻¹)) :=
  Cardinal.mk_congr (closureInvMulEquivClosureMulInv S).toEquiv

/-- Unconditional `Nat.card` equality between `Subgroup.closure (S⁻¹ * S)` and
`Subgroup.closure (S * S⁻¹)`. -/
@[to_additive] theorem card_closure_inv_mul_eq_card_closure_mul_inv (S : Set G) :
    Nat.card ↥(closure (S⁻¹ * S)) = Nat.card ↥(closure (S * S⁻¹)) :=
  Nat.card_congr (closureInvMulEquivClosureMulInv S).toEquiv

end DifferenceClosure

section ComplementDivisibility

variable {G : Type*} [Group G]

/-- **Bergman's left complement fiber bijection**: if `Subgroup.IsComplement S T` and `g ∈ S`,
multiplication restricts to `↥S × ↥{t ∈ T | g * t ∈ closure (S * S⁻¹)} ≃ ↥(closure (S * S⁻¹))`. -/
@[to_additive /-- **Bergman's left complement fiber bijection (additive)** for `g ∈ S`. -/]
noncomputable def IsComplement.closureMulInvEquiv {S T : Set G} (hST : IsComplement S T)
    {g : G} (hg : g ∈ S) :
    ↥S × ↥{t ∈ T | g * t ∈ closure (S * S⁻¹)} ≃ ↥(closure (S * S⁻¹)) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1 : G) * p.2.1, by
      have hsg : (p.1 : G) * g⁻¹ ∈ closure (S * S⁻¹) :=
        subset_closure ⟨p.1.1, p.1.2, g⁻¹, Set.inv_mem_inv.mpr hg, rfl⟩
      simpa [mul_assoc] using (closure (S * S⁻¹)).mul_mem hsg p.2.2.2⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hpair := hST.1 (a₁ := (p₁.1, ⟨p₁.2.1, p₁.2.2.1⟩)) (a₂ := (p₂.1, ⟨p₂.2.1, p₂.2.2.1⟩))
        (congrArg Subtype.val heq)
      obtain ⟨hs, ht⟩ := Prod.ext_iff.mp hpair
      exact Prod.ext hs (Subtype.ext (congrArg (fun x : ↥T ↦ x.1) ht)),
     by
      rintro ⟨u, hu⟩; obtain ⟨⟨s, t⟩, hst⟩ := hST.2 u; change (s : G) * (t : G) = u at hst
      have hgs : g * (s : G)⁻¹ ∈ closure (S * S⁻¹) :=
        subset_closure ⟨g, hg, (s : G)⁻¹, Set.inv_mem_inv.mpr s.2, rfl⟩
      have hgt : g * (t : G) ∈ closure (S * S⁻¹) := by
        have hmul := (closure (S * S⁻¹)).mul_mem hgs hu
        rwa [← hst, ← mul_assoc, inv_mul_cancel_right] at hmul
      exact ⟨(s, ⟨t.1, t.2, hgt⟩), Subtype.ext hst⟩⟩

@[to_additive (attr := simp, grind =)]
theorem IsComplement.coe_closureMulInvEquiv_apply {S T : Set G} (hST : IsComplement S T)
    {g : G} (hg : g ∈ S) (p : ↥S × ↥{t ∈ T | g * t ∈ closure (S * S⁻¹)}) :
    (hST.closureMulInvEquiv hg p : G) = (p.1 : G) * p.2.1 := by rw [closureMulInvEquiv]; rfl

/-- **Bergman's right complement fiber bijection**: if `Subgroup.IsComplement S T` and `g ∈ T`,
multiplication restricts to `↥{s ∈ S | s * g ∈ closure (T⁻¹ * T)} × ↥T ≃ ↥(closure (T⁻¹ * T))`. -/
@[to_additive /-- **Bergman's right complement fiber bijection (additive)** for `g ∈ T`. -/]
noncomputable def IsComplement.closureInvMulEquiv {S T : Set G} (hST : IsComplement S T)
    {g : G} (hg : g ∈ T) :
    ↥{s ∈ S | s * g ∈ closure (T⁻¹ * T)} × ↥T ≃ ↥(closure (T⁻¹ * T)) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1.1 : G) * p.2, by
      have hgt : g⁻¹ * (p.2 : G) ∈ closure (T⁻¹ * T) :=
        subset_closure ⟨g⁻¹, Set.inv_mem_inv.mpr hg, p.2.1, p.2.2, rfl⟩
      simpa [mul_assoc] using (closure (T⁻¹ * T)).mul_mem p.1.2.2 hgt⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hpair := hST.1 (a₁ := (⟨p₁.1.1, p₁.1.2.1⟩, p₁.2)) (a₂ := (⟨p₂.1.1, p₂.1.2.1⟩, p₂.2))
        (congrArg Subtype.val heq)
      obtain ⟨hs, ht⟩ := Prod.ext_iff.mp hpair
      exact Prod.ext (Subtype.ext (congrArg (fun x : ↥S ↦ x.1) hs)) ht,
     by
      rintro ⟨v, hv⟩; obtain ⟨⟨s, t⟩, hst⟩ := hST.2 v; change (s : G) * (t : G) = v at hst
      have htg : (t : G)⁻¹ * g ∈ closure (T⁻¹ * T) :=
        subset_closure ⟨(t : G)⁻¹, Set.inv_mem_inv.mpr t.2, g, hg, rfl⟩
      have hsg : (s : G) * g ∈ closure (T⁻¹ * T) := by
        have hmul := (closure (T⁻¹ * T)).mul_mem hv htg
        rwa [← hst, mul_assoc, mul_inv_cancel_left] at hmul
      exact ⟨(⟨s.1, s.2, hsg⟩, t), Subtype.ext hst⟩⟩

@[to_additive (attr := simp, grind =)]
theorem IsComplement.coe_closureInvMulEquiv_apply {S T : Set G} (hST : IsComplement S T)
    {g : G} (hg : g ∈ T) (p : ↥{s ∈ S | s * g ∈ closure (T⁻¹ * T)} × ↥T) :
    (hST.closureInvMulEquiv hg p : G) = (p.1.1 : G) * p.2 := by rw [closureInvMulEquiv]; rfl

/-- **Bergman's left divisibility lemma (`S * S⁻¹` form)**: in a finite group `G`, if
`Subgroup.IsComplement S T`, then `Nat.card S ∣ Nat.card ↥(Subgroup.closure (S * S⁻¹))`. -/
@[to_additive] theorem IsComplement.card_left_dvd_card_closure_mul_inv [Finite G] {S T : Set G}
    (hST : IsComplement S T) : Nat.card S ∣ Nat.card ↥(closure (S * S⁻¹)) := by
  classical
  let _ := Fintype.ofFinite G; obtain ⟨g, hg⟩ := hST.nonempty_left
  refine ⟨Fintype.card ↥{t ∈ T | g * t ∈ closure (S * S⁻¹)}, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod] using
    Fintype.card_congr (hST.closureMulInvEquiv hg).symm

/-- **Bergman's left divisibility lemma (`S⁻¹ * S` form)**: in a finite group `G`, if
`Subgroup.IsComplement S T`, then `Nat.card S ∣ Nat.card ↥(Subgroup.closure (S⁻¹ * S))`. -/
@[to_additive] theorem IsComplement.card_left_dvd_card_closure_inv_mul [Finite G] {S T : Set G}
    (hST : IsComplement S T) : Nat.card S ∣ Nat.card ↥(closure (S⁻¹ * S)) := by
  rw [card_closure_inv_mul_eq_card_closure_mul_inv]; exact hST.card_left_dvd_card_closure_mul_inv

/-- **Bergman's right divisibility lemma (`T⁻¹ * T` form)**: in a finite group `G`, if
`Subgroup.IsComplement S T`, then `Nat.card T ∣ Nat.card ↥(Subgroup.closure (T⁻¹ * T))`. -/
@[to_additive] theorem IsComplement.card_right_dvd_card_closure_inv_mul [Finite G] {S T : Set G}
    (hST : IsComplement S T) : Nat.card T ∣ Nat.card ↥(closure (T⁻¹ * T)) := by
  classical
  let _ := Fintype.ofFinite G; obtain ⟨g, hg⟩ := hST.nonempty_right
  refine ⟨Fintype.card ↥{s ∈ S | s * g ∈ closure (T⁻¹ * T)}, ?_⟩
  rw [mul_comm]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod] using
    Fintype.card_congr (hST.closureInvMulEquiv hg).symm

/-- **Bergman's right divisibility lemma (`T * T⁻¹` form)**: in a finite group `G`, if
`Subgroup.IsComplement S T`, then `Nat.card T ∣ Nat.card ↥(Subgroup.closure (T * T⁻¹))`. -/
@[to_additive] theorem IsComplement.card_right_dvd_card_closure_mul_inv [Finite G] {S T : Set G}
    (hST : IsComplement S T) : Nat.card T ∣ Nat.card ↥(closure (T * T⁻¹)) := by
  rw [← card_closure_inv_mul_eq_card_closure_mul_inv]; exact hST.card_right_dvd_card_closure_inv_mul

end ComplementDivisibility

end Subgroup

namespace Set

section TupleDivisibility

variable {G : Type*} [Group G] [Finite G] {k : ℕ}

/-- In a finite group `G`, `Nat.card (A 0)` divides `Nat.card ↥(Subgroup.closure ((A 0)⁻¹ * A 0))`
for any exact `k`-fold subset factorization `A` (`0 < k`). -/
@[to_additive] theorem IsTupleFactorization.card_first_dvd_card_closure_inv_mul (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) :
    Nat.card ↥(A ⟨0, hk⟩) ∣ Nat.card ↥(Subgroup.closure ((A ⟨0, hk⟩)⁻¹ * A ⟨0, hk⟩)) :=
  (hA.isComplement_first hk).card_left_dvd_card_closure_inv_mul

/-- In a finite group `G`, `Nat.card (A 0)` divides `Nat.card ↥(Subgroup.closure (A 0 * (A 0)⁻¹))`
for any exact `k`-fold subset factorization `A` (`0 < k`). -/
@[to_additive] theorem IsTupleFactorization.card_first_dvd_card_closure_mul_inv (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) :
    Nat.card ↥(A ⟨0, hk⟩) ∣ Nat.card ↥(Subgroup.closure (A ⟨0, hk⟩ * (A ⟨0, hk⟩)⁻¹)) :=
  (hA.isComplement_first hk).card_left_dvd_card_closure_mul_inv

/-- In a finite group `G`, `Nat.card (A (k - 1))` divides
`Nat.card ↥(Subgroup.closure ((A (k - 1))⁻¹ * A (k - 1)))` (`0 < k`). -/
@[to_additive] theorem IsTupleFactorization.card_last_dvd_card_closure_inv_mul (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) :
    Nat.card ↥(A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ∣
      Nat.card ↥(Subgroup.closure
        ((A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)⁻¹ * A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)) :=
  (hA.isComplement_last hk).card_right_dvd_card_closure_inv_mul

/-- In a finite group `G`, `Nat.card (A (k - 1))` divides
`Nat.card ↥(Subgroup.closure (A (k - 1) * (A (k - 1))⁻¹))` (`0 < k`). -/
@[to_additive] theorem IsTupleFactorization.card_last_dvd_card_closure_mul_inv (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) :
    Nat.card ↥(A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ∣
      Nat.card ↥(Subgroup.closure
        (A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * (A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)⁻¹)) :=
  (hA.isComplement_last hk).card_right_dvd_card_closure_mul_inv

@[to_additive] private theorem card_pair_one_of_ne {H : Type*} [One H] {a : H} (ha : a ≠ 1) :
    Nat.card ↥({1, a} : Set H) = 2 := by
  classical
  simpa [Nat.card_eq_fintype_card] using (Finset.card_pair ha.symm : ({1, a} : Finset H).card = 2)

/-- If the first factor of an exact `k`-fold subset factorization of a finite group `G` (`0 < k`)
is `{1, a}` with `a ≠ 1`, then `2 ∣ orderOf a`. -/
@[to_additive] theorem IsTupleFactorization.two_dvd_orderOf_of_first_eq_pair (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) {a : G}
    (h0 : A ⟨0, hk⟩ = {1, a}) (ha : a ≠ 1) : 2 ∣ orderOf a := by
  have hdvd := hA.card_first_dvd_card_closure_inv_mul hk
  rwa [h0, card_pair_one_of_ne ha, Subgroup.closure_inv_mul_pair_one, Nat.card_zpowers] at hdvd

/-- If the last factor of an exact `k`-fold subset factorization of a finite group `G` (`0 < k`)
is `{1, b}` with `b ≠ 1`, then `2 ∣ orderOf b`. -/
@[to_additive] theorem IsTupleFactorization.two_dvd_orderOf_of_last_eq_pair (hk : 0 < k)
    {A : Fin k → Set G} (hA : IsTupleFactorization A) {b : G}
    (hlast : A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = {1, b}) (hb : b ≠ 1) : 2 ∣ orderOf b := by
  have hdvd := hA.card_last_dvd_card_closure_inv_mul hk
  rwa [hlast, card_pair_one_of_ne hb, Subgroup.closure_inv_mul_pair_one, Nat.card_zpowers] at hdvd

end TupleDivisibility

/-! ### 4. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- **Domain-authentic positive witness in `DihedralGroup 4` (order `8 = 2 * 2 * 2`)**: the
`3`-tuple `0 ↦ {r 1, r 3}`, `1 ↦ {1, r 1}`, `2 ↦ {1, sr 0}` is an exact `3`-fold subset
factorization of `DihedralGroup 4` with `Nat.card (A i) = 2` for every `i`, yet neither `A 0`
(`1 ∉ A 0`) nor `A 1` (`r 1 * r 1 = r 2 ∉ A 1`) is the carrier of any subgroup. -/
theorem dihedralGroup_four_three_tupleFactorization_witness :
    let A : Fin 3 → Set (DihedralGroup 4) := fun
      | 0 => {DihedralGroup.r 1, DihedralGroup.r 3}
      | 1 => {1, DihedralGroup.r 1}
      | 2 => {1, DihedralGroup.sr 0}
    IsTupleFactorization A ∧ (∀ i : Fin 3, Nat.card ↥(A i) = 2) ∧ (1 : DihedralGroup 4) ∉ A 0 ∧
      (¬ ∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = A 0) ∧
      (¬ ∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = A 1) := by
  intro A
  have hcard0 : Nat.card ↥(A 0) = 2 := by
    have hfin : ({DihedralGroup.r 1, DihedralGroup.r 3} : Finset (DihedralGroup 4)).card = 2 := by
      decide
    simpa [A, Nat.card_eq_fintype_card] using hfin
  have hcard1 : Nat.card ↥(A 1) = 2 :=
    card_pair_one_of_ne (by decide : (DihedralGroup.r 1 : DihedralGroup 4) ≠ 1)
  have hcard2 : Nat.card ↥(A 2) = 2 :=
    card_pair_one_of_ne (by decide : (DihedralGroup.sr 0 : DihedralGroup 4) ≠ 1)
  have huniv : (List.ofFn A).prod = Set.univ := by
    rw [prod_ofFn_eq_first_mul_tupleInteriorProd_mul_last (by decide : 2 ≤ 3) A,
      tupleInteriorProd_three]
    refine Set.eq_univ_of_forall fun g ↦ ?_
    have hrot : ∀ j : ZMod 4, DihedralGroup.r j ∈ A ⟨0, by omega⟩ * A 1 := by
      intro j; fin_cases j
      · exact ⟨DihedralGroup.r 3, Or.inr rfl, DihedralGroup.r 1, Or.inr rfl, by decide⟩
      · exact ⟨DihedralGroup.r 1, Or.inl rfl, 1, Or.inl rfl, mul_one _⟩
      · exact ⟨DihedralGroup.r 1, Or.inl rfl, DihedralGroup.r 1, Or.inr rfl, by decide⟩
      · exact ⟨DihedralGroup.r 3, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
    rcases g with i | i
    · exact ⟨DihedralGroup.r i, hrot i, 1, Or.inl rfl, mul_one _⟩
    · exact ⟨DihedralGroup.r (-i), hrot (-i), DihedralGroup.sr 0, Or.inr rfl, by simp⟩
  have hfact : IsTupleFactorization A := by
    rw [isTupleFactorization_iff_prod_eq_univ_and_card_eq]
    refine ⟨huniv, ?_⟩
    rw [Fin.prod_ofFn, Fin.prod_univ_three, hcard0, hcard1, hcard2, DihedralGroup.nat_card]; rfl
  have h1not0 : (1 : DihedralGroup 4) ∉ A 0 := by
    change DihedralGroup.r 0 ∉ ({DihedralGroup.r 1, DihedralGroup.r 3} : Set (DihedralGroup 4))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hnotSub1 : ¬ ∃ H : Subgroup (DihedralGroup 4), (H : Set (DihedralGroup 4)) = A 1 := by
    rintro ⟨H, hH⟩
    have hr1 : (DihedralGroup.r 1 : DihedralGroup 4) ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact Or.inr rfl
    have hr2 : (DihedralGroup.r 1 * DihedralGroup.r 1 : DihedralGroup 4) ∈ A 1 :=
      hH ▸ H.mul_mem hr1 hr1
    change DihedralGroup.r 1 * DihedralGroup.r 1 ∈
      ({1, DihedralGroup.r 1} : Set (DihedralGroup 4)) at hr2
    revert hr2; decide
  refine ⟨hfact, fun i ↦ ?_, h1not0, fun ⟨H, hH⟩ ↦ h1not0 (hH ▸ H.one_mem), hnotSub1⟩
  fin_cases i; exacts [hcard0, hcard1, hcard2]

/-- **Domain-authentic sharpness witness in `DihedralGroup 6` (order `12`)**: the `4`-element
subset `S = {r 0, r 1, r 2, r 3}` satisfies `Nat.card S = 4 ∣ 12 = Nat.card (DihedralGroup 6)`,
yet `Nat.card ↥(Subgroup.closure (S⁻¹ * S)) = 6` (`¬ (4 ∣ 6)`), so by Bergman's divisibility
theorem `S` has neither a right nor a left subset complement in `DihedralGroup 6` and cannot occur
as the first or last factor of any exact `k`-fold subset factorization (`0 < k`). -/
theorem dihedralGroup_six_four_subset_not_complement_witness :
    let S : Set (DihedralGroup 6) :=
      {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3}
    Nat.card ↥S = 4 ∧ Nat.card (DihedralGroup 6) = 12 ∧
      (Nat.card ↥S ∣ Nat.card (DihedralGroup 6)) ∧
      Nat.card ↥(Subgroup.closure (S⁻¹ * S)) = 6 ∧
      (¬ ∃ T : Set (DihedralGroup 6), Subgroup.IsComplement S T) ∧
      (¬ ∃ T : Set (DihedralGroup 6), Subgroup.IsComplement T S) ∧
      (∀ {k : ℕ} (hk : 0 < k) (A : Fin k → Set (DihedralGroup 6)),
        (A ⟨0, hk⟩ = S ∨ A ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = S) →
          ¬ IsTupleFactorization A) := by
  intro S
  have hcardS : Nat.card ↥S = 4 := by
    have hfin : ({DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3} :
        Finset (DihedralGroup 6)).card = 4 := by decide
    simpa [S, Nat.card_eq_fintype_card] using hfin
  have hcardG : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  have hcl : Subgroup.closure (S⁻¹ * S) = Subgroup.zpowers (DihedralGroup.r 1) := by
    rw [Subgroup.closure_inv_mul_self_eq (Or.inl rfl : (1 : DihedralGroup 6) ∈ S)]
    have hset : ({(1 : DihedralGroup 6)⁻¹} : Set (DihedralGroup 6)) * S = S := by simp
    rw [hset, Subgroup.zpowers_eq_closure]
    refine le_antisymm ((Subgroup.closure_le _).mpr fun x hx ↦ ?_)
      (Subgroup.closure_mono (fun _ hx ↦ Or.inr (Or.inl (Set.mem_singleton_iff.mp hx))))
    rw [← Subgroup.zpowers_eq_closure]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · exact (by decide : (DihedralGroup.r 1 : DihedralGroup 6) ^ (2 : ℕ) = DihedralGroup.r 2) ▸
        Subgroup.npow_mem_zpowers _ 2
    · exact (by decide : (DihedralGroup.r 1 : DihedralGroup 6) ^ (3 : ℕ) = DihedralGroup.r 3) ▸
        Subgroup.npow_mem_zpowers _ 3
  have hcardCl : Nat.card ↥(Subgroup.closure (S⁻¹ * S)) = 6 := by
    rw [hcl, Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hndvd : ¬ (Nat.card ↥S ∣ Nat.card ↥(Subgroup.closure (S⁻¹ * S))) := by
    rw [hcardS, hcardCl]; decide
  refine ⟨hcardS, hcardG, by rw [hcardS, hcardG]; decide, hcardCl, ?_, ?_, ?_⟩
  · rintro ⟨T, hST⟩; exact hndvd hST.card_left_dvd_card_closure_inv_mul
  · rintro ⟨T, hTS⟩; exact hndvd hTS.card_right_dvd_card_closure_inv_mul
  · rintro k hk A (h0 | hlast) hA
    · exact hndvd (h0 ▸ hA.card_first_dvd_card_closure_inv_mul hk)
    · exact hndvd (hlast ▸ hA.card_last_dvd_card_closure_inv_mul hk)

end Witnesses

end Set
