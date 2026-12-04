/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.PermHomomesy
public import PaperLib.Order.Interval.IntervalClosedSet
public import PaperLib.Order.Interval.ShellablePoset

import Mathlib.Tactic.FinCases

/-!
# Products of Two Chains, Maximal-Minus-Minimal Statistics, and Rowmotion Conjectures

This module develops paper-independent order-theoretic and dynamical combinatorics API for
products of two finite chains `Fin m × Fin n`, maximal elements and the maximal-minus-minimal
element statistic on finite posets, and canonical `Prop` formulations of open conjectures on
interval-closed set rowmotion on products of two chains (Elder–Lafrenière–McNicholas–Striker–Welch
2024). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Order.prodChainGradeOrder`: the coordinate-sum `ℕ`-grading `(i, j) ↦ i.val + j.val` on
  `Fin m × Fin n`.
* `Order.maximalElems`: the set of maximal elements of a subset `s ⊆ P` in a preordered set.
* `Order.maxMinusMin`, `Order.maxMinusMinRat`: the integer- and rational-valued
  maximal-minus-minimal statistic `#(max s) - #(min s)` on finite preordered sets.
* `Order.IntervalClosedSet.SignedCardHomomesyConjecture`: open `0`-homomesy conjecture for signed
  cardinality under interval-closed set rowmotion on `Fin m × Fin n` (`m ∈ {2, 3}`, `m + n - 1`
  even).
* `Order.IntervalClosedSet.MaxMinusMinHomomesyConjecture`: open `0`-homomesy conjecture for
  `Order.maxMinusMinRat` under interval-closed set rowmotion on `Fin m × Fin n`.
* `Order.IntervalClosedSet.typicalOrbitFraction`,
  `Order.IntervalClosedSet.TypicalOrbitSizeConjecture`: the fraction of interval-closed sets of
  `Fin m × Fin n` in rowmotion orbits of size `m + n + 1` and the conjecture that it tends to `1`
  as `n → ∞`.

## Main results

* `Order.prodChainGradeOrder_def`, `Order.prodChainGradeOrder_grade`: definitional and pointwise
  evaluation of the coordinate-sum grading.
* `Order.maximalElems_subset`, `Order.maximalElems_empty`, `Order.maximalElems_singleton`,
  `Order.exists_mem_maximalElems_ge`, `Order.image_maximalElems`,
  `Order.isAntichain_maximalElems`: basic properties, finitary existence, order-isomorphism
  equivariance, and antichain property of maximal elements.
* `Order.maxMinusMin_empty`, `Order.maxMinusMin_singleton`,
  `Order.maxMinusMin_univ_of_boundedOrder`, `Order.maxMinusMin_image`,
  `Order.maxMinusMinRat_empty`, `Order.maxMinusMinRat_singleton`: vanishing and equivariance
  identities for the maximal-minus-minimal statistic.
* `Order.IntervalClosedSet.typicalOrbitFraction_nonneg`,
  `Order.IntervalClosedSet.typicalOrbitFraction_le_one`: unit-interval bounds for the typical
  orbit fraction.
* `Order.IntervalClosedSet.maxMinusMin_isMesic_fin_one_prod_fin_one`,
  `Order.IntervalClosedSet.signedCard_isMesic_fin_two_prod_fin_one`: concrete base-case homomesy
  verifications on `Fin 1 × Fin 1` and `Fin 2 × Fin 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* J. Propp and T. Roby, *Homomesy in products of two chains*, Electron. J. Combin. **22** (2015),
  no. 3, Paper #P3.4, doi:10.37236/3579.
* J. Elder, N. Lafrenière, E. McNicholas, J. Striker, and A. Welch, *Toggling, rowmotion, and
  homomesy on interval-closed sets*, J. Comb. (2024), doi:10.4310/joc.240906223550.
-/

public section

namespace Order

/-! ### 1. Coordinate-Sum Grading on Products of Two Finite Chains -/

section ProdChainGrade

/-- The coordinate-sum `ℕ`-grading on the product `Fin m × Fin n` of two finite chains, mapping
`(i, j)` to `i.val + j.val`. Declared as a definition rather than a global instance. -/
@[instance_reducible]
def prodChainGradeOrder (m n : ℕ) : GradeOrder ℕ (Fin m × Fin n) where
  grade p := p.1.val + p.2.val
  grade_strictMono :=
    (@Order.gradeOrderProd (Fin m) (Fin n) _ _
      (GradeOrder.finToNat m) (GradeOrder.finToNat n)).grade_strictMono
  covBy_grade :=
    (@Order.gradeOrderProd (Fin m) (Fin n) _ _
      (GradeOrder.finToNat m) (GradeOrder.finToNat n)).covBy_grade

/-- Definitional unfolding of `Order.prodChainGradeOrder`. -/
theorem prodChainGradeOrder_def (m n : ℕ) :
    prodChainGradeOrder m n =
      @Order.gradeOrderProd (Fin m) (Fin n) _ _
        (GradeOrder.finToNat m) (GradeOrder.finToNat n) := by
  rfl

/-- The coordinate-sum grade of `p : Fin m × Fin n` under `Order.prodChainGradeOrder m n` is
`p.1.val + p.2.val`. -/
@[simp, grind =]
theorem prodChainGradeOrder_grade (m n : ℕ) (p : Fin m × Fin n) :
    @grade ℕ (Fin m × Fin n) _ _ (prodChainGradeOrder m n) p = p.1.val + p.2.val := by
  rfl

end ProdChainGrade

/-! ### 2. Maximal Elements and the Maximal-Minus-Minimal Statistic -/

section MaxElements

variable {P Q : Type*}

section Preorder

variable [Preorder P] [Preorder Q]

/-- The set of maximal elements of a subset `s ⊆ P`. -/
def maximalElems (s : Set P) : Set P := {x | Maximal (· ∈ s) x}

/-- Definitional unfolding of `Order.maximalElems`. -/
theorem maximalElems_def (s : Set P) : maximalElems s = {x | Maximal (· ∈ s) x} := by rfl

/-- Membership criterion for `Order.maximalElems`. -/
@[simp, grind =]
theorem mem_maximalElems_iff {s : Set P} {x : P} :
    x ∈ maximalElems s ↔ Maximal (· ∈ s) x := Iff.rfl

/-- Every maximal element of `s` belongs to `s`. -/
theorem maximalElems_subset (s : Set P) : maximalElems s ⊆ s :=
  fun _ hx ↦ hx.prop

/-- The empty set has no maximal elements. -/
@[simp]
theorem maximalElems_empty : maximalElems (∅ : Set P) = ∅ := by
  ext x
  simp [maximalElems, Maximal]

/-- The unique element of a singleton is its sole maximal element. -/
@[simp]
theorem maximalElems_singleton (x : P) : maximalElems ({x} : Set P) = {x} := by
  ext y
  simp only [mem_maximalElems_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.prop, by rintro rfl; exact ⟨rfl, fun _ hz _ ↦ hz ▸ le_rfl⟩⟩

/-- In a finite preordered set, every element of `s` lies below a maximal element of `s`. -/
theorem exists_mem_maximalElems_ge [Finite P] {s : Set P} {x : P} (hx : x ∈ s) :
    ∃ m ∈ maximalElems s, x ≤ m := by
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ s) x hx
  exact ⟨m, hm, hxm⟩

/-- Order isomorphisms commute with `Order.maximalElems`. -/
theorem image_maximalElems (e : P ≃o Q) (s : Set P) :
    e '' maximalElems s = maximalElems (e '' s) := by
  ext y
  simp only [Set.mem_image, mem_maximalElems_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.prop, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hxz
    exact e.le_iff_le.mpr (hx.le_of_ge hz (e.le_iff_le.mp hxz))
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.prop
    refine ⟨x, ⟨hx, fun z hz hxz ↦ ?_⟩, rfl⟩
    exact e.le_iff_le.mp (hy.le_of_ge ⟨z, hz, rfl⟩ (e.le_iff_le.mpr hxz))

end Preorder

section PartialOrder

variable [PartialOrder P]

/-- The maximal elements of any subset of a poset form an antichain. -/
theorem isAntichain_maximalElems (s : Set P) : IsAntichain (· ≤ ·) (maximalElems s) :=
  fun _ hx _ hy hne hxy ↦ hne (hx.eq_of_le hy.prop hxy)

end PartialOrder

end MaxElements

section MaxMinusMin

variable {P Q : Type*}

section Preorder

variable [Preorder P] [Fintype P] [Preorder Q] [Fintype Q]

/-- The integer-valued maximal-minus-minimal statistic `#(max s) - #(min s)` of a subset `s` of
a finite preordered set `P`. -/
noncomputable def maxMinusMin (s : Set P) : ℤ := by
  classical
  exact ((Finset.univ.filter (· ∈ maximalElems s)).card : ℤ) -
    ((Finset.univ.filter (· ∈ minElements s)).card : ℤ)

/-- Definitional evaluation of `Order.maxMinusMin` using any decidable membership predicates. -/
theorem maxMinusMin_def (s : Set P)
    [DecidablePred (· ∈ maximalElems s)] [DecidablePred (· ∈ minElements s)] :
    maxMinusMin s =
      ((Finset.univ.filter (· ∈ maximalElems s)).card : ℤ) -
        ((Finset.univ.filter (· ∈ minElements s)).card : ℤ) := by
  classical
  simp only [maxMinusMin]
  congr 1 <;> exact congrArg (fun t : Finset P ↦ (t.card : ℤ)) (Finset.filter_congr_decidable _ _ _)

/-- The maximal-minus-minimal statistic of the empty set is `0`. -/
@[simp]
theorem maxMinusMin_empty : maxMinusMin (∅ : Set P) = 0 := by
  classical
  simp [maxMinusMin_def]

/-- The maximal-minus-minimal statistic of a singleton `{x}` is `0`. -/
@[simp]
theorem maxMinusMin_singleton (x : P) : maxMinusMin ({x} : Set P) = 0 := by
  classical
  have hmin : minElements ({x} : Set P) = {x} := by
    ext y
    simp only [mem_minElements_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.prop, by rintro rfl; exact ⟨rfl, fun _ hz _ ↦ hz ▸ le_rfl⟩⟩
  rw [maxMinusMin_def, maximalElems_singleton, hmin, sub_self]

/-- Order isomorphisms preserve `Order.maxMinusMin`. -/
theorem maxMinusMin_image (e : P ≃o Q) (s : Set P) :
    maxMinusMin (e '' s) = maxMinusMin s := by
  classical
  rw [maxMinusMin_def, maxMinusMin_def, ← image_maximalElems e s, ← image_minElements e s]
  have hcard : ∀ t : Set P,
      (Finset.univ.filter (· ∈ e '' t)).card = (Finset.univ.filter (· ∈ t)).card := by
    intro t
    have himg : Finset.univ.filter (· ∈ e '' t) =
        (Finset.univ.filter (· ∈ t)).image e := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_image]
    rw [himg, Finset.card_image_of_injective _ e.injective]
  rw [hcard, hcard]

/-- Rational-valued maximal-minus-minimal statistic `#(max s) - #(min s)` of a subset `s` of a
finite preordered set `P`. -/
noncomputable def maxMinusMinRat (s : Set P) : ℚ := (maxMinusMin s : ℚ)

/-- Definitional unfolding of `Order.maxMinusMinRat`. -/
theorem maxMinusMinRat_def (s : Set P) : maxMinusMinRat s = (maxMinusMin s : ℚ) := by rfl

/-- The rational maximal-minus-minimal statistic of the empty set is `0`. -/
@[simp]
theorem maxMinusMinRat_empty : maxMinusMinRat (∅ : Set P) = 0 := by
  rw [maxMinusMinRat_def, maxMinusMin_empty, Int.cast_zero]

/-- The rational maximal-minus-minimal statistic of a singleton `{x}` is `0`. -/
@[simp]
theorem maxMinusMinRat_singleton (x : P) : maxMinusMinRat ({x} : Set P) = 0 := by
  rw [maxMinusMinRat_def, maxMinusMin_singleton, Int.cast_zero]

end Preorder

section BoundedOrder

variable [PartialOrder P] [Fintype P] [BoundedOrder P]

/-- In a finite bounded poset, `Set.univ` has unique maximal element `⊤` and unique minimal
element `⊥`, so `Order.maxMinusMin Set.univ = 0`. -/
theorem maxMinusMin_univ_of_boundedOrder : maxMinusMin (Set.univ : Set P) = 0 := by
  classical
  have hmax : Finset.univ.filter (· ∈ maximalElems (Set.univ : Set P)) = {⊤} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_maximalElems_iff,
      Finset.mem_singleton]
    exact ⟨fun hx ↦ hx.eq_of_le (Set.mem_univ ⊤) le_top,
      fun hx ↦ hx ▸ ⟨Set.mem_univ ⊤, fun _ _ _ ↦ le_top⟩⟩
  have hmin : Finset.univ.filter (· ∈ minElements (Set.univ : Set P)) = {⊥} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_minElements_iff,
      Finset.mem_singleton]
    exact ⟨fun hx ↦ hx.eq_of_ge (Set.mem_univ ⊥) bot_le,
      fun hx ↦ hx ▸ ⟨Set.mem_univ ⊥, fun _ _ _ ↦ bot_le⟩⟩
  rw [maxMinusMin_def, hmax, hmin, Finset.card_singleton, Finset.card_singleton, sub_self]

end BoundedOrder

end MaxMinusMin

/-! ### 3. Open Conjectures on Interval-Closed Set Rowmotion on `Fin m × Fin n` -/

namespace IntervalClosedSet

/-- **Signed cardinality homomesy conjecture** (Elder–Lafrenière–McNicholas–Striker–Welch 2024):
for `m ∈ {2, 3}` and `n > 0` with `m + n - 1` even, the signed cardinality statistic under the
coordinate-sum grading is `0`-mesic with respect to interval-closed set rowmotion on
`Fin m × Fin n`. -/
def SignedCardHomomesyConjecture : Prop :=
  ∀ m n : ℕ, (m = 2 ∨ m = 3) → 0 < n → Even (m + n - 1) →
    Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin m × Fin n)))
      (fun I : IntervalClosedSet (Fin m × Fin n) ↦ @Order.signedCardRat (Fin m × Fin n) _
        (Order.prodChainGradeOrder m n) _ (I : Set (Fin m × Fin n))) 0

/-- Definitional unfolding of `Order.IntervalClosedSet.SignedCardHomomesyConjecture`. -/
theorem signedCardHomomesyConjecture_def :
    SignedCardHomomesyConjecture ↔
      ∀ m n : ℕ, (m = 2 ∨ m = 3) → 0 < n → Even (m + n - 1) →
        Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin m × Fin n)))
          (fun I : IntervalClosedSet (Fin m × Fin n) ↦ @Order.signedCardRat (Fin m × Fin n) _
            (Order.prodChainGradeOrder m n) _ (I : Set (Fin m × Fin n))) 0 :=
  Iff.rfl

/-- **Maximal-minus-minimal homomesy conjecture** (Elder–Lafrenière–McNicholas–Striker–Welch
2024): for all positive `m, n : ℕ`, the maximal-minus-minimal statistic `Order.maxMinusMinRat`
is `0`-mesic with respect to interval-closed set rowmotion on `Fin m × Fin n`. -/
def MaxMinusMinHomomesyConjecture : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin m × Fin n)))
      (fun I : IntervalClosedSet (Fin m × Fin n) ↦
        Order.maxMinusMinRat (I : Set (Fin m × Fin n))) 0

/-- Definitional unfolding of `Order.IntervalClosedSet.MaxMinusMinHomomesyConjecture`. -/
theorem maxMinusMinHomomesyConjecture_def :
    MaxMinusMinHomomesyConjecture ↔
      ∀ m n : ℕ, 0 < m → 0 < n →
        Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin m × Fin n)))
          (fun I : IntervalClosedSet (Fin m × Fin n) ↦
            Order.maxMinusMinRat (I : Set (Fin m × Fin n))) 0 :=
  Iff.rfl

/-- The fraction of interval-closed sets of `Fin m × Fin n` whose orbit under rowmotion has
cardinality `m + n + 1`. -/
noncomputable def typicalOrbitFraction (m n : ℕ) : ℝ :=
  (((Finset.univ : Finset (IntervalClosedSet (Fin m × Fin n))).filter
    (fun I ↦ (rowmotion.orbitFinset I).card = m + n + 1)).card : ℝ) /
    (Fintype.card (IntervalClosedSet (Fin m × Fin n)) : ℝ)

/-- Definitional unfolding of `Order.IntervalClosedSet.typicalOrbitFraction`. -/
theorem typicalOrbitFraction_def (m n : ℕ) :
    typicalOrbitFraction m n =
      (((Finset.univ : Finset (IntervalClosedSet (Fin m × Fin n))).filter
        (fun I ↦ (rowmotion.orbitFinset I).card = m + n + 1)).card : ℝ) /
        (Fintype.card (IntervalClosedSet (Fin m × Fin n)) : ℝ) := by
  rfl

/-- `Order.IntervalClosedSet.typicalOrbitFraction m n` is always nonnegative. -/
theorem typicalOrbitFraction_nonneg (m n : ℕ) : 0 ≤ typicalOrbitFraction m n := by
  rw [typicalOrbitFraction_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `Order.IntervalClosedSet.typicalOrbitFraction m n` is always at most `1`. -/
theorem typicalOrbitFraction_le_one (m n : ℕ) : typicalOrbitFraction m n ≤ 1 := by
  rw [typicalOrbitFraction_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

/-- **Typical orbit size conjecture**: for every fixed `m > 0`, as `n → ∞` the fraction of
interval-closed sets of `Fin m × Fin n` lying in a rowmotion orbit of size `m + n + 1` converges
to `1`. -/
def TypicalOrbitSizeConjecture : Prop :=
  ∀ m : ℕ, 0 < m → Filter.Tendsto (typicalOrbitFraction m) Filter.atTop (nhds 1)

/-- Definitional unfolding of `Order.IntervalClosedSet.TypicalOrbitSizeConjecture`. -/
theorem typicalOrbitSizeConjecture_def :
    TypicalOrbitSizeConjecture ↔
      ∀ m : ℕ, 0 < m → Filter.Tendsto (typicalOrbitFraction m) Filter.atTop (nhds 1) :=
  Iff.rfl

/-! ### 4. Concrete Base-Case Witnesses -/

/-- Base-case witness for `MaxMinusMinHomomesyConjecture` at `(m, n) = (1, 1)`: the
maximal-minus-minimal statistic is `0`-mesic under rowmotion on `Fin 1 × Fin 1`. -/
theorem maxMinusMin_isMesic_fin_one_prod_fin_one :
    Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin 1 × Fin 1)))
      (fun I : IntervalClosedSet (Fin 1 × Fin 1) ↦
        Order.maxMinusMinRat (I : Set (Fin 1 × Fin 1))) 0 := by
  rw [Combinatorics.isGroupHomomesicWith_zpowers_zero_iff]
  intro I
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases h0 : ((0 : Fin 1), (0 : Fin 1)) ∈ J
  · have hJ : (J : Set (Fin 1 × Fin 1)) = {(0, 0)} := by
      ext ⟨a, b⟩
      fin_cases a; fin_cases b
      simpa using h0
    rw [hJ, Order.maxMinusMinRat_singleton]
  · have hJ : (J : Set (Fin 1 × Fin 1)) = ∅ := by
      ext ⟨a, b⟩
      fin_cases a; fin_cases b
      simpa using h0
    rw [hJ, Order.maxMinusMinRat_empty]

private def finTwoEquivProdFinOne : Fin 2 ≃o Fin 2 × Fin 1 where
  toFun i := (i, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases j
    rfl
  map_rel_iff' := by intro _ _; simp

private theorem sum_orbitFinset_eq_zero_of_twoCycle {X M : Type*} [Fintype X] [AddCommMonoid M]
    (φ : Equiv.Perm X) (f : X → M) {x y : X} (hxy : φ x = y) (hyx : φ y = x) (hne : x ≠ y)
    (hadd : f x + f y = 0) :
    ∑ z ∈ φ.orbitFinset x, f z = 0 := by
  have hper : (φ ^ 2) x = x := by
    rw [sq, Equiv.Perm.mul_apply, hxy, hyx]
  have hmin : ∀ k, 0 < k → k < 2 → (φ ^ k) x ≠ x := by
    intro k hk0 hk2
    have hk1 : k = 1 := by omega
    subst hk1
    simpa [pow_one, hxy] using hne.symm
  rw [Equiv.Perm.sum_orbitFinset_eq_sum_range f (by omega) hper hmin,
    Finset.sum_range_succ, Finset.sum_range_one]
  simpa [pow_zero, pow_one, hxy] using hadd

/-- Base-case witness for `SignedCardHomomesyConjecture` at `(m, n) = (2, 1)`: the signed
cardinality statistic under `Order.prodChainGradeOrder 2 1` is `0`-mesic under rowmotion on
`Fin 2 × Fin 1`. -/
theorem signedCard_isMesic_fin_two_prod_fin_one :
    Combinatorics.IsGroupHomomesicWith ℚ (Subgroup.zpowers (rowmotion (P := Fin 2 × Fin 1)))
      (fun I : IntervalClosedSet (Fin 2 × Fin 1) ↦ @Order.signedCardRat (Fin 2 × Fin 1) _
        (Order.prodChainGradeOrder 2 1) _ (I : Set (Fin 2 × Fin 1))) 0 := by
  classical
  let _ : GradeOrder ℕ (Fin 2 × Fin 1) := Order.prodChainGradeOrder 2 1
  let f : IntervalClosedSet (Fin 2 × Fin 1) → ℚ :=
    fun I ↦ @Order.signedCardRat (Fin 2 × Fin 1) _ (Order.prodChainGradeOrder 2 1) _ (I : Set _)
  change Combinatorics.IsGroupHomomesicWith ℚ
    (Subgroup.zpowers (rowmotion (P := Fin 2 × Fin 1))) f 0
  rw [Combinatorics.isGroupHomomesicWith_zpowers_zero_iff]
  -- Step 1: Compute the action of rowmotion on the two singleton interval-closed sets.
  have hmap_sing : ∀ i : Fin 2,
      map finTwoEquivProdFinOne (singleton i) = singleton (i, (0 : Fin 1)) := fun i ↦ by
    ext ⟨a, b⟩
    fin_cases b
    simp [finTwoEquivProdFinOne]
  have hrow_s0 : rowmotion (singleton ((0 : Fin 2), (0 : Fin 1))) = singleton (1, 0) := by
    rw [← hmap_sing 0, ← map_rowmotion, rowmotion_fin_two_singleton_zero, hmap_sing 1]
  have hrow_s1 : rowmotion (singleton ((1 : Fin 2), (0 : Fin 1))) = singleton (0, 0) := by
    rw [← hmap_sing 1, ← map_rowmotion, rowmotion_fin_two_singleton_one, hmap_sing 0]
  -- Step 2: Evaluate the signed cardinality statistic `f` on all four interval-closed sets.
  have hf_bot : f ⊥ = 0 := by
    simp only [f, coe_bot, Order.signedCardRat_def, Order.signedCard_empty, Int.cast_zero]
  have hf_s0 : f (singleton (0, 0)) = 1 := by
    have hev : Even (@grade ℕ (Fin 2 × Fin 1) _ _ (Order.prodChainGradeOrder 2 1) (0, 0)) :=
      ⟨0, Order.prodChainGradeOrder_grade 2 1 (0, 0)⟩
    simp only [f, coe_singleton, Order.signedCardRat_def, Order.signedCard_singleton,
      Order.signedCardElem_even hev, Int.cast_one]
  have hf_s1 : f (singleton (1, 0)) = -1 := by
    have hodd : Odd (@grade ℕ (Fin 2 × Fin 1) _ _ (Order.prodChainGradeOrder 2 1) (1, 0)) :=
      ⟨0, Order.prodChainGradeOrder_grade 2 1 (1, 0)⟩
    simp only [f, coe_singleton, Order.signedCardRat_def, Order.signedCard_singleton,
      Order.signedCardElem_odd hodd, Int.cast_neg, Int.cast_one]
  have hf_top : f ⊤ = 0 := by
    have huniv : ((⊤ : IntervalClosedSet (Fin 2 × Fin 1)) : Set (Fin 2 × Fin 1)) =
        ({((0 : Fin 2), (0 : Fin 1))} : Set _) ∪ {((1 : Fin 2), (0 : Fin 1))} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp
    have hdisj : Disjoint ({((0 : Fin 2), (0 : Fin 1))} : Set (Fin 2 × Fin 1)) {(1, 0)} := by
      simp
    have h0 : @Order.signedCard (Fin 2 × Fin 1) _ (Order.prodChainGradeOrder 2 1) _
        ({((0 : Fin 2), (0 : Fin 1))} : Set _) = 1 := by
      have h := hf_s0
      simp only [f, coe_singleton, Order.signedCardRat_def] at h
      exact_mod_cast h
    have h1 : @Order.signedCard (Fin 2 × Fin 1) _ (Order.prodChainGradeOrder 2 1) _
        ({((1 : Fin 2), (0 : Fin 1))} : Set _) = -1 := by
      have h := hf_s1
      simp only [f, coe_singleton, Order.signedCardRat_def] at h
      exact_mod_cast h
    simp only [f, Order.signedCardRat_def, huniv, Order.signedCard_union_of_disjoint hdisj,
      h0, h1, add_neg_cancel, Int.cast_zero]
  -- Step 3: Verify that both 2-cycles `{⊤, ⊥}` and `{{(0, 0)}, {(1, 0)}}` have orbit sum `0`.
  have hsum_top : ∑ J ∈ rowmotion.orbitFinset (⊤ : IntervalClosedSet (Fin 2 × Fin 1)), f J = 0 :=
    sum_orbitFinset_eq_zero_of_twoCycle rowmotion f rowmotion_top rowmotion_bot
      (fun heq ↦ notMem_bot _ (heq ▸ mem_top ((0 : Fin 2), (0 : Fin 1))))
      (by rw [hf_top, hf_bot, add_zero])
  have hsum_s0 : ∑ J ∈ rowmotion.orbitFinset (singleton ((0 : Fin 2), (0 : Fin 1))), f J = 0 :=
    sum_orbitFinset_eq_zero_of_twoCycle rowmotion f hrow_s0 hrow_s1
      (fun heq ↦ by simpa using singleton_inj.mp heq)
      (by rw [hf_s0, hf_s1, add_neg_cancel])
  intro I
  by_cases h0 : ((0 : Fin 2), (0 : Fin 1)) ∈ I <;> by_cases h1 : ((1 : Fin 2), (0 : Fin 1)) ∈ I
  · have hI : I = ⊤ := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h0, h1]
    rw [hI, hsum_top]
  · have hI : I = singleton (0, 0) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h0, h1]
    rw [hI, hsum_s0]
  · have hI : I = singleton (1, 0) := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h0, h1]
    rw [hI, ← hrow_s0, Equiv.Perm.orbitFinset_apply, hsum_s0]
  · have hI : I = ⊥ := by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h0, h1]
    rw [hI, ← rowmotion_top, Equiv.Perm.orbitFinset_apply, hsum_top]

end IntervalClosedSet

end Order
