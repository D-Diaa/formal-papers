/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.Combinatorics.Additive.HigherSidon

import Mathlib.NumberTheory.Bertrand

/-!
# The Bose–Chowla Theorem and Higher-Order Sidon Constructions

This module formalizes the Bose–Chowla finite-field construction of dense additive $B_k[1]$ sets
(`Set.IsAddSidonOfOrder S k 1`) in `Finset.Icc 1 (p ^ k - 1)`, Bertrand's-postulate existence of
$n$-element $B_k[1]$ sets inside `Finset.Icc 1 ((2 * n) ^ k)` for all `n, k : ℕ` with `1 ≤ k`,
general $B_h[g]$-set bridges (subset-sum injectivity, polynomial power coefficient bounds, and
affine invariance in `ℕ`), and concrete separation and computation witnesses. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `GaloisField.primitiveGenerator`: canonical cyclic generator of `(GaloisField p k)ˣ`.
* `GaloisField.boseChowlaLog`: discrete logarithm of
  `algebraMap (ZMod p) (GaloisField p k) c + θ` base `θ`.
* `GaloisField.boseChowlaSetOf`: arbitrary-generator Bose–Chowla $B_k[1]$ subset of
  `Finset.Icc 1 (p ^ k - 1)`.
* `GaloisField.boseChowlaSet`: canonical Bose–Chowla set in `Finset.Icc 1 (p ^ k - 1)`.

## Main results

* `GaloisField.algebra_adjoin_of_zpowers_eq_top`,
  `GaloisField.natDegree_minpoly_of_zpowers_eq_top`,
  `GaloisField.notMem_range_algebraMap_of_zpowers_eq_top`,
  `GaloisField.add_ne_zero_of_zpowers_eq_top`: algebra generation, minimal polynomial degree, and
  non-vanishing of `c + θ` for cyclic unit-group generators `θ : (GaloisField p k)ˣ`.
* `GaloisField.zpowers_primitiveGenerator`, `GaloisField.existsUnique_boseChowlaLog`,
  `GaloisField.boseChowlaLog_lt`, `GaloisField.units_pow_boseChowlaLog`,
  `GaloisField.pow_boseChowlaLog`, `GaloisField.boseChowlaLog_eq_iff`,
  `GaloisField.boseChowlaLog_inj`: specification and injectivity of the Bose–Chowla discrete
  logarithm.
* `GaloisField.mem_boseChowlaSetOf_iff`, `GaloisField.card_boseChowlaSetOf`,
  `GaloisField.boseChowlaSetOf_subset_Icc`, `GaloisField.isAddSidonOfOrder_boseChowlaSetOf`:
  cardinality, interval inclusion, and the Bose–Chowla $B_k[1]$ theorem for
  `GaloisField.boseChowlaSetOf`.
* `GaloisField.boseChowlaSet_of_lt_two`, `GaloisField.boseChowlaSet_of_two_le`,
  `GaloisField.mem_boseChowlaSet_iff`, `GaloisField.card_boseChowlaSet`,
  `GaloisField.boseChowlaSet_subset_Icc`, `GaloisField.isAddSidonOfOrder_boseChowlaSet`:
  API and the Bose–Chowla $B_k[1]$ theorem for `GaloisField.boseChowlaSet`.
* `Finset.exists_finset_isAddSidonOfOrder_Icc`: Bertrand-postulate existence of $n$-element
  $B_k[1]$ subsets of `Finset.Icc 1 ((2 * n) ^ k)` for every `n` and `1 ≤ k`.
* `Set.IsMulSidonOfOrder.injOn_powersetCard_prod`,
  `Set.IsAddSidonOfOrder.injOn_powersetCard_sum`,
  `Finset.coeff_sum_X_pow_pow_eq_addRepCount`, `Finset.coeff_sum_X_pow_pow_le_factorial`,
  `Set.isAddSidonOfOrder_image_mul_add_iff`, `Set.IsAddSidonOfOrder.image_mul_add`:
  subset-product/sum injectivity, polynomial coefficient upper bound, and affine invariance.
* `Finset.exists_finset_isAddSidonOfOrder_nat_three`,
  `Finset.exists_finset_not_isAddSidonOfOrder_nat_three`,
  `Finset.exists_isAddSidon_not_isAddSidonOfOrder_nat_three`,
  `GaloisField.boseChowlaSet_two_one`, `GaloisField.boseChowlaSet_two_two`,
  `GaloisField.isAddSidonOfOrder_boseChowlaSet_three_three`: non-vacuity, separation, and
  concrete Bose–Chowla evaluations.

## References

* R. C. Bose and S. Chowla, *Theorems in the additive theory of numbers*, Comment. Math. Helv.
  **37** (1962/63), 141–147.
* J. Cilleruelo, *Combinatorial problems in finite fields and Sidon sets*, Combinatorica **32**
  (2012), no. 5, 497–511, `doi:10.1007/s00493-012-2819-4`.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. **s1-16** (1941), no. 4, 212–215,
  `doi:10.1112/jlms/s1-16.4.212`.
* Y. Kohayakawa, S. J. Lee, V. Rödl, and W. Samotij, *The number of Sidon sets and the maximum
  size of Sidon sets contained in a sparse random set of integers*, Random Structures &
  Algorithms **46** (2013), no. 1, 1–25, `doi:10.1002/rsa.20496`.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*,
  Cambridge University Press, 1994, `doi:10.1017/cbo9781139172769`.

## Tags

additive combinatorics, bose-chowla theorem, higher-order sidon sets, galois fields
-/

public section

open Finset

namespace GaloisField

/-! ### Cyclic Generators and Minimal Polynomials of `GaloisField p k` -/

section Generator

/-- Any cyclic generator `θ` of `(GaloisField p k)ˣ` generates `GaloisField p k` as a
`(ZMod p)`-algebra. -/
theorem algebra_adjoin_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] {θ : (GaloisField p k)ˣ}
    (hθ : Subgroup.zpowers θ = ⊤) :
    Algebra.adjoin (ZMod p) {(θ : GaloisField p k)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx
    exact zero_mem _
  · have hu : Units.mk0 x hx ∈ Subgroup.zpowers θ := hθ ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr hu
    have hxn : (θ : GaloisField p k) ^ n = x := by
      calc (θ : GaloisField p k) ^ n
          = ((θ ^ n : (GaloisField p k)ˣ) : GaloisField p k) := by
              rw [Units.val_pow_eq_pow_val]
        _ = x := congrArg Units.val hn
    rw [← hxn]
    exact pow_mem (Algebra.subset_adjoin rfl) n

/-- For `1 ≤ k`, the minimal polynomial over `ZMod p` of any cyclic generator `θ` of
`(GaloisField p k)ˣ` has degree `k`. -/
theorem natDegree_minpoly_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (minpoly (ZMod p) (θ : GaloisField p k)).natDegree = k := by
  have hadj : IntermediateField.adjoin (ZMod p) {(θ : GaloisField p k)} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra _ _ (algebra_adjoin_of_zpowers_eq_top hθ)
  have hint : IsIntegral (ZMod p) (θ : GaloisField p k) := IsIntegral.of_finite _ _
  calc
    (minpoly (ZMod p) (θ : GaloisField p k)).natDegree
      = Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {(θ : GaloisField p k)}) :=
        (IntermediateField.adjoin.finrank hint).symm
    _ = Module.finrank (ZMod p) (⊤ : IntermediateField (ZMod p) (GaloisField p k)) := by
        rw [hadj]
    _ = Module.finrank (ZMod p) (GaloisField p k) :=
        IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    _ = k := GaloisField.finrank p (Nat.pos_iff_ne_zero.mp hk)

/-- For `2 ≤ k`, no cyclic generator `θ` of `(GaloisField p k)ˣ` lies in the prime subfield
`Set.range (algebraMap (ZMod p) (GaloisField p k))`. -/
theorem notMem_range_algebraMap_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (θ : GaloisField p k) ∉ Set.range (algebraMap (ZMod p) (GaloisField p k)) := by
  have hdeg : 2 ≤ (minpoly (ZMod p) (θ : GaloisField p k)).natDegree := by
    rw [natDegree_minpoly_of_zpowers_eq_top (by omega) hθ]
    exact hk
  have hint : IsIntegral (ZMod p) (θ : GaloisField p k) := IsIntegral.of_finite _ _
  exact (minpoly.two_le_natDegree_iff hint).mp hdeg

/-- For `2 ≤ k`, any cyclic generator `θ` of `(GaloisField p k)ˣ`, and any `c : ZMod p`, the
sum `algebraMap (ZMod p) (GaloisField p k) c + θ` is nonzero. -/
theorem add_ne_zero_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (c : ZMod p) :
    algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k) ≠ 0 := by
  intro h0
  apply notMem_range_algebraMap_of_zpowers_eq_top hk hθ
  refine ⟨-c, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_right h0).symm

/-- A canonical cyclic generator of `(GaloisField p k)ˣ`. -/
@[expose] noncomputable def primitiveGenerator (p k : ℕ) [Fact p.Prime] : (GaloisField p k)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (GaloisField p k)ˣ))

/-- Definitional equality unfolding `GaloisField.primitiveGenerator`. -/
theorem primitiveGenerator_def (p k : ℕ) [Fact p.Prime] :
    primitiveGenerator p k =
      Classical.choose (IsCyclic.exists_generator (α := (GaloisField p k)ˣ)) :=
  rfl

/-- The canonical generator `GaloisField.primitiveGenerator p k` generates `(GaloisField p k)ˣ`. -/
@[simp]
theorem zpowers_primitiveGenerator (p k : ℕ) [Fact p.Prime] :
    Subgroup.zpowers (primitiveGenerator p k) = ⊤ := by
  ext x
  exact iff_of_true
    (Classical.choose_spec (IsCyclic.exists_generator (α := (GaloisField p k)ˣ)) x) trivial

end Generator

/-! ### Discrete Logarithms and the Bose–Chowla Set -/

section BoseChowlaConstruction

private lemma orderOf_generator {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    orderOf θ = p ^ k - 1 := by
  rw [orderOf_eq_card_of_zpowers_eq_top hθ, Nat.card_units,
    GaloisField.card p k (Nat.pos_iff_ne_zero.mp hk)]

/-- For `2 ≤ k` and a cyclic generator `θ` of `(GaloisField p k)ˣ`, there is a unique
`n < p ^ k - 1` such that `θ ^ n = Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ) _`. -/
theorem existsUnique_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    ∃! n : ℕ, n < p ^ k - 1 ∧
      θ ^ n = Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) := by
  have hord : orderOf θ = p ^ k - 1 := orderOf_generator (by omega) hθ
  have hord_pos : 0 < p ^ k - 1 := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h4 : 4 ≤ p ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  let u : (GaloisField p k)ˣ :=
    Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
      (add_ne_zero_of_zpowers_eq_top hk hθ c)
  have hu : u ∈ Subgroup.zpowers θ := hθ ▸ Subgroup.mem_top u
  obtain ⟨m, (hm : θ ^ m = u)⟩ := mem_powers_iff_mem_zpowers.mpr hu
  refine ⟨m % (p ^ k - 1), ⟨Nat.mod_lt m hord_pos, ?_⟩, fun n ⟨hn_lt, hn_eq⟩ ↦ ?_⟩
  · rw [← hord, pow_mod_orderOf, hm]
  · refine pow_injOn_Iio_orderOf (x := θ) ?_ ?_ ?_
    · simpa [hord] using hn_lt
    · simpa [hord] using Nat.mod_lt m hord_pos
    · dsimp only
      rw [hn_eq, ← hord, pow_mod_orderOf, hm]

/-- The Bose–Chowla discrete logarithm of `algebraMap (ZMod p) (GaloisField p k) c + θ` base `θ`:
the unique `n < p ^ k - 1` such that `θ ^ n = Units.mk0 (algebraMap _ _ c + θ) _`. -/
@[expose] noncomputable def boseChowlaLog {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k)
    (c : ZMod p) : ℕ :=
  Classical.choose (existsUnique_boseChowlaLog hθ hk c).exists

/-- Definitional equality unfolding `GaloisField.boseChowlaLog`. -/
theorem boseChowlaLog_def {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k)
    (c : ZMod p) :
    boseChowlaLog θ hθ hk c =
      Classical.choose (existsUnique_boseChowlaLog hθ hk c).exists :=
  rfl

/-- `GaloisField.boseChowlaLog θ hθ hk c` is strictly less than `p ^ k - 1`. -/
theorem boseChowlaLog_lt {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    boseChowlaLog θ hθ hk c < p ^ k - 1 :=
  (Classical.choose_spec (existsUnique_boseChowlaLog hθ hk c).exists).1

/-- Unit-group power specification for `GaloisField.boseChowlaLog`. -/
theorem units_pow_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    θ ^ boseChowlaLog θ hθ hk c =
      Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) :=
  (Classical.choose_spec (existsUnique_boseChowlaLog hθ hk c).exists).2

/-- Field-element power identity for `GaloisField.boseChowlaLog`. -/
@[simp]
theorem pow_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c =
      algebraMap (ZMod p) (GaloisField p k) c + θ := by
  have hu := congrArg Units.val (units_pow_boseChowlaLog hθ hk c)
  simpa using hu

/-- Uniqueness characterization of `GaloisField.boseChowlaLog` on `[0, p ^ k - 1)`. -/
theorem boseChowlaLog_eq_iff {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p)
    {n : ℕ} (hn : n < p ^ k - 1) :
    boseChowlaLog θ hθ hk c = n ↔
      (θ : GaloisField p k) ^ n = algebraMap (ZMod p) (GaloisField p k) c + θ := by
  refine ⟨fun h ↦ by rw [← h, pow_boseChowlaLog], fun h ↦ ?_⟩
  have hunit : θ ^ n =
      Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) := by
    ext
    simpa using h
  exact (existsUnique_boseChowlaLog hθ hk c).unique
    ⟨boseChowlaLog_lt hθ hk c, units_pow_boseChowlaLog hθ hk c⟩ ⟨hn, hunit⟩

/-- Injectivity of `GaloisField.boseChowlaLog θ hθ hk` on `ZMod p`. -/
theorem boseChowlaLog_inj {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    Function.Injective (boseChowlaLog θ hθ hk) := by
  intro c₁ c₂ heq
  have h1 : (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c₁ =
      (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c₂ := congrArg _ heq
  rw [pow_boseChowlaLog, pow_boseChowlaLog] at h1
  exact (algebraMap (ZMod p) (GaloisField p k)).injective (add_right_cancel h1)

/-- The shifted Bose–Chowla set `{boseChowlaLog θ c + 1 | c : ZMod p} ⊆ Finset.Icc 1 (p ^ k - 1)`
associated to a given cyclic generator `θ` of `(GaloisField p k)ˣ`. -/
@[expose] noncomputable def boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) : Finset ℕ :=
  Finset.univ.image fun c : ZMod p ↦ boseChowlaLog θ hθ hk c + 1

/-- Definitional equality unfolding `GaloisField.boseChowlaSetOf`. -/
theorem boseChowlaSetOf_def {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    boseChowlaSetOf θ hθ hk = Finset.univ.image fun c : ZMod p ↦ boseChowlaLog θ hθ hk c + 1 :=
  rfl

/-- Membership characterization for `GaloisField.boseChowlaSetOf`. -/
@[simp]
theorem mem_boseChowlaSetOf_iff {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (a : ℕ) :
    a ∈ boseChowlaSetOf θ hθ hk ↔ ∃ c : ZMod p, boseChowlaLog θ hθ hk c + 1 = a := by
  simp [boseChowlaSetOf_def]

/-- Cardinality of `GaloisField.boseChowlaSetOf θ hθ hk` equals `p`. -/
@[simp]
theorem card_boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    #(boseChowlaSetOf θ hθ hk) = p := by
  rw [boseChowlaSetOf_def, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦
    boseChowlaLog_inj hθ hk (Nat.succ.inj h)), Finset.card_univ, ZMod.card]

/-- `GaloisField.boseChowlaSetOf θ hθ hk` is contained in `Finset.Icc 1 (p ^ k - 1)`. -/
theorem boseChowlaSetOf_subset_Icc {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    boseChowlaSetOf θ hθ hk ⊆ Finset.Icc 1 (p ^ k - 1) := by
  intro a ha
  rw [mem_boseChowlaSetOf_iff] at ha
  obtain ⟨c, rfl⟩ := ha
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, boseChowlaLog_lt hθ hk c⟩

private lemma pow_multiset_sum {M : Type*} [CommMonoid M] (x : M) (s : Multiset ℕ) :
    x ^ s.sum = (s.map (x ^ ·)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [pow_add, ih]

private lemma sum_map_add_one {α : Type*} (m : Multiset α) (f : α → ℕ) :
    (m.map fun c ↦ f c + 1).sum = (m.map f).sum + m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

private lemma aeval_prod_X_sub_neg {p k : ℕ} [Fact p.Prime] (θ : GaloisField p k)
    (M : Multiset (ZMod p)) :
    Polynomial.aeval θ (((M.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod) =
      (M.map fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + θ).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  simp [add_comm]

/-- **Bose–Chowla Theorem (arbitrary generator)**: for `Fact p.Prime`, `2 ≤ k`, and any cyclic
generator `θ` of `(GaloisField p k)ˣ`, `GaloisField.boseChowlaSetOf θ hθ hk` is an additive
$B_k[1]$ set. -/
theorem isAddSidonOfOrder_boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    Set.IsAddSidonOfOrder (boseChowlaSetOf θ hθ hk : Set ℕ) k 1 := by
  rw [Set.isAddSidonOfOrder_iff]
  intro s F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  -- Step 1: Pull `m₁, m₂ ∈ F` back along `c ↦ boseChowlaLog θ c + 1`.
  let f : ZMod p → ℕ := fun c ↦ boseChowlaLog θ hθ hk c + 1
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    boseChowlaLog_inj hθ hk (Nat.succ.inj h)
  let g : ℕ → ZMod p := Function.invFun f
  have hgf : ∀ c : ZMod p, g (f c) = c := Function.leftInverse_invFun hf_inj
  have hmap_back : ∀ m ∈ F, ((m : Multiset ℕ).map g).map f = (m : Multiset ℕ) := by
    intro m hm
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun a ha ↦ ?_).trans (Multiset.map_id _)
    have ha' : a ∈ boseChowlaSetOf θ hθ hk := Finset.mem_coe.mp ((hF m hm).1 a ha)
    obtain ⟨c, rfl⟩ := (mem_boseChowlaSetOf_iff θ hθ hk a).mp ha'
    exact congrArg f (hgf c)
  let M₁ : Multiset (ZMod p) := (m₁ : Multiset ℕ).map g
  let M₂ : Multiset (ZMod p) := (m₂ : Multiset ℕ).map g
  have hM₁_card : M₁.card = k := by simp [M₁]
  have hM₂_card : M₂.card = k := by simp [M₂]
  -- Step 2: Convert equal shifted sums in `ℕ` into equal products in `GaloisField p k`.
  have hsum_shift : ∀ m ∈ F,
      (m : Multiset ℕ).sum = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum + k := by
    intro m hm
    calc (m : Multiset ℕ).sum
        = (((m : Multiset ℕ).map g).map f).sum := by rw [hmap_back m hm]
      _ = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum +
            ((m : Multiset ℕ).map g).card := sum_map_add_one _ _
      _ = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum + k := by simp
  have hsum_eq : (M₁.map (boseChowlaLog θ hθ hk)).sum =
      (M₂.map (boseChowlaLog θ hθ hk)).sum := by
    have hs : (m₁ : Multiset ℕ).sum = (m₂ : Multiset ℕ).sum :=
      (hF m₁ hm₁).2.trans (hF m₂ hm₂).2.symm
    have h₁ := hsum_shift m₁ hm₁
    have h₂ := hsum_shift m₂ hm₂
    dsimp only [M₁, M₂]
    omega
  have hprod_eq :
      (M₁.map (fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k))).prod =
      (M₂.map (fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k))).prod := by
    have hpow : (θ : GaloisField p k) ^ (M₁.map (boseChowlaLog θ hθ hk)).sum =
        (θ : GaloisField p k) ^ (M₂.map (boseChowlaLog θ hθ hk)).sum := congrArg _ hsum_eq
    rw [pow_multiset_sum, pow_multiset_sum,
      Multiset.map_map ((θ : GaloisField p k) ^ ·) (boseChowlaLog θ hθ hk) M₁,
      Multiset.map_map ((θ : GaloisField p k) ^ ·) (boseChowlaLog θ hθ hk) M₂] at hpow
    simp_rw [Function.comp_def, pow_boseChowlaLog] at hpow
    exact hpow
  -- Step 3: Compare monic degree-`k` polynomials `P₁, P₂ ∈ (ZMod p)[X]` vanishing at `θ`.
  let P₁ : Polynomial (ZMod p) := ((M₁.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod
  let P₂ : Polynomial (ZMod p) := ((M₂.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod
  have hP₁_monic : P₁.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP₂_monic : P₂.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP₁_deg : P₁.natDegree = k := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hM₁_card]
  have hP₂_deg : P₂.natDegree = k := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hM₂_card]
  have haeval : Polynomial.aeval (θ : GaloisField p k) (P₁ - P₂) = 0 := by
    rw [map_sub, aeval_prod_X_sub_neg, aeval_prod_X_sub_neg, hprod_eq, sub_self]
  have hP_zero : P₁ - P₂ = 0 := by
    by_contra hne
    have hdeg_eq : P₁.degree = P₂.degree := by
      rw [Polynomial.degree_eq_natDegree hP₁_monic.ne_zero,
        Polynomial.degree_eq_natDegree hP₂_monic.ne_zero, hP₁_deg, hP₂_deg]
    have hlc_eq : P₁.leadingCoeff = P₂.leadingCoeff := by
      rw [hP₁_monic.leadingCoeff, hP₂_monic.leadingCoeff]
    have hlt_nat : (P₁ - P₂).natDegree < k := by
      rw [← hP₁_deg]
      exact (Polynomial.natDegree_lt_natDegree_iff hne).mpr
        (Polynomial.degree_sub_lt_left hdeg_eq hP₁_monic.ne_zero hlc_eq)
    have hle : k ≤ (P₁ - P₂).natDegree := by
      rw [← natDegree_minpoly_of_zpowers_eq_top (by omega) hθ]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ haeval) hne
    omega
  -- Step 4: Conclude `M₁ = M₂` and hence `m₁ = m₂` from `P₁ = P₂`.
  have hroots : M₁.map Neg.neg = M₂.map Neg.neg := by
    have h := congrArg Polynomial.roots (sub_eq_zero.mp hP_zero)
    dsimp only [P₁, P₂] at h
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h
  apply Sym.coe_inj.mp
  rw [← hmap_back m₁ hm₁, ← hmap_back m₂ hm₂]
  exact congrArg (Multiset.map f) (Multiset.map_injective neg_injective hroots)

/-- The Bose–Chowla subset of `Finset.Icc 1 (p ^ k - 1)` for a prime `p` and exponent `k`,
defined as `{boseChowlaLog θ c + 1 | c : ZMod p}` for `2 ≤ k` and `∅` for `k < 2`. -/
@[expose] noncomputable def boseChowlaSet (p k : ℕ) [Fact p.Prime] : Finset ℕ :=
  if hk : 2 ≤ k then
    boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk
  else ∅

/-- Definitional equality unfolding `GaloisField.boseChowlaSet`. -/
theorem boseChowlaSet_def (p k : ℕ) [Fact p.Prime] :
    boseChowlaSet p k =
      if hk : 2 ≤ k then
        boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk
      else ∅ :=
  rfl

/-- For `k < 2`, `GaloisField.boseChowlaSet p k` is empty. -/
@[simp]
theorem boseChowlaSet_of_lt_two {p k : ℕ} [Fact p.Prime] (hk : k < 2) :
    boseChowlaSet p k = ∅ :=
  dite_eq_right (not_le.mpr hk)

/-- For `2 ≤ k`, `GaloisField.boseChowlaSet p k` coincides with `boseChowlaSetOf` at the
canonical generator `GaloisField.primitiveGenerator p k`. -/
theorem boseChowlaSet_of_two_le {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    boseChowlaSet p k =
      boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk :=
  dite_eq_left hk

/-- Membership characterization for `GaloisField.boseChowlaSet p k` when `2 ≤ k`. -/
@[simp]
theorem mem_boseChowlaSet_iff {p k a : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    a ∈ boseChowlaSet p k ↔
      ∃ c : ZMod p,
        boseChowlaLog (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk c + 1 = a := by
  rw [boseChowlaSet_of_two_le hk, mem_boseChowlaSetOf_iff]

/-- For `2 ≤ k`, `GaloisField.boseChowlaSet p k` has cardinality `p`. -/
@[simp]
theorem card_boseChowlaSet {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    #(boseChowlaSet p k) = p := by
  rw [boseChowlaSet_of_two_le hk, card_boseChowlaSetOf]

/-- For every prime `p` and `k : ℕ`, `GaloisField.boseChowlaSet p k ⊆ Finset.Icc 1 (p ^ k - 1)`. -/
theorem boseChowlaSet_subset_Icc (p k : ℕ) [Fact p.Prime] :
    boseChowlaSet p k ⊆ Finset.Icc 1 (p ^ k - 1) := by
  by_cases hk : 2 ≤ k
  · rw [boseChowlaSet_of_two_le hk]
    exact boseChowlaSetOf_subset_Icc _ _ hk
  · rw [boseChowlaSet_of_lt_two (lt_of_not_ge hk)]
    exact Finset.empty_subset _

/-- **Bose–Chowla Theorem**: for every prime `p` and `2 ≤ k`, `GaloisField.boseChowlaSet p k`
is an additive $B_k[1]$ set (`Set.IsAddSidonOfOrder _ k 1`) of size `p` in
`Finset.Icc 1 (p ^ k - 1)`. -/
theorem isAddSidonOfOrder_boseChowlaSet {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    Set.IsAddSidonOfOrder (boseChowlaSet p k : Set ℕ) k 1 := by
  rw [boseChowlaSet_of_two_le hk]
  exact isAddSidonOfOrder_boseChowlaSetOf (zpowers_primitiveGenerator p k) hk

end BoseChowlaConstruction

end GaloisField

/-! ### Bertrand Existence of $B_k[1]$ Sets in `Finset.Icc 1 ((2 * n) ^ k)` -/

namespace Finset

/-- For all `n, k : ℕ` with `1 ≤ k`, there exists an $n$-element additive $B_k[1]$ subset
`S ⊆ Finset.Icc 1 ((2 * n) ^ k)`. -/
theorem exists_finset_isAddSidonOfOrder_Icc (n k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, #S = n ∧ S ⊆ Finset.Icc 1 ((2 * n) ^ k) ∧
      Set.IsAddSidonOfOrder (S : Set ℕ) k 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨∅, rfl, empty_subset _, by simpa using Set.isAddSidonOfOrder_empty (g := 1) hk⟩
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨Icc 1 n, by rw [Nat.card_Icc]; omega,
        Icc_subset_Icc_right (by rw [pow_one]; omega), ?_⟩
      exact Set.isAddSidonOfOrder_one le_rfl
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
      have hp_fact : Fact p.Prime := ⟨hp⟩
      let B := GaloisField.boseChowlaSet p k
      have hnB : n ≤ #B := by
        rw [GaloisField.card_boseChowlaSet hk2]
        exact hnp.le
      obtain ⟨S, hSB, hScard⟩ := exists_subset_card_eq hnB
      refine ⟨S, hScard, hSB.trans ((GaloisField.boseChowlaSet_subset_Icc p k).trans ?_), ?_⟩
      · exact Icc_subset_Icc_right ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hp2n k))
      · exact (GaloisField.isAddSidonOfOrder_boseChowlaSet hk2).mono (coe_subset.mpr hSB)

end Finset

/-! ### General $B_h[g]$-Set Bridges: Subset Sums, Polynomial Coefficients, and Affine Invariance -/

namespace Set

section SubsetProdSum

variable {α : Type*} [CommMonoid α]

/-- If `(S : Set α)` is a multiplicative $B_k[1]$ set, then the subset-product map
`e ↦ ∏ x ∈ e, x` is injective on `S.powersetCard k`. -/
@[to_additive
/-- If `(S : Set α)` is an additive $B_k[1]$ set, then the subset-sum map
`e ↦ ∑ x ∈ e, x` is injective on `S.powersetCard k`. -/]
theorem IsMulSidonOfOrder.injOn_powersetCard_prod {S : Finset α} {k : ℕ}
    (hS : IsMulSidonOfOrder (S : Set α) k 1) :
    ((S.powersetCard k : Finset (Finset α)) : Set (Finset α)).InjOn fun e ↦ ∏ x ∈ e, x := by
  classical
  intro e₁ he₁ e₂ he₂ hprod
  rw [mem_coe, mem_powersetCard] at he₁ he₂
  let m₁ : Sym α k := ⟨e₁.1, he₁.2⟩
  let m₂ : Sym α k := ⟨e₂.1, he₂.2⟩
  let p : α := ∏ x ∈ e₁, x
  have hm₁ : (∀ a ∈ m₁, a ∈ (S : Set α)) ∧ (m₁ : Multiset α).prod = p :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (he₁.1 ha), Finset.prod_val e₁⟩
  have hm₂ : (∀ a ∈ m₂, a ∈ (S : Set α)) ∧ (m₂ : Multiset α).prod = p :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (he₂.1 ha), (Finset.prod_val e₂).trans hprod.symm⟩
  have hcard : ({m₁, m₂} : Finset (Sym α k)).card ≤ 1 :=
    hS p {m₁, m₂} fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hm₁) fun hm' ↦
      (Finset.mem_singleton.mp hm') ▸ hm₂
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have h2 : ({m₁, m₂} : Finset (Sym α k)).card = 2 := Finset.card_pair hne
    omega
  exact Finset.val_injective (congrArg Sym.toMultiset hm_eq)

end SubsetProdSum

section AffineInvariance

private lemma sym_map_sum_mul_add {a b k : ℕ} (m : Sym ℕ k) :
    ((m.map fun s ↦ a * s + b : Sym ℕ k) : Multiset ℕ).sum =
      a * (m : Multiset ℕ).sum + k * b := by
  change ((m : Multiset ℕ).map fun s ↦ a * s + b).sum = a * (m : Multiset ℕ).sum + k * b
  rw [Multiset.sum_map_add]
  have h1 : ((m : Multiset ℕ).map (a * ·)).sum = a * (m : Multiset ℕ).sum := by
    rw [Multiset.sum_map_mul_left]; simp
  have h2 : ((m : Multiset ℕ).map fun _ ↦ b).sum = k * b := by
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Sym.card_coe]
  rw [h1, h2]

/-- Affine invariance on `Set ℕ`: for `0 < a`, `(fun s ↦ a * s + b) '' S` is an additive
$B_k[g]$ set if and only if `S` is an additive $B_k[g]$ set. -/
theorem isAddSidonOfOrder_image_mul_add_iff {S : Set ℕ} {k g a : ℕ} (ha : 0 < a) (b : ℕ) :
    IsAddSidonOfOrder ((fun s ↦ a * s + b) '' S) k g ↔ IsAddSidonOfOrder S k g := by
  classical
  let f : ℕ → ℕ := fun s ↦ a * s + b
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
    dsimp only [f] at h
    have hmul : a * s₁ = a * s₂ := Nat.add_right_cancel h
    exact Nat.mul_left_cancel ha hmul
  let gInv : ℕ → ℕ := Function.invFun f
  have hgf : ∀ s, gInv (f s) = s := Function.leftInverse_invFun hf_inj
  refine ⟨fun hImg p F hF ↦ ?_, fun hS p F hF ↦ ?_⟩
  · rw [← Finset.card_image_of_injective F (Sym.map_injective hf_inj k)]
    refine hImg (a * p + k * b) (F.image (Sym.map f)) fun m' hm' ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Sym.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨s, (hF m hm).1 s hs, rfl⟩
    · rw [sym_map_sum_mul_add, (hF m hm).2]
  · rcases F.eq_empty_or_nonempty with rfl | ⟨m₀', hm₀'⟩
    · simp
    · have hmap_back : ∀ m' ∈ F, (m'.map gInv).map f = m' := fun m' hm' ↦ by
        rw [Sym.map_map]
        refine Sym.ext ?_
        rw [Sym.coe_map]
        refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id _)
        obtain ⟨s, _, rfl⟩ := (hF m' hm').1 x hx
        change f (gInv (f s)) = f s
        rw [hgf s]
      have hinj : (F : Set (Sym ℕ k)).InjOn (Sym.map gInv) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have h := congrArg (Sym.map f) heq
        rwa [hmap_back m₁ hm₁, hmap_back m₂ hm₂] at h
      have hsum_pre : ∀ m' ∈ F,
          a * ((m'.map gInv : Sym ℕ k) : Multiset ℕ).sum + k * b = p := by
        intro m' hm'
        have hscaled := sym_map_sum_mul_add (a := a) (b := b) (m'.map gInv)
        rw [hmap_back m' hm'] at hscaled
        exact hscaled.symm.trans (hF m' hm').2
      let p₀ : ℕ := ((m₀'.map gInv : Sym ℕ k) : Multiset ℕ).sum
      rw [← Finset.card_image_of_injOn hinj]
      refine hS p₀ (F.image (Sym.map gInv)) fun m hm ↦ ?_
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rw [Sym.mem_map] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        obtain ⟨t, ht, rfl⟩ := (hF m' hm').1 x hx
        rwa [show gInv (f t) = t from hgf t]
      · exact Nat.mul_left_cancel ha
          (Nat.add_right_cancel ((hsum_pre m' hm').trans (hsum_pre m₀' hm₀').symm))

/-- **Affine invariance**: if `S : Finset ℕ` is an additive $B_k[g]$ set and `0 < a`, then
`S.image (fun s ↦ a * s + b)` is also an additive $B_k[g]$ set. -/
theorem IsAddSidonOfOrder.image_mul_add {S : Finset ℕ} {k g : ℕ}
    (hS : IsAddSidonOfOrder (S : Set ℕ) k g) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    IsAddSidonOfOrder ((S.image fun s ↦ a * s + b : Finset ℕ) : Set ℕ) k g := by
  rw [Finset.coe_image, isAddSidonOfOrder_image_mul_add_iff ha b]
  exact hS

end AffineInvariance

end Set

namespace Finset

section PolynomialCoeff

/-- The `m`-th coefficient of `(∑ a ∈ S, X ^ a) ^ k` in `ℕ[X]` equals `Finset.addRepCount k S m`. -/
theorem coeff_sum_X_pow_pow_eq_addRepCount (k : ℕ) (S : Finset ℕ) (m : ℕ) :
    ((∑ a ∈ S, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m = addRepCount k S m := by
  rw [sum_pow']
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [addRepCount_eq_card_filter, card_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

/-- If `S : Finset ℕ` is an additive $B_k[1]$ set, then every coefficient of
`(∑ a ∈ S, X ^ a) ^ k` in `ℕ[X]` is at most `k.factorial`. -/
theorem coeff_sum_X_pow_pow_le_factorial {S : Finset ℕ} {k : ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) k 1) (m : ℕ) :
    ((∑ a ∈ S, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m ≤ k.factorial := by
  rw [coeff_sum_X_pow_pow_eq_addRepCount]
  simpa using addRepCount_le_mul_factorial_of_isAddSidonOfOrder hS m

end PolynomialCoeff

/-! ### Non-Vacuity, Separation, and Concrete Bose–Chowla Witnesses -/

section Witnesses

/-- Non-vacuity witness: `{1, 2, 5, 14}` is a $4$-element additive $B_3[1]$ set in `ℕ`. -/
theorem exists_finset_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 4 ∧ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 5, 14}, by decide⟩

/-- Sharpness witness: `{1, 2, 3}` is a $3$-element subset of `ℕ` that is not an additive
$B_3[1]$ set. -/
theorem exists_finset_not_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 3 ∧ ¬ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 3}, by decide⟩

/-- Separation witness: `{1, 2, 4, 8}` is an additive Sidon ($B_2[1]$) set in `ℕ` of size `4`,
yet fails to be an additive $B_3[1]$ set (since `1 + 1 + 8 = 2 + 4 + 4`). -/
theorem exists_isAddSidon_not_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 4 ∧ Set.IsAddSidon (A : Set ℕ) ∧
      ¬ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 4, 8}, by decide⟩

end Witnesses

end Finset

namespace GaloisField

section ConcreteBoseChowla

/-- At `p = 2, k = 1`, `GaloisField.boseChowlaSet 2 1` is empty. -/
theorem boseChowlaSet_two_one : boseChowlaSet 2 1 = ∅ :=
  boseChowlaSet_of_lt_two (by decide)

/-- At `p = 2, k = 2`, the Bose–Chowla set is `{2, 3}` regardless of the chosen primitive
generator of `(GaloisField 2 2)ˣ`. -/
theorem boseChowlaSet_two_two : boseChowlaSet 2 2 = {2, 3} := by
  -- Step 1: Show any primitive generator `θ` of `(GaloisField 2 2)ˣ` satisfies `1 + θ = θ ^ 2`.
  let θ := primitiveGenerator 2 2
  have hθ : Subgroup.zpowers θ = ⊤ := zpowers_primitiveGenerator 2 2
  have hord : orderOf θ = 3 := by
    have h := orderOf_generator (p := 2) (k := 2) (by decide) hθ
    norm_num at h
    exact h
  have hθ_ne : (θ : GaloisField 2 2) ≠ 1 := by
    intro h1
    rw [show θ = 1 from Units.ext h1, orderOf_one] at hord
    omega
  have hθ_cube : (θ : GaloisField 2 2) ^ 3 = 1 := by
    simpa [hord] using congrArg Units.val (pow_orderOf_eq_one θ)
  have hfactor : ((θ : GaloisField 2 2) - 1) * ((θ : GaloisField 2 2) ^ 2 + θ + 1) = 0 := by
    calc ((θ : GaloisField 2 2) - 1) * ((θ : GaloisField 2 2) ^ 2 + θ + 1)
        = (θ : GaloisField 2 2) ^ 3 - 1 := by ring
      _ = 0 := by rw [hθ_cube, sub_self]
  have hquad : (θ : GaloisField 2 2) ^ 2 + θ + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hθ_ne)
  have hchar2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have h1θ : (1 : GaloisField 2 2) + θ = (θ : GaloisField 2 2) ^ 2 := by
    have hadd : ((θ : GaloisField 2 2) ^ 2 + θ + 1) + (θ : GaloisField 2 2) ^ 2 =
        0 + (θ : GaloisField 2 2) ^ 2 := congrArg (· + (θ : GaloisField 2 2) ^ 2) hquad
    have htwo : (θ : GaloisField 2 2) ^ 2 + (θ : GaloisField 2 2) ^ 2 = 0 := by
      rw [← two_mul, hchar2, zero_mul]
    calc (1 : GaloisField 2 2) + θ
        = ((θ : GaloisField 2 2) ^ 2 + (θ : GaloisField 2 2) ^ 2) + (1 + θ) := by
            rw [htwo, zero_add]
      _ = ((θ : GaloisField 2 2) ^ 2 + θ + 1) + (θ : GaloisField 2 2) ^ 2 := by ring
      _ = 0 + (θ : GaloisField 2 2) ^ 2 := hadd
      _ = (θ : GaloisField 2 2) ^ 2 := zero_add _
  -- Step 2: Evaluate `boseChowlaLog` on `0, 1 : ZMod 2` and match `{2, 3}`.
  have hlog0 : boseChowlaLog θ hθ (le_refl 2) 0 = 1 :=
    (boseChowlaLog_eq_iff hθ (le_refl 2) 0 (by norm_num)).mpr (by simp)
  have hlog1 : boseChowlaLog θ hθ (le_refl 2) 1 = 2 :=
    (boseChowlaLog_eq_iff hθ (le_refl 2) 1 (by norm_num)).mpr (by simpa using h1θ.symm)
  ext a
  rw [mem_boseChowlaSet_iff (le_refl 2)]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · left; exact congrArg (· + 1) hlog0
    · right; exact congrArg (· + 1) hlog1
  · rintro (rfl | rfl)
    · exact ⟨0, congrArg (· + 1) hlog0⟩
    · exact ⟨1, congrArg (· + 1) hlog1⟩

/-- Concrete $B_3[1]$ Bose–Chowla witness at `p = 3, k = 3`: `GaloisField.boseChowlaSet 3 3` has
cardinality `3`, lies in `Finset.Icc 1 26`, and satisfies `Set.IsAddSidonOfOrder _ 3 1`. -/
theorem isAddSidonOfOrder_boseChowlaSet_three_three :
    #(boseChowlaSet 3 3) = 3 ∧ boseChowlaSet 3 3 ⊆ Finset.Icc 1 26 ∧
      Set.IsAddSidonOfOrder (boseChowlaSet 3 3 : Set ℕ) 3 1 :=
  ⟨card_boseChowlaSet (by decide), boseChowlaSet_subset_Icc 3 3,
    isAddSidonOfOrder_boseChowlaSet (by decide)⟩

end ConcreteBoseChowla

end GaloisField
