/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restricted Sumsets and the Restricted-Sumset Balog–Szemerédi–Gowers Theorem

This module develops finite restricted sumsets `A +_F B = {a + b | a ∈ A, b ∈ B, (a, b) ∈ F}`
and the restricted-sumset Balog–Szemerédi–Gowers reduction in additive commutative groups,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `PaperLib.restrictedSumset` along with its membership characterization
   `PaperLib.mem_restrictedSumset` and empty-set simplification lemmas.
2. The Ruzsa sum-difference cardinality bound `#(A + A) ≤ #(A - A) ^ 2 / #A` for nonempty `A`.
3. Extraction of a dense pair set `F ⊆ A ×ˢ A` with small restricted sumset from large additive
   energy `E(A, A) ≥ #A ^ 3 / K`.
4. The restricted-sumset Balog–Szemerédi–Gowers theorem extracting a dense subset `A' ⊆ A` with
   small difference set `A' - A'`, and its additive-energy corollary.

## Main definitions

* `PaperLib.restrictedSumset`: the `F`-restricted sumset of two finite subsets along `F`.

## Main results

* `PaperLib.mem_restrictedSumset`, `PaperLib.restrictedSumset_empty`,
  `PaperLib.restrictedSumset_empty_left`, `PaperLib.restrictedSumset_empty_right`:
  membership characterization and empty-set identities for `PaperLib.restrictedSumset`.
* `PaperLib.card_add_self_le_sq_card_sub_div`: Ruzsa sum-difference bound
  `#(A + A) ≤ #(A - A) ^ 2 / #A`.
* `PaperLib.exists_popular_restrictedSumset`: popular restricted-sumset extraction from additive
  energy `#A ^ 3 / K ≤ E(A, A)`.
* `PaperLib.exists_subset_sub_le_of_restrictedSumset`: restricted-sumset Balog–Szemerédi–Gowers
  theorem.
* `PaperLib.exists_subset_sub_le_of_addEnergy`: Balog–Szemerédi–Gowers difference-set bound
  from additive energy.

## References

* A. Balog and E. Szemerédi, *A statistical theorem of set addition*, Combinatorica **14**
  (1994), no. 3, 263–268, doi:10.1007/bf01212974.
* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. **11** (2001),
  no. 3, 465–588, doi:10.1007/s00039-001-0332-9.
* M. B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Graduate Texts in Mathematics, vol. 165, Springer, New York, 1996, ISBN 978-1-4419-2848-1,
  doi:10.1007/978-1-4757-3845-2.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics,
  vol. 105, Cambridge University Press, 2006, ISBN 0-521-85386-9,
  doi:10.1017/cbo9780511755149.

## Tags

additive combinatorics, restricted sumset, additive energy, Balog-Szemeredi-Gowers theorem
-/

public section

open scoped Pointwise

namespace PaperLib

/-- The `F`-restricted sumset `A +_F B = {a + b | a ∈ A, b ∈ B, (a, b) ∈ F}` of two finite
subsets `A, B` of an additive type along a set of allowed pairs `F`. -/
@[expose] def restrictedSumset {G : Type*} [Add G] [DecidableEq G] (A B : Finset G)
    (F : Finset (G × G)) : Finset G :=
  (F.filter fun x ↦ x.fst ∈ A ∧ x.snd ∈ B).image fun x ↦ x.fst + x.snd

/-- Membership characterization for `PaperLib.restrictedSumset`. -/
lemma mem_restrictedSumset {G : Type*} [Add G] [DecidableEq G]
    {A B : Finset G} {F : Finset (G × G)} {x : G} :
    x ∈ restrictedSumset A B F ↔ ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ F ∧ a + b = x := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, hab, h⟩,
    fun ⟨a, ha, b, hb, hab, h⟩ ↦ ⟨a, b, ⟨hab, ha, hb⟩, h⟩⟩

/-- The restricted sumset along the empty pair set is empty. -/
@[simp]
lemma restrictedSumset_empty {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    restrictedSumset A B ∅ = ∅ := by
  simp [restrictedSumset]

/-- The restricted sumset with empty left summand is empty. -/
@[simp]
lemma restrictedSumset_empty_left {G : Type*} [Add G] [DecidableEq G] (B : Finset G)
    (F : Finset (G × G)) : restrictedSumset ∅ B F = ∅ := by
  simp [restrictedSumset]

/-- The restricted sumset with empty right summand is empty. -/
@[simp]
lemma restrictedSumset_empty_right {G : Type*} [Add G] [DecidableEq G] (A : Finset G)
    (F : Finset (G × G)) : restrictedSumset A ∅ F = ∅ := by
  simp [restrictedSumset]

/-- Ruzsa sum-difference cardinality inequality: for any nonempty finite subset `A` of an
additive commutative group, `#(A + A) ≤ #(A - A) ^ 2 / #A`. -/
theorem card_add_self_le_sq_card_sub_div {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ 2 / (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
  rw [le_div_iff₀ hApos, sq]
  exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub A A A

/-- Popular-sumset extraction from dense additive energy: if `#A ^ 3 / K ≤ E(A, A)` with `0 < K`,
then there exists a pair set `F ⊆ A ×ˢ A` with `#A ^ 2 / (2 * K) ≤ #F` whose `F`-restricted
sumset has size at most `2 * K * #A`. -/
theorem exists_popular_restrictedSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} (hK : 0 < K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ F ⊆ A ×ˢ A,
      (A.card : ℝ) ^ 2 / (2 * K) ≤ (F.card : ℝ) ∧
      ((restrictedSumset A A F).card : ℝ) ≤ 2 * K * (A.card : ℝ) := by
  by_cases hA : A.Nonempty
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
    set theta : ℝ := (Finset.addEnergy A A : ℝ) / (2 * (A.card : ℝ) * (A.card : ℝ))
    set P : Finset G := A.popularSumset A theta
    set F : Finset (G × G) := (A ×ˢ A).filter fun p ↦ p.fst + p.snd ∈ P
    have hF_sub : F ⊆ A ×ˢ A := Finset.filter_subset _ _
    have hc_pos : 0 < 1 / K := one_div_pos.2 hK
    have hE_sq : (1 / K) ^ 2 * (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 ≤
        (Finset.addEnergy A A : ℝ) ^ 2 := by
      have hE' : (1 / K) * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ) := by
        rwa [one_div, ← div_eq_inv_mul]
      have hsq := mul_self_le_mul_self (by positivity) hE'
      linarith [show ((1 / K) * (A.card : ℝ) ^ 3) * ((1 / K) * (A.card : ℝ) ^ 3) =
        (1 / K) ^ 2 * (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 by ring,
        sq (Finset.addEnergy A A : ℝ)]
    have hF_card_raw := Finset.div_two_mul_card_le_card_popularAddEdges hA hA hc_pos hE_sq
    have hF_card : (A.card : ℝ) ^ 2 / (2 * K) ≤ (F.card : ℝ) := by
      have hrew : (1 / K) / 2 * (A.card : ℝ) * (A.card : ℝ) = (A.card : ℝ) ^ 2 / (2 * K) := by
        ring
      linarith
    have hrest_sub : restrictedSumset A A F ⊆ P := by
      intro s hs
      rcases mem_restrictedSumset.1 hs with ⟨a, _, b, _, hab, rfl⟩
      exact (Finset.mem_filter.1 hab).right
    have htheta_lb : (A.card : ℝ) / (2 * K) ≤ theta := by
      dsimp [theta]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hE1 := (div_le_iff₀ hK).1 hE
      nlinarith
    have hP_le := Finset.mul_card_popularSumset_le A A theta
    have hP_bound : (P.card : ℝ) ≤ 2 * K * (A.card : ℝ) := by
      have h1 : (A.card : ℝ) / (2 * K) * (P.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) :=
        (mul_le_mul_of_nonneg_right htheta_lb (Nat.cast_nonneg _)).trans hP_le
      have h2 := (div_mul_eq_mul_div _ _ _).symm.trans_le h1
      rw [div_le_iff₀ (by positivity : 0 < 2 * K)] at h2
      nlinarith
    have hrest_le : ((restrictedSumset A A F).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hrest_sub
    exact ⟨F, hF_sub, hF_card, hrest_le.trans hP_bound⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp
    · simp

private lemma card_sub_mul_three_walk_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' X : Finset G} {F : Finset (G × G)} {mu : ℝ} (hmu : 0 ≤ mu)
    (hA'A : A' ⊆ A) (hXA : X ⊆ A)
    (hrich : ∀ a₁ ∈ A', ∀ a₂ ∈ A',
      (X.card : ℝ) / 2 ≤
        ((X.filter fun x ↦
          mu * (A.card : ℝ) ≤
            ((A.filter (fun b ↦ (a₁, b) ∈ F) ∩ A.filter (fun b ↦ (x, b) ∈ F)).card : ℝ) ∧
          mu * (A.card : ℝ) ≤
            ((A.filter (fun b ↦ (x, b) ∈ F) ∩ A.filter (fun b ↦ (a₂, b) ∈ F)).card : ℝ)).card :
          ℝ)) :
    ((A' - A').card : ℝ) * ((X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2) ≤
      ((restrictedSumset A A F).card : ℝ) ^ 4 := by
  classical
  set S : Finset G := restrictedSumset A A F
  let N : G → Finset G := fun u ↦ A.filter fun b ↦ (u, b) ∈ F
  have hwit : ∀ z ∈ A' - A', ∃ p : G × G, p.fst ∈ A' ∧ p.snd ∈ A' ∧ p.fst - p.snd = z := by
    intro z hz
    rcases Finset.mem_sub.1 hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    exact ⟨(a₁, a₂), ha₁, ha₂, rfl⟩
  let w1 : G → G := fun z ↦ if hz : z ∈ A' - A' then (Classical.choose (hwit z hz)).fst else 0
  let w2 : G → G := fun z ↦ if hz : z ∈ A' - A' then (Classical.choose (hwit z hz)).snd else 0
  have hw1_mem : ∀ z ∈ A' - A', w1 z ∈ A' := by
    intro z hz
    simp only [w1, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hwit z hz)).left
  have hw2_mem : ∀ z ∈ A' - A', w2 z ∈ A' := by
    intro z hz
    simp only [w2, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hwit z hz)).right.left
  have hw_sub : ∀ z ∈ A' - A', w1 z - w2 z = z := by
    intro z hz
    simp only [w1, w2, hz, ↓reduceDIte]
    exact (Classical.choose_spec (hwit z hz)).right.right
  let X0 : G → Finset G := fun z ↦ X.filter fun x ↦
    mu * (A.card : ℝ) ≤ ((N (w1 z) ∩ N x).card : ℝ) ∧
    mu * (A.card : ℝ) ≤ ((N x ∩ N (w2 z)).card : ℝ)
  let fiberX : G → G → Finset (G × G × G × G) := fun z x ↦
    ((N (w1 z) ∩ N x) ×ˢ (N x ∩ N (w2 z))).image fun bb ↦ (z, x, bb.fst, bb.snd)
  let fiberZ : G → Finset (G × G × G × G) := fun z ↦ (X0 z).biUnion (fiberX z)
  let T : Finset (G × G × G × G) := (A' - A').biUnion fiberZ
  have hfiberZ_lb : ∀ z ∈ A' - A',
      (X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2 ≤ ((fiberZ z).card : ℝ) := by
    intro z hz
    have hdisjX : ((X0 z : Finset G) : Set G).PairwiseDisjoint (fiberX z) := by
      intro x₁ _ x₂ _ hne
      simp only [fiberX, Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro t ⟨_, _, rfl⟩ ⟨_, _, heq⟩
      exact hne (congr_arg (fun q ↦ q.snd.fst) heq).symm
    have hcard_x : ∀ x ∈ X0 z, (mu * (A.card : ℝ)) ^ 2 ≤ ((fiberX z x).card : ℝ) := by
      intro x hx
      have hinj : Function.Injective fun bb : G × G ↦ (z, x, bb.fst, bb.snd) := by
        intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ huv
        simp only [Prod.mk.injEq] at huv
        exact Prod.ext huv.right.right.left huv.right.right.right
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Nat.cast_mul, sq]
      have hx' := (Finset.mem_filter.1 hx).right
      exact mul_le_mul hx'.left hx'.right (by positivity) (Nat.cast_nonneg _)
    calc (X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2
        ≤ ((X0 z).card : ℝ) * (mu * (A.card : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (hrich _ (hw1_mem z hz) _ (hw2_mem z hz)) (sq_nonneg _)
      _ = ∑ _x ∈ X0 z, (mu * (A.card : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X0 z, ((fiberX z x).card : ℝ) := Finset.sum_le_sum hcard_x
      _ = ((fiberZ z).card : ℝ) := by rw [Finset.card_biUnion hdisjX, Nat.cast_sum]
  have hT_lb : ((A' - A').card : ℝ) * ((X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2) ≤
      (T.card : ℝ) := by
    have hdisjZ : ((A' - A' : Finset G) : Set G).PairwiseDisjoint fiberZ := by
      intro z₁ _ z₂ _ hne
      simp only [fiberZ, fiberX, Function.onFun, Finset.disjoint_left, Finset.mem_biUnion,
        Finset.mem_image]
      rintro t ⟨_, _, ⟨_, _, rfl⟩⟩ ⟨_, _, ⟨_, _, heq⟩⟩
      exact hne (congr_arg Prod.fst heq).symm
    calc ((A' - A').card : ℝ) * ((X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2)
        = ∑ _z ∈ A' - A', ((X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ A' - A', ((fiberZ z).card : ℝ) := Finset.sum_le_sum hfiberZ_lb
      _ = (T.card : ℝ) := by rw [Finset.card_biUnion hdisjZ, Nat.cast_sum]
  have hT_ub : T.card ≤ ((S ×ˢ S) ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_le_card_of_injOn
      (fun (z, x, b₁, b₂) ↦ ((w1 z + b₁, x + b₁), (x + b₂, w2 z + b₂))) ?_ ?_
    · rintro ⟨z, x, b₁, b₂⟩ ht
      rw [Finset.mem_coe] at ht ⊢
      rcases Finset.mem_biUnion.1 ht with ⟨z', hz', htz⟩
      rcases Finset.mem_biUnion.1 htz with ⟨x', hx', htx⟩
      rcases Finset.mem_image.1 htx with ⟨⟨c₁, c₂⟩, hbb, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      rcases Finset.mem_product.1 hbb with ⟨hb₁, hb₂⟩
      rcases Finset.mem_inter.1 hb₁ with ⟨hb₁a, hb₁x⟩
      rcases Finset.mem_inter.1 hb₂ with ⟨hb₂x, hb₂a⟩
      have hxA : x' ∈ A := hXA (Finset.mem_filter.1 hx').left
      have hw1A : w1 z' ∈ A := hA'A (hw1_mem z' hz')
      have hw2A : w2 z' ∈ A := hA'A (hw2_mem z' hz')
      have hb₁_mem := Finset.mem_filter.1 hb₁a
      have hb₁x_mem := Finset.mem_filter.1 hb₁x
      have hb₂x_mem := Finset.mem_filter.1 hb₂x
      have hb₂_mem := Finset.mem_filter.1 hb₂a
      exact Finset.mem_product.2 ⟨Finset.mem_product.2
        ⟨mem_restrictedSumset.2 ⟨w1 z', hw1A, c₁, hb₁_mem.left, hb₁_mem.right, rfl⟩,
         mem_restrictedSumset.2 ⟨x', hxA, c₁, hb₁x_mem.left, hb₁x_mem.right, rfl⟩⟩,
        Finset.mem_product.2
        ⟨mem_restrictedSumset.2 ⟨x', hxA, c₂, hb₂x_mem.left, hb₂x_mem.right, rfl⟩,
         mem_restrictedSumset.2 ⟨w2 z', hw2A, c₂, hb₂_mem.left, hb₂_mem.right, rfl⟩⟩⟩
    · intro u hu v hv heq
      rw [Finset.mem_coe] at hu hv
      rcases Finset.mem_biUnion.1 hu with ⟨z₁, hz₁, hu1⟩
      rcases Finset.mem_biUnion.1 hu1 with ⟨x₁, _, hu2⟩
      rcases Finset.mem_image.1 hu2 with ⟨⟨b₁, b₂⟩, _, rfl⟩
      rcases Finset.mem_biUnion.1 hv with ⟨z₂, hz₂, hv1⟩
      rcases Finset.mem_biUnion.1 hv1 with ⟨x₂, _, hv2⟩
      rcases Finset.mem_image.1 hv2 with ⟨⟨c₁, c₂⟩, _, rfl⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := heq
      have hz_eq : z₁ = z₂ := by
        calc z₁ = w1 z₁ - w2 z₁ := (hw_sub z₁ hz₁).symm
          _ = (w1 z₁ + b₁) - (x₁ + b₁) + ((x₁ + b₂) - (w2 z₁ + b₂)) := by abel
          _ = (w1 z₂ + c₁) - (x₂ + c₁) + ((x₂ + c₂) - (w2 z₂ + c₂)) := by rw [h1, h2, h3, h4]
          _ = w1 z₂ - w2 z₂ := by abel
          _ = z₂ := hw_sub z₂ hz₂
      subst hz_eq
      have hb₁_eq : b₁ = c₁ := add_left_cancel h1
      subst hb₁_eq
      have hx_eq : x₁ = x₂ := add_right_cancel h2
      subst hx_eq
      have hb₂_eq : b₂ = c₂ := add_left_cancel h3
      subst hb₂_eq
      rfl
  have hS4 : (((S ×ˢ S) ×ˢ (S ×ˢ S)).card : ℝ) = (S.card : ℝ) ^ 4 := by
    simp only [Finset.card_product, Nat.cast_mul]; ring
  exact hT_lb.trans (hS4 ▸ (by exact_mod_cast hT_ub))

/-- Restricted-sumset Balog–Szemerédi–Gowers theorem: if `F ⊆ A ×ˢ A` has `#A ^ 2 / L ≤ #F` and
`#(A +_F A) ≤ L * #A` with `0 < L`, then there exists `A' ⊆ A` with `#A / (10 * L) ≤ #A'` and
`#(A' - A') ≤ 10 ^ 4 * L ^ 9 * #A`. -/
theorem exists_subset_sub_le_of_restrictedSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {F : Finset (G × G)} {L : ℝ} (hL : 0 < L) (hF_sub : F ⊆ A ×ˢ A)
    (hF_card : (A.card : ℝ) ^ 2 / L ≤ (F.card : ℝ))
    (hsum : ((restrictedSumset A A F).card : ℝ) ≤ L * (A.card : ℝ)) :
    ∃ A' ⊆ A,
      (A.card : ℝ) / (10 * L) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ 10 ^ 4 * L ^ 9 * (A.card : ℝ) := by
  by_cases hA : A.Nonempty
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
    set delta : ℝ := 1 / L
    have hdelta : 0 < delta := one_div_pos.2 hL
    have hF_bip : delta * (A.card : ℝ) * (A.card : ℝ) ≤ (F.card : ℝ) := by
      have hrew : delta * (A.card : ℝ) * (A.card : ℝ) = (A.card : ℝ) ^ 2 / L := by
        dsimp [delta]; ring
      linarith
    obtain ⟨A', X, hA'X, hXA, _, hX_card, hA'_card, hrich⟩ :=
      Finset.exists_rich_three_walks_of_dense_bipartite hF_sub hA hA hdelta hF_bip
    have hA'A : A' ⊆ A := hA'X.trans hXA
    have hA'_lb : (A.card : ℝ) / (10 * L) ≤ (A'.card : ℝ) := by
      have h1 : (A.card : ℝ) / (10 * L) ≤ delta / 4 * (A.card : ℝ) := by
        dsimp [delta]
        field_simp
        linarith
      exact h1.trans hA'_card
    set mu : ℝ := delta ^ 2 / 16
    have hwalk := card_sub_mul_three_walk_le (by positivity : 0 ≤ mu) hA'A hXA hrich
    have hsum4 : ((restrictedSumset A A F).card : ℝ) ^ 4 ≤ (L * (A.card : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 4
    have hden_lb : (A.card : ℝ) ^ 3 / (1024 * L ^ 5) ≤
        (X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2 := by
      have hX_half : delta / 4 * (A.card : ℝ) ≤ (X.card : ℝ) / 2 := by linarith
      calc (A.card : ℝ) ^ 3 / (1024 * L ^ 5)
          = (delta / 4 * (A.card : ℝ)) * (mu * (A.card : ℝ)) ^ 2 := by
            dsimp [delta, mu]; field_simp; ring
        _ ≤ (X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hX_half (sq_nonneg _)
    have hcomb : ((A' - A').card : ℝ) * ((A.card : ℝ) ^ 3 / (1024 * L ^ 5)) ≤
        L ^ 4 * (A.card : ℝ) ^ 4 := by
      calc ((A' - A').card : ℝ) * ((A.card : ℝ) ^ 3 / (1024 * L ^ 5))
          ≤ ((A' - A').card : ℝ) * ((X.card : ℝ) / 2 * (mu * (A.card : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_lb (Nat.cast_nonneg _)
        _ ≤ (L * (A.card : ℝ)) ^ 4 := hwalk.trans hsum4
        _ = L ^ 4 * (A.card : ℝ) ^ 4 := by ring
    have hsub_ub : ((A' - A').card : ℝ) ≤ 10 ^ 4 * L ^ 9 * (A.card : ℝ) := by
      have h1 : ((A' - A').card : ℝ) * (A.card : ℝ) ^ 3 ≤
          1024 * L ^ 9 * (A.card : ℝ) * (A.card : ℝ) ^ 3 := by
        have hpos_den : 0 < 1024 * L ^ 5 := by positivity
        have hcomb' : ((A' - A').card : ℝ) * (A.card : ℝ) ^ 3 / (1024 * L ^ 5) ≤
            L ^ 4 * (A.card : ℝ) ^ 4 := by
          simpa only [mul_div_assoc] using hcomb
        rw [div_le_iff₀ hpos_den] at hcomb'
        linarith [show L ^ 4 * (A.card : ℝ) ^ 4 * (1024 * L ^ 5) =
          1024 * L ^ 9 * (A.card : ℝ) * (A.card : ℝ) ^ 3 by ring]
      have h2 : ((A' - A').card : ℝ) ≤ 1024 * L ^ 9 * (A.card : ℝ) :=
        le_of_mul_le_mul_right h1 (by positivity : 0 < (A.card : ℝ) ^ 3)
      have h3 : 1024 * L ^ 9 * (A.card : ℝ) ≤ 10 ^ 4 * L ^ 9 * (A.card : ℝ) := by
        have hL9 : 0 ≤ L ^ 9 * (A.card : ℝ) := by positivity
        nlinarith
      exact h2.trans h3
    exact ⟨A', hA'A, hA'_lb, hsub_ub⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp
    · simp

/-- Balog–Szemerédi–Gowers corollary from additive energy: if `#A ^ 3 / K ≤ E(A, A)` with `0 < K`,
then there exists `A' ⊆ A` with `#A / (20 * K) ≤ #A'` and `#(A' - A') ≤ 10 ^ 7 * K ^ 9 * #A`. -/
theorem exists_subset_sub_le_of_addEnergy {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} (hK : 0 < K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ A' ⊆ A,
      (A.card : ℝ) / (20 * K) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ 10 ^ 7 * K ^ 9 * (A.card : ℝ) := by
  obtain ⟨F, hF_sub, hF_card, hsum⟩ := exists_popular_restrictedSumset hK hE
  obtain ⟨A', hA'A, hA'_lb, hsub_ub⟩ :=
    exists_subset_sub_le_of_restrictedSumset (by positivity : 0 < 2 * K) hF_sub hF_card hsum
  refine ⟨A', hA'A, ?_, ?_⟩
  · have hrew : (A.card : ℝ) / (20 * K) = (A.card : ℝ) / (10 * (2 * K)) := by ring
    exact hrew ▸ hA'_lb
  · have hconst : 10 ^ 4 * (2 * K) ^ 9 * (A.card : ℝ) ≤ 10 ^ 7 * K ^ 9 * (A.card : ℝ) := by
      have hK9 : 0 ≤ K ^ 9 * (A.card : ℝ) := by positivity
      linarith [show 10 ^ 4 * (2 * K) ^ 9 * (A.card : ℝ) =
        5120000 * (K ^ 9 * (A.card : ℝ)) by ring,
        show (10 : ℝ) ^ 7 * K ^ 9 * (A.card : ℝ) =
        10000000 * (K ^ 9 * (A.card : ℝ)) by ring]
    exact hsub_ub.trans hconst

example :
    let A : Finset ℤ := {0, 1, 2}
    (1 : ℤ) ∈ restrictedSumset A A {(0, 1), (1, 0)} ∧
      ((A + A).card : ℝ) ≤ ((A - A).card : ℝ) ^ 2 / (A.card : ℝ) ∧
      (∃ F ⊆ A ×ˢ A, (A.card : ℝ) ^ 2 / 4 ≤ (F.card : ℝ) ∧
        ((restrictedSumset A A F).card : ℝ) ≤ 4 * (A.card : ℝ)) ∧
      (∃ A' ⊆ A, (A.card : ℝ) / 40 ≤ (A'.card : ℝ) ∧
        ((A' - A').card : ℝ) ≤ 10 ^ 7 * 2 ^ 9 * (A.card : ℝ)) := by
  let A : Finset ℤ := {0, 1, 2}
  have hcard : A.card = 3 := by decide
  have hE_nat : Finset.addEnergy A A = 19 := by decide
  have hE : (A.card : ℝ) ^ 3 / 2 ≤ (Finset.addEnergy A A : ℝ) := by
    rw [hcard, hE_nat]
    norm_num
  have hK : (0 : ℝ) < 2 := by norm_num
  obtain ⟨F, hF_sub, hF_card, hF_sum⟩ := exists_popular_restrictedSumset hK hE
  obtain ⟨A', hA'_sub, hA'_lb, hA'_ub⟩ := exists_subset_sub_le_of_addEnergy hK hE
  refine ⟨mem_restrictedSumset.2 ⟨0, by decide, 1, by decide, by decide, rfl⟩,
    card_add_self_le_sq_card_sub_div ⟨0, by decide⟩,
    ⟨F, hF_sub, by linarith, by linarith⟩,
    A', hA'_sub, ?_, ?_⟩
  · linarith [show (A.card : ℝ) / 40 = (A.card : ℝ) / (20 * 2) by ring]
  · exact hA'_ub

end PaperLib
