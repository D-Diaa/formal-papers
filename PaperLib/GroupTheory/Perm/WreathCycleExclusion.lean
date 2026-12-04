/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Hamming

/-!
# Product-Action Wreath Cycle Exclusion and Block-System Cycle Dichotomy

This module develops the elementary permutation-group theory eliminating nontrivial single cycles
with fixed points in O'Nan–Scott product-action wreath groups `D ≀ Sym(ι)` acting on `ι → Λ`
via `TauCeti.WreathProduct.productToPerm`, together with the general single-cycle block dichotomy
on finite sets, proved unconditionally under standard Lean axioms:

1. **Product-action wreath subgroup cardinality**:
   When `Λ` is nontrivial and the action of `D` on `Λ` is faithful, the image subgroup
   `(TauCeti.WreathProduct.productToPerm D ι Λ).range ≤ Equiv.Perm (ι → Λ)` has natural
   cardinality `Nat.card D ^ Nat.card ι * (Nat.card ι).factorial`, specializing for
   `D = Equiv.Perm Γ` to `(Nat.card Γ).factorial ^ Nat.card ι * (Nat.card ι).factorial`.
2. **Basepoint Hamming-distance invariance**:
   Any `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing a basepoint `f₀ : ι → Λ`
   preserves `hammingDist · f₀` (`Mathlib.InformationTheory.Hamming`). Consequently, any cycle `g`
   in this subgroup fixing `f₀` has constant positive Hamming weight `w` across all of
   `g.support` and fixes every tuple of Hamming distance different from `w`.
3. **Weight rigidity and unconditional product-action cycle exclusion**:
   Fixing `f₀` and every weight-`1` tuple forces `g = 1`, so any cycle fixing `f₀` must be
   supported on weight `1` and fix every tuple of Hamming distance at least `2`. Higher-weight
   rigidity then forces `g = 1` whenever either `2 ≤ |ι| ∧ 3 ≤ |Λ|` or `3 ≤ |ι| ∧ 2 ≤ |Λ|`.
   Hence no element of `(TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing a point is a
   cycle when `5 ≤ |ι → Λ|`, and unconditionally for all `2 ≤ |ι|` and `2 ≤ |Λ|` (including the
   `(2, 2)` boundary), no cycle `g` in `(productToPerm D ι Λ).range` satisfies
   `g.support.card + 3 ≤ Fintype.card (ι → Λ)`.
4. **Sharp `(2, 2)` boundary and `(3, 2)` split-sphere examples**:
   `PaperLib.WreathProduct.finTwoBoolCoordSwap` on `Fin 2 → Bool` is a `2`-cycle in the
   product-action wreath subgroup with two fixed points (`2 + 2 = 4`), proving sharpness of both
   `5 ≤ |ι → Λ|` and `+ 3`, whereas `PaperLib.WreathProduct.finThreeBoolCoordCycle` on
   `Fin 3 → Bool` has support size `6` splitting across weights `1` and `2` and is not a cycle.
5. **Single-cycle block dichotomy**:
   For any cycle `γ : Equiv.Perm α` on a finite type `α` and any `⟨γ⟩`-block `B : Finset α`,
   either `γ.support ⊆ B`, `Disjoint B γ.support`, or
   `B ⊆ γ.support ∧ B.card ∣ γ.support.card`.

## Main definitions

* `PaperLib.WreathProduct.finTwoBoolCoordSwap`: coordinate transposition on `Fin 2 → Bool`,
  witnessing sharpness at `(|ι|, |Λ|) = (2, 2)`.
* `PaperLib.WreathProduct.finThreeBoolCoordCycle`: `3`-cycle coordinate shift on `Fin 3 → Bool`,
  witnessing split Hamming-sphere orbits.

## Main results

* `PaperLib.hammingDist_update_ne`: single-coordinate update has Hamming distance `1`.
* `PaperLib.WreathProduct.productToPerm_symm_apply`,
  `PaperLib.WreathProduct.natCard_range_productToPerm`,
  `PaperLib.WreathProduct.natCard_range_productToPerm_perm`: inverse evaluation and cardinality
  of the product-action wreath subgroup.
* `PaperLib.WreathProduct.hammingDist_productToPerm_eq_of_fixed`,
  `PaperLib.WreathProduct.hammingDist_eq_of_mem_range_of_fixed`,
  `PaperLib.WreathProduct.exists_hammingDist_support_of_isCycle`: basepoint Hamming invariance and
  constant-weight support for cycles fixing a basepoint.
* `PaperLib.WreathProduct.eq_one_of_mem_range_of_fixed_weight_zero_one`,
  `PaperLib.WreathProduct.not_isCycle_of_mem_range_of_fixedPt_of_five_le_card`,
  `PaperLib.WreathProduct.not_isCycle_of_mem_range_of_support_card_add_three_le`,
  `PaperLib.WreathProduct.not_exists_isCycle_mem_of_le_range`: weight rigidity and unconditional
  product-action cycle exclusion.
* `PaperLib.WreathProduct.finTwoBoolCoordSwap_isCycle`,
  `PaperLib.WreathProduct.not_isCycle_finThreeBoolCoordCycle`: sharp `(2, 2)` and `(3, 2)`
  boundary behavior.
* `PaperLib.Equiv.Perm.isCycle_support_subset_of_smul_eq`,
  `PaperLib.Equiv.Perm.isCycle_block_subset_and_card_dvd_of_smul_ne`,
  `PaperLib.Equiv.Perm.isCycle_block_subset_support_or_support_subset`,
  `PaperLib.Equiv.Perm.isCycle_block_subset_support_or_support_subset_of_isBlock`: single-cycle
  block dichotomy.

## References

* [G. A. Jones, *Primitive permutation groups containing a cycle*][jones-2014], Bull. Aust. Math.
  Soc. 89 (2014), no. 1, 159–165, §3.
* [J. D. Dixon and B. Mortimer, *Permutation Groups*][dixon-mortimer-1996], Springer-Verlag, New
  York (1996), §§1.5, 2.6, 2.7, 4.5.
* [H. Wielandt, *Finite Permutation Groups*][Wielandt-1964], Academic Press (1964), Ch. I, §7;
  Ch. II, §13.

## Tags

permutation group, wreath product, product action, Hamming distance, single cycle, block system
-/

public section

open scoped Pointwise

namespace PaperLib

section Hamming

/-- Updating a single coordinate `i` of `f₀` to `c ≠ f₀ i` produces Hamming distance `1` from
`f₀`. -/
theorem hammingDist_update_ne {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, DecidableEq (β i)] (f₀ : ∀ i, β i) (i : ι) {c : β i} (hc : c ≠ f₀ i) :
    hammingDist (Function.update f₀ i c) f₀ = 1 := by
  have hflt : (Finset.univ.filter fun j : ι ↦ Function.update f₀ i c j ≠ f₀ j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hc]
    · simp [hji]
  rw [hammingDist, hflt, Finset.card_singleton]

end Hamming

namespace WreathProduct

open TauCeti

/-! ### 1. Product-action wreath subgroup cardinality and inverse evaluation -/

/-- Coordinate evaluation of `(TauCeti.WreathProduct.productToPerm D ι Λ w).symm`. -/
theorem productToPerm_symm_apply {D : Type*} {ι : Type*} {Λ : Type*} [Group D] [MulAction D Λ]
    (w : TauCeti.WreathProduct D ι) (x : ι → Λ) (j : ι) :
    (TauCeti.WreathProduct.productToPerm D ι Λ w).symm x j =
      (w.left (w.right j))⁻¹ • x (w.right j) := by
  change (TauCeti.WreathProduct.productToPerm D ι Λ w)⁻¹ x j = _
  rw [← map_inv, TauCeti.WreathProduct.productToPerm_apply,
    TauCeti.PermutationWreathProduct.inv_left, SemidirectProduct.inv_right, inv_inv]
  rfl

/-- Natural cardinality of the product-action wreath subgroup
`(TauCeti.WreathProduct.productToPerm D ι Λ).range` when `ι` is finite, `Λ` is nontrivial, and
`D` acts faithfully on `Λ`. -/
theorem natCard_range_productToPerm (D : Type*) (ι : Type*) (Λ : Type*)
    [Group D] [MulAction D Λ] [Finite ι] [Nontrivial Λ] [FaithfulSMul D Λ] :
    Nat.card (TauCeti.WreathProduct.productToPerm D ι Λ).range =
      Nat.card D ^ Nat.card ι * (Nat.card ι).factorial := by
  let e : TauCeti.WreathProduct D ι ≃ (TauCeti.WreathProduct.productToPerm D ι Λ).range :=
    (MonoidHom.ofInjective (TauCeti.WreathProduct.productToPerm_injective D ι Λ)).toEquiv
  rw [← Nat.card_congr e, TauCeti.WreathProduct.card]

/-- Natural cardinality of the full symmetric product-action wreath subgroup `Sym(Γ) ≀ Sym(ι)` on
`ι → Γ` when `ι` and `Γ` are finite and `Γ` is nontrivial. -/
theorem natCard_range_productToPerm_perm (ι : Type*) (Γ : Type*)
    [Finite ι] [Finite Γ] [Nontrivial Γ] :
    Nat.card (TauCeti.WreathProduct.productToPerm (Equiv.Perm Γ) ι Γ).range =
      (Nat.card Γ).factorial ^ Nat.card ι * (Nat.card ι).factorial := by
  rw [natCard_range_productToPerm, Nat.card_perm]

/-! ### 2. Hamming-distance invariance relative to a fixed basepoint -/

/-- Any `w : TauCeti.WreathProduct D ι` fixing a basepoint `f₀ : ι → Λ` preserves Hamming distance
to `f₀`. -/
theorem hammingDist_productToPerm_eq_of_fixed {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ]
    (w : TauCeti.WreathProduct D ι) {f₀ : ι → Λ}
    (hfix : TauCeti.WreathProduct.productToPerm D ι Λ w f₀ = f₀) (f : ι → Λ) :
    hammingDist (TauCeti.WreathProduct.productToPerm D ι Λ w f) f₀ = hammingDist f f₀ := by
  have hf : TauCeti.WreathProduct.productToPerm D ι Λ w f =
      fun i ↦ w.left i • f (w.right⁻¹ i) :=
    funext fun i ↦ TauCeti.WreathProduct.productToPerm_apply D ι Λ w f i
  have h0 : f₀ = fun i ↦ w.left i • f₀ (w.right⁻¹ i) :=
    funext fun i ↦
      (congr_fun hfix i).symm.trans (TauCeti.WreathProduct.productToPerm_apply D ι Λ w f₀ i)
  calc
    hammingDist (TauCeti.WreathProduct.productToPerm D ι Λ w f) f₀
      = hammingDist (fun i ↦ w.left i • f (w.right⁻¹ i))
          (fun i ↦ w.left i • f₀ (w.right⁻¹ i)) := by
        rw [hf]
        nth_rw 1 [h0]
    _ = hammingDist (f ∘ (w.right⁻¹ : Equiv.Perm ι)) (f₀ ∘ (w.right⁻¹ : Equiv.Perm ι)) :=
        hammingDist_comp (fun i (a : Λ) ↦ w.left i • a) (fun i ↦ MulAction.injective (w.left i))
    _ = hammingDist f f₀ := Equiv.hammingDist_comp w.right⁻¹ f f₀

/-- Any element `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing `f₀` preserves
Hamming distance to `f₀`. -/
theorem hammingDist_eq_of_mem_range_of_fixed {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix : g f₀ = f₀) (f : ι → Λ) :
    hammingDist (g f) f₀ = hammingDist f f₀ := by
  rcases hg with ⟨w, rfl⟩
  exact hammingDist_productToPerm_eq_of_fixed w hfix f

/-- Integer powers of `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing `f₀` preserve
Hamming distance to `f₀` along every `⟨g⟩`-orbit. -/
theorem hammingDist_zpow_eq_of_mem_range_of_fixed {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix : g f₀ = f₀) (k : ℤ) (f : ι → Λ) :
    hammingDist ((g ^ k) f) f₀ = hammingDist f f₀ := by
  have hstab : g ∈ MulAction.stabilizer (Equiv.Perm (ι → Λ)) f₀ := hfix
  have hfix_k : (g ^ k) f₀ = f₀ := zpow_mem hstab k
  exact hammingDist_eq_of_mem_range_of_fixed (zpow_mem hg k) hfix_k f

private lemma exists_hammingDist_moved_of_isCycle_of_fixed {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix : g f₀ = f₀) (hcyc : g.IsCycle) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ Fintype.card ι ∧ (∀ f : ι → Λ, g f ≠ f → hammingDist f f₀ = w) ∧
      ∀ f : ι → Λ, hammingDist f f₀ ≠ w → g f = f := by
  rcases hcyc with ⟨x, hx_ne, hsame⟩
  refine ⟨hammingDist x f₀, ?_, hammingDist_le_card_fintype, ?_, ?_⟩
  · by_contra hw0
    have hz : hammingDist x f₀ = 0 := by omega
    have hxf : x = f₀ := hammingDist_eq_zero.mp hz
    exact hx_ne (by rw [hxf, hfix])
  · intro f hf
    obtain ⟨k, rfl⟩ := hsame hf
    exact hammingDist_zpow_eq_of_mem_range_of_fixed hg hfix k x
  · intro f hne
    by_contra hgf
    obtain ⟨k, rfl⟩ := hsame hgf
    exact hne (hammingDist_zpow_eq_of_mem_range_of_fixed hg hfix k x)

/-- If a cycle `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixes `f₀`, then
`hammingDist · f₀` assumes a single constant value `w ∈ [1, Fintype.card ι]` across all of
`g.support`, and `g` fixes every tuple `f` with `hammingDist f f₀ ≠ w`. -/
theorem exists_hammingDist_support_of_isCycle {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix : g f₀ = f₀) (hcyc : g.IsCycle) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ Fintype.card ι ∧ (∀ f ∈ g.support, hammingDist f f₀ = w) ∧
      ∀ f : ι → Λ, hammingDist f f₀ ≠ w → g f = f := by
  obtain ⟨w, hw1, hwi, hwall, hwfix⟩ :=
    exists_hammingDist_moved_of_isCycle_of_fixed hg hfix hcyc
  exact ⟨w, hw1, hwi, fun f hf ↦ hwall f (Equiv.Perm.mem_support.mp hf), hwfix⟩

/-! ### 3. Weight rigidity and unconditional O'Nan–Scott product-action cycle exclusion -/

private lemma productToPerm_eq_one_of_right_eq_one {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] {w : TauCeti.WreathProduct D ι} {f₀ : ι → Λ}
    (hright : w.right = 1)
    (hfix₀ : TauCeti.WreathProduct.productToPerm D ι Λ w f₀ = f₀)
    (hfix_ne : ∀ i : ι, ∀ a : Λ, a ≠ f₀ i → w.left i • a = a) :
    TauCeti.WreathProduct.productToPerm D ι Λ w = 1 := by
  ext f i
  rw [TauCeti.WreathProduct.productToPerm_apply, hright, inv_one, Equiv.Perm.coe_one, id_eq,
    Equiv.Perm.one_apply]
  by_cases ha : f i = f₀ i
  · rw [ha]
    simpa [TauCeti.WreathProduct.productToPerm_apply, hright] using congr_fun hfix₀ i
  · exact hfix_ne i (f i) ha

private lemma two_le_hammingDist_of_ne_pair {ι : Type*} {Λ : Type*}
    [Fintype ι] [DecidableEq Λ]
    {f f₀ : ι → Λ} {j k : ι} (hjk : j ≠ k) (hj : f j ≠ f₀ j) (hk : f k ≠ f₀ k) :
    2 ≤ hammingDist f f₀ := by
  classical
  have hsub : ({j, k} : Finset ι) ⊆ Finset.univ.filter (fun t : ι ↦ f t ≠ f₀ t) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · exact hj
    · exact hk
  calc
    2 = ({j, k} : Finset ι).card := (Finset.card_pair hjk).symm
    _ ≤ hammingDist f f₀ := Finset.card_le_card hsub

private lemma exists_two_ne_of_three_le_card {α : Type*} [Fintype α]
    (hα : 3 ≤ Fintype.card α) (x : α) :
    ∃ b₁ b₂ : α, b₁ ≠ x ∧ b₂ ≠ x ∧ b₂ ≠ b₁ := by
  classical
  have hc1 : 0 < (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hc1
  have hc2 : 0 < ((Finset.univ.erase x).erase b₁).card := by
    rw [Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    omega
  obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp hc2
  exact ⟨b₁, b₂, Finset.ne_of_mem_erase hb₁,
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb₂), Finset.ne_of_mem_erase hb₂⟩

/-- **Weight-1 Rigidity Lemma**: over a nontrivial alphabet `Λ`, any
`g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing both a basepoint `f₀` (weight `0`)
and every tuple at Hamming distance `1` from `f₀` is the identity permutation `1`. -/
theorem eq_one_of_mem_range_of_fixed_weight_zero_one
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ] [Nontrivial Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix₀ : g f₀ = f₀)
    (hfix₁ : ∀ f : ι → Λ, hammingDist f f₀ = 1 → g f = f) :
    g = 1 := by
  classical
  rcases hg with ⟨w, rfl⟩
  -- Step 1: weight-`1` rigidity forces the top index permutation `w.right` to be `1`.
  have hright : w.right = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨c, hc⟩ := exists_ne (f₀ i)
    let u : ι → Λ := Function.update f₀ i c
    have hu_fix : TauCeti.WreathProduct.productToPerm D ι Λ w u = u :=
      hfix₁ u (hammingDist_update_ne f₀ i hc)
    have h_at : u (w.right i) ≠ f₀ (w.right i) := by
      have h1 : w.left (w.right i) • c = u (w.right i) := by
        have hv := congr_fun hu_fix (w.right i)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        simpa [u] using hv
      have h0 : w.left (w.right i) • f₀ i = f₀ (w.right i) := by
        have hv := congr_fun hfix₀ (w.right i)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        exact hv
      rw [← h1, ← h0, (MulAction.injective (w.left (w.right i))).ne_iff]
      exact hc
    by_contra hne
    change w.right i ≠ i at hne
    exact h_at (by dsimp only [u]; rw [Function.update_of_ne hne])
  -- Step 2: once `w.right = 1`, weight-`0` and weight-`1` invariance force each `w.left i` to fix
  -- every coordinate value.
  refine productToPerm_eq_one_of_right_eq_one hright hfix₀ fun i a ha ↦ ?_
  let u : ι → Λ := Function.update f₀ i a
  have hu_fix : TauCeti.WreathProduct.productToPerm D ι Λ w u = u :=
    hfix₁ u (hammingDist_update_ne f₀ i ha)
  have hv := congr_fun hu_fix i
  rw [TauCeti.WreathProduct.productToPerm_apply, hright, inv_one, Equiv.Perm.coe_one, id_eq] at hv
  simpa [u] using hv

/-- Any cycle `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing `f₀` (with
`[Nontrivial Λ]`) fixes every tuple `f : ι → Λ` of Hamming distance `2 ≤ hammingDist f f₀`. -/
theorem apply_eq_self_of_two_le_hammingDist_of_isCycle
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ] [Nontrivial Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix₀ : g f₀ = f₀) (hcyc : g.IsCycle)
    {f : ι → Λ} (hf : 2 ≤ hammingDist f f₀) :
    g f = f := by
  classical
  obtain ⟨w, _, _, _, hwfix⟩ := exists_hammingDist_moved_of_isCycle_of_fixed hg hfix₀ hcyc
  have hw_eq : w = 1 := by
    by_contra hw_ne
    have hg1 : g = 1 :=
      eq_one_of_mem_range_of_fixed_weight_zero_one hg hfix₀ fun u hu ↦ hwfix u (by omega)
    exact hcyc.ne_one hg1
  exact hwfix f (by omega)

/-- Every moved point of a cycle `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing
`f₀` (with `[Nontrivial Λ]`) has Hamming distance `1` from `f₀`. -/
theorem hammingDist_eq_one_of_mem_support_of_isCycle
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Nontrivial Λ]
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix₀ : g f₀ = f₀) (hcyc : g.IsCycle)
    {f : ι → Λ} (hf : f ∈ g.support) :
    hammingDist f f₀ = 1 := by
  have hne : g f ≠ f := Equiv.Perm.mem_support.mp hf
  have hle1 : hammingDist f f₀ ≤ 1 := by
    by_contra hgt
    exact hne (apply_eq_self_of_two_le_hammingDist_of_isCycle hg hfix₀ hcyc (by omega))
  have hne0 : hammingDist f f₀ ≠ 0 := by
    intro hz
    have hff₀ : f = f₀ := hammingDist_eq_zero.mp hz
    exact hne (by rw [hff₀, hfix₀])
  omega

/-- **Higher-Weight Rigidity (`2 ≤ |ι|`, `3 ≤ |Λ|`)**: if
`g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixes `f₀` and fixes every tuple of
Hamming distance at least `2` from `f₀`, then `g = 1`. -/
theorem eq_one_of_fixed_two_le_hammingDist_of_three_le_card
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [Fintype Λ] [DecidableEq Λ]
    (hι : 2 ≤ Fintype.card ι) (hΛ : 3 ≤ Fintype.card Λ)
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix₀ : g f₀ = f₀)
    (hfix₂ : ∀ f : ι → Λ, 2 ≤ hammingDist f f₀ → g f = f) :
    g = 1 := by
  classical
  rcases hg with ⟨w, rfl⟩
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Step 1: separate two values at coordinate `j` using an auxiliary difference at `i ≠ j`.
  have hright : w.right = 1 := by
    apply Equiv.ext
    intro j
    obtain ⟨i, hij⟩ := exists_ne j
    obtain ⟨a, _, ha, _, _⟩ := exists_two_ne_of_three_le_card hΛ (f₀ i)
    obtain ⟨b₁, b₂, hb₁, hb₂, hb₂₁⟩ := exists_two_ne_of_three_le_card hΛ (f₀ j)
    let u₁ : ι → Λ := Function.update (Function.update f₀ i a) j b₁
    let u₂ : ι → Λ := Function.update (Function.update f₀ i a) j b₂
    have hu₁_fix : TauCeti.WreathProduct.productToPerm D ι Λ w u₁ = u₁ :=
      hfix₂ u₁ (two_le_hammingDist_of_ne_pair hij
        (by dsimp only [u₁]; rw [Function.update_of_ne hij, Function.update_self]; exact ha)
        (by dsimp only [u₁]; rw [Function.update_self]; exact hb₁))
    have hu₂_fix : TauCeti.WreathProduct.productToPerm D ι Λ w u₂ = u₂ :=
      hfix₂ u₂ (two_le_hammingDist_of_ne_pair hij
        (by dsimp only [u₂]; rw [Function.update_of_ne hij, Function.update_self]; exact ha)
        (by dsimp only [u₂]; rw [Function.update_self]; exact hb₂))
    have hdiff : u₁ (w.right j) ≠ u₂ (w.right j) := by
      have h1 : w.left (w.right j) • b₁ = u₁ (w.right j) := by
        have hv := congr_fun hu₁_fix (w.right j)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        simpa [u₁] using hv
      have h2 : w.left (w.right j) • b₂ = u₂ (w.right j) := by
        have hv := congr_fun hu₂_fix (w.right j)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        simpa [u₂] using hv
      rw [← h1, ← h2, (MulAction.injective (w.left (w.right j))).ne_iff]
      exact hb₂₁.symm
    by_contra hne
    change w.right j ≠ j at hne
    exact hdiff (by dsimp only [u₁, u₂]; rw [Function.update_of_ne hne, Function.update_of_ne hne])
  -- Step 2: deduce `w.left i • a = a` for all `a ≠ f₀ i` by perturbing one other coordinate.
  refine productToPerm_eq_one_of_right_eq_one hright hfix₀ fun i a ha ↦ ?_
  obtain ⟨j, hji⟩ := exists_ne i
  have hij : i ≠ j := hji.symm
  obtain ⟨b₁, _, hb₁, _, _⟩ := exists_two_ne_of_three_le_card hΛ (f₀ j)
  let u₁ : ι → Λ := Function.update (Function.update f₀ i a) j b₁
  have hu₁_fix : TauCeti.WreathProduct.productToPerm D ι Λ w u₁ = u₁ :=
    hfix₂ u₁ (two_le_hammingDist_of_ne_pair hij
      (by dsimp only [u₁]; rw [Function.update_of_ne hij, Function.update_self]; exact ha)
      (by dsimp only [u₁]; rw [Function.update_self]; exact hb₁))
  have hv := congr_fun hu₁_fix i
  rw [TauCeti.WreathProduct.productToPerm_apply, hright, inv_one, Equiv.Perm.coe_one, id_eq] at hv
  dsimp only [u₁] at hv
  rwa [Function.update_of_ne hij, Function.update_self] at hv

/-- **Higher-Weight Rigidity (`3 ≤ |ι|`, `[Nontrivial Λ]`)**: if
`g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` fixes `f₀` and fixes every tuple of
Hamming distance at least `2` from `f₀`, then `g = 1`. -/
theorem eq_one_of_fixed_two_le_hammingDist_of_three_le
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq Λ] [Nontrivial Λ]
    (hι : 3 ≤ Fintype.card ι)
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    {f₀ : ι → Λ} (hfix₀ : g f₀ = f₀)
    (hfix₂ : ∀ f : ι → Λ, 2 ≤ hammingDist f f₀ → g f = f) :
    g = 1 := by
  classical
  rcases hg with ⟨w, rfl⟩
  -- Step 1: use two auxiliary coordinates `j, k ≠ i` to isolate coordinate `i` at weight `≥ 2`.
  have hright : w.right = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨j, k, hji, hki, hjk⟩ := exists_two_ne_of_three_le_card hι i
    obtain ⟨a, ha⟩ := exists_ne (f₀ i)
    obtain ⟨b, hb⟩ := exists_ne (f₀ j)
    obtain ⟨c, hc⟩ := exists_ne (f₀ k)
    let v₂ : ι → Λ := Function.update (Function.update f₀ j b) k c
    let v₃ : ι → Λ := Function.update v₂ i a
    have hv₂_dist : 2 ≤ hammingDist v₂ f₀ :=
      two_le_hammingDist_of_ne_pair hjk.symm
        (by dsimp only [v₂]; rw [Function.update_of_ne hjk.symm, Function.update_self]; exact hb)
        (by dsimp only [v₂]; rw [Function.update_self]; exact hc)
    have hv₃_dist : 2 ≤ hammingDist v₃ f₀ :=
      two_le_hammingDist_of_ne_pair hjk.symm
        (by
          dsimp only [v₃, v₂]
          rw [Function.update_of_ne hji, Function.update_of_ne hjk.symm, Function.update_self]
          exact hb)
        (by dsimp only [v₃, v₂]; rw [Function.update_of_ne hki, Function.update_self]; exact hc)
    have hv₂_fix : TauCeti.WreathProduct.productToPerm D ι Λ w v₂ = v₂ := hfix₂ v₂ hv₂_dist
    have hv₃_fix : TauCeti.WreathProduct.productToPerm D ι Λ w v₃ = v₃ := hfix₂ v₃ hv₃_dist
    have hdiff : v₃ (w.right i) ≠ v₂ (w.right i) := by
      have h3 : w.left (w.right i) • a = v₃ (w.right i) := by
        have hv := congr_fun hv₃_fix (w.right i)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        simpa [v₃] using hv
      have h2 : w.left (w.right i) • f₀ i = v₂ (w.right i) := by
        have hv := congr_fun hv₂_fix (w.right i)
        rw [TauCeti.WreathProduct.productToPerm_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] at hv
        dsimp only [v₂] at hv
        rwa [Function.update_of_ne hki.symm, Function.update_of_ne hji.symm] at hv
      rw [← h3, ← h2, (MulAction.injective (w.left (w.right i))).ne_iff]
      exact ha
    by_contra hne
    change w.right i ≠ i at hne
    exact hdiff (by dsimp only [v₃]; rw [Function.update_of_ne hne])
  -- Step 2: perturb two coordinates away from `i` to conclude `w.left i • a = a`.
  refine productToPerm_eq_one_of_right_eq_one hright hfix₀ fun i a _ ↦ ?_
  obtain ⟨j, k, hji, hki, hjk⟩ := exists_two_ne_of_three_le_card hι i
  obtain ⟨b, hb⟩ := exists_ne (f₀ j)
  obtain ⟨c, hc⟩ := exists_ne (f₀ k)
  let v₂ : ι → Λ := Function.update (Function.update f₀ j b) k c
  let v₃ : ι → Λ := Function.update v₂ i a
  have hv₃_fix : TauCeti.WreathProduct.productToPerm D ι Λ w v₃ = v₃ :=
    hfix₂ v₃ (two_le_hammingDist_of_ne_pair hjk.symm
      (by
        dsimp only [v₃, v₂]
        rw [Function.update_of_ne hji, Function.update_of_ne hjk.symm, Function.update_self]
        exact hb)
      (by dsimp only [v₃, v₂]; rw [Function.update_of_ne hki, Function.update_self]; exact hc))
  have hv := congr_fun hv₃_fix i
  rw [TauCeti.WreathProduct.productToPerm_apply, hright, inv_one, Equiv.Perm.coe_one, id_eq] at hv
  dsimp only [v₃] at hv
  rwa [Function.update_self] at hv

/-- For all finite `ι` and `Λ` with `2 ≤ Nat.card ι`, `2 ≤ Nat.card Λ`, and
`(Nat.card ι, Nat.card Λ) ≠ (2, 2)`, no element of
`(TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing at least one point is a single cycle. -/
theorem not_isCycle_of_mem_range_of_fixedPt_of_ne_two_two
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Finite ι] [Finite Λ]
    (hι : 2 ≤ Nat.card ι) (hΛ : 2 ≤ Nat.card Λ) (hne : ¬ (Nat.card ι = 2 ∧ Nat.card Λ = 2))
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    (hfix : ∃ f₀ : ι → Λ, g f₀ = f₀) :
    ¬ g.IsCycle := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype Λ := Fintype.ofFinite Λ
  simp only [Nat.card_eq_fintype_card] at hι hΛ hne
  intro hcyc
  obtain ⟨f₀, hfix₀⟩ := hfix
  have : Nontrivial Λ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hfix₂ : ∀ f : ι → Λ, 2 ≤ hammingDist f f₀ → g f = f :=
    fun _ hf ↦ apply_eq_self_of_two_le_hammingDist_of_isCycle hg hfix₀ hcyc hf
  have hg1 : g = 1 := by
    by_cases hι3 : 3 ≤ Fintype.card ι
    · exact eq_one_of_fixed_two_le_hammingDist_of_three_le hι3 hg hfix₀ hfix₂
    · have hΛ3 : 3 ≤ Fintype.card Λ := by omega
      exact eq_one_of_fixed_two_le_hammingDist_of_three_le_card hι hΛ3 hg hfix₀ hfix₂
  exact hcyc.ne_one hg1

/-- For all finite `ι` and `Λ` with `2 ≤ Nat.card ι`, `2 ≤ Nat.card Λ`, and
`5 ≤ Nat.card (ι → Λ)`, no element of `(TauCeti.WreathProduct.productToPerm D ι Λ).range` fixing
at least one point is a single cycle. -/
theorem not_isCycle_of_mem_range_of_fixedPt_of_five_le_card
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Finite ι] [Finite Λ]
    (hι : 2 ≤ Nat.card ι) (hΛ : 2 ≤ Nat.card Λ) (hcard : 5 ≤ Nat.card (ι → Λ))
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    (hfix : ∃ f₀ : ι → Λ, g f₀ = f₀) :
    ¬ g.IsCycle := by
  have hne : ¬ (Nat.card ι = 2 ∧ Nat.card Λ = 2) := by
    rintro ⟨h1, h2⟩
    rw [Nat.card_fun, h1, h2] at hcard
    omega
  exact not_isCycle_of_mem_range_of_fixedPt_of_ne_two_two hι hΛ hne hg hfix

/-- Support-cardinality form of the one-fixed-point exclusion when `5 ≤ Fintype.card (ι → Λ)`:
no `g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` with
`g.support.card + 1 ≤ Fintype.card (ι → Λ)` is a cycle. -/
theorem not_isCycle_of_mem_range_of_support_card_add_one_le
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (hι : 2 ≤ Fintype.card ι) (hΛ : 2 ≤ Fintype.card Λ) (hcard : 5 ≤ Fintype.card (ι → Λ))
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    (hsupp : g.support.card + 1 ≤ Fintype.card (ι → Λ)) :
    ¬ g.IsCycle := by
  have hfix : ∃ f₀ : ι → Λ, g f₀ = f₀ := by
    have hpos : 0 < (Finset.univ \ g.support).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hpos
    exact ⟨f₀, Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp hf₀).2⟩
  rw [← Nat.card_eq_fintype_card] at hι hΛ hcard
  exact not_isCycle_of_mem_range_of_fixedPt_of_five_le_card hι hΛ hcard hg hfix

/-- **Unconditional O'Nan–Scott Product-Action Cycle Exclusion (Jones 2014, §3)**: for all
`2 ≤ Fintype.card ι` and `2 ≤ Fintype.card Λ` (with no exception at `(2, 2)`), no
`g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range` satisfying
`g.support.card + 3 ≤ Fintype.card (ι → Λ)` is a single cycle. -/
theorem not_isCycle_of_mem_range_of_support_card_add_three_le
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (hι : 2 ≤ Fintype.card ι) (hΛ : 2 ≤ Fintype.card Λ)
    {g : Equiv.Perm (ι → Λ)} (hg : g ∈ (TauCeti.WreathProduct.productToPerm D ι Λ).range)
    (hsupp : g.support.card + 3 ≤ Fintype.card (ι → Λ)) :
    ¬ g.IsCycle := by
  intro hcyc
  have h2 : 2 ≤ g.support.card := hcyc.two_le_card_support
  exact not_isCycle_of_mem_range_of_support_card_add_one_le
    hι hΛ (by omega) hg (by omega) hcyc

/-- Subgroup form of unconditional product-action cycle exclusion: no subgroup
`G ≤ (TauCeti.WreathProduct.productToPerm D ι Λ).range` (`2 ≤ Fintype.card ι`,
`2 ≤ Fintype.card Λ`) contains a cycle fixing at least three points. -/
theorem not_exists_isCycle_mem_of_le_range
    {D : Type*} {ι : Type*} {Λ : Type*}
    [Group D] [MulAction D Λ] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (hι : 2 ≤ Fintype.card ι) (hΛ : 2 ≤ Fintype.card Λ)
    {G : Subgroup (Equiv.Perm (ι → Λ))}
    (hG : G ≤ (TauCeti.WreathProduct.productToPerm D ι Λ).range) :
    ¬ ∃ g ∈ G, g.IsCycle ∧ g.support.card + 3 ≤ Fintype.card (ι → Λ) := by
  rintro ⟨g, hgG, hcyc, hsupp⟩
  exact not_isCycle_of_mem_range_of_support_card_add_three_le
    hι hΛ (hG hgG) hsupp hcyc

/-! ### 4. Sharp `(2, 2)` boundary and `(3, 2)` split-sphere examples -/

/-- Coordinate-swap product-action permutation on `Fin 2 → Bool`, swapping the two coordinates
`(f 0, f 1) ↦ (f 1, f 0)`. -/
def finTwoBoolCoordSwap : Equiv.Perm (Fin 2 → Bool) :=
  TauCeti.WreathProduct.productToPerm (Equiv.Perm Bool) (Fin 2) Bool
    (SemidirectProduct.inr (Equiv.swap 0 1))

/-- Coordinate evaluation of `finTwoBoolCoordSwap`. -/
theorem finTwoBoolCoordSwap_apply (f : Fin 2 → Bool) (i : Fin 2) :
    finTwoBoolCoordSwap f i = f (Equiv.swap (0 : Fin 2) 1 i) := by
  rw [finTwoBoolCoordSwap, TauCeti.WreathProduct.productToPerm_apply, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, Pi.one_apply, one_smul, Equiv.Perm.inv_def, Equiv.symm_swap]

/-- `finTwoBoolCoordSwap` belongs to the product-action wreath subgroup on `Fin 2 → Bool`. -/
theorem finTwoBoolCoordSwap_mem_range :
    finTwoBoolCoordSwap ∈
      (TauCeti.WreathProduct.productToPerm (Equiv.Perm Bool) (Fin 2) Bool).range :=
  ⟨SemidirectProduct.inr (Equiv.swap 0 1), rfl⟩

/-- `finTwoBoolCoordSwap` fixes both constant tuples `fun _ ↦ false` and `fun _ ↦ true`. -/
theorem finTwoBoolCoordSwap_fixed_const (b : Bool) :
    finTwoBoolCoordSwap (fun _ ↦ b) = fun _ ↦ b := by
  ext i
  rw [finTwoBoolCoordSwap_apply]

private lemma finTwoBoolCoordSwap_isSwap : finTwoBoolCoordSwap.IsSwap := by
  let u₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let u₁ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hu : u₀ ≠ u₁ := by
    intro h
    have hv := congr_fun h 0
    simp [u₀, u₁] at hv
  refine ⟨u₀, u₁, hu, ?_⟩
  ext f i
  rw [finTwoBoolCoordSwap_apply]
  conv_rhs => rw [Equiv.swap_apply_def]
  split_ifs with h0 h1
  · subst h0
    fin_cases i <;> rfl
  · subst h1
    fin_cases i <;> rfl
  · cases hb0 : f 0 <;> cases hb1 : f 1
    · fin_cases i <;> simp [hb0, hb1]
    · exact False.elim (h1 (by funext j; fin_cases j <;> simp [u₁, hb0, hb1]))
    · exact False.elim (h0 (by funext j; fin_cases j <;> simp [u₀, hb0, hb1]))
    · fin_cases i <;> simp [hb0, hb1]

/-- At the boundary `(|ι|, |Λ|) = (2, 2)` of degree `4`, `finTwoBoolCoordSwap` is a `2`-cycle
fixing two points (`2 + 2 = 4`), proving sharpness of `5 ≤ |ι → Λ|` and `+ 3`. -/
theorem finTwoBoolCoordSwap_isCycle : finTwoBoolCoordSwap.IsCycle :=
  finTwoBoolCoordSwap_isSwap.isCycle

/-- `finTwoBoolCoordSwap` moves exactly `2` of the `4` tuples in `Fin 2 → Bool`. -/
theorem card_support_finTwoBoolCoordSwap : finTwoBoolCoordSwap.support.card = 2 :=
  Equiv.Perm.card_support_eq_two.mpr finTwoBoolCoordSwap_isSwap

/-- Cyclic coordinate permutation on `Fin 3 → Bool` induced by the `3`-cycle
`Equiv.swap 0 1 * Equiv.swap 1 2` on `Fin 3`. -/
def finThreeBoolCoordCycle : Equiv.Perm (Fin 3 → Bool) :=
  TauCeti.WreathProduct.productToPerm (Equiv.Perm Bool) (Fin 3) Bool
    (SemidirectProduct.inr (Equiv.swap 0 1 * Equiv.swap 1 2))

/-- Coordinate evaluation of `finThreeBoolCoordCycle`. -/
theorem finThreeBoolCoordCycle_apply (f : Fin 3 → Bool) (i : Fin 3) :
    finThreeBoolCoordCycle f i = f ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm i) := by
  rw [finThreeBoolCoordCycle, TauCeti.WreathProduct.productToPerm_apply,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, Pi.one_apply, one_smul]
  rfl

/-- `finThreeBoolCoordCycle` belongs to the product-action wreath subgroup on `Fin 3 → Bool`. -/
theorem finThreeBoolCoordCycle_mem_range :
    finThreeBoolCoordCycle ∈
      (TauCeti.WreathProduct.productToPerm (Equiv.Perm Bool) (Fin 3) Bool).range :=
  ⟨SemidirectProduct.inr (Equiv.swap 0 1 * Equiv.swap 1 2), rfl⟩

/-- On `Fin 3 → Bool` (degree `8 ≥ 5`), `finThreeBoolCoordCycle` is not a single cycle because it
splits into disjoint `3`-cycles on the weight-`1` and weight-`2` Hamming spheres. -/
theorem not_isCycle_finThreeBoolCoordCycle : ¬ finThreeBoolCoordCycle.IsCycle := by
  refine not_isCycle_of_mem_range_of_fixedPt_of_five_le_card
    (by simp) (by simp) (by simp) finThreeBoolCoordCycle_mem_range ⟨fun _ ↦ false, ?_⟩
  ext i
  rw [finThreeBoolCoordCycle_apply]

/-- `finThreeBoolCoordCycle` moves `6` of the `8` tuples in `Fin 3 → Bool` (fixing only the two
constant tuples). -/
theorem card_support_finThreeBoolCoordCycle : finThreeBoolCoordCycle.support.card = 6 := by
  let c₀ : Fin 3 → Bool := fun _ ↦ false
  let c₁ : Fin 3 → Bool := fun _ ↦ true
  have hsymm1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
  have hsymm2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
  have hsupp : finThreeBoolCoordCycle.support = (Finset.univ.erase c₀).erase c₁ := by
    ext f
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    refine ⟨fun hne ↦ ⟨?_, ?_⟩, fun ⟨hne₁, hne₀⟩ heq ↦ ?_⟩
    · rintro rfl
      exact hne (by ext i; rw [finThreeBoolCoordCycle_apply])
    · rintro rfl
      exact hne (by ext i; rw [finThreeBoolCoordCycle_apply])
    · have h0 : finThreeBoolCoordCycle f 1 = f 1 := congr_fun heq 1
      have h1 : finThreeBoolCoordCycle f 2 = f 2 := congr_fun heq 2
      rw [finThreeBoolCoordCycle_apply, hsymm1] at h0
      rw [finThreeBoolCoordCycle_apply, hsymm2] at h1
      have hconst : ∀ b : Bool, f 0 = b → f = fun _ ↦ b := fun b hb ↦ by
        funext i
        fin_cases i
        · exact hb
        · exact h0.symm.trans hb
        · exact h1.symm.trans (h0.symm.trans hb)
      cases hb : f 0
      · exact hne₀ (hconst false hb)
      · exact hne₁ (hconst true hb)
  have hc₁₀ : c₁ ≠ c₀ := fun h ↦ by
    have hv := congr_fun h 0
    simp [c₀, c₁] at hv
  have hmem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc₁₀, Finset.mem_univ c₁⟩
  rw [hsupp, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ c₀),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

end WreathProduct

namespace Equiv.Perm

/-! ### 5. Block-system single-cycle dichotomy -/

private lemma smul_finset_zpow_eq_of_smul_eq {α : Type*} [DecidableEq α]
    {γ : _root_.Equiv.Perm α} {B : Finset α} (hinv : γ • B = B) (k : ℤ) :
    (γ ^ k) • B = B := by
  have hinv_neg : γ⁻¹ • B = B := by
    calc
      γ⁻¹ • B = γ⁻¹ • (γ • B) := by rw [hinv]
      _ = B := inv_smul_smul γ B
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, mul_smul, hinv, ih]
  | pred n ih => rw [zpow_sub_one, mul_smul, hinv_neg, ih]

/-- If a cycle `γ : Equiv.Perm α` fixes `B : Finset α` setwise (`γ • B = B`) and `B` meets
`γ.support`, then `γ.support ⊆ B`. -/
theorem isCycle_support_subset_of_smul_eq {α : Type*} [Fintype α] [DecidableEq α]
    {γ : _root_.Equiv.Perm α} (hcyc : γ.IsCycle) {B : Finset α} (hinv : γ • B = B)
    (hinter : (B ∩ γ.support).Nonempty) :
    γ.support ⊆ B := by
  obtain ⟨x₀, hx₀⟩ := hinter
  obtain ⟨hx₀B, hx₀S⟩ := Finset.mem_inter.mp hx₀
  intro y hyS
  obtain ⟨k, rfl⟩ := hcyc.sameCycle (_root_.Equiv.Perm.mem_support.mp hx₀S)
    (_root_.Equiv.Perm.mem_support.mp hyS)
  rw [← smul_finset_zpow_eq_of_smul_eq hinv k]
  exact Finset.mem_smul_finset.mpr ⟨x₀, hx₀B, rfl⟩

/-- If `γ : Equiv.Perm α` is a cycle and `B : Finset α` is a `⟨γ⟩`-block moved by `γ`
(`γ • B ≠ B`), then `B ⊆ γ.support` and `B.card ∣ γ.support.card`. -/
theorem isCycle_block_subset_and_card_dvd_of_smul_ne {α : Type*} [Fintype α] [DecidableEq α]
    {γ : _root_.Equiv.Perm α} (hcyc : γ.IsCycle) {B : Finset α}
    (hB : ∀ k : ℕ, (γ ^ k) • B = B ∨ Disjoint ((γ ^ k) • B) B) (hne : γ • B ≠ B) :
    B ⊆ γ.support ∧ B.card ∣ γ.support.card := by
  -- Step 1: `γ • B` is disjoint from `B`, so every element of `B` is moved by `γ`.
  have hdisj₁ : Disjoint (γ • B) B := by
    rcases hB 1 with h1 | h1
    · rw [pow_one] at h1
      exact False.elim (hne h1)
    · simpa [pow_one] using h1
  have hBsub : B ⊆ γ.support := by
    intro b hb
    rw [_root_.Equiv.Perm.mem_support]
    intro hfix
    exact Finset.disjoint_left.mp hdisj₁ (Finset.mem_smul_finset.mpr ⟨b, hb, hfix⟩) hb
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (by simp [hempty])
  -- Step 2: promote the `ℕ`-power dichotomy to `MulAction.IsBlock` for `Subgroup.zpowers γ`.
  have hblock : MulAction.IsBlock (Subgroup.zpowers γ) (B : Set α) := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    rintro ⟨_, k, rfl⟩
    have hpos : 0 < orderOf γ := orderOf_pos γ
    let m : ℕ := (k % (orderOf γ : ℤ)).toNat
    have hm : γ ^ m = γ ^ k := by
      have hnn : 0 ≤ k % (orderOf γ : ℤ) :=
        Int.emod_nonneg k (Int.natCast_ne_zero.mpr hpos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]
    change (γ ^ k) • (B : Set α) = (B : Set α) ∨ Disjoint ((γ ^ k) • (B : Set α)) (B : Set α)
    rw [← hm]
    rcases hB m with heq | hdisj
    · left
      rw [← Finset.coe_smul_finset, heq]
    · right
      rw [← Finset.coe_smul_finset, Finset.disjoint_coe]
      exact hdisj
  -- Step 3: restrict to the `⟨γ⟩`-invariant transitive orbit `γ.support` and divide cardinalities.
  let S : SubMulAction (Subgroup.zpowers γ) α :=
    { carrier := (γ.support : Set α)
      smul_mem' := fun ⟨_, k, rfl⟩ _ hx ↦ _root_.Equiv.Perm.zpow_apply_mem_support.mpr hx }
  have htrans : MulAction.IsPretransitive (Subgroup.zpowers γ) S := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨k, hk⟩ := hcyc.sameCycle (_root_.Equiv.Perm.mem_support.mp x.2)
      (_root_.Equiv.Perm.mem_support.mp y.2)
    exact ⟨⟨γ ^ k, k, rfl⟩, Subtype.ext hk⟩
  let B' : Set S := Subtype.val ⁻¹' (B : Set α)
  have hblock' : MulAction.IsBlock (Subgroup.zpowers γ) B' := hblock.subtype_val_preimage
  obtain ⟨x₀, hx₀B⟩ := hBne
  have hB'ne : B'.Nonempty := ⟨⟨x₀, hBsub hx₀B⟩, hx₀B⟩
  have hdvd := hblock'.ncard_dvd_card hB'ne
  have himg : Subtype.val '' B' = (B : Set α) := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hBsub hx⟩, hx, rfl⟩⟩
  have hcardB' : B'.ncard = B.card := by
    rw [← Set.ncard_image_of_injective B' Subtype.val_injective, himg, Set.ncard_coe_finset]
  have hcardS : Nat.card S = γ.support.card := by
    change Nat.card (γ.support : Set α) = γ.support.card
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact ⟨hBsub, by rwa [← hcardB', ← hcardS]⟩

/-- **Block-System Single-Cycle Dichotomy**: for any cycle `γ : Equiv.Perm α` on a finite type `α`
and any `⟨γ⟩`-block `B : Finset α` (`∀ k : ℕ, (γ ^ k) • B = B ∨ Disjoint ((γ ^ k) • B) B`), either
`γ.support ⊆ B`, `Disjoint B γ.support`, or `B ⊆ γ.support ∧ B.card ∣ γ.support.card`. -/
theorem isCycle_block_subset_support_or_support_subset {α : Type*} [Fintype α] [DecidableEq α]
    {γ : _root_.Equiv.Perm α} (hcyc : γ.IsCycle) {B : Finset α}
    (hB : ∀ k : ℕ, (γ ^ k) • B = B ∨ Disjoint ((γ ^ k) • B) B) :
    γ.support ⊆ B ∨ Disjoint B γ.support ∨ (B ⊆ γ.support ∧ B.card ∣ γ.support.card) := by
  by_cases hinv : γ • B = B
  · by_cases hdisj : Disjoint B γ.support
    · exact Or.inr (Or.inl hdisj)
    · rw [Finset.not_disjoint_iff_nonempty_inter] at hdisj
      exact Or.inl (isCycle_support_subset_of_smul_eq hcyc hinv hdisj)
  · exact Or.inr (Or.inr (isCycle_block_subset_and_card_dvd_of_smul_ne hcyc hB hinv))

/-- Mathlib `MulAction.IsBlock` form of the single-cycle block dichotomy on a finite type `α`:
any finite `⟨γ⟩`-block `B : Finset α` satisfies either `γ.support ⊆ B`, `Disjoint B γ.support`,
or `B ⊆ γ.support ∧ B.card ∣ γ.support.card`. -/
theorem isCycle_block_subset_support_or_support_subset_of_isBlock
    {α : Type*} [Fintype α] [DecidableEq α]
    {γ : _root_.Equiv.Perm α} (hcyc : γ.IsCycle) {B : Finset α}
    (hB : MulAction.IsBlock (Subgroup.zpowers γ) (B : Set α)) :
    γ.support ⊆ B ∨ Disjoint B γ.support ∨ (B ⊆ γ.support ∧ B.card ∣ γ.support.card) := by
  refine isCycle_block_subset_support_or_support_subset hcyc fun k ↦ ?_
  rcases hB.smul_eq_or_disjoint ⟨γ ^ k, k, rfl⟩ with heq | hdisj
  · left
    apply Finset.coe_injective
    rw [Finset.coe_smul_finset]
    exact heq
  · right
    rw [← Finset.disjoint_coe, Finset.coe_smul_finset]
    exact hdisj

end Equiv.Perm

end PaperLib
