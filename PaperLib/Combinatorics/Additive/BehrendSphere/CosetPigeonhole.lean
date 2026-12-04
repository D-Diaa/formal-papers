module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Coset Pigeonhole Bounds, Subgroup Roth Density Monotonicity, and Varnavides Averaging

This module develops translational double-counting, coset pigeonhole bounds, subgroup and product
Roth-density monotonicity, and Varnavides progression averaging for `ThreeAPFree` subsets of finite
abelian groups (Behrend 1946, Varnavides 1959, and Tao and Vu, *Additive Combinatorics*, §10.2).

## Main declarations

* `groupRothNumber`, `groupRothNumber_def`, `exists_threeAPFree_card_eq_groupRothNumber`,
  `card_le_groupRothNumber_of_threeAPFree`, `one_le_groupRothNumber`, `groupRothNumber_pos`,
  `groupRothNumber_le_card`, `groupRothNumber_subsingleton`, `groupRothNumber_congr`.
* `groupRothDensity`, `groupRothDensity_def`, `groupRothDensity_mul_card`,
  `card_div_le_groupRothDensity_of_threeAPFree`, `one_div_card_le_groupRothDensity`,
  `groupRothDensity_pos`, `groupRothDensity_nonneg`, `groupRothDensity_le_one`,
  `groupRothDensity_subsingleton`, `groupRothDensity_congr`.
* `cosetSlice`, `cosetSlice_def`, `mem_cosetSlice`, `cosetSlice_empty`, `cosetSlice_univ`,
  `cosetSlice_mono`, `cosetSlice_inter`, `cosetSlice_union`, `card_cosetSlice_le_card`,
  `card_cosetSlice_add_coe`, `card_cosetSlice_eq_of_quotient_eq`, `sum_card_cosetSlice`,
  `card_eq_sum_quotient_cosetSlice`, `isAddFreimanHom_cosetEmbed`, `threeAPFree_cosetSlice`,
  `card_cosetSlice_le_groupRothNumber`.
* `exists_cosetSlice_card_ge`, `exists_cosetSlice_card_le`, `exists_cosetSlice_density_ge`,
  `card_mul_groupRothNumber_le`, `groupRothNumber_le_index_mul`,
  `groupRothDensity_le_of_addSubgroup`, `card_mul_groupRothNumber_le_of_injective`,
  `groupRothDensity_le_of_injective`, `groupRothDensity_le_zmod_of_dvd_addOrderOf`,
  `groupRothNumber_prod_le_left`, `groupRothNumber_prod_le_right`,
  `groupRothDensity_prod_le_left`, `groupRothDensity_prod_le_right`,
  `groupRothDensity_prod_le_min`, `groupRothNumber_mul_le_prod`, `groupRothDensity_mul_le_prod`.
* `apSlice`, `apSlice_def`, `mem_apSlice`, `apSlice_zero`, `apSlice_empty`,
  `apSlice_subset_range`, `card_apSlice_le`, `apSlice_mono_set`, `apSlice_mono_len`,
  `sum_card_apSlice`, `exists_apSlice_card_ge`, `isAddFreimanHom_apEmbed`,
  `injOn_range_nsmul_of_le_addOrderOf`, `threeAPFree_apSlice`,
  `threeAPFree_apSlice_of_le_addOrderOf`, `card_apSlice_le_rothNumberNat`,
  `card_apSlice_le_rothNumberNat_of_le_addOrderOf`,
  `mul_groupRothNumber_le_card_mul_rothNumberNat`, `groupRothDensity_le_rothNumberNat_div`,
  `mul_groupRothNumber_le_of_le_addOrderOf`, `groupRothDensity_le_of_le_addOrderOf`.
* `rothNumberNat_three`, `rothNumberNat_eight`, `rothNumberNat_nine`,
  `groupRothDensity_le_two_thirds_of_three_le_addOrderOf`,
  `groupRothDensity_le_one_half_of_eight_le_addOrderOf`,
  `groupRothDensity_le_five_ninths_of_nine_le_addOrderOf`,
  `threeAPFree_zmod_nine_quad`, `apSlice_zmod_nine_quad`, `groupRothNumber_zmod_nine`,
  `groupRothDensity_zmod_nine`, `groupRothDensity_le_four_ninths_of_nine_dvd_addOrderOf`,
  `threeAPFree_pair_zero_one_zmod_three`, `apSlice_zmod_three_pair`,
  `groupRothNumber_zmod_three`, `groupRothDensity_zmod_three`,
  `threeAPFree_unitSquare_zmod_three`, `card_cosetSlice_ker_fst_unitSquare`,
  `card_cosetSlice_ker_fst_shifted`, `groupRothNumber_zmod_three_prod_le_six`,
  `groupRothNumber_zmod_three_prod`, `groupRothDensity_zmod_three_prod`,
  `groupRothDensity_zmod_three_prod_lt_zmod_three`, `card_preimage_fst_pair_zmod_three`,
  `not_threeAPFree_preimage_fst_pair_zmod_three`, `not_threeAPFree_apSlice_wraparound`.
-/

@[expose] public section

open scoped Finset

namespace Additive.CosetPigeonhole

/-! ### 1. Group Roth Number and Normalized Roth Density -/

section GroupRoth

/-- Maximum cardinality of a `ThreeAPFree` subset of `G` (`\label{def:behrend_group_roth}`). -/
def groupRothNumber (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ :=
  addRothNumber (Finset.univ : Finset G)

/-- Definitional unfolding of `groupRothNumber` (`\label{def:behrend_group_roth}`). -/
theorem groupRothNumber_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupRothNumber G = addRothNumber (Finset.univ : Finset G) := rfl

/-- Attainment of `groupRothNumber G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem exists_threeAPFree_card_eq_groupRothNumber (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∃ A : Finset G, #A = groupRothNumber G ∧ ThreeAPFree (A : Set G) :=
  let ⟨A, _, hcard, hfree⟩ := addRothNumber_spec (Finset.univ : Finset G)
  ⟨A, hcard, hfree⟩

/-- Upper bound `#A ≤ groupRothNumber G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem card_le_groupRothNumber_of_threeAPFree {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    #A ≤ groupRothNumber G := hA.le_addRothNumber (Finset.subset_univ A)

/-- Lower bound `1 ≤ groupRothNumber G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem one_le_groupRothNumber (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    1 ≤ groupRothNumber G := by
  have hzero : ThreeAPFree (({(0 : G)} : Finset G) : Set G) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton (0 : G)
  simpa using card_le_groupRothNumber_of_threeAPFree hzero

/-- Strict positivity `0 < groupRothNumber G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothNumber_pos (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    0 < groupRothNumber G := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_groupRothNumber G)

/-- Trivial upper bound `groupRothNumber G ≤ |G|` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothNumber_le_card (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupRothNumber G ≤ Fintype.card G :=
  (addRothNumber_le (Finset.univ : Finset G)).trans_eq Finset.card_univ

/-- On a `Subsingleton` group, `groupRothNumber G = 1` (`\label{prop:behrend_group_roth_basic}`). -/
@[simp]
theorem groupRothNumber_subsingleton (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Subsingleton G] : groupRothNumber G = 1 :=
  le_antisymm
    ((groupRothNumber_le_card G).trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance))
    (one_le_groupRothNumber G)

/-- Isomorphism invariance of `groupRothNumber` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothNumber_congr {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') :
    groupRothNumber G = groupRothNumber G' := by
  have hb : Set.BijOn e (Finset.univ : Finset G) (Finset.univ : Finset G') := by
    simpa only [Finset.coe_univ] using e.bijective.bijOn_univ
  exact (AddEquivClass.isAddFreimanIso e hb).addRothNumber_congr

/-- Normalized Roth density `(groupRothNumber G : ℝ) / |G|` (`\label{def:behrend_group_roth}`). -/
noncomputable def groupRothDensity (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℝ :=
  (groupRothNumber G : ℝ) / (Fintype.card G : ℝ)

/-- Definitional unfolding of `groupRothDensity` (`\label{def:behrend_group_roth}`). -/
theorem groupRothDensity_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupRothDensity G = (groupRothNumber G : ℝ) / (Fintype.card G : ℝ) := rfl

/-- Clearing `|G|` in `groupRothDensity G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothDensity_mul_card (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupRothDensity G * (Fintype.card G : ℝ) = (groupRothNumber G : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩)
  rw [groupRothDensity_def]
  exact div_mul_cancel₀ _ hpos.ne'

/-- Density bound for `ThreeAPFree` subsets (`\label{prop:behrend_group_roth_basic}`). -/
theorem card_div_le_groupRothDensity_of_threeAPFree {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    (#A : ℝ) / (Fintype.card G : ℝ) ≤ groupRothDensity G := by
  rw [groupRothDensity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_groupRothNumber_of_threeAPFree hA

/-- Lower bound `1 / |G| ≤ groupRothDensity G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem one_div_card_le_groupRothDensity (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    1 / (Fintype.card G : ℝ) ≤ groupRothDensity G := by
  rw [groupRothDensity_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_groupRothNumber G) (Nat.cast_nonneg _)

/-- Strict positivity `0 < groupRothDensity G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothDensity_pos (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    0 < groupRothDensity G := by
  rw [groupRothDensity_def]
  exact div_pos (by exact_mod_cast groupRothNumber_pos G)
    (by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩))

/-- Nonnegativity `0 ≤ groupRothDensity G` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothDensity_nonneg (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    0 ≤ groupRothDensity G := (groupRothDensity_pos G).le

/-- Upper bound `groupRothDensity G ≤ 1` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothDensity_le_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupRothDensity G ≤ 1 := by
  rw [groupRothDensity_def, div_le_one (by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩))]
  exact_mod_cast groupRothNumber_le_card G

/-- Subsingleton density `groupRothDensity G = 1` (`\label{prop:behrend_group_roth_basic}`). -/
@[simp]
theorem groupRothDensity_subsingleton (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Subsingleton G] : groupRothDensity G = 1 := by
  have hcard : Fintype.card G = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) (@Fintype.card_pos G _ ⟨0⟩)
  rw [groupRothDensity_def, groupRothNumber_subsingleton, hcard]
  norm_num

/-- Isomorphism invariance of `groupRothDensity` (`\label{prop:behrend_group_roth_basic}`). -/
theorem groupRothDensity_congr {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') :
    groupRothDensity G = groupRothDensity G' := by
  rw [groupRothDensity_def, groupRothDensity_def, groupRothNumber_congr e,
    Fintype.card_congr e.toEquiv]

end GroupRoth

/-! ### 2. Coset Slice Functional and Translational Double-Counting -/

/-- The affine coset embedding `h ↦ g + (h : G)` is an additive `2`-Freiman homomorphism
(`\label{thm:behrend_coset_double_counting}`). -/
theorem isAddFreimanHom_cosetEmbed {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (g : G) :
    IsAddFreimanHom 2 (Set.univ : Set H) (Set.univ : Set G) (fun h : H ↦ g + (h : G)) := by
  rw [isAddFreimanHom_two]
  refine ⟨Set.mapsTo_univ _ _, fun a _ b _ c _ d _ habcd ↦ ?_⟩
  have hcoe : (a : G) + (b : G) = (c : G) + (d : G) := by
    simpa only [AddSubgroup.coe_add] using congrArg (Subtype.val : H → G) habcd
  calc (g + (a : G)) + (g + (b : G)) = (g + g) + ((a : G) + (b : G)) := by abel
    _ = (g + g) + ((c : G) + (d : G)) := by rw [hcoe]
    _ = (g + (c : G)) + (g + (d : G)) := by abel

section CosetSlice

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Pullback `{h ∈ H | g + h ∈ A}` along `h ↦ g + (h : G)` (`\label{def:behrend_coset_slice}`). -/
def cosetSlice (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A : Finset G) : Finset H :=
  Finset.univ.filter (fun h : H ↦ g + (h : G) ∈ A)

/-- Definitional unfolding of `cosetSlice` (`\label{def:behrend_coset_slice}`). -/
theorem cosetSlice_def (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A : Finset G) :
    cosetSlice H g A = Finset.univ.filter (fun h : H ↦ g + (h : G) ∈ A) := rfl

/-- Membership characterization for `cosetSlice H g A` (`\label{def:behrend_coset_slice}`). -/
@[simp]
theorem mem_cosetSlice (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A : Finset G) (h : H) :
    h ∈ cosetSlice H g A ↔ g + (h : G) ∈ A := by
  simp only [cosetSlice, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Empty-set evaluation for `cosetSlice` (`\label{def:behrend_coset_slice}`). -/
@[simp]
theorem cosetSlice_empty (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) :
    cosetSlice H g (∅ : Finset G) = ∅ := by simp [cosetSlice_def]

/-- Full-group evaluation for `cosetSlice` (`\label{def:behrend_coset_slice}`). -/
@[simp]
theorem cosetSlice_univ (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) :
    cosetSlice H g (Finset.univ : Finset G) = Finset.univ := by simp [cosetSlice_def]

/-- Monotonicity of `cosetSlice H g` in `A` (`\label{def:behrend_coset_slice}`). -/
theorem cosetSlice_mono (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G)
    {A B : Finset G} (hAB : A ⊆ B) : cosetSlice H g A ⊆ cosetSlice H g B :=
  fun h hh ↦ (mem_cosetSlice H g B h).mpr (hAB ((mem_cosetSlice H g A h).mp hh))

/-- Intersection compatibility for `cosetSlice` (`\label{def:behrend_coset_slice}`). -/
@[simp]
theorem cosetSlice_inter (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A B : Finset G) :
    cosetSlice H g (A ∩ B) = cosetSlice H g A ∩ cosetSlice H g B := by
  ext h
  simp

/-- Union compatibility for `cosetSlice` (`\label{def:behrend_coset_slice}`). -/
@[simp]
theorem cosetSlice_union (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A B : Finset G) :
    cosetSlice H g (A ∪ B) = cosetSlice H g A ∪ cosetSlice H g B := by
  ext h
  simp

/-- Trivial bound `#(cosetSlice H g A) ≤ |H|` (`\label{def:behrend_coset_slice}`). -/
theorem card_cosetSlice_le_card (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) (A : Finset G) :
    #(cosetSlice H g A) ≤ Fintype.card H :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Coset shift invariance (`\label{def:behrend_coset_slice}`). -/
theorem card_cosetSlice_add_coe (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (g : G) (h₀ : H) (A : Finset G) :
    #(cosetSlice H (g + (h₀ : G)) A) = #(cosetSlice H g A) := by
  refine Finset.card_bij (fun (h : H) _ ↦ h₀ + h) ?_ ?_ ?_
  · intro h hh
    rw [mem_cosetSlice] at hh ⊢
    simpa only [AddSubgroup.coe_add, add_assoc] using hh
  · intro h₁ _ h₂ _ heq
    exact add_left_cancel heq
  · intro h hh
    refine ⟨-h₀ + h, ?_, add_neg_cancel_left h₀ h⟩
    rw [mem_cosetSlice] at hh ⊢
    have heq : g + (h₀ : G) + ((-h₀ + h : H) : G) = g + (h : G) := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rwa [heq]

/-- Quotient-coset invariance (`\label{def:behrend_coset_slice}`). -/
theorem card_cosetSlice_eq_of_quotient_eq (H : AddSubgroup G) [DecidablePred (· ∈ H)] {g₁ g₂ : G}
    (hq : (QuotientAddGroup.mk g₁ : G ⧸ H) = QuotientAddGroup.mk g₂) (A : Finset G) :
    #(cosetSlice H g₁ A) = #(cosetSlice H g₂ A) := by
  let h₀ : H := ⟨-g₁ + g₂, QuotientAddGroup.eq.mp hq⟩
  have hg₂ : g₂ = g₁ + (h₀ : G) := by
    change g₂ = g₁ + (-g₁ + g₂)
    abel
  rw [hg₂, card_cosetSlice_add_coe]

/-- **Translational Coset Double-Counting** (`\label{thm:behrend_coset_double_counting}`). -/
theorem sum_card_cosetSlice (H : AddSubgroup G) [DecidablePred (· ∈ H)] (A : Finset G) :
    ∑ g : G, #(cosetSlice H g A) = #A * Fintype.card H := by
  have hexpand : ∑ g : G, #(cosetSlice H g A) =
      ∑ g : G, ∑ h : H, if g + (h : G) ∈ A then 1 else 0 :=
    Finset.sum_congr rfl fun g _ ↦ Finset.card_filter _ _
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ h : H, (∑ g : G, if g + (h : G) ∈ A then 1 else 0) = #A := by
    intro h
    have heq : (∑ g : G, if g + (h : G) ∈ A then 1 else 0) = ∑ x : G, if x ∈ A then 1 else 0 :=
      Fintype.sum_equiv (Equiv.addRight (h : G)) _ _ (fun _ ↦ rfl)
    rw [heq, ← Finset.card_filter]
    congr 1
    ext x
    simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Quotient Coset Partition Identity** (`\label{thm:behrend_coset_double_counting}`). -/
theorem card_eq_sum_quotient_cosetSlice
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] [Fintype (G ⧸ H)] (A : Finset G) :
    #A = ∑ q : G ⧸ H, #(cosetSlice H (Quotient.out q) A) := by
  classical
  have hfib : #A =
      ∑ q ∈ (Finset.univ : Finset (G ⧸ H)), #({x ∈ A | (QuotientAddGroup.mk x : G ⧸ H) = q}) :=
    Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (QuotientAddGroup.mk x))
  rw [hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hout : (QuotientAddGroup.mk (Quotient.out q) : G ⧸ H) = q := Quotient.out_eq q
  symm
  refine Finset.card_bij (fun (h : H) _ ↦ Quotient.out q + (h : G)) ?_ ?_ ?_
  · intro h hh
    have hh0 : (QuotientAddGroup.mk (h : G) : G ⧸ H) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := H) (h : G)).mpr h.2
    refine Finset.mem_filter.mpr ⟨(mem_cosetSlice H _ A h).mp hh, ?_⟩
    rw [QuotientAddGroup.mk_add, hout, hh0, add_zero]
  · intro h₁ _ h₂ _ heq
    exact Subtype.ext (add_left_cancel heq)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxq⟩
    have hdiff : -Quotient.out q + x ∈ H := by rw [← QuotientAddGroup.eq, hout, hxq]
    refine ⟨⟨-Quotient.out q + x, hdiff⟩, ?_, add_neg_cancel_left (Quotient.out q) x⟩
    rw [mem_cosetSlice]
    simpa only [add_neg_cancel_left] using hxA

/-- Reflection of `ThreeAPFree` to `cosetSlice` (`\label{thm:behrend_coset_double_counting}`). -/
theorem threeAPFree_cosetSlice (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G) {A : Finset G}
    (hA : ThreeAPFree (A : Set G)) : ThreeAPFree (cosetSlice H g A : Set H) := by
  have hinj : Set.InjOn (fun h : H ↦ g + (h : G)) (Set.univ : Set H) :=
    fun _ _ _ _ heq ↦ Subtype.ext (add_left_cancel heq)
  have himg : (fun h : H ↦ g + (h : G)) '' (cosetSlice H g A : Set H) ⊆ (A : Set G) := by
    rintro _ ⟨h, hh, rfl⟩
    exact (mem_cosetSlice H g A h).mp hh
  exact ThreeAPFree.of_image (isAddFreimanHom_cosetEmbed H g) hinj (Set.subset_univ _)
    (hA.mono himg)

/-- Slice cardinality bound for `ThreeAPFree` sets (`\label{thm:behrend_coset_double_counting}`). -/
theorem card_cosetSlice_le_groupRothNumber (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G)
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    #(cosetSlice H g A) ≤ groupRothNumber H :=
  card_le_groupRothNumber_of_threeAPFree (threeAPFree_cosetSlice H g hA)

/-! ### 3. Coset Pigeonhole Subgroup Bound and Density Monotonicity -/

/-- **Coset Pigeonhole Heavy-Slice Existence** (`\label{thm:behrend_coset_pigeonhole}`). -/
theorem exists_cosetSlice_card_ge (H : AddSubgroup G) [DecidablePred (· ∈ H)] (A : Finset G) :
    ∃ g : G, #A * Fintype.card H ≤ Fintype.card G * #(cosetSlice H g A) := by
  by_contra hnone
  push Not at hnone
  have hsum_lt :
      ∑ g : G, Fintype.card G * #(cosetSlice H g A) < ∑ _g : G, #A * Fintype.card H :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun g _ ↦ hnone g)
  have hlhs : (∑ g : G, Fintype.card G * #(cosetSlice H g A)) =
      Fintype.card G * (#A * Fintype.card H) := by rw [← Finset.mul_sum, sum_card_cosetSlice]
  have hrhs : (∑ _g : G, #A * Fintype.card H) = Fintype.card G * (#A * Fintype.card H) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hlhs, hrhs] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Coset Pigeonhole Light-Slice Existence** (`\label{thm:behrend_coset_pigeonhole}`). -/
theorem exists_cosetSlice_card_le (H : AddSubgroup G) [DecidablePred (· ∈ H)] (A : Finset G) :
    ∃ g : G, Fintype.card G * #(cosetSlice H g A) ≤ #A * Fintype.card H := by
  by_contra hnone
  push Not at hnone
  have hsum_lt :
      ∑ _g : G, #A * Fintype.card H < ∑ g : G, Fintype.card G * #(cosetSlice H g A) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun g _ ↦ hnone g)
  have hlhs : (∑ _g : G, #A * Fintype.card H) = Fintype.card G * (#A * Fintype.card H) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hrhs : (∑ g : G, Fintype.card G * #(cosetSlice H g A)) =
      Fintype.card G * (#A * Fintype.card H) := by rw [← Finset.mul_sum, sum_card_cosetSlice]
  rw [hlhs, hrhs] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Real-density formulation of heavy-coset existence (`\label{thm:behrend_coset_pigeonhole}`). -/
theorem exists_cosetSlice_density_ge (H : AddSubgroup G) [DecidablePred (· ∈ H)] (A : Finset G) :
    ∃ g : G, (#A : ℝ) / (Fintype.card G : ℝ) ≤
      (#(cosetSlice H g A) : ℝ) / (Fintype.card H : ℝ) := by
  obtain ⟨g, hg⟩ := exists_cosetSlice_card_ge H A
  refine ⟨g, ?_⟩
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast (@Fintype.card_pos H _ ⟨0⟩)
  rw [div_le_div_iff₀ hG_pos hH_pos]
  have hcast : (#A : ℝ) * (Fintype.card H : ℝ) ≤
      (Fintype.card G : ℝ) * (#(cosetSlice H g A) : ℝ) := by exact_mod_cast hg
  linarith

/-- **Cleared-Denominator Subgroup Roth Bound** (`\label{thm:behrend_coset_pigeonhole}`). -/
theorem card_mul_groupRothNumber_le (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    Fintype.card H * groupRothNumber G ≤ Fintype.card G * groupRothNumber H := by
  obtain ⟨A, hA_card, hA_free⟩ := exists_threeAPFree_card_eq_groupRothNumber G
  obtain ⟨g, hg⟩ := exists_cosetSlice_card_ge H A
  calc Fintype.card H * groupRothNumber G = #A * Fintype.card H := by rw [hA_card, mul_comm]
    _ ≤ Fintype.card G * #(cosetSlice H g A) := hg
    _ ≤ Fintype.card G * groupRothNumber H :=
        Nat.mul_le_mul_left _ (card_cosetSlice_le_groupRothNumber H g hA_free)

/-- **Exact Lagrange Index Bound**: `groupRothNumber G ≤ H.index * groupRothNumber H`
(`\label{thm:behrend_coset_pigeonhole}`). -/
theorem groupRothNumber_le_index_mul (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    groupRothNumber G ≤ H.index * groupRothNumber H := by
  have hlag : H.index * Fintype.card H = Fintype.card G := by
    have h := AddSubgroup.index_mul_card H
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  have hmul : Fintype.card H * groupRothNumber G ≤
      Fintype.card H * (H.index * groupRothNumber H) := by
    calc Fintype.card H * groupRothNumber G
        ≤ Fintype.card G * groupRothNumber H := card_mul_groupRothNumber_le H
      _ = (H.index * Fintype.card H) * groupRothNumber H := by rw [hlag]
      _ = Fintype.card H * (H.index * groupRothNumber H) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (@Fintype.card_pos H _ ⟨0⟩)

/-- **Subgroup Monotonicity of Roth Density**: `groupRothDensity G ≤ groupRothDensity H`
(`\label{thm:behrend_coset_pigeonhole}`). -/
theorem groupRothDensity_le_of_addSubgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    groupRothDensity G ≤ groupRothDensity H := by
  rw [groupRothDensity_def, groupRothDensity_def]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast (@Fintype.card_pos H _ ⟨0⟩)
  rw [div_le_div_iff₀ hG_pos hH_pos]
  have hcast : (Fintype.card H : ℝ) * (groupRothNumber G : ℝ) ≤
      (Fintype.card G : ℝ) * (groupRothNumber H : ℝ) := by
    exact_mod_cast card_mul_groupRothNumber_le H
  linarith

end CosetSlice

section HomAndProductBounds

/-- Cleared-denominator Roth bound along any injective homomorphism `φ : H →+ G`
(`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem card_mul_groupRothNumber_le_of_injective {H G : Type*}
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (φ : H →+ G) (hφ : Function.Injective φ) :
    Fintype.card H * groupRothNumber G ≤ Fintype.card G * groupRothNumber H := by
  obtain ⟨A, hA_card, hA_free⟩ := exists_threeAPFree_card_eq_groupRothNumber G
  let S : G → Finset H := fun g ↦ Finset.univ.filter (fun h : H ↦ g + φ h ∈ A)
  have hsum : ∑ g : G, #(S g) = #A * Fintype.card H := by
    have hexp : ∑ g : G, #(S g) = ∑ g : G, ∑ h : H, if g + φ h ∈ A then 1 else 0 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.card_filter]
    rw [hexp, Finset.sum_comm]
    have hinner : ∀ h : H, (∑ g : G, if g + φ h ∈ A then 1 else 0) = #A := by
      intro h
      have heq : (∑ g : G, if g + φ h ∈ A then 1 else 0) = ∑ x : G, if x ∈ A then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addRight (φ h)) _ _ (fun _ ↦ rfl)
      rw [heq, ← Finset.card_filter]
      congr 1
      ext x
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hle : ∀ g : G, #(S g) ≤ groupRothNumber H := by
    intro g
    refine card_le_groupRothNumber_of_threeAPFree (fun a ha b hb c hc habc ↦ ?_)
    have haA : g + φ a ∈ A := (Finset.mem_filter.mp ha).2
    have hbA : g + φ b ∈ A := (Finset.mem_filter.mp hb).2
    have hcA : g + φ c ∈ A := (Finset.mem_filter.mp hc).2
    have hmap : φ a + φ c = φ b + φ b := by rw [← map_add, ← map_add, habc]
    have hEq : (g + φ a) + (g + φ c) = (g + φ b) + (g + φ b) := by
      calc (g + φ a) + (g + φ c) = (g + g) + (φ a + φ c) := by abel
        _ = (g + g) + (φ b + φ b) := by rw [hmap]
        _ = (g + φ b) + (g + φ b) := by abel
    exact hφ (add_left_cancel (hA_free haA hbA hcA hEq))
  calc Fintype.card H * groupRothNumber G = #A * Fintype.card H := by rw [hA_card, mul_comm]
    _ = ∑ g : G, #(S g) := hsum.symm
    _ ≤ ∑ _g : G, groupRothNumber H := Finset.sum_le_sum (fun g _ ↦ hle g)
    _ = Fintype.card G * groupRothNumber H := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Injective Homomorphism Monotonicity of Roth Density**
(`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_le_of_injective {H G : Type*}
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (φ : H →+ G) (hφ : Function.Injective φ) :
    groupRothDensity G ≤ groupRothDensity H := by
  rw [groupRothDensity_def, groupRothDensity_def]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast (@Fintype.card_pos H _ ⟨0⟩)
  rw [div_le_div_iff₀ hG_pos hH_pos]
  have hcast : (Fintype.card H : ℝ) * (groupRothNumber G : ℝ) ≤
      (Fintype.card G : ℝ) * (groupRothNumber H : ℝ) := by
    exact_mod_cast card_mul_groupRothNumber_le_of_injective φ hφ
  linarith

/-- **Cyclic Subgroup Embedding Transfer**: `n ∣ addOrderOf d` (`[NeZero n]`) implies
`groupRothDensity G ≤ groupRothDensity (ZMod n)` (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_le_zmod_of_dvd_addOrderOf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {d : G} {n : ℕ} [NeZero n] (hdvd : n ∣ addOrderOf d) :
    groupRothDensity G ≤ groupRothDensity (ZMod n) := by
  have hd_pos : 0 < addOrderOf d := (isOfFinAddOrder_of_finite d).addOrderOf_pos
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hq_eq
    omega
  let d' : G := q • d
  have hnsmul : (n : ℤ) • d' = 0 := by
    rw [natCast_zsmul]
    change n • (q • d) = 0
    rw [← mul_nsmul', ← hq_eq, addOrderOf_nsmul_eq_zero]
  let φ : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G d', hnsmul⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hk_smul : (k.val * q) • d = 0 := by
      have hz : (k.val : ℤ) • d' = 0 := by
        have hlift : φ (k.val : ZMod n) = (k.val : ℤ) • d' := by
          simpa using ZMod.lift_coe n ⟨zmultiplesHom G d', hnsmul⟩ (k.val : ℤ)
        rw [ZMod.natCast_zmod_val] at hlift
        exact hlift.symm.trans hk
      rw [natCast_zsmul] at hz
      change k.val • (q • d) = 0 at hz
      rwa [← mul_nsmul'] at hz
    have hdvd_kq : addOrderOf d ∣ k.val * q := addOrderOf_dvd_of_nsmul_eq_zero hk_smul
    have hlt_kq : k.val * q < addOrderOf d :=
      hq_eq ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt k) hq_pos
    have hkq_zero : k.val * q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_kq hlt_kq
    have hk_zero : k.val = 0 := (Nat.mul_eq_zero.mp hkq_zero).resolve_right hq_pos.ne'
    exact ZMod.val_injective n (by simpa using hk_zero)
  exact groupRothDensity_le_of_injective φ hφ_inj

end HomAndProductBounds

section ProductBounds

variable (G₁ G₂ : Type*) [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]

/-- First-factor product bound (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothNumber_prod_le_left :
    groupRothNumber (G₁ × G₂) ≤ Fintype.card G₂ * groupRothNumber G₁ := by
  have hmul := card_mul_groupRothNumber_le_of_injective (AddMonoidHom.inl G₁ G₂)
    (fun _ _ h ↦ congrArg Prod.fst h)
  rw [Fintype.card_prod] at hmul
  have hmul' : Fintype.card G₁ * groupRothNumber (G₁ × G₂) ≤
      Fintype.card G₁ * (Fintype.card G₂ * groupRothNumber G₁) := by
    calc Fintype.card G₁ * groupRothNumber (G₁ × G₂)
        ≤ (Fintype.card G₁ * Fintype.card G₂) * groupRothNumber G₁ := hmul
      _ = Fintype.card G₁ * (Fintype.card G₂ * groupRothNumber G₁) := by ring
  exact Nat.le_of_mul_le_mul_left hmul' (@Fintype.card_pos G₁ _ ⟨0⟩)

/-- Second-factor product bound (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothNumber_prod_le_right :
    groupRothNumber (G₁ × G₂) ≤ Fintype.card G₁ * groupRothNumber G₂ := by
  have hmul := card_mul_groupRothNumber_le_of_injective (AddMonoidHom.inr G₁ G₂)
    (fun _ _ h ↦ congrArg Prod.snd h)
  rw [Fintype.card_prod] at hmul
  have hmul' : Fintype.card G₂ * groupRothNumber (G₁ × G₂) ≤
      Fintype.card G₂ * (Fintype.card G₁ * groupRothNumber G₂) := by
    calc Fintype.card G₂ * groupRothNumber (G₁ × G₂)
        ≤ (Fintype.card G₁ * Fintype.card G₂) * groupRothNumber G₂ := hmul
      _ = Fintype.card G₂ * (Fintype.card G₁ * groupRothNumber G₂) := by ring
  exact Nat.le_of_mul_le_mul_left hmul' (@Fintype.card_pos G₂ _ ⟨0⟩)

/-- First-factor density monotonicity (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_prod_le_left : groupRothDensity (G₁ × G₂) ≤ groupRothDensity G₁ :=
  groupRothDensity_le_of_injective (AddMonoidHom.inl G₁ G₂) (fun _ _ h ↦ congrArg Prod.fst h)

/-- Second-factor density monotonicity (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_prod_le_right : groupRothDensity (G₁ × G₂) ≤ groupRothDensity G₂ :=
  groupRothDensity_le_of_injective (AddMonoidHom.inr G₁ G₂) (fun _ _ h ↦ congrArg Prod.snd h)

/-- **Product Density Monotonicity** (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_prod_le_min :
    groupRothDensity (G₁ × G₂) ≤ min (groupRothDensity G₁) (groupRothDensity G₂) :=
  le_min (groupRothDensity_prod_le_left G₁ G₂) (groupRothDensity_prod_le_right G₁ G₂)

/-- **Supermultiplicativity of Group Roth Numbers** (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothNumber_mul_le_prod :
    groupRothNumber G₁ * groupRothNumber G₂ ≤ groupRothNumber (G₁ × G₂) := by
  rw [groupRothNumber_def, groupRothNumber_def, groupRothNumber_def, ← Finset.univ_product_univ]
  exact le_addRothNumber_product Finset.univ Finset.univ

/-- **Supermultiplicativity of Group Roth Density** (`\label{cor:behrend_hom_and_prod_bounds}`). -/
theorem groupRothDensity_mul_le_prod :
    groupRothDensity G₁ * groupRothDensity G₂ ≤ groupRothDensity (G₁ × G₂) := by
  rw [groupRothDensity_def, groupRothDensity_def, groupRothDensity_def, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast groupRothNumber_mul_le_prod G₁ G₂

end ProductBounds

/-! ### 4. Varnavides Progression-Averaging and Cyclic-Element Density Transfer -/

/-- The progression parameterization `j ↦ x + j • d` is an additive `2`-Freiman homomorphism
(`\label{thm:behrend_varnavides_averaging}`). -/
theorem isAddFreimanHom_apEmbed {G : Type*} [AddCommGroup G] (x d : G) (S : Set ℕ) :
    IsAddFreimanHom 2 S (Set.univ : Set G) (fun j : ℕ ↦ x + j • d) := by
  rw [isAddFreimanHom_two]
  refine ⟨Set.mapsTo_univ _ _, fun a _ b _ c _ e _ habce ↦ ?_⟩
  calc (x + a • d) + (x + b • d) = (x + x) + (a • d + b • d) := by abel
    _ = (x + x) + (a + b) • d := by rw [← add_nsmul]
    _ = (x + x) + (c + e) • d := by rw [habce]
    _ = (x + x) + (c • d + e • d) := by rw [add_nsmul]
    _ = (x + c • d) + (x + e • d) := by abel

/-- Whenever `L ≤ addOrderOf d`, `j ↦ j • d` is injective on `Finset.range L`
(`\label{thm:behrend_varnavides_averaging}`). -/
theorem injOn_range_nsmul_of_le_addOrderOf {G : Type*} [AddCommGroup G]
    {d : G} {L : ℕ} (hL : L ≤ addOrderOf d) :
    Set.InjOn (fun j : ℕ ↦ j • d) (Finset.range L : Set ℕ) := by
  rw [Finset.coe_range]
  exact nsmul_injOn_Iio_addOrderOf.mono (Set.Iio_subset_Iio hL)

section VarnavidesSlice

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Index slice `{j ∈ range L | x + j • d ∈ A}` (`\label{def:behrend_ap_slice}`). -/
def apSlice (x d : G) (L : ℕ) (A : Finset G) : Finset ℕ :=
  (Finset.range L).filter (fun j ↦ x + j • d ∈ A)

/-- Definitional unfolding of `apSlice` (`\label{def:behrend_ap_slice}`). -/
theorem apSlice_def (x d : G) (L : ℕ) (A : Finset G) :
    apSlice x d L A = (Finset.range L).filter (fun j ↦ x + j • d ∈ A) := rfl

/-- Membership characterization for `apSlice x d L A` (`\label{def:behrend_ap_slice}`). -/
@[simp]
theorem mem_apSlice (x d : G) (L : ℕ) (A : Finset G) (j : ℕ) :
    j ∈ apSlice x d L A ↔ j < L ∧ x + j • d ∈ A := by
  simp only [apSlice, Finset.mem_filter, Finset.mem_range]

/-- At length `L = 0`, `apSlice x d 0 A = ∅` (`\label{def:behrend_ap_slice}`). -/
@[simp]
theorem apSlice_zero (x d : G) (A : Finset G) : apSlice x d 0 A = ∅ := by simp [apSlice_def]

/-- Empty-set evaluation for `apSlice` (`\label{def:behrend_ap_slice}`). -/
@[simp]
theorem apSlice_empty (x d : G) (L : ℕ) : apSlice x d L (∅ : Finset G) = ∅ := by simp [apSlice_def]

/-- Inclusion `apSlice x d L A ⊆ Finset.range L` (`\label{def:behrend_ap_slice}`). -/
theorem apSlice_subset_range (x d : G) (L : ℕ) (A : Finset G) :
    apSlice x d L A ⊆ Finset.range L := Finset.filter_subset _ _

/-- Cardinality bound `#(apSlice x d L A) ≤ L` (`\label{def:behrend_ap_slice}`). -/
theorem card_apSlice_le (x d : G) (L : ℕ) (A : Finset G) : #(apSlice x d L A) ≤ L :=
  (Finset.card_le_card (apSlice_subset_range x d L A)).trans_eq (Finset.card_range L)

/-- Monotonicity of `apSlice` in `A` (`\label{def:behrend_ap_slice}`). -/
theorem apSlice_mono_set (x d : G) (L : ℕ) {A B : Finset G} (hAB : A ⊆ B) :
    apSlice x d L A ⊆ apSlice x d L B := fun j hj ↦
  let ⟨hjL, hjA⟩ := (mem_apSlice x d L A j).mp hj
  (mem_apSlice x d L B j).mpr ⟨hjL, hAB hjA⟩

/-- Monotonicity of `apSlice` in `L` (`\label{def:behrend_ap_slice}`). -/
theorem apSlice_mono_len (x d : G) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (A : Finset G) :
    apSlice x d L₁ A ⊆ apSlice x d L₂ A := fun j hj ↦
  let ⟨hjL, hjA⟩ := (mem_apSlice x d L₁ A j).mp hj
  (mem_apSlice x d L₂ A j).mpr ⟨lt_of_lt_of_le hjL hL, hjA⟩

/-- Reflection of `ThreeAPFree` along `apSlice` (`\label{thm:behrend_varnavides_averaging}`). -/
theorem threeAPFree_apSlice (x : G) {d : G} {L : ℕ}
    (hd : Set.InjOn (fun j : ℕ ↦ j • d) (Finset.range L : Set ℕ))
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree (apSlice x d L A : Set ℕ) := by
  have hinj : Set.InjOn (fun j : ℕ ↦ x + j • d) (Finset.range L : Set ℕ) :=
    fun _ hj₁ _ hj₂ heq ↦ hd hj₁ hj₂ (add_left_cancel heq)
  have hsub : (apSlice x d L A : Set ℕ) ⊆ (Finset.range L : Set ℕ) :=
    Finset.coe_subset.mpr (apSlice_subset_range x d L A)
  have himg : (fun j : ℕ ↦ x + j • d) '' (apSlice x d L A : Set ℕ) ⊆ (A : Set G) := by
    rintro _ ⟨j, hj, rfl⟩
    exact ((mem_apSlice x d L A j).mp hj).2
  exact ThreeAPFree.of_image (isAddFreimanHom_apEmbed x d _) hinj hsub (hA.mono himg)

/-- Add-order `ThreeAPFree` reflection (`\label{thm:behrend_varnavides_averaging}`). -/
theorem threeAPFree_apSlice_of_le_addOrderOf (x : G) {d : G} {L : ℕ} (hL : L ≤ addOrderOf d)
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) : ThreeAPFree (apSlice x d L A : Set ℕ) :=
  threeAPFree_apSlice x (injOn_range_nsmul_of_le_addOrderOf hL) hA

/-- Bound `#(apSlice x d L A) ≤ rothNumberNat L` (`\label{thm:behrend_varnavides_averaging}`). -/
theorem card_apSlice_le_rothNumberNat (x : G) {d : G} {L : ℕ}
    (hd : Set.InjOn (fun j : ℕ ↦ j • d) (Finset.range L : Set ℕ))
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) : #(apSlice x d L A) ≤ rothNumberNat L :=
  (threeAPFree_apSlice x hd hA).le_rothNumberNat (apSlice x d L A)
    (fun j hj ↦ ((mem_apSlice x d L A j).mp hj).1) rfl

/-- Add-order `rothNumberNat` slice bound (`\label{thm:behrend_varnavides_averaging}`). -/
theorem card_apSlice_le_rothNumberNat_of_le_addOrderOf (x : G) {d : G} {L : ℕ}
    (hL : L ≤ addOrderOf d) {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    #(apSlice x d L A) ≤ rothNumberNat L :=
  card_apSlice_le_rothNumberNat x (injOn_range_nsmul_of_le_addOrderOf hL) hA

end VarnavidesSlice

section VarnavidesAveraging

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Exact Translational Progression Averaging** (`\label{thm:behrend_varnavides_averaging}`). -/
theorem sum_card_apSlice (d : G) (L : ℕ) (A : Finset G) :
    ∑ x : G, #(apSlice x d L A) = #A * L := by
  have hexpand : ∑ x : G, #(apSlice x d L A) =
      ∑ x : G, ∑ j ∈ Finset.range L, if x + j • d ∈ A then 1 else 0 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ j : ℕ, (∑ x : G, if x + j • d ∈ A then 1 else 0) = #A := by
    intro j
    have heq : (∑ x : G, if x + j • d ∈ A then 1 else 0) = ∑ y : G, if y ∈ A then 1 else 0 :=
      Fintype.sum_equiv (Equiv.addRight (j • d)) _ _ (fun _ ↦ rfl)
    rw [heq, ← Finset.card_filter]
    congr 1
    ext y
    simp
  have hconst : (∑ j ∈ Finset.range L, ∑ x : G, if x + j • d ∈ A then 1 else 0) =
      ∑ _j ∈ Finset.range L, #A := Finset.sum_congr rfl fun j _ ↦ hinner j
  rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- **Heavy Progression Existence** (`\label{thm:behrend_varnavides_averaging}`). -/
theorem exists_apSlice_card_ge (d : G) (L : ℕ) (A : Finset G) :
    ∃ x : G, #A * L ≤ Fintype.card G * #(apSlice x d L A) := by
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ x : G, Fintype.card G * #(apSlice x d L A) < ∑ _x : G, #A * L :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun x _ ↦ hnone x)
  have hlhs : (∑ x : G, Fintype.card G * #(apSlice x d L A)) = Fintype.card G * (#A * L) := by
    rw [← Finset.mul_sum, sum_card_apSlice]
  have hrhs : (∑ _x : G, #A * L) = Fintype.card G * (#A * L) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hlhs, hrhs] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Varnavides Subgroup-Free Progression Bound** (`\label{thm:behrend_varnavides_averaging}`). -/
theorem mul_groupRothNumber_le_card_mul_rothNumberNat
    {d : G} {L : ℕ} (hd : Set.InjOn (fun j : ℕ ↦ j • d) (Finset.range L : Set ℕ)) :
    L * groupRothNumber G ≤ Fintype.card G * rothNumberNat L := by
  obtain ⟨A, hA_card, hA_free⟩ := exists_threeAPFree_card_eq_groupRothNumber G
  obtain ⟨x, hx⟩ := exists_apSlice_card_ge d L A
  calc L * groupRothNumber G = #A * L := by rw [hA_card, mul_comm]
    _ ≤ Fintype.card G * #(apSlice x d L A) := hx
    _ ≤ Fintype.card G * rothNumberNat L :=
        Nat.mul_le_mul_left _ (card_apSlice_le_rothNumberNat x hd hA_free)

/-- **Varnavides Progression Density Theorem** (`\label{thm:behrend_varnavides_averaging}`). -/
theorem groupRothDensity_le_rothNumberNat_div {d : G} {L : ℕ} (hL : 1 ≤ L)
    (hd : Set.InjOn (fun j : ℕ ↦ j • d) (Finset.range L : Set ℕ)) :
    groupRothDensity G ≤ (rothNumberNat L : ℝ) / (L : ℝ) := by
  rw [groupRothDensity_def]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (@Fintype.card_pos G _ ⟨0⟩)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  rw [div_le_div_iff₀ hG_pos hL_pos]
  have hcast : (L : ℝ) * (groupRothNumber G : ℝ) ≤
      (Fintype.card G : ℝ) * (rothNumberNat L : ℝ) := by
    exact_mod_cast mul_groupRothNumber_le_card_mul_rothNumberNat hd
  linarith

/-- Add-order cleared-denominator bound (`\label{thm:behrend_varnavides_averaging}`). -/
theorem mul_groupRothNumber_le_of_le_addOrderOf {d : G} {L : ℕ} (hL : L ≤ addOrderOf d) :
    L * groupRothNumber G ≤ Fintype.card G * rothNumberNat L :=
  mul_groupRothNumber_le_card_mul_rothNumberNat (injOn_range_nsmul_of_le_addOrderOf hL)

/-- Add-order progression density bound (`\label{thm:behrend_varnavides_averaging}`). -/
theorem groupRothDensity_le_of_le_addOrderOf {d : G} {L : ℕ} (h1 : 1 ≤ L) (hL : L ≤ addOrderOf d) :
    groupRothDensity G ≤ (rothNumberNat L : ℝ) / (L : ℝ) :=
  groupRothDensity_le_rothNumberNat_div h1 (injOn_range_nsmul_of_le_addOrderOf hL)

end VarnavidesAveraging

/-! ### 5. Concrete Evaluations, Order Thresholds, and Sharpness Counterexamples -/

section ConcreteEvaluationsAndSharpness

private lemma threeAPFree_range_eight_card_le {A : Finset ℕ} (hsub : A ⊆ Finset.range 8)
    (hA : ThreeAPFree (A : Set ℕ)) : #A ≤ 4 := by
  have hfilter : (Finset.range 8).filter (· ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hsub hx, hx⟩⟩
  have hcard : #A = ∑ i ∈ Finset.range 8, if i ∈ A then 1 else 0 := by
    conv_lhs => rw [← hfilter]
    rw [Finset.card_filter]
  rw [hcard]
  have h02 : ¬(0 ∈ A ∧ 1 ∈ A ∧ 2 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h13 : ¬(1 ∈ A ∧ 2 ∈ A ∧ 3 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h24 : ¬(2 ∈ A ∧ 3 ∈ A ∧ 4 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h35 : ¬(3 ∈ A ∧ 4 ∈ A ∧ 5 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h46 : ¬(4 ∈ A ∧ 5 ∈ A ∧ 6 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h57 : ¬(5 ∈ A ∧ 6 ∈ A ∧ 7 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h04 : ¬(0 ∈ A ∧ 2 ∈ A ∧ 4 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h15 : ¬(1 ∈ A ∧ 3 ∈ A ∧ 5 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h26 : ¬(2 ∈ A ∧ 4 ∈ A ∧ 6 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h37 : ¬(3 ∈ A ∧ 5 ∈ A ∧ 7 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h06 : ¬(0 ∈ A ∧ 3 ∈ A ∧ 6 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  have h17 : ¬(1 ∈ A ∧ 4 ∈ A ∧ 7 ∈ A) := fun ⟨a, b, c⟩ ↦ absurd (hA a b c rfl) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  grind

/-- Exact evaluation `rothNumberNat 3 = 2` (`\label{prop:behrend_small_roth_thresholds}`). -/
theorem rothNumberNat_three : rothNumberNat 3 = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hsub, hcard, hA⟩ := rothNumberNat_spec 3
    rw [← hcard]
    by_contra hgt
    have h3 : #(Finset.range 3) ≤ #A := by
      rw [Finset.card_range]
      omega
    rw [Finset.eq_of_subset_of_card_le hsub h3] at hA
    exact absurd (hA (by decide : 0 ∈ Finset.range 3) (by decide : 1 ∈ Finset.range 3)
      (by decide : 2 ∈ Finset.range 3) rfl) (by decide)
  · exact (by decide : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ)).le_rothNumberNat
      {0, 1} (by decide) (by decide)

/-- Exact evaluation `rothNumberNat 8 = 4` (`\label{prop:behrend_small_roth_thresholds}`). -/
theorem rothNumberNat_eight : rothNumberNat 8 = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hsub, hcard, hA⟩ := rothNumberNat_spec 8
    rw [← hcard]
    exact threeAPFree_range_eight_card_le hsub hA
  · exact (by decide : ThreeAPFree (({0, 1, 3, 4} : Finset ℕ) : Set ℕ)).le_rothNumberNat
      {0, 1, 3, 4} (by decide) (by decide)

/-- Exact evaluation `rothNumberNat 9 = 5` (`\label{prop:behrend_small_roth_thresholds}`). -/
theorem rothNumberNat_nine : rothNumberNat 9 = 5 := by
  refine le_antisymm ?_ ?_
  · calc rothNumberNat 9 = rothNumberNat (8 + 1) := rfl
      _ ≤ rothNumberNat 8 + rothNumberNat 1 := rothNumberNat_add_le 8 1
      _ ≤ 4 + 1 := Nat.add_le_add (le_of_eq rothNumberNat_eight) (rothNumberNat_le 1)
      _ = 5 := rfl
  · exact (by decide : ThreeAPFree (({0, 1, 3, 7, 8} : Finset ℕ) : Set ℕ)).le_rothNumberNat
      {0, 1, 3, 7, 8} (by decide) (by decide)

/-- Order-`≥ 3` threshold `groupRothDensity G ≤ 2 / 3`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothDensity_le_two_thirds_of_three_le_addOrderOf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : G} (hd : 3 ≤ addOrderOf d) :
    groupRothDensity G ≤ 2 / 3 := by
  have h := groupRothDensity_le_of_le_addOrderOf (by decide : 1 ≤ 3) hd
  rw [rothNumberNat_three] at h
  norm_num at h ⊢
  exact h

/-- Order-`≥ 8` threshold `groupRothDensity G ≤ 1 / 2`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothDensity_le_one_half_of_eight_le_addOrderOf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : G} (hd : 8 ≤ addOrderOf d) :
    groupRothDensity G ≤ 1 / 2 := by
  have h := groupRothDensity_le_of_le_addOrderOf (by decide : 1 ≤ 8) hd
  rw [rothNumberNat_eight] at h
  norm_num at h ⊢
  exact h

/-- Order-`≥ 9` threshold `groupRothDensity G ≤ 5 / 9`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothDensity_le_five_ninths_of_nine_le_addOrderOf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : G} (hd : 9 ≤ addOrderOf d) :
    groupRothDensity G ≤ 5 / 9 := by
  have h := groupRothDensity_le_of_le_addOrderOf (by decide : 1 ≤ 9) hd
  rw [rothNumberNat_nine] at h
  norm_num at h ⊢
  exact h

/-- Witness `{0, 1, 3, 4} ⊆ ZMod 9` (`\label{prop:behrend_small_roth_thresholds}`). -/
theorem threeAPFree_zmod_nine_quad :
    ThreeAPFree (({0, 1, 3, 4} : Finset (ZMod 9)) : Set (ZMod 9)) := by decide

/-- Concrete `apSlice` evaluation on `ZMod 9` (`\label{prop:behrend_small_roth_thresholds}`). -/
theorem apSlice_zmod_nine_quad :
    apSlice (0 : ZMod 9) 1 8 ({0, 1, 3, 4} : Finset (ZMod 9)) = {0, 1, 3, 4} := by decide

/-- Exact evaluation `groupRothNumber (ZMod 9) = 4`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothNumber_zmod_nine : groupRothNumber (ZMod 9) = 4 := by
  refine le_antisymm ?_ ?_
  · have hinj : Set.InjOn (fun j : ℕ ↦ j • (1 : ZMod 9)) (Finset.range 8 : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hcast : ((i : ZMod 9) : ZMod 9) = (j : ZMod 9) := by simpa only [nsmul_one] using hij
      calc i = (i : ZMod 9).val := (ZMod.val_natCast_of_lt (by omega)).symm
        _ = (j : ZMod 9).val := congrArg ZMod.val hcast
        _ = j := ZMod.val_natCast_of_lt (by omega)
    have hmul := mul_groupRothNumber_le_card_mul_rothNumberNat hinj
    rw [ZMod.card 9, rothNumberNat_eight] at hmul
    omega
  · have hle := card_le_groupRothNumber_of_threeAPFree threeAPFree_zmod_nine_quad
    have hcard : #({0, 1, 3, 4} : Finset (ZMod 9)) = 4 := by decide
    rwa [hcard] at hle

/-- Exact density `groupRothDensity (ZMod 9) = 4 / 9`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothDensity_zmod_nine : groupRothDensity (ZMod 9) = 4 / 9 := by
  rw [groupRothDensity_def, groupRothNumber_zmod_nine, ZMod.card 9]
  norm_num

/-- Divisibility-by-`9` threshold `groupRothDensity G ≤ 4 / 9`
(`\label{prop:behrend_small_roth_thresholds}`). -/
theorem groupRothDensity_le_four_ninths_of_nine_dvd_addOrderOf
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : G} (hdvd : 9 ∣ addOrderOf d) :
    groupRothDensity G ≤ 4 / 9 := by
  have h := groupRothDensity_le_zmod_of_dvd_addOrderOf hdvd
  rwa [groupRothDensity_zmod_nine] at h

/-- Witness `{0, 1} ⊆ ZMod 3` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem threeAPFree_pair_zero_one_zmod_three :
    ThreeAPFree (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by decide

/-- Concrete `apSlice` evaluation on `ZMod 3` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem apSlice_zmod_three_pair :
    apSlice (0 : ZMod 3) 1 3 ({0, 1} : Finset (ZMod 3)) = {0, 1} := by decide

/-- Exact evaluation `groupRothNumber (ZMod 3) = 2` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothNumber_zmod_three : groupRothNumber (ZMod 3) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA_free⟩ := exists_threeAPFree_card_eq_groupRothNumber (ZMod 3)
    rw [← hA_card]
    by_contra hgt
    have h3 : #(Finset.univ : Finset (ZMod 3)) ≤ #A := by
      have hc : #(Finset.univ : Finset (ZMod 3)) = 3 := by decide
      omega
    rw [Finset.eq_of_subset_of_card_le (Finset.subset_univ A) h3] at hA_free
    exact absurd
      (hA_free (Finset.mem_univ 0) (Finset.mem_univ 1) (Finset.mem_univ 2) (by decide))
      (by decide)
  · have hle := card_le_groupRothNumber_of_threeAPFree threeAPFree_pair_zero_one_zmod_three
    have hcard : #({0, 1} : Finset (ZMod 3)) = 2 := by decide
    rwa [hcard] at hle

/-- Exact density `groupRothDensity (ZMod 3) = 2 / 3` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothDensity_zmod_three : groupRothDensity (ZMod 3) = 2 / 3 := by
  rw [groupRothDensity_def, groupRothNumber_zmod_three, ZMod.card 3]
  norm_num

/-- Unit-square witness `{0, 1} × {0, 1}` in `ZMod 3 × ZMod 3`
(`\label{thm:behrend_f3_plane_roth}`). -/
theorem threeAPFree_unitSquare_zmod_three :
    ThreeAPFree
      ((({0, 1} : Finset (ZMod 3)) ×ˢ ({0, 1} : Finset (ZMod 3)) :
        Finset (ZMod 3 × ZMod 3)) : Set (ZMod 3 × ZMod 3)) := by
  rw [Finset.coe_product]
  exact threeAPFree_pair_zero_one_zmod_three.prod threeAPFree_pair_zero_one_zmod_three

/-- Concrete `cosetSlice` at `(0, 0)` on `{0, 1} × {0, 1}` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem card_cosetSlice_ker_fst_unitSquare :
    #(cosetSlice (AddMonoidHom.fst (ZMod 3) (ZMod 3)).ker (0, 0)
        (({0, 1} : Finset (ZMod 3)) ×ˢ ({0, 1} : Finset (ZMod 3)))) = 2 := by decide

/-- Concrete `cosetSlice` at `(1, 0)` on `{0, 1} × {0, 1}` (`\label{thm:behrend_f3_plane_roth}`). -/
theorem card_cosetSlice_ker_fst_shifted :
    #(cosetSlice (AddMonoidHom.fst (ZMod 3) (ZMod 3)).ker (1, 0)
        (({0, 1} : Finset (ZMod 3)) ×ˢ ({0, 1} : Finset (ZMod 3)))) = 2 := by decide

/-- Single-subgroup coset bound `groupRothNumber (ZMod 3 × ZMod 3) ≤ 6`
(`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothNumber_zmod_three_prod_le_six : groupRothNumber (ZMod 3 × ZMod 3) ≤ 6 := by
  have h := groupRothNumber_prod_le_left (ZMod 3) (ZMod 3)
  rw [ZMod.card 3, groupRothNumber_zmod_three] at h
  exact h

private lemma threeAPFree_zmod_three_prod_card_le {A : Finset (ZMod 3 × ZMod 3)}
    (hA : ThreeAPFree (A : Set (ZMod 3 × ZMod 3))) : #A ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ #A := Nat.lt_of_not_ge hlt
  obtain ⟨B, hBA, hB_card⟩ := Finset.exists_subset_card_eq h5
  have hB : ThreeAPFree (B : Set (ZMod 3 × ZMod 3)) := hA.mono (Finset.coe_subset.mpr hBA)
  let S : ZMod 3 → Finset (ZMod 3) := fun y ↦ Finset.univ.filter (fun x : ZMod 3 ↦ (x, y) ∈ B)
  have hS_le : ∀ y : ZMod 3, #(S y) ≤ 2 := by
    intro y
    by_contra hy_gt
    have hy3 : 3 ≤ #(S y) := Nat.lt_of_not_ge hy_gt
    have hcard3 : #(Finset.univ : Finset (ZMod 3)) ≤ #(S y) := by simpa using hy3
    have hSy_univ : S y = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard3
    have hmem : ∀ x : ZMod 3, (x, y) ∈ B := fun x ↦
      (Finset.mem_filter.mp (show x ∈ S y by simp [hSy_univ])).2
    have hsum : ((0 : ZMod 3), y) + ((2 : ZMod 3), y) = ((1 : ZMod 3), y) + ((1 : ZMod 3), y) :=
      Prod.ext (show (0 : ZMod 3) + 2 = 1 + 1 by decide) rfl
    have h01 : (0 : ZMod 3) = 1 := congrArg Prod.fst (hB (hmem 0) (hmem 1) (hmem 2) hsum)
    exact absurd h01 (by decide)
  have hS_sum : #(S 0) + #(S 1) + #(S 2) = 5 := by
    have hbij : #B = ∑ y : ZMod 3, #(S y) := by
      have hunivB : B = Finset.univ.filter (· ∈ B) := by
        ext p
        simp
      conv_lhs => rw [hunivB]
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun y _ ↦ (Finset.card_filter _ _).symm
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have hsum3 : ∑ y : ZMod 3, #(S y) = #(S 0) + #(S 1) + #(S 2) := by
      rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      omega
    omega
  have hex_one : ∃ y₀ : ZMod 3, #(S y₀) = 1 := by
    have h0 := hS_le 0
    have h1 := hS_le 1
    have h2 := hS_le 2
    by_cases hc0 : #(S 0) = 1
    · exact ⟨0, hc0⟩
    · by_cases hc1 : #(S 1) = 1
      · exact ⟨1, hc1⟩
      · exact ⟨2, by omega⟩
  obtain ⟨y₀, hy₀⟩ := hex_one
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hy₀
  let p : ZMod 3 × ZMod 3 := (x₀, y₀)
  have hpB : p ∈ B := (Finset.mem_filter.mp (show x₀ ∈ S y₀ by simp [hx₀])).2
  let B' : Finset (ZMod 3 × ZMod 3) := B.erase p
  have hB'_card : #(Finset.univ : Finset (ZMod 3)) < #B' := by
    have hB'4 : #B' = 4 := by rw [Finset.card_erase_of_mem hpB, hB_card]
    have hu3 : #(Finset.univ : Finset (ZMod 3)) = 3 := by decide
    omega
  let slope : ZMod 3 × ZMod 3 → ZMod 3 := fun q ↦ (q.1 - p.1) * (q.2 - p.2)
  obtain ⟨q₁, hq₁, q₂, hq₂, hq_ne, hslope⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hB'_card (fun q _ ↦ Finset.mem_univ (slope q))
  have ht_ne : ∀ q ∈ B', q.2 - p.2 ≠ 0 := by
    intro q hq hsub
    have hqy : q.2 = y₀ := sub_eq_zero.mp hsub
    have hqx_in : q.1 ∈ S y₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hqy]
      exact Finset.mem_of_mem_erase hq
    rw [hx₀, Finset.mem_singleton] at hqx_in
    exact Finset.ne_of_mem_erase hq (Prod.ext hqx_in hqy)
  have hsq : ∀ t : ZMod 3, t ≠ 0 → t * t = 1 := by decide
  have hrec : ∀ q ∈ B', q.1 = p.1 + slope q * (q.2 - p.2) := by
    intro q hq
    dsimp only [slope]
    calc q.1 = p.1 + (q.1 - p.1) * 1 := by ring
      _ = p.1 + (q.1 - p.1) * ((q.2 - p.2) * (q.2 - p.2)) := by rw [hsq _ (ht_ne q hq)]
      _ = p.1 + (q.1 - p.1) * (q.2 - p.2) * (q.2 - p.2) := by ring
  have ht_diff : q₁.2 - p.2 ≠ q₂.2 - p.2 := by
    intro heqt
    have hy_eq : q₁.2 = q₂.2 := by
      calc q₁.2 = p.2 + (q₁.2 - p.2) := by ring
        _ = p.2 + (q₂.2 - p.2) := by rw [heqt]
        _ = q₂.2 := by ring
    have hx_eq : q₁.1 = q₂.1 := by rw [hrec q₁ hq₁, hrec q₂ hq₂, hslope, heqt]
    exact hq_ne (Prod.ext hx_eq hy_eq)
  have hsum_zero : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → a + b = 0 := by decide
  have ht_sum : (q₁.2 - p.2) + (q₂.2 - p.2) = 0 :=
    hsum_zero _ _ (ht_ne q₁ hq₁) (ht_ne q₂ hq₂) ht_diff
  have hap : q₁ + q₂ = p + p := by
    ext
    · change q₁.1 + q₂.1 = p.1 + p.1
      rw [hrec q₁ hq₁, hrec q₂ hq₂, hslope]
      calc p.1 + slope q₂ * (q₁.2 - p.2) + (p.1 + slope q₂ * (q₂.2 - p.2))
          = p.1 + p.1 + slope q₂ * ((q₁.2 - p.2) + (q₂.2 - p.2)) := by ring
        _ = p.1 + p.1 + slope q₂ * 0 := by rw [ht_sum]
        _ = p.1 + p.1 := by ring
    · change q₁.2 + q₂.2 = p.2 + p.2
      calc q₁.2 + q₂.2 = p.2 + p.2 + ((q₁.2 - p.2) + (q₂.2 - p.2)) := by ring
        _ = p.2 + p.2 + 0 := by rw [ht_sum]
        _ = p.2 + p.2 := by ring
  exact Finset.ne_of_mem_erase hq₁
    (hB (Finset.mem_of_mem_erase hq₁) hpB (Finset.mem_of_mem_erase hq₂) hap)

/-- Exact evaluation `groupRothNumber (ZMod 3 × ZMod 3) = 4`
(`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothNumber_zmod_three_prod : groupRothNumber (ZMod 3 × ZMod 3) = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_card, hA_free⟩ :=
      exists_threeAPFree_card_eq_groupRothNumber (ZMod 3 × ZMod 3)
    rw [← hA_card]
    exact threeAPFree_zmod_three_prod_card_le hA_free
  · have hprod := groupRothNumber_mul_le_prod (ZMod 3) (ZMod 3)
    rw [groupRothNumber_zmod_three] at hprod
    exact hprod

/-- Exact density `groupRothDensity (ZMod 3 × ZMod 3) = 4 / 9`
(`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothDensity_zmod_three_prod : groupRothDensity (ZMod 3 × ZMod 3) = 4 / 9 := by
  rw [groupRothDensity_def, groupRothNumber_zmod_three_prod, Fintype.card_prod, ZMod.card 3]
  norm_num

/-- **Strict Subgroup Density Decay** (`\label{thm:behrend_f3_plane_roth}`). -/
theorem groupRothDensity_zmod_three_prod_lt_zmod_three :
    groupRothDensity (ZMod 3 × ZMod 3) < groupRothDensity (ZMod 3) := by
  rw [groupRothDensity_zmod_three_prod, groupRothDensity_zmod_three]
  norm_num

/-- Full preimage of `{0, 1} ⊆ ZMod 3` under `Prod.fst` has cardinality `6`
(`\label{prop:behrend_preimage_and_wraparound_counterexamples}`). -/
theorem card_preimage_fst_pair_zmod_three :
    #(Finset.univ.filter (fun p : ZMod 3 × ZMod 3 ↦
        AddMonoidHom.fst (ZMod 3) (ZMod 3) p ∈ ({0, 1} : Finset (ZMod 3)))) = 6 := by decide

/-- **Sharpness Counterexample (Quotient Preimage Fails `ThreeAPFree`)**
(`\label{prop:behrend_preimage_and_wraparound_counterexamples}`). -/
theorem not_threeAPFree_preimage_fst_pair_zmod_three :
    ¬ ThreeAPFree ((AddMonoidHom.fst (ZMod 3) (ZMod 3) : (ZMod 3 × ZMod 3) → ZMod 3) ⁻¹'
        (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3))) := by
  intro hfree
  have hmem : ∀ y : ZMod 3, ((0 : ZMod 3), y) ∈
      (AddMonoidHom.fst (ZMod 3) (ZMod 3) : (ZMod 3 × ZMod 3) → ZMod 3) ⁻¹'
        (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := fun _ ↦ by simp
  have hap : ((0 : ZMod 3), (0 : ZMod 3)) + (0, 2) = ((0 : ZMod 3), (1 : ZMod 3)) + (0, 1) := by
    decide
  exact absurd (congrArg Prod.snd (hfree (hmem 0) (hmem 1) (hmem 2) hap)) (by decide)

/-- **Sharpness Counterexample (`apSlice` Injectivity Hypothesis)**
(`\label{prop:behrend_preimage_and_wraparound_counterexamples}`). -/
theorem not_threeAPFree_apSlice_wraparound :
    ¬ ThreeAPFree (apSlice (0 : ZMod 3) 1 7 ({0} : Finset (ZMod 3)) : Set ℕ) := by
  intro hfree
  have h0 : 0 ∈ (apSlice (0 : ZMod 3) 1 7 ({0} : Finset (ZMod 3)) : Set ℕ) := by decide
  have h3 : 3 ∈ (apSlice (0 : ZMod 3) 1 7 ({0} : Finset (ZMod 3)) : Set ℕ) := by decide
  have h6 : 6 ∈ (apSlice (0 : ZMod 3) 1 7 ({0} : Finset (ZMod 3)) : Set ℕ) := by decide
  exact absurd (hfree h0 h3 h6 rfl) (by decide)

end ConcreteEvaluationsAndSharpness

end Additive.CosetPigeonhole
