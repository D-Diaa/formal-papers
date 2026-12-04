/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.MappingTorus
public import Mathlib.GroupTheory.Rank

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite Generation and Rank Bounds for Semidirect Products and Mapping Tori

This module establishes finite generation (`Group.FG`) and sharp rank bounds (`Group.rank`) for
external semidirect products `N ⋊[φ] G`, free-by-cyclic groups `FreeByCyclic F ψ`, and presented
group mapping tori `GroupMappingTorus F φ`.

## Main declarations

- `Group.rank_le_one_iff_isCyclic`, `Group.rank_eq_one_iff_isCyclic_and_nontrivial`: cyclic
  characterizations of groups of rank at most `1` and rank equal to `1`.
- `Group.rank_multiplicative_int`: `Group.rank (Multiplicative ℤ) = 1`.
- `SemidirectProduct.closure_inl_union_inr`, `SemidirectProduct.instGroupFG`,
  `SemidirectProduct.rank_le`, `SemidirectProduct.rank_right_le`: finite generation and the
  subadditivity bound `Group.rank (N ⋊[φ] G) ≤ Group.rank N + Group.rank G`, together with the
  retract lower bound `Group.rank G ≤ Group.rank (N ⋊[φ] G)`.
- `FreeByCyclic.instGroupFG`, `FreeByCyclic.rank_le`, `FreeByCyclic.one_le_rank`: finite generation
  and the two-sided bounds `1 ≤ Group.rank (FreeByCyclic F ψ) ≤ Group.rank F + 1`.
- `GroupMappingTorus.instGroupFG`, `GroupMappingTorus.rank_le`, `GroupMappingTorus.one_le_rank`:
  the analogous bounds `1 ≤ Group.rank (GroupMappingTorus F φ) ≤ Group.rank F + 1` for arbitrary
  group endomorphisms `φ : F →* F`.
- `FreeByCyclic.rank_punit_refl`, `FreeByCyclic.rank_multiplicative_int_refl`,
  `FreeByCyclic.exists_rank_lt_rank_add_one`: concrete sharpness and strict-inequality witnesses.
-/

@[expose] public section

section CyclicRank

variable {G : Type*} [Group G]

/-- A finitely generated group has rank at most `1` if and only if it is cyclic. -/
theorem Group.rank_le_one_iff_isCyclic [Group.FG G] : Group.rank G ≤ 1 ↔ IsCyclic G := by
  constructor
  · intro hrank
    obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec G
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hScard.trans_le hrank) with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      have hsub : Subsingleton G := by
        simpa [subsingleton_iff_bot_eq_top] using hSgen
      exact isCyclic_of_subsingleton
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨g, fun x ↦ ?_⟩
      have hx : x ∈ Subgroup.closure ({g} : Set G) := by
        rw [← Finset.coe_singleton, hSgen]
        trivial
      exact Subgroup.mem_zpowers_iff.mp (by simpa [Subgroup.zpowers_eq_closure] using hx)
  · rintro ⟨g, hg⟩
    refine (Group.rank_le (S := {g}) ?_).trans (by simp)
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, eq_top_iff]
    intro x _
    exact Subgroup.mem_zpowers_iff.mpr (hg x)

/-- A finitely generated group has rank equal to `1` if and only if it is cyclic and nontrivial. -/
theorem Group.rank_eq_one_iff_isCyclic_and_nontrivial [Group.FG G] :
    Group.rank G = 1 ↔ IsCyclic G ∧ Nontrivial G := by
  constructor
  · intro h
    refine ⟨Group.rank_le_one_iff_isCyclic.mp h.le, ?_⟩
    rw [← not_subsingleton_iff_nontrivial, ← Group.rank_eq_zero_iff]
    omega
  · rintro ⟨hcyc, hnt⟩
    have hle : Group.rank G ≤ 1 := Group.rank_le_one_iff_isCyclic.mpr hcyc
    have hpos : 0 < Group.rank G := Group.rank_pos G
    omega

/-- The infinite cyclic group `Multiplicative ℤ` has rank `1`. -/
@[simp]
theorem Group.rank_multiplicative_int : Group.rank (Multiplicative ℤ) = 1 :=
  Group.rank_eq_one_iff_isCyclic_and_nontrivial.mpr ⟨inferInstance, inferInstance⟩

end CyclicRank

section SemidirectProductRank

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- If `S ⊆ N` generates `N` and `T ⊆ G` generates `G`, then `inl '' S ∪ inr '' T` generates
`N ⋊[φ] G`. -/
theorem closure_inl_union_inr {S : Set N} {T : Set G}
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    Subgroup.closure ((inl (φ := φ) '' S) ∪ (inr (φ := φ) '' T)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← inl_left_mul_inr_right x]
  refine Subgroup.mul_mem _ ?_ ?_
  · have hleft : x.left ∈ Subgroup.closure S := by rw [hS]; trivial
    have hmap : inl (φ := φ) x.left ∈ (Subgroup.closure S).map (inl (φ := φ)) :=
      Subgroup.mem_map_of_mem _ hleft
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono Set.subset_union_left hmap
  · have hright : x.right ∈ Subgroup.closure T := by rw [hT]; trivial
    have hmap : inr (φ := φ) x.right ∈ (Subgroup.closure T).map (inr (φ := φ)) :=
      Subgroup.mem_map_of_mem _ hright
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono Set.subset_union_right hmap

/-- The external semidirect product of two finitely generated groups is finitely generated. -/
instance instGroupFG [Group.FG N] [Group.FG G] : Group.FG (N ⋊[φ] G) := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG N
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG G
  refine Group.isMulFG_iff.mpr ⟨S.image (inl (φ := φ)) ∪ T.image (inr (φ := φ)), ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
  exact closure_inl_union_inr hS hT

/-- Subadditivity of group rank for external semidirect products:
`Group.rank (N ⋊[φ] G) ≤ Group.rank N + Group.rank G`. -/
theorem rank_le [Group.FG N] [Group.FG G] :
    Group.rank (N ⋊[φ] G) ≤ Group.rank N + Group.rank G := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec N
  obtain ⟨T, hTcard, hTgen⟩ := Group.rank_spec G
  have hgen :
      Subgroup.closure ((S.image (inl (φ := φ)) ∪ T.image (inr (φ := φ)) : Finset (N ⋊[φ] G)) :
        Set (N ⋊[φ] G)) = ⊤ := by
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
    exact closure_inl_union_inr hSgen hTgen
  calc
    Group.rank (N ⋊[φ] G) ≤ (S.image (inl (φ := φ)) ∪ T.image (inr (φ := φ))).card :=
      Group.rank_le hgen
    _ ≤ (S.image (inl (φ := φ))).card + (T.image (inr (φ := φ))).card :=
      Finset.card_union_le _ _
    _ ≤ S.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Group.rank N + Group.rank G := by rw [hScard, hTcard]

/-- The quotient factor `G` of a semidirect product `N ⋊[φ] G` has rank at most that of
`N ⋊[φ] G`. -/
theorem rank_right_le [Group.FG N] [Group.FG G] :
    Group.rank G ≤ Group.rank (N ⋊[φ] G) :=
  Group.rank_le_of_surjective (rightHom (φ := φ)) rightHom_surjective

end SemidirectProduct

end SemidirectProductRank

section FreeByCyclicAndMappingTorusRank

variable {F : Type*} [Group F]

namespace FreeByCyclic

/-- The free-by-cyclic semidirect product `FreeByCyclic F ψ` is finitely generated whenever `F`
is finitely generated. -/
instance instGroupFG [Group.FG F] (ψ : F ≃* F) : Group.FG (FreeByCyclic F ψ) :=
  SemidirectProduct.instGroupFG

/-- Rank upper bound for `FreeByCyclic F ψ`:
`Group.rank (FreeByCyclic F ψ) ≤ Group.rank F + 1`. -/
theorem rank_le [Group.FG F] (ψ : F ≃* F) :
    Group.rank (FreeByCyclic F ψ) ≤ Group.rank F + 1 := by
  simpa only [Group.rank_multiplicative_int] using
    (SemidirectProduct.rank_le (N := F) (G := Multiplicative ℤ) (φ := zpowersHom (MulAut F) ψ⁻¹))

/-- Every finitely generated `FreeByCyclic F ψ` has rank at least `1`, since it is nontrivial
(or equivalently, retracts onto `Multiplicative ℤ`). -/
theorem one_le_rank [Group.FG F] (ψ : F ≃* F) :
    1 ≤ Group.rank (FreeByCyclic F ψ) :=
  Group.rank_pos (FreeByCyclic F ψ)

end FreeByCyclic

namespace GroupMappingTorus

/-- If `S ⊆ F` generates `F`, then `inl φ '' S ∪ {t φ}` generates `GroupMappingTorus F φ`. -/
theorem closure_inl_insert_t (φ : F →* F) {S : Set F} (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (insert (t φ) (inl φ '' S)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine QuotientGroup.induction_on x fun w ↦ ?_
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · exact Subgroup.one_mem _
  · rintro (f | ⟨⟩)
    · have hf : f ∈ Subgroup.closure S := by rw [hS]; trivial
      have hmap : inl φ f ∈ (Subgroup.closure S).map (inl φ) := Subgroup.mem_map_of_mem _ hf
      rw [MonoidHom.map_closure] at hmap
      exact Subgroup.closure_mono (Set.subset_insert _ _) hmap
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · intro a ha
    rw [QuotientGroup.mk_inv]
    exact Subgroup.inv_mem _ ha
  · intro a b ha hb
    rw [QuotientGroup.mk_mul]
    exact Subgroup.mul_mem _ ha hb

/-- The presented mapping torus `GroupMappingTorus F φ` of an endomorphism of a finitely generated
group is finitely generated. -/
instance instGroupFG [Group.FG F] (φ : F →* F) : Group.FG (GroupMappingTorus F φ) := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG F
  refine Group.isMulFG_iff.mpr ⟨insert (t φ) (S.image (inl φ)), ?_⟩
  rw [Finset.coe_insert, Finset.coe_image]
  exact closure_inl_insert_t φ hS

/-- Rank upper bound for `GroupMappingTorus F φ`:
`Group.rank (GroupMappingTorus F φ) ≤ Group.rank F + 1`. -/
theorem rank_le [Group.FG F] (φ : F →* F) :
    Group.rank (GroupMappingTorus F φ) ≤ Group.rank F + 1 := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec F
  have hgen :
      Subgroup.closure ((insert (t φ) (S.image (inl φ)) : Finset (GroupMappingTorus F φ)) :
        Set (GroupMappingTorus F φ)) = ⊤ := by
    rw [Finset.coe_insert, Finset.coe_image]
    exact closure_inl_insert_t φ hSgen
  calc
    Group.rank (GroupMappingTorus F φ) ≤ (insert (t φ) (S.image (inl φ))).card :=
      Group.rank_le hgen
    _ ≤ (S.image (inl φ)).card + 1 := Finset.card_insert_le _ _
    _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = Group.rank F + 1 := by rw [hScard]

/-- Every finitely generated `GroupMappingTorus F φ` has rank at least `1`. -/
theorem one_le_rank [Group.FG F] (φ : F →* F) :
    1 ≤ Group.rank (GroupMappingTorus F φ) :=
  Group.rank_pos (GroupMappingTorus F φ)

end GroupMappingTorus

end FreeByCyclicAndMappingTorusRank

section SharpnessWitnesses

private theorem not_isCyclic_multiplicative_zmod_two_prod :
    ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
  rintro ⟨g, hg⟩
  have hsq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ (2 : ℕ) = 1 := fun x ↦ by
    rcases Multiplicative.ofAdd.surjective x with ⟨⟨a, b⟩, rfl⟩
    rw [← ofAdd_nsmul]
    change Multiplicative.ofAdd ((2 : ℕ) • a, (2 : ℕ) • b) = Multiplicative.ofAdd (0, 0)
    congr 1
    ext <;> fin_cases a <;> fin_cases b <;> decide
  have hmem : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x = 1 ∨ x = g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    dsimp only
    have hmod : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have hpow : g ^ k = g ^ (k % 2) := by
      conv_lhs => rw [hmod, zpow_add, zpow_mul]
      have hg2 : g ^ (2 : ℤ) = 1 := by simpa using hsq g
      rw [hg2, one_zpow, one_mul]
    rw [hpow]
    have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  have h10 : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ≠ 1 := by decide
  have h01 : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ≠ 1 := by decide
  have hne : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ≠
      Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) := by decide
  rcases hmem (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) with h | h1
  · exact h10 h
  · rcases hmem (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) with h | h2
    · exact h01 h
    · exact hne (h1.trans h2.symm)

private theorem two_le_rank_multiplicative_zmod_two_prod :
    2 ≤ Group.rank (Multiplicative (ZMod 2 × ZMod 2)) := by
  by_contra hlt
  have hle : Group.rank (Multiplicative (ZMod 2 × ZMod 2)) ≤ 1 := by omega
  exact not_isCyclic_multiplicative_zmod_two_prod (Group.rank_le_one_iff_isCyclic.mp hle)

namespace FreeByCyclic

/-- Sharpness of `FreeByCyclic.one_le_rank` and `FreeByCyclic.rank_le` at fiber rank `0`:
`FreeByCyclic PUnit (MulEquiv.refl _)` has rank `1`. -/
@[simp]
theorem rank_punit_refl :
    Group.rank (FreeByCyclic PUnit (MulEquiv.refl PUnit)) = 1 := by
  have hle : Group.rank (FreeByCyclic PUnit (MulEquiv.refl PUnit)) ≤ 1 := by
    simpa only [Group.rank_eq_zero PUnit, zero_add] using rank_le (MulEquiv.refl PUnit)
  have hge : 1 ≤ Group.rank (FreeByCyclic PUnit (MulEquiv.refl PUnit)) :=
    one_le_rank (MulEquiv.refl PUnit)
  omega

/-- Sharpness of `FreeByCyclic.rank_le` at fiber rank `1`:
`FreeByCyclic (Multiplicative ℤ) (MulEquiv.refl _)` (isomorphic to `ℤ²`) has rank `2`. -/
@[simp]
theorem rank_multiplicative_int_refl :
    Group.rank (FreeByCyclic (Multiplicative ℤ) (MulEquiv.refl (Multiplicative ℤ))) = 2 := by
  have hle :
      Group.rank (FreeByCyclic (Multiplicative ℤ) (MulEquiv.refl (Multiplicative ℤ))) ≤ 2 := by
    simpa only [Group.rank_multiplicative_int] using
      rank_le (MulEquiv.refl (Multiplicative ℤ))
  let toZMod :
      FreeByCyclic (Multiplicative ℤ) (MulEquiv.refl (Multiplicative ℤ)) →*
        Multiplicative (ZMod 2 × ZMod 2) :=
    SemidirectProduct.lift
      { toFun := fun a ↦
          Multiplicative.ofAdd (((Multiplicative.toAdd a : ℤ) : ZMod 2), (0 : ZMod 2))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          rw [← ofAdd_add]
          congr 1
          ext <;> simp }
      { toFun := fun b ↦
          Multiplicative.ofAdd ((0 : ZMod 2), ((Multiplicative.toAdd b : ℤ) : ZMod 2))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          rw [← ofAdd_add]
          congr 1
          ext <;> simp }
      (fun g ↦ MonoidHom.ext fun a ↦ by
        have htriv :
            zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.refl (Multiplicative ℤ))⁻¹ g = 1 := by
          obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
          have h1 : (MulEquiv.refl (Multiplicative ℤ) : MulAut (Multiplicative ℤ)) = 1 := rfl
          rw [zpowersHom_apply, h1, inv_one, one_zpow]
        simp [htriv])
  have hsurj : Function.Surjective toZMod := by
    intro y
    rcases Multiplicative.ofAdd.surjective y with ⟨⟨a, b⟩, rfl⟩
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (a.val : ℤ)) *
      SemidirectProduct.inr (Multiplicative.ofAdd (b.val : ℤ)), ?_⟩
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    change Multiplicative.ofAdd (((a.val : ℤ) : ZMod 2), (0 : ZMod 2)) *
        Multiplicative.ofAdd ((0 : ZMod 2), ((b.val : ℤ) : ZMod 2)) =
      Multiplicative.ofAdd (a, b)
    rw [← ofAdd_add]
    congr 1
    ext <;> simp
  have hge :
      2 ≤ Group.rank (FreeByCyclic (Multiplicative ℤ) (MulEquiv.refl (Multiplicative ℤ))) :=
    two_le_rank_multiplicative_zmod_two_prod.trans
      (Group.rank_le_of_surjective toZMod hsurj)
  omega

/-- Strict-inequality witness showing `FreeByCyclic.rank_le` can be strict: the Fibonacci
automorphism `(a, b) ↦ (b, a + b)` on `Multiplicative (ℤ × ℤ)` yields a free-by-cyclic group of
rank `2 < 3 = Group.rank (Multiplicative (ℤ × ℤ)) + 1`. -/
theorem exists_rank_lt_rank_add_one :
    ∃ ψ : Multiplicative (ℤ × ℤ) ≃* Multiplicative (ℤ × ℤ),
      Group.rank (Multiplicative (ℤ × ℤ)) = 2 ∧
        Group.rank (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) = 2 := by
  let ψ : Multiplicative (ℤ × ℤ) ≃* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x ↦
        let p := Multiplicative.toAdd x
        Multiplicative.ofAdd (p.2, p.1 + p.2)
      invFun := fun y ↦
        let q := Multiplicative.toAdd y
        Multiplicative.ofAdd (q.2 - q.1, q.1)
      left_inv := fun x ↦ by
        rcases Multiplicative.ofAdd.surjective x with ⟨⟨a, b⟩, rfl⟩
        simp
      right_inv := fun y ↦ by
        rcases Multiplicative.ofAdd.surjective y with ⟨⟨a, b⟩, rfl⟩
        simp
      map_mul' := fun x y ↦ by
        rcases Multiplicative.ofAdd.surjective x with ⟨⟨a₁, b₁⟩, rfl⟩
        rcases Multiplicative.ofAdd.surjective y with ⟨⟨a₂, b₂⟩, rfl⟩
        change Multiplicative.ofAdd (b₁ + b₂, (a₁ + a₂) + (b₁ + b₂)) =
          Multiplicative.ofAdd (b₁, a₁ + b₁) * Multiplicative.ofAdd (b₂, a₂ + b₂)
        rw [← ofAdd_add]
        congr 1
        ext
        · dsimp only [Prod.fst_add]
        · dsimp only [Prod.snd_add]; ring }
  have hF_le : Group.rank (Multiplicative (ℤ × ℤ)) ≤ 2 := by
    have hgen : Subgroup.closure
        (({Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))} :
          Finset (Multiplicative (ℤ × ℤ))) : Set (Multiplicative (ℤ × ℤ))) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases Multiplicative.ofAdd.surjective x with ⟨⟨a, b⟩, rfl⟩
      have hdecomp : Multiplicative.ofAdd (a, b) =
          Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ a *
            Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ b := by
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        congr 1
        ext <;> simp
      rw [hdecomp]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)
    exact (Group.rank_le hgen).trans (Finset.card_le_two)
  have hF_surj : Function.Surjective
      ({ toFun := fun x : Multiplicative (ℤ × ℤ) ↦
          let p := Multiplicative.toAdd x
          Multiplicative.ofAdd ((p.1 : ZMod 2), (p.2 : ZMod 2))
         map_one' := by simp
         map_mul' := fun x y ↦ by
           rcases Multiplicative.ofAdd.surjective x with ⟨⟨a₁, b₁⟩, rfl⟩
           rcases Multiplicative.ofAdd.surjective y with ⟨⟨a₂, b₂⟩, rfl⟩
           change Multiplicative.ofAdd (((a₁ + a₂ : ℤ) : ZMod 2), ((b₁ + b₂ : ℤ) : ZMod 2)) =
             Multiplicative.ofAdd ((a₁ : ZMod 2), (b₁ : ZMod 2)) *
               Multiplicative.ofAdd ((a₂ : ZMod 2), (b₂ : ZMod 2))
           rw [← ofAdd_add]
           congr 1
           ext <;> simp } : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod 2 × ZMod 2)) := by
    intro y
    rcases Multiplicative.ofAdd.surjective y with ⟨⟨a, b⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd ((a.val : ℤ), (b.val : ℤ)), ?_⟩
    change Multiplicative.ofAdd (((a.val : ℤ) : ZMod 2), ((b.val : ℤ) : ZMod 2)) = _
    congr 1
    ext <;> simp
  have hF_ge : 2 ≤ Group.rank (Multiplicative (ℤ × ℤ)) :=
    two_le_rank_multiplicative_zmod_two_prod.trans (Group.rank_le_of_surjective _ hF_surj)
  have hF_eq : Group.rank (Multiplicative (ℤ × ℤ)) = 2 := by omega
  have hG_le : Group.rank (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) ≤ 2 := by
    let e₁ : FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ :=
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
    let S : Finset (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) := {e₁, t ψ}
    have hgen : Subgroup.closure (S : Set (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [← eq_inl_mul_t_zpow ψ x]
      have he₁ : e₁ ∈ Subgroup.closure (S : Set _) := Subgroup.subset_closure (by simp [S])
      have ht : t ψ ∈ Subgroup.closure (S : Set _) := Subgroup.subset_closure (by simp [S])
      have he₂ :
          (SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) :
            FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) ∈ Subgroup.closure (S : Set _) := by
        have hconj := t_inv_mul_inl_mul_t ψ (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
        have hψ : ψ (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) =
            Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) := by
          simp [ψ]
        rw [hψ] at hconj
        rw [← hconj]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) he₁) ht
      rcases Multiplicative.ofAdd.surjective x.left with ⟨⟨a, b⟩, hleft⟩
      have hxl : (SemidirectProduct.inl x.left : FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) =
          e₁ ^ a *
            (SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) :
              FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) ^ b := by
        rw [← hleft]
        dsimp only [e₁]
        rw [← map_zpow (SemidirectProduct.inl (φ := zpowersHom (MulAut _) ψ⁻¹)),
          ← map_zpow (SemidirectProduct.inl (φ := zpowersHom (MulAut _) ψ⁻¹)),
          ← map_mul (SemidirectProduct.inl (φ := zpowersHom (MulAut _) ψ⁻¹))]
        congr 1
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        congr 1
        ext <;> simp
      refine Subgroup.mul_mem _ ?_ (Subgroup.zpow_mem _ ht _)
      rw [hxl]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ he₁ a) (Subgroup.zpow_mem _ he₂ b)
    exact (Group.rank_le hgen).trans Finset.card_le_two
  have hG_ge : 2 ≤ Group.rank (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) := by
    by_contra hlt
    obtain ⟨g, hg⟩ := Group.rank_le_one_iff_isCyclic.mp (by omega :
      Group.rank (FreeByCyclic (Multiplicative (ℤ × ℤ)) ψ) ≤ 1)
    obtain ⟨m, hm⟩ := hg (SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))
    obtain ⟨n, hn⟩ := hg (t ψ)
    have hmul :
        (t ψ)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) * t ψ =
          SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
      rw [← hm, ← hn, ← zpow_neg, ← zpow_add, ← zpow_add, neg_add_eq_sub, sub_add_cancel]
    rw [t_inv_mul_inl_mul_t] at hmul
    have hψ : ψ (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) =
        Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) :=
      SemidirectProduct.inl_injective hmul
    have h01 : ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) := by
      have := congrArg Multiplicative.toAdd hψ
      simp [ψ] at this
    exact zero_ne_one (congrArg Prod.fst h01)
  exact ⟨ψ, hF_eq, by omega⟩

end FreeByCyclic

end SharpnessWitnesses
