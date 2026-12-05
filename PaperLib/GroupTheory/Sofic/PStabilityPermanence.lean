/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sofic.PStability
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.Sofic.Permanence
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Glebsky–Rivera Finite P-Stability, Free-Product Permanence, and Solvable Counterexample

This module continues `PaperLib.GroupTheory.Sofic.PStability`, establishing unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Glebsky–Rivera linear and uniform P-stability of finite groups**: every finite group `G` is
   linearly P-stable with respect to its multiplication-table presentation on `FreeGroup G`, and
   hence linearly P-stable and P-stable.
2. **Free-product permanence**: binary and finite indexed free products preserve linear P-stability
   and (for finitely generated factors) P-stability.
3. **Philip Hall's finitely generated three-step solvable non-P-stable witness**: every sofic group
   that is not residually finite fails to be P-stable, and Philip Hall's finitely generated
   three-step solvable group quotient furnishes a finitely generated solvable (hence sofic)
   non-P-stable group.

## Main results

- `Group.isLinearlyPStableWith_finite_mulTable`, `Group.isLinearlyPStable_of_finite`,
  `Group.isPStable_of_finite`: Glebsky–Rivera linear P-stability and P-stability of finite groups.
- `Group.isLinearlyPStable_coprod`, `Group.isPStable_coprod`, `Group.isLinearlyPStable_coprodI`,
  `Group.isPStable_coprodI`: binary and finite indexed free-product permanence.
- `Group.not_isPStable_of_isSofic_not_residuallyFinite`,
  `Group.exists_fg_isSolvable_isSofic_not_isPStable`: non-P-stability of non-residually-finite
  sofic groups and Philip Hall's three-step solvable witness.

## References

* L. Glebsky and L. M. Rivera, *Almost solutions of equations in permutations*, Taiwanese J. Math.
  **13** (2009), no. 2A, 493–500.
* G. Arzhantseva and L. Păunescu, *Linear sofic groups and stability*, J. Funct. Anal. **269**
  (2015), no. 3, 745–763.
* O. Becker, A. Lubotzky, and A. Thom, *Stability and invariant random subgroups*, Invent. Math.
  (2019).
* P. Hall, *On the finiteness of certain soluble groups*, Proc. London Math. Soc. (1959).

## Tags

sofic groups, permutation stability, Glebsky-Rivera, free products, Philip Hall group
-/

public section

namespace Group

open Equiv.Perm Monoid

section FreeFiniteAndFreeProduct

/-- Glebsky–Rivera linear P-stability of every finite group `G` with respect to its
multiplication-table presentation on `FreeGroup G`. -/
theorem isLinearlyPStableWith_finite_mulTable (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    IsLinearlyPStableWith (FreeGroup.lift (id : G → G))
      ((Finset.univ ×ˢ Finset.univ).image fun p : G × G ↦
        FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹) := by
  classical
  let π : FreeGroup G →* G := FreeGroup.lift (id : G → G)
  let R : Finset (FreeGroup G) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : G × G ↦
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  -- Step 1: verify that the multiplication-table relators `R` normally generate `ker π`.
  have hπ : Function.Surjective π := fun g ↦ ⟨FreeGroup.of g, by simp [π]⟩
  have hR_sub : Subgroup.normalClosure (R : Set (FreeGroup G)) ≤ MonoidHom.ker π := by
    refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
    rw [Finset.mem_coe, Finset.mem_image] at hr
    rcases hr with ⟨⟨g, h⟩, _, rfl⟩
    simp [π]
  have hker_sub : MonoidHom.ker π ≤ Subgroup.normalClosure (R : Set (FreeGroup G)) := by
    let N := Subgroup.normalClosure (R : Set (FreeGroup G))
    let q : FreeGroup G →* FreeGroup G ⧸ N := QuotientGroup.mk' N
    have hmul_q : ∀ g h : G,
        q (FreeGroup.of (g * h)) = q (FreeGroup.of g) * q (FreeGroup.of h) := by
      intro g h
      have hmem : FreeGroup.of g * FreeGroup.of h * (FreeGroup.of (g * h))⁻¹ ∈ N := by
        refine Subgroup.subset_normalClosure ?_
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨(g, h), Finset.mem_univ _, rfl⟩
      have heq := (QuotientGroup.eq_one_iff _).mpr hmem
      change q (FreeGroup.of g * FreeGroup.of h * (FreeGroup.of (g * h))⁻¹) = 1 at heq
      simp only [map_mul, map_inv] at heq
      exact (eq_of_mul_inv_eq_one heq).symm
    have hone_q : q (FreeGroup.of 1) = 1 := by
      have h11 := hmul_q 1 1
      rw [mul_one] at h11
      exact mul_left_cancel (a := q (FreeGroup.of 1)) (by simpa using h11)
    have hinv_q : ∀ g : G, q (FreeGroup.of g⁻¹) = (q (FreeGroup.of g))⁻¹ := by
      intro g
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul_q, inv_mul_cancel, hone_q]
    have hword_q : ∀ w : FreeGroup G, q w = q (FreeGroup.of (π w)) := by
      intro w
      refine FreeGroup.induction_on w (by simp [hone_q]) (fun g ↦ by simp [π])
        (fun g _ ↦ by simp [π, hinv_q]) (fun u v hu hv ↦ by simp [hu, hv, hmul_q])
    intro w hw
    rw [MonoidHom.mem_ker] at hw
    have hqw : q w = 1 := by rw [hword_q w, hw, hone_q]
    exact (QuotientGroup.eq_one_iff w).mp hqw
  have hcardG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hC : 0 <
      (1 + (Fintype.card G : ℝ)) * ((Fintype.card G : ℝ) * (1 + (Fintype.card G : ℝ))) := by
    positivity
  let C : ℝ := (1 + (Fintype.card G : ℝ)) * ((Fintype.card G : ℝ) * (1 + (Fintype.card G : ℝ)))
  refine ⟨hπ, le_antisymm hR_sub hker_sub, C, hC, fun X _ ρ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hempty | hne
  · refine ⟨1, ?_⟩
    simp [normHammingDist_of_isEmpty, relatorDefect_of_isEmpty]
  · -- Step 2: define `X₀` (associative points) and `X₁` (`G`-stable core) and bound `|X \ X₁|`.
    let f : G → Equiv.Perm X := fun g ↦ ρ (FreeGroup.of g)
    let X₀ : Finset X := Finset.univ.filter fun x : X ↦ ∀ g h : G, f g (f h x) = f (g * h) x
    let X₁ : Finset X := X₀.filter fun x : X ↦ ∀ k : G, f k x ∈ X₀
    have hcard_X₀ : ((Finset.univ \ X₀).card : ℝ) ≤
        (1 + (Fintype.card G : ℝ)) * (Fintype.card X : ℝ) * relatorDefect R ρ := by
      have hsub : Finset.univ \ X₀ ⊆ (Finset.univ ×ˢ Finset.univ).biUnion fun p : G × G ↦
          Finset.univ.filter fun x : X ↦ f p.1 (f p.2 x) ≠ f (p.1 * p.2) x := by
        intro x hx
        simp only [X₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_forall] at hx
        rcases hx with ⟨g, h, hgh⟩
        rw [Finset.mem_biUnion]
        exact ⟨(g, h), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgh⟩⟩
      have hcard_pair : ∀ p : G × G,
          ((Finset.univ.filter fun x : X ↦ f p.1 (f p.2 x) ≠ f (p.1 * p.2) x).card : ℝ) ≤
            (Fintype.card X : ℝ) * (ρ (FreeGroup.of p.1 * FreeGroup.of p.2 *
              (FreeGroup.of (p.1 * p.2))⁻¹)).normHammingDist 1 := by
        intro p
        have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
        rw [normHammingDist_eq_filter_card_div, mul_div_cancel₀ _ hXpos.ne']
        norm_cast
        refine le_of_eq (Finset.card_bij (fun x _ ↦ f (p.1 * p.2) x) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ (f (p.1 * p.2)).injective h) ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv,
            Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, id_eq] at hx ⊢
          rw [Equiv.symm_apply_apply]
          exact hx
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv,
            Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, id_eq] at hy
          refine ⟨(f (p.1 * p.2))⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Equiv.apply_symm_apply _ _⟩
          dsimp only [f]
          simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
          exact hy
      let rel : G × G → FreeGroup G := fun p ↦
        FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
      have hrel_mem : ∀ p : G × G, rel p ∈ R := fun p ↦
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      have hrel_inj : Set.InjOn rel (((Finset.univ.erase (1 : G)) ×ˢ Finset.univ : Finset (G × G)) :
          Set (G × G)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.coe_product, Finset.coe_erase, Finset.coe_univ, Set.mem_prod,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, and_true] at hp₁ hp₂
        have hw1 : (rel p₁).toWord = [(p₁.1, true), (p₁.2, true), (p₁.1 * p₁.2, false)] := by
          have hne1 : p₁.2 ≠ p₁.1 * p₁.2 := fun h ↦ hp₁ (mul_eq_right.mp h.symm)
          change (FreeGroup.mk [(p₁.1, true), (p₁.2, true), (p₁.1 * p₁.2, false)]).toWord = _
          rw [FreeGroup.toWord_mk]
          simp [FreeGroup.reduce, hne1]
        have hw2 : (rel p₂).toWord = [(p₂.1, true), (p₂.2, true), (p₂.1 * p₂.2, false)] := by
          have hne2 : p₂.2 ≠ p₂.1 * p₂.2 := fun h ↦ hp₂ (mul_eq_right.mp h.symm)
          change (FreeGroup.mk [(p₂.1, true), (p₂.2, true), (p₂.1 * p₂.2, false)]).toWord = _
          rw [FreeGroup.toWord_mk]
          simp [FreeGroup.reduce, hne2]
        have hwords := hw1.symm.trans ((congrArg FreeGroup.toWord heq).trans hw2)
        injection hwords with h1 hrest
        injection hrest with h2 _
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1
      have hsum_ne1 : ∑ p ∈ (Finset.univ.erase (1 : G)) ×ˢ Finset.univ,
            (ρ (rel p)).normHammingDist 1 ≤ relatorDefect R ρ := by
        have himg : ∑ r ∈ ((Finset.univ.erase (1 : G)) ×ˢ Finset.univ).image rel,
              (ρ r).normHammingDist 1 =
            ∑ p ∈ (Finset.univ.erase (1 : G)) ×ˢ Finset.univ,
              (ρ (rel p)).normHammingDist 1 := Finset.sum_image hrel_inj
        rw [relatorDefect_def, ← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
            exact hrel_mem p)
          fun _ _ _ ↦ normHammingDist_nonneg _ _
      have hsum_eq1 : ∑ h : G, (ρ (rel (1, h))).normHammingDist 1 ≤
          (Fintype.card G : ℝ) * relatorDefect R ρ := by
        have hrel1 : ∀ h : G, rel (1, h) = FreeGroup.of (1 : G) := fun h ↦ by
          simp [rel, mul_assoc]
        calc ∑ h : G, (ρ (rel (1, h))).normHammingDist 1
          _ = ∑ _h : G, (ρ (FreeGroup.of (1 : G))).normHammingDist 1 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [hrel1 h]
          _ = (Fintype.card G : ℝ) * (ρ (FreeGroup.of (1 : G))).normHammingDist 1 := by
            simp
          _ ≤ (Fintype.card G : ℝ) * relatorDefect R ρ := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [← hrel1 1]
            exact Finset.single_le_sum (fun r _ ↦ normHammingDist_nonneg (ρ r) 1) (hrel_mem (1, 1))
      have hsum_all : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (G × G)),
            (ρ (rel p)).normHammingDist 1 ≤ (1 + (Fintype.card G : ℝ)) * relatorDefect R ρ := by
        rw [Finset.sum_product, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
        have htail : ∑ g ∈ Finset.univ.erase (1 : G), ∑ h : G, (ρ (rel (g, h))).normHammingDist 1 =
            ∑ p ∈ (Finset.univ.erase (1 : G)) ×ˢ Finset.univ,
              (ρ (rel p)).normHammingDist 1 := by
          rw [Finset.sum_product]
        rw [htail]
        linarith
      calc ((Finset.univ \ X₀).card : ℝ)
        _ ≤ (((Finset.univ ×ˢ Finset.univ).biUnion fun p : G × G ↦
              Finset.univ.filter fun x : X ↦ f p.1 (f p.2 x) ≠ f (p.1 * p.2) x).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (G × G)),
              ((Finset.univ.filter fun x : X ↦ f p.1 (f p.2 x) ≠ f (p.1 * p.2) x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (G × G)),
              (Fintype.card X : ℝ) * (ρ (rel p)).normHammingDist 1 :=
          Finset.sum_le_sum fun p _ ↦ hcard_pair p
        _ = (Fintype.card X : ℝ) * ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (G × G)),
              (ρ (rel p)).normHammingDist 1 := by
          rw [Finset.mul_sum]
        _ ≤ (Fintype.card X : ℝ) * ((1 + (Fintype.card G : ℝ)) * relatorDefect R ρ) :=
          mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
        _ = (1 + (Fintype.card G : ℝ)) * (Fintype.card X : ℝ) * relatorDefect R ρ := by ring
    have hcard_X₁ : ((Finset.univ \ X₁).card : ℝ) ≤
        (1 + (Fintype.card G : ℝ)) * ((Finset.univ \ X₀).card : ℝ) := by
      have hsub₁ : Finset.univ \ X₁ ⊆ (Finset.univ \ X₀) ∪
          Finset.univ.biUnion fun k : G ↦
            Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀ := by
        intro x hx
        simp only [X₁, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        by_cases hx₀ : x ∈ X₀
        · rw [Finset.mem_union]
          refine .inr (Finset.mem_biUnion.mpr ?_)
          have hnotk : ¬ ∀ k : G, f k x ∈ X₀ := fun hall ↦ hx ⟨hx₀, hall⟩
          push Not at hnotk
          rcases hnotk with ⟨k, hk⟩
          exact ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩⟩
        · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx₀⟩))
      have hcard_shift : ∀ k : G,
          (Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀).card =
            (Finset.univ \ X₀).card := by
        intro k
        refine Finset.card_bij (fun x _ ↦ f k x)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ (f k).injective h)
          (fun y hy ↦ ⟨(f k)⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              dsimp only [f]
              simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
              exact (Finset.mem_sdiff.mp hy).2⟩⟩,
            Equiv.apply_symm_apply _ _⟩)
      calc ((Finset.univ \ X₁).card : ℝ)
        _ ≤ (((Finset.univ \ X₀) ∪ Finset.univ.biUnion fun k : G ↦
              Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub₁)
        _ ≤ ((Finset.univ \ X₀).card : ℝ) +
              ∑ k : G, ((Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀).card : ℝ) := by
          have h1 := Finset.card_union_le (Finset.univ \ X₀)
            (Finset.univ.biUnion fun k : G ↦
              Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀)
          have h2 : (Finset.univ.biUnion fun k : G ↦
              Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀).card ≤
              ∑ k : G, (Finset.univ.filter fun x : X ↦ f k x ∈ Finset.univ \ X₀).card :=
            Finset.card_biUnion_le
          exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
        _ = (1 + (Fintype.card G : ℝ)) * ((Finset.univ \ X₀).card : ℝ) := by
          simp only [hcard_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    -- Step 3: construct the `G`-invariant subset `U` (`X₁ ⊆ U ⊆ X₀`) and homomorphism `ρ'`.
    let U : Finset X := X₁.biUnion fun x : X ↦ Finset.univ.image fun g : G ↦ f g x
    have hX₁_sub_U : X₁ ⊆ U := by
      intro x hx
      have hx₀ : x ∈ X₀ := (Finset.mem_filter.mp hx).1
      have h11 : f 1 (f 1 x) = f 1 x := by
        simpa only [mul_one] using (Finset.mem_filter.mp hx₀).2 1 1
      have hf1 : f 1 x = x := (f 1).injective h11
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hf1⟩⟩
    have hU_sub_X₀ : U ⊆ X₀ := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx₁, hyx⟩
      rcases Finset.mem_image.mp hyx with ⟨k, _, rfl⟩
      exact (Finset.mem_filter.mp hx₁).2 k
    have hU_inv : ∀ a : G, ∀ y ∈ U, f a y ∈ U := by
      intro a y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx₁, hyx⟩
      rcases Finset.mem_image.mp hyx with ⟨k, _, rfl⟩
      have hx₀ : x ∈ X₀ := (Finset.mem_filter.mp hx₁).1
      have hak : f a (f k x) = f (a * k) x := (Finset.mem_filter.mp hx₀).2 a k
      exact Finset.mem_biUnion.mpr
        ⟨x, hx₁, Finset.mem_image.mpr ⟨a * k, Finset.mem_univ _, hak.symm⟩⟩
    let permOf : G → Equiv.Perm X := fun a ↦
      Equiv.ofBijective (fun x : X ↦ if x ∈ U then f a x else x)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
          by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
          · simp only [hx, hy, ↓reduceIte] at hxy
            exact (f a).injective hxy
          · simp only [hx, hy, ↓reduceIte] at hxy
            exact absurd (hxy ▸ hU_inv a x hx) hy
          · simp only [hx, hy, ↓reduceIte] at hxy
            exact absurd (hxy.symm ▸ hU_inv a y hy) hx
          · simpa only [hx, hy, ↓reduceIte] using hxy, rfl⟩)
    let ρ' : G →* Equiv.Perm X :=
      { toFun := permOf
        map_one' := by
          ext x
          change (if x ∈ U then f 1 x else x) = x
          split_ifs with hx
          · have hx₀ : x ∈ X₀ := hU_sub_X₀ hx
            have h11 : f 1 (f 1 x) = f 1 x := by
              simpa only [mul_one] using (Finset.mem_filter.mp hx₀).2 1 1
            exact (f 1).injective h11
          · rfl
        map_mul' := fun a b ↦ by
          ext x
          change (if x ∈ U then f (a * b) x else x) =
            (if (if x ∈ U then f b x else x) ∈ U then f a (if x ∈ U then f b x else x) else
              (if x ∈ U then f b x else x))
          split_ifs with hx hbx
          · exact ((Finset.mem_filter.mp (hU_sub_X₀ hx)).2 a b).symm
          · exact absurd (hU_inv b x hx) hbx
          · rfl }
    refine ⟨ρ', ?_⟩
    have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have hdist_a : ∀ a : G, (f a).normHammingDist (ρ' a) ≤
        ((Finset.univ \ X₁).card : ℝ) / (Fintype.card X : ℝ) := by
      intro a
      rw [normHammingDist_eq_filter_card_div]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_))
        (Nat.cast_nonneg _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx₁ ↦ hx ?_⟩
      have hxU : x ∈ U := hX₁_sub_U hx₁
      change f a x = (if x ∈ U then f a x else x)
      simp [hxU]
    calc ∑ a : G, (ρ (FreeGroup.of a)).normHammingDist (ρ' (π (FreeGroup.of a)))
      _ = ∑ a : G, (f a).normHammingDist (ρ' a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [f, π]
      _ ≤ ∑ _a : G, (((Finset.univ \ X₁).card : ℝ) / (Fintype.card X : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦ hdist_a a
      _ = (Fintype.card G : ℝ) * (((Finset.univ \ X₁).card : ℝ) / (Fintype.card X : ℝ)) := by
        simp
      _ ≤ (Fintype.card G : ℝ) *
            (((1 + (Fintype.card G : ℝ)) * ((Finset.univ \ X₀).card : ℝ)) /
              (Fintype.card X : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hcard_X₁ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ (Fintype.card G : ℝ) *
            (((1 + (Fintype.card G : ℝ)) *
              ((1 + (Fintype.card G : ℝ)) * (Fintype.card X : ℝ) * relatorDefect R ρ)) /
              (Fintype.card X : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_X₀ (by positivity)) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      _ = C * relatorDefect R ρ := by
        dsimp only [C]
        field_simp [hXpos.ne']

/-- Every finite group is linearly P-stable. -/
theorem isLinearlyPStable_of_finite (G : Type*) [Group G] [Finite G] :
    IsLinearlyPStable G := by
  classical
  have := Fintype.ofFinite G
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  obtain ⟨hπG, hRG, C, hC, hLinG⟩ := isLinearlyPStableWith_finite_mulTable G
  let R₀ : Finset (FreeGroup G) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : G × G ↦
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  let R : Finset (FreeGroup (Fin (Fintype.card G))) := R₀.image (FreeGroup.map e.symm)
  have hmap_inv : ∀ w : FreeGroup G, FreeGroup.map e (FreeGroup.map e.symm w) = w := by
    intro w
    refine FreeGroup.induction_on w (by simp) (fun g ↦ by simp)
      (fun g _ ↦ by simp) (fun u v hu hv ↦ by simp [hu, hv])
  have hmap_symm_inv : ∀ w : FreeGroup (Fin (Fintype.card G)),
      FreeGroup.map e.symm (FreeGroup.map e w) = w := by
    intro w
    refine FreeGroup.induction_on w (by simp) (fun i ↦ by simp)
      (fun i _ ↦ by simp) (fun u v hu hv ↦ by simp [hu, hv])
  have hmap_inj : Function.Injective (FreeGroup.map e.symm) :=
    Function.LeftInverse.injective hmap_inv
  refine ⟨Fin (Fintype.card G), inferInstance, FreeGroup.lift e, R, ?_, ?_, C, hC, fun X _ ρ ↦ ?_⟩
  · intro g
    obtain ⟨w, hw⟩ := hπG g
    refine ⟨FreeGroup.map e.symm w, ?_⟩
    have hcomp : (FreeGroup.lift e).comp (FreeGroup.map e.symm) = FreeGroup.lift (id : G → G) :=
      FreeGroup.ext_hom _ _ fun x ↦ by simp
    calc FreeGroup.lift e (FreeGroup.map e.symm w)
      _ = ((FreeGroup.lift e).comp (FreeGroup.map e.symm)) w := rfl
      _ = FreeGroup.lift (id : G → G) w := by rw [hcomp]
      _ = g := hw
  · apply le_antisymm
    · refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
      rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
      have hwker : w ∈ MonoidHom.ker (FreeGroup.lift (id : G → G)) :=
        hRG ▸ Subgroup.subset_normalClosure hw
      rw [SetLike.mem_coe]
      rw [MonoidHom.mem_ker] at hwker ⊢
      have hcomp : (FreeGroup.lift e).comp (FreeGroup.map e.symm) = FreeGroup.lift (id : G → G) :=
        FreeGroup.ext_hom _ _ fun x ↦ by simp
      calc FreeGroup.lift e (FreeGroup.map e.symm w)
        _ = FreeGroup.lift (id : G → G) w := by rw [← hcomp]; rfl
        _ = 1 := hwker
    · intro w hw
      rw [MonoidHom.mem_ker] at hw
      have hcomp : (FreeGroup.lift (id : G → G)).comp (FreeGroup.map e) = FreeGroup.lift e :=
        FreeGroup.ext_hom _ _ fun i ↦ by simp
      have hkerG : FreeGroup.map e w ∈
          Subgroup.normalClosure (R₀ : Set (FreeGroup G)) := by
        rw [hRG, MonoidHom.mem_ker]
        calc FreeGroup.lift (id : G → G) (FreeGroup.map e w)
          _ = ((FreeGroup.lift (id : G → G)).comp (FreeGroup.map e)) w := rfl
          _ = FreeGroup.lift e w := by rw [hcomp]
          _ = 1 := hw
      have hsub : Subgroup.normalClosure (R₀ : Set (FreeGroup G)) ≤
          (Subgroup.normalClosure (R : Set (FreeGroup (Fin (Fintype.card G))))).comap
            (FreeGroup.map e.symm) := by
        refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      have hmem := hsub hkerG
      rw [Subgroup.mem_comap, hmap_symm_inv] at hmem
      exact hmem
  · obtain ⟨ρ', hρ'⟩ := hLinG X (ρ.comp (FreeGroup.map e.symm))
    refine ⟨ρ', ?_⟩
    have hdef : relatorDefect R ρ = relatorDefect R₀ (ρ.comp (FreeGroup.map e.symm)) := by
      rw [relatorDefect_def, relatorDefect_def, Finset.sum_image hmap_inj.injOn]
      rfl
    rw [hdef]
    calc ∑ i : Fin (Fintype.card G),
          (ρ (FreeGroup.of i)).normHammingDist (ρ' (FreeGroup.lift e (FreeGroup.of i)))
      _ = ∑ g : G,
            ((ρ.comp (FreeGroup.map e.symm)) (FreeGroup.of g)).normHammingDist
              (ρ' (FreeGroup.lift (id : G → G) (FreeGroup.of g))) := by
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        simp
      _ ≤ C * relatorDefect R₀ (ρ.comp (FreeGroup.map e.symm)) := hρ'

/-- Every finite group is P-stable. -/
theorem isPStable_of_finite (G : Type*) [Group G] [Finite G] :
    IsPStable G :=
  (isLinearlyPStable_of_finite G).isPStable

private def coprodFreeCover {I_A I_B A B : Type*} [Group A] [Group B]
    (π_A : FreeGroup I_A →* A) (π_B : FreeGroup I_B →* B) :
    FreeGroup (I_A ⊕ I_B) →* Coprod A B :=
  FreeGroup.lift (Sum.elim (fun i ↦ Coprod.inl (π_A (FreeGroup.of i)))
    (fun j ↦ Coprod.inr (π_B (FreeGroup.of j))))

private lemma coprodFreeCover_map_inl {I_A I_B A B : Type*} [Group A] [Group B]
    (π_A : FreeGroup I_A →* A) (π_B : FreeGroup I_B →* B) (w : FreeGroup I_A) :
    coprodFreeCover π_A π_B (FreeGroup.map Sum.inl w) = Coprod.inl (π_A w) := by
  refine FreeGroup.induction_on w (by simp) (fun i ↦ by simp [coprodFreeCover])
    (fun i _ ↦ by simp [coprodFreeCover]) (fun u v hu hv ↦ by simp [hu, hv])

private lemma coprodFreeCover_map_inr {I_A I_B A B : Type*} [Group A] [Group B]
    (π_A : FreeGroup I_A →* A) (π_B : FreeGroup I_B →* B) (w : FreeGroup I_B) :
    coprodFreeCover π_A π_B (FreeGroup.map Sum.inr w) = Coprod.inr (π_B w) := by
  refine FreeGroup.induction_on w (by simp) (fun j ↦ by simp [coprodFreeCover])
    (fun j _ ↦ by simp [coprodFreeCover]) (fun u v hu hv ↦ by simp [hu, hv])

private lemma coprodFreeCover_surjective {I_A I_B A B : Type*} [Group A] [Group B]
    {π_A : FreeGroup I_A →* A} {π_B : FreeGroup I_B →* B}
    (hπ_A : Function.Surjective π_A) (hπ_B : Function.Surjective π_B) :
    Function.Surjective (coprodFreeCover π_A π_B) := by
  intro x
  induction x using Coprod.induction_on with
  | inl a =>
    obtain ⟨w, rfl⟩ := hπ_A a
    exact ⟨FreeGroup.map Sum.inl w, coprodFreeCover_map_inl π_A π_B w⟩
  | inr b =>
    obtain ⟨w, rfl⟩ := hπ_B b
    exact ⟨FreeGroup.map Sum.inr w, coprodFreeCover_map_inr π_A π_B w⟩
  | mul _ _ hu hv =>
    rcases hu with ⟨u, rfl⟩
    rcases hv with ⟨v, rfl⟩
    exact ⟨u * v, map_mul _ u v⟩

private def freeGroupProjL (I_A I_B : Type*) : FreeGroup (I_A ⊕ I_B) →* FreeGroup I_A :=
  FreeGroup.lift (Sum.elim FreeGroup.of fun _ ↦ 1)

private lemma freeGroupProjL_map_inl {I_A I_B : Type*} (w : FreeGroup I_A) :
    freeGroupProjL I_A I_B (FreeGroup.map Sum.inl w) = w := by
  refine FreeGroup.induction_on w (by simp) (fun i ↦ by simp [freeGroupProjL])
    (fun i _ ↦ by simp [freeGroupProjL]) (fun u v hu hv ↦ by simp [hu, hv])

private lemma freeGroupProjL_map_inr {I_A I_B : Type*} (w : FreeGroup I_B) :
    freeGroupProjL I_A I_B (FreeGroup.map Sum.inr w) = 1 := by
  refine FreeGroup.induction_on w (by simp) (fun j ↦ by simp [freeGroupProjL])
    (fun j _ ↦ by simp [freeGroupProjL]) (fun u v hu hv ↦ by simp [hu, hv])

private lemma freeGroup_map_inl_injective (I_A I_B : Type*) :
    Function.Injective (FreeGroup.map (Sum.inl : I_A → I_A ⊕ I_B)) :=
  Function.LeftInverse.injective (g := freeGroupProjL I_A I_B) freeGroupProjL_map_inl

private lemma freeGroup_map_inr_injective (I_A I_B : Type*) :
    Function.Injective (FreeGroup.map (Sum.inr : I_B → I_A ⊕ I_B)) := by
  let projR : FreeGroup (I_A ⊕ I_B) →* FreeGroup I_B :=
    FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
  refine Function.LeftInverse.injective (g := projR) fun w ↦ ?_
  refine FreeGroup.induction_on w (by simp) (fun j ↦ by simp [projR])
    (fun j _ ↦ by simp [projR]) (fun u v hu hv ↦ by simp [hu, hv])

private lemma freeGroup_lift_val_surjective {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) :
    Function.Surjective (FreeGroup.lift (Subtype.val : S → G)) := by
  intro g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (fun x hx ↦ ⟨FreeGroup.of ⟨x, hx⟩, by simp⟩)
    ⟨1, map_one _⟩ (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u * v, by simp [hu, hv]⟩)
    (fun _ _ ⟨u, hu⟩ ↦ ⟨u⁻¹, by simp [hu]⟩) hg

/-- Binary free products preserve linear P-stability. -/
theorem isLinearlyPStable_coprod {A B : Type*} [Group A] [Group B]
    (hA : IsLinearlyPStable A) (hB : IsLinearlyPStable B) :
    IsLinearlyPStable (Coprod A B) := by
  classical
  rcases hA with ⟨I_A, hI_A, π_A, R_A, hπ_A, hR_A, C_A, hC_A, hLin_A⟩
  rcases hB with ⟨I_B, hI_B, π_B, R_B, hπ_B, hR_B, C_B, _, hLin_B⟩
  let π := coprodFreeCover π_A π_B
  let R : Finset (FreeGroup (I_A ⊕ I_B)) :=
    R_A.image (FreeGroup.map Sum.inl) ∪ R_B.image (FreeGroup.map Sum.inr)
  -- Step 1: verify that `R` normally generates `ker π`.
  have hR_sub : Subgroup.normalClosure (R : Set (FreeGroup (I_A ⊕ I_B))) ≤ MonoidHom.ker π := by
    refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
    rw [Finset.mem_coe, Finset.mem_union] at hr
    rcases hr with hrA | hrB
    · rcases Finset.mem_image.mp hrA with ⟨w, hw, rfl⟩
      have hw0 : π_A w = 1 := by
        rw [← MonoidHom.mem_ker, ← hR_A]
        exact Subgroup.subset_normalClosure hw
      simp [π, coprodFreeCover_map_inl, hw0]
    · rcases Finset.mem_image.mp hrB with ⟨w, hw, rfl⟩
      have hw0 : π_B w = 1 := by
        rw [← MonoidHom.mem_ker, ← hR_B]
        exact Subgroup.subset_normalClosure hw
      simp [π, coprodFreeCover_map_inr, hw0]
  have hker_sub : MonoidHom.ker π ≤ Subgroup.normalClosure (R : Set (FreeGroup (I_A ⊕ I_B))) := by
    let N := Subgroup.normalClosure (R : Set (FreeGroup (I_A ⊕ I_B)))
    let q : FreeGroup (I_A ⊕ I_B) →* FreeGroup (I_A ⊕ I_B) ⧸ N := QuotientGroup.mk' N
    have hkerA : MonoidHom.ker π_A ≤ MonoidHom.ker (q.comp (FreeGroup.map Sum.inl)) := by
      rw [← hR_A]
      refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
      change q (FreeGroup.map Sum.inl w) = 1
      refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hw)))
    have hkerB : MonoidHom.ker π_B ≤ MonoidHom.ker (q.comp (FreeGroup.map Sum.inr)) := by
      rw [← hR_B]
      refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
      change q (FreeGroup.map Sum.inr w) = 1
      refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hw)))
    let secA : A → FreeGroup I_A := Function.surjInv hπ_A
    have hsecA : ∀ a : A, π_A (secA a) = a := Function.surjInv_eq hπ_A
    let secB : B → FreeGroup I_B := Function.surjInv hπ_B
    have hsecB : ∀ b : B, π_B (secB b) = b := Function.surjInv_eq hπ_B
    let φ_A : A →* FreeGroup (I_A ⊕ I_B) ⧸ N :=
      { toFun := fun a ↦ q (FreeGroup.map Sum.inl (secA a))
        map_one' := by
          have hmem : secA 1 ∈ MonoidHom.ker π_A := by simp [hsecA]
          exact hkerA hmem
        map_mul' := fun a₁ a₂ ↦ by
          have hmem : secA (a₁ * a₂) * (secA a₁ * secA a₂)⁻¹ ∈ MonoidHom.ker π_A := by
            simp [hsecA]
          have hqeq : q (FreeGroup.map Sum.inl (secA (a₁ * a₂) * (secA a₁ * secA a₂)⁻¹)) = 1 :=
            hkerA hmem
          simp only [map_mul, map_inv] at hqeq
          exact eq_of_mul_inv_eq_one hqeq }
    let φ_B : B →* FreeGroup (I_A ⊕ I_B) ⧸ N :=
      { toFun := fun b ↦ q (FreeGroup.map Sum.inr (secB b))
        map_one' := by
          have hmem : secB 1 ∈ MonoidHom.ker π_B := by simp [hsecB]
          exact hkerB hmem
        map_mul' := fun b₁ b₂ ↦ by
          have hmem : secB (b₁ * b₂) * (secB b₁ * secB b₂)⁻¹ ∈ MonoidHom.ker π_B := by
            simp [hsecB]
          have hqeq : q (FreeGroup.map Sum.inr (secB (b₁ * b₂) * (secB b₁ * secB b₂)⁻¹)) = 1 :=
            hkerB hmem
          simp only [map_mul, map_inv] at hqeq
          exact eq_of_mul_inv_eq_one hqeq }
    let ψ : Coprod A B →* FreeGroup (I_A ⊕ I_B) ⧸ N := Coprod.lift φ_A φ_B
    have hψπ : ψ.comp π = q := by
      refine FreeGroup.ext_hom _ _ fun x ↦ ?_
      rcases x with i | j
      · have hmem : secA (π_A (FreeGroup.of i)) * (FreeGroup.of i)⁻¹ ∈ MonoidHom.ker π_A := by
          simp [hsecA]
        have hqeq : q (FreeGroup.map Sum.inl (secA (π_A (FreeGroup.of i)) *
            (FreeGroup.of i)⁻¹)) = 1 := hkerA hmem
        simp only [map_mul, map_inv] at hqeq
        change φ_A (π_A (FreeGroup.of i)) = q (FreeGroup.of (Sum.inl i))
        exact eq_of_mul_inv_eq_one hqeq
      · have hmem : secB (π_B (FreeGroup.of j)) * (FreeGroup.of j)⁻¹ ∈ MonoidHom.ker π_B := by
          simp [hsecB]
        have hqeq : q (FreeGroup.map Sum.inr (secB (π_B (FreeGroup.of j)) *
            (FreeGroup.of j)⁻¹)) = 1 := hkerB hmem
        simp only [map_mul, map_inv] at hqeq
        change φ_B (π_B (FreeGroup.of j)) = q (FreeGroup.of (Sum.inr j))
        exact eq_of_mul_inv_eq_one hqeq
    intro w hw
    rw [MonoidHom.mem_ker] at hw
    have hqw : q w = 1 := by
      rw [← hψπ, MonoidHom.comp_apply, hw, map_one]
    exact (QuotientGroup.eq_one_iff w).mp hqw
  refine ⟨I_A ⊕ I_B, inferInstance, π, R, coprodFreeCover_surjective hπ_A hπ_B,
    le_antisymm hR_sub hker_sub, max C_A C_B, lt_sup_of_lt_left hC_A, fun X _ ρ ↦ ?_⟩
  -- Step 2: restrict `ρ` to each factor, approximate independently, and lift via `Coprod.lift`.
  let ρ_A : FreeGroup I_A →* Equiv.Perm X := ρ.comp (FreeGroup.map Sum.inl)
  let ρ_B : FreeGroup I_B →* Equiv.Perm X := ρ.comp (FreeGroup.map Sum.inr)
  obtain ⟨ρ'_A, hρ'_A⟩ := hLin_A X ρ_A
  obtain ⟨ρ'_B, hρ'_B⟩ := hLin_B X ρ_B
  let ρ' : Coprod A B →* Equiv.Perm X := Coprod.lift ρ'_A ρ'_B
  refine ⟨ρ', ?_⟩
  -- Step 3: show that any shared relator in `R_A` and `R_B` is trivial (`1`) and sum bounds.
  have hdef_sum : relatorDefect R_A ρ_A + relatorDefect R_B ρ_B = relatorDefect R ρ := by
    have h1 : ∑ r ∈ R_A.image (FreeGroup.map Sum.inl), (ρ r).normHammingDist 1 =
        relatorDefect R_A ρ_A := by
      rw [relatorDefect_def, Finset.sum_image (freeGroup_map_inl_injective I_A I_B).injOn]
      rfl
    have h2 : ∑ r ∈ R_B.image (FreeGroup.map Sum.inr), (ρ r).normHammingDist 1 =
        relatorDefect R_B ρ_B := by
      rw [relatorDefect_def, Finset.sum_image (freeGroup_map_inr_injective I_A I_B).injOn]
      rfl
    have hinter : ∑ r ∈ R_A.image (FreeGroup.map Sum.inl) ∩ R_B.image (FreeGroup.map Sum.inr),
        (ρ r).normHammingDist 1 = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_inter] at hr
      rcases Finset.mem_image.mp hr.1 with ⟨wA, _, rfl⟩
      rcases Finset.mem_image.mp hr.2 with ⟨wB, _, heq⟩
      have hwA1 : wA = 1 := by
        rw [← freeGroupProjL_map_inl (I_B := I_B) wA, ← heq, freeGroupProjL_map_inr]
      rw [hwA1, map_one, map_one, normHammingDist_self]
    rw [← h1, ← h2, relatorDefect_def, ← Finset.sum_union_inter, hinter, add_zero]
  calc ∑ x : I_A ⊕ I_B, (ρ (FreeGroup.of x)).normHammingDist (ρ' (π (FreeGroup.of x)))
    _ = (∑ i : I_A, (ρ_A (FreeGroup.of i)).normHammingDist (ρ'_A (π_A (FreeGroup.of i)))) +
          (∑ j : I_B, (ρ_B (FreeGroup.of j)).normHammingDist (ρ'_B (π_B (FreeGroup.of j)))) := by
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by simp [ρ_A, ρ', π, coprodFreeCover])
        (Finset.sum_congr rfl fun _ _ ↦ by simp [ρ_B, ρ', π, coprodFreeCover])
    _ ≤ C_A * relatorDefect R_A ρ_A + C_B * relatorDefect R_B ρ_B := add_le_add hρ'_A hρ'_B
    _ ≤ max C_A C_B * relatorDefect R_A ρ_A + max C_A C_B * relatorDefect R_B ρ_B :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (relatorDefect_nonneg _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (relatorDefect_nonneg _ _))
    _ = max C_A C_B * (relatorDefect R_A ρ_A + relatorDefect R_B ρ_B) := by ring
    _ = max C_A C_B * relatorDefect R ρ := by rw [hdef_sum]

/-- Binary free products of finitely generated P-stable groups are P-stable. -/
theorem isPStable_coprod {A B : Type*} [Group A] [Group B] [Group.FG A] [Group.FG B]
    (hA : IsPStable A) (hB : IsPStable B) :
    IsPStable (Coprod A B) := by
  classical
  obtain ⟨S_A, hS_A⟩ := Group.fg_iff.mp ‹Group.FG A›
  obtain ⟨S_B, hS_B⟩ := Group.fg_iff.mp ‹Group.FG B›
  have := hS_A.2.fintype
  have := hS_B.2.fintype
  let π_A : FreeGroup S_A →* A := FreeGroup.lift Subtype.val
  let π_B : FreeGroup S_B →* B := FreeGroup.lift Subtype.val
  have hπ_A : Function.Surjective π_A := freeGroup_lift_val_surjective hS_A.1
  have hπ_B : Function.Surjective π_B := freeGroup_lift_val_surjective hS_B.1
  let π := coprodFreeCover π_A π_B
  rw [isPStable_iff_freeGroup_surjective (coprodFreeCover_surjective hπ_A hπ_B)]
  intro ε hε
  obtain ⟨R_A, δ_A, hR_A, hδ_A, hFree_A⟩ :=
    (isPStable_iff_freeGroup_surjective hπ_A).mp hA (ε / 2) (half_pos hε)
  obtain ⟨R_B, δ_B, hR_B, hδ_B, hFree_B⟩ :=
    (isPStable_iff_freeGroup_surjective hπ_B).mp hB (ε / 2) (half_pos hε)
  let R : Finset (FreeGroup (S_A ⊕ S_B)) :=
    R_A.image (FreeGroup.map Sum.inl) ∪ R_B.image (FreeGroup.map Sum.inr)
  refine ⟨R, min δ_A δ_B, fun r hr ↦ ?_, lt_min hδ_A hδ_B, fun X _ ρ hρ ↦ ?_⟩
  · rw [Finset.mem_union] at hr
    rcases hr with hrA | hrB
    · rcases Finset.mem_image.mp hrA with ⟨w, hw, rfl⟩
      simp [coprodFreeCover_map_inl, hR_A w hw]
    · rcases Finset.mem_image.mp hrB with ⟨w, hw, rfl⟩
      simp [coprodFreeCover_map_inr, hR_B w hw]
  · let ρ_A : FreeGroup S_A →* Equiv.Perm X := ρ.comp (FreeGroup.map Sum.inl)
    let ρ_B : FreeGroup S_B →* Equiv.Perm X := ρ.comp (FreeGroup.map Sum.inr)
    have hdef_A : relatorDefect R_A ρ_A < δ_A := by
      have hle : relatorDefect R_A ρ_A ≤ relatorDefect R ρ := by
        calc relatorDefect R_A ρ_A
          _ = ∑ r ∈ R_A.image (FreeGroup.map Sum.inl), (ρ r).normHammingDist 1 := by
            rw [relatorDefect_def, Finset.sum_image (freeGroup_map_inl_injective S_A S_B).injOn]
            rfl
          _ ≤ relatorDefect R ρ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun _ _ _ ↦ normHammingDist_nonneg _ _
      exact hle.trans_lt (hρ.trans_le (min_le_left _ _))
    have hdef_B : relatorDefect R_B ρ_B < δ_B := by
      have hle : relatorDefect R_B ρ_B ≤ relatorDefect R ρ := by
        calc relatorDefect R_B ρ_B
          _ = ∑ r ∈ R_B.image (FreeGroup.map Sum.inr), (ρ r).normHammingDist 1 := by
            rw [relatorDefect_def, Finset.sum_image (freeGroup_map_inr_injective S_A S_B).injOn]
            rfl
          _ ≤ relatorDefect R ρ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun _ _ _ ↦ normHammingDist_nonneg _ _
      exact hle.trans_lt (hρ.trans_le (min_le_right _ _))
    obtain ⟨ρ'_A, hρ'_A⟩ := hFree_A X ρ_A hdef_A
    obtain ⟨ρ'_B, hρ'_B⟩ := hFree_B X ρ_B hdef_B
    refine ⟨Coprod.lift ρ'_A ρ'_B, ?_⟩
    rw [Fintype.sum_sum_type]
    have hsumA : ∑ i : S_A,
        (ρ (FreeGroup.of (Sum.inl i))).normHammingDist
          ((Coprod.lift ρ'_A ρ'_B) (π (FreeGroup.of (Sum.inl i)))) < ε / 2 := by
      simpa [ρ_A, π, coprodFreeCover] using hρ'_A
    have hsumB : ∑ j : S_B,
        (ρ (FreeGroup.of (Sum.inr j))).normHammingDist
          ((Coprod.lift ρ'_A ρ'_B) (π (FreeGroup.of (Sum.inr j)))) < ε / 2 := by
      simpa [ρ_B, π, coprodFreeCover] using hρ'_B
    linarith

private def coprodIFinSuccEquiv {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Group (G i)] :
    CoprodI G ≃* Coprod (G 0) (CoprodI fun i : Fin n ↦ G i.succ) :=
  MonoidHom.toMulEquiv
    (CoprodI.lift
      (Fin.cases (Coprod.inl : G 0 →* _) fun i : Fin n ↦
        Coprod.inr.comp (CoprodI.of (M := fun k : Fin n ↦ G k.succ) (i := i))))
    (Coprod.lift (CoprodI.of (M := G) (i := (0 : Fin (n + 1))))
      (CoprodI.lift fun i : Fin n ↦ CoprodI.of (M := G) (i := i.succ)))
    (by
      apply CoprodI.ext_hom
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> ext g <;> simp)
    (by
      ext <;> simp)

private theorem isLinearlyPStable_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (hA : IsLinearlyPStable A) (e : A ≃* B) : IsLinearlyPStable B := by
  rcases hA with ⟨I, hI, π, R, hπ, hR, C, hC, hLin⟩
  refine ⟨I, hI, e.toMonoidHom.comp π, R, e.surjective.comp hπ, ?_, C, hC, fun X _ ρ ↦ ?_⟩
  · rw [hR]
    ext w
    simp
  · obtain ⟨ρ', hρ'⟩ := hLin X ρ
    exact ⟨ρ'.comp e.symm.toMonoidHom, by simpa using hρ'⟩

private lemma coprodI_of_eq_rec {α : Type*} (H : α → Type*) [∀ a, Group (H a)]
    {a₁ a₂ : α} (h : a₁ = a₂) (x : H a₂) :
    CoprodI.of (M := H) (i := a₁) (MulEquiv.cast (M := H) h.symm x) =
      CoprodI.of (M := H) (i := a₂) x := by
  subst h
  simp

private def coprodIReindexEquiv {α β : Type*} (e : α ≃ β) (G : β → Type*) [∀ b, Group (G b)] :
    CoprodI (fun a : α ↦ G (e a)) ≃* CoprodI G :=
  MonoidHom.toMulEquiv
    (CoprodI.lift fun a ↦ CoprodI.of (M := G) (i := e a))
    (CoprodI.lift fun b ↦
      (CoprodI.of (M := fun a : α ↦ G (e a)) (i := e.symm b)).comp
        (MulEquiv.cast (M := G) (e.apply_symm_apply b).symm).toMonoidHom)
    (by
      apply CoprodI.ext_hom
      intro a
      ext g
      simp only [MonoidHom.comp_apply, CoprodI.lift_of, MonoidHom.id_apply]
      exact coprodI_of_eq_rec (fun a' ↦ G (e a')) (e.symm_apply_apply a) g)
    (by
      apply CoprodI.ext_hom
      intro b
      ext g
      simp only [MonoidHom.comp_apply, CoprodI.lift_of, MonoidHom.id_apply]
      exact coprodI_of_eq_rec G (e.apply_symm_apply b) g)

private def mulEquivOfSubsingleton {M N : Type*} [Group M] [Group N]
    [Subsingleton M] [Subsingleton N] : M ≃* N where
  toFun _ := 1
  invFun _ := 1
  left_inv x := Subsingleton.elim 1 x
  right_inv y := Subsingleton.elim 1 y
  map_mul' _ _ := (one_mul 1).symm

private lemma subsingleton_coprodI_of_isEmpty {J : Type*} [IsEmpty J]
    (G : J → Type*) [∀ j, Group (G j)] : Subsingleton (CoprodI G) := by
  have eq_one : ∀ x : CoprodI G, x = 1 := fun x ↦ by
    induction x using CoprodI.induction_on with
    | one => rfl
    | of j _ => exact False.elim (IsEmpty.false j)
    | mul _ _ hx hy => simp [hx, hy]
  exact ⟨fun x y ↦ (eq_one x).trans (eq_one y).symm⟩

/-- Finite indexed free products preserve linear P-stability. -/
theorem isLinearlyPStable_coprodI.{u, v} {J : Type u} [Finite J] (G : J → Type v)
    [∀ j, Group (G j)] (hG : ∀ j, IsLinearlyPStable (G j)) :
    IsLinearlyPStable (CoprodI G) := by
  have := Fintype.ofFinite J
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  suffices hFin : ∀ (n : ℕ) (H : Fin n → Type v) [∀ i, Group (H i)],
      (∀ i, IsLinearlyPStable (H i)) → IsLinearlyPStable (CoprodI H) from
    isLinearlyPStable_of_mulEquiv (hFin (Fintype.card J) (fun i ↦ G (eJ i)) fun i ↦ hG (eJ i))
      (coprodIReindexEquiv eJ G)
  intro n
  induction n with
  | zero =>
    intro H _ _
    have := subsingleton_coprodI_of_isEmpty H
    exact isLinearlyPStable_of_mulEquiv (isLinearlyPStable_freeGroup Empty) mulEquivOfSubsingleton
  | succ n ih =>
    intro H _ hH
    have h0 := hH 0
    have hrest := ih (fun i : Fin n ↦ H i.succ) (fun i ↦ hH i.succ)
    exact isLinearlyPStable_of_mulEquiv (isLinearlyPStable_coprod h0 hrest)
      (coprodIFinSuccEquiv H).symm

private theorem group_fg_coprod {A B : Type*} [Group A] [Group B] [Group.FG A] [Group.FG B] :
    Group.FG (Coprod A B) := by
  obtain ⟨S_A, hS_A⟩ := Group.fg_iff.mp ‹Group.FG A›
  obtain ⟨S_B, hS_B⟩ := Group.fg_iff.mp ‹Group.FG B›
  let π_A : FreeGroup S_A →* A := FreeGroup.lift Subtype.val
  let π_B : FreeGroup S_B →* B := FreeGroup.lift Subtype.val
  have hπ_A : Function.Surjective π_A := freeGroup_lift_val_surjective hS_A.1
  have hπ_B : Function.Surjective π_B := freeGroup_lift_val_surjective hS_B.1
  have := hS_A.2.fintype
  have := hS_B.2.fintype
  have : Group.FG (FreeGroup (↥S_A ⊕ ↥S_B)) := by
    refine Group.fg_iff.mpr ⟨Set.range FreeGroup.of, ?_, Set.finite_range _⟩
    rw [eq_top_iff]
    intro w _
    refine FreeGroup.induction_on w (one_mem _)
      (fun x ↦ Subgroup.subset_closure ⟨x, rfl⟩)
      (fun x _ ↦ inv_mem (Subgroup.subset_closure ⟨x, rfl⟩))
      (fun _ _ hu hv ↦ mul_mem hu hv)
  exact Group.fg_of_surjective (coprodFreeCover_surjective hπ_A hπ_B)

/-- Finite indexed free products of finitely generated P-stable groups are P-stable. -/
theorem isPStable_coprodI.{u, v} {J : Type u} [Finite J] (G : J → Type v) [∀ j, Group (G j)]
    [∀ j, Group.FG (G j)] (hG : ∀ j, IsPStable (G j)) :
    IsPStable (CoprodI G) := by
  have := Fintype.ofFinite J
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  suffices hFin : ∀ (n : ℕ) (H : Fin n → Type v) [∀ i, Group (H i)] [∀ i, Group.FG (H i)],
      (∀ i, IsPStable (H i)) → Group.FG (CoprodI H) ∧ IsPStable (CoprodI H) from
    ((hFin (Fintype.card J) (fun i ↦ G (eJ i)) fun i ↦ hG (eJ i)).2).of_mulEquiv
      (coprodIReindexEquiv eJ G)
  intro n
  induction n with
  | zero =>
    intro H _ _ _
    have := subsingleton_coprodI_of_isEmpty H
    refine ⟨Group.fg_iff.mpr ⟨∅, ?_, Set.finite_empty⟩,
      (isPStable_freeGroup Empty).of_mulEquiv mulEquivOfSubsingleton⟩
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 1]
    exact one_mem _
  | succ n ih =>
    intro H _ _ hH
    have h0 := hH 0
    have hrest := ih (fun i : Fin n ↦ H i.succ) (fun i ↦ hH i.succ)
    have : Group.FG (CoprodI fun i : Fin n ↦ H i.succ) := hrest.1
    have : Group.FG (Coprod (H 0) (CoprodI fun i : Fin n ↦ H i.succ)) := group_fg_coprod
    refine ⟨Group.fg_of_surjective (coprodIFinSuccEquiv H).symm.surjective,
      (isPStable_coprod h0 hrest.2).of_mulEquiv (coprodIFinSuccEquiv H).symm⟩

/-- Every sofic group that is not residually finite fails to be P-stable. -/
theorem not_isPStable_of_isSofic_not_residuallyFinite {G : Type*} [Group G]
    (hS : Group.IsSofic G) (hRF : ¬ Group.ResiduallyFinite G) :
    ¬ IsPStable G :=
  fun hP ↦ hRF (hP.residuallyFinite_of_isSofic hS)

private structure PhilipHallQuotient where
  a : ℚ
  b : ℚ
  c : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
  n : ℤ

@[ext] private lemma PhilipHallQuotient.ext {x y : PhilipHallQuotient}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hn : x.n = y.n) : x = y := by
  cases x; cases y; simp_all

private instance : Group PhilipHallQuotient where
  mul x y :=
    { a := y.a + (2 : ℚ) ^ y.n * x.a
      b := (2 : ℚ) ^ x.n * y.b + x.b
      c := y.c + QuotientAddGroup.mk (x.a * y.b) + x.c
      n := x.n + y.n }
  one := ⟨0, 0, 0, 0⟩
  inv x :=
    { a := -((2 : ℚ) ^ (-x.n) * x.a)
      b := -((2 : ℚ) ^ (-x.n) * x.b)
      c := -x.c + QuotientAddGroup.mk ((2 : ℚ) ^ (-x.n) * x.a * x.b)
      n := -x.n }
  mul_assoc x y z := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    ext
    · change z.a + (2 : ℚ) ^ z.n * (y.a + (2 : ℚ) ^ y.n * x.a) =
        (z.a + (2 : ℚ) ^ z.n * y.a) + (2 : ℚ) ^ (y.n + z.n) * x.a
      rw [zpow_add₀ h2]; ring
    · change (2 : ℚ) ^ (x.n + y.n) * z.b + ((2 : ℚ) ^ x.n * y.b + x.b) =
        (2 : ℚ) ^ x.n * ((2 : ℚ) ^ y.n * z.b + y.b) + x.b
      rw [zpow_add₀ h2]; ring
    · change z.c + QuotientAddGroup.mk ((y.a + (2 : ℚ) ^ y.n * x.a) * z.b) +
          (y.c + QuotientAddGroup.mk (x.a * y.b) + x.c) =
        (z.c + QuotientAddGroup.mk (y.a * z.b) + y.c) +
          QuotientAddGroup.mk (x.a * ((2 : ℚ) ^ y.n * z.b + y.b)) + x.c
      have hlin : (y.a + (2 : ℚ) ^ y.n * x.a) * z.b =
          y.a * z.b + x.a * ((2 : ℚ) ^ y.n * z.b) := by ring
      have hlin2 : x.a * ((2 : ℚ) ^ y.n * z.b + y.b) =
          x.a * ((2 : ℚ) ^ y.n * z.b) + x.a * y.b := by ring
      rw [hlin, hlin2, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
      abel
    · change (x.n + y.n) + z.n = x.n + (y.n + z.n)
      ring
  one_mul x := by
    ext
    · change x.a + (2 : ℚ) ^ x.n * 0 = x.a; ring
    · change (2 : ℚ) ^ (0 : ℤ) * x.b + 0 = x.b; norm_num
    · change x.c + QuotientAddGroup.mk (0 * x.b) + 0 = x.c; simp
    · change 0 + x.n = x.n; ring
  mul_one x := by
    ext
    · change 0 + (2 : ℚ) ^ (0 : ℤ) * x.a = x.a; norm_num
    · change (2 : ℚ) ^ x.n * 0 + x.b = x.b; ring
    · change 0 + QuotientAddGroup.mk (x.a * 0) + x.c = x.c; simp
    · change x.n + 0 = x.n; ring
  inv_mul_cancel x := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    ext
    · change x.a + (2 : ℚ) ^ x.n * (-((2 : ℚ) ^ (-x.n) * x.a)) = 0
      rw [mul_neg, ← mul_assoc, ← zpow_add₀ h2, add_neg_cancel, zpow_zero]
      ring
    · change (2 : ℚ) ^ (-x.n) * x.b + (-((2 : ℚ) ^ (-x.n) * x.b)) = 0
      ring
    · change x.c + QuotientAddGroup.mk ((-((2 : ℚ) ^ (-x.n) * x.a)) * x.b) +
          (-x.c + QuotientAddGroup.mk ((2 : ℚ) ^ (-x.n) * x.a * x.b)) = 0
      have hterm : -((2 : ℚ) ^ (-x.n) * x.a) * x.b = -((2 : ℚ) ^ (-x.n) * x.a * x.b) := by ring
      rw [hterm, QuotientAddGroup.mk_neg]
      abel
    · change -x.n + x.n = 0
      exact neg_add_cancel x.n

@[simp] private lemma one_a : (1 : PhilipHallQuotient).a = 0 := rfl

@[simp] private lemma one_b : (1 : PhilipHallQuotient).b = 0 := rfl

@[simp] private lemma one_c : (1 : PhilipHallQuotient).c = 0 := rfl

@[simp] private lemma one_n : (1 : PhilipHallQuotient).n = 0 := rfl

@[simp] private lemma mul_a (x y : PhilipHallQuotient) :
    (x * y).a = y.a + (2 : ℚ) ^ y.n * x.a := rfl

@[simp] private lemma mul_b (x y : PhilipHallQuotient) :
    (x * y).b = (2 : ℚ) ^ x.n * y.b + x.b := rfl

@[simp] private lemma mul_c (x y : PhilipHallQuotient) :
    (x * y).c = y.c + QuotientAddGroup.mk (x.a * y.b) + x.c := rfl

@[simp] private lemma mul_n (x y : PhilipHallQuotient) : (x * y).n = x.n + y.n := rfl

@[simp] private lemma inv_a (x : PhilipHallQuotient) :
    x⁻¹.a = -((2 : ℚ) ^ (-x.n) * x.a) := rfl

@[simp] private lemma inv_b (x : PhilipHallQuotient) :
    x⁻¹.b = -((2 : ℚ) ^ (-x.n) * x.b) := rfl

@[simp] private lemma inv_c (x : PhilipHallQuotient) :
    x⁻¹.c = -x.c + QuotientAddGroup.mk ((2 : ℚ) ^ (-x.n) * x.a * x.b) := rfl

@[simp] private lemma inv_n (x : PhilipHallQuotient) : x⁻¹.n = -x.n := rfl

/-- Philip Hall's finitely generated three-step solvable group quotient furnishes a finitely
generated solvable (hence sofic) group that is not residually finite and hence not P-stable. -/
theorem exists_fg_isSolvable_isSofic_not_isPStable :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Group.IsSolvable G ∧
      Group.IsSofic G ∧ ¬ IsPStable G := by
  -- Step 1: establish three-step solvability and soficity of the ambient `PhilipHallQuotient`.
  let π_n : PhilipHallQuotient →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.n
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let K₀ := MonoidHom.ker π_n
  have hK₀_n : ∀ x : K₀, x.1.n = 0 := fun x ↦ x.2
  let π_ab : K₀ →* Multiplicative (ℚ × ℚ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.1.a, x.1.b)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        ext <;> simp [hK₀_n x, hK₀_n y, add_comm] }
  let K₁ := MonoidHom.ker π_ab
  have hK₁_comm : ∀ x y : K₁, x * y = y * x := by
    intro x y
    have hxa : x.1.1.a = 0 := (Prod.mk.inj x.2).1
    have hxb : x.1.1.b = 0 := (Prod.mk.inj x.2).2
    have hya : y.1.1.a = 0 := (Prod.mk.inj y.2).1
    have hyb : y.1.1.b = 0 := (Prod.mk.inj y.2).2
    ext <;> simp [hxa, hxb, hya, hyb, hK₀_n x.1, hK₀_n y.1, add_comm]
  let : CommGroup K₁ := { (inferInstance : Group K₁) with mul_comm := hK₁_comm }
  have hK₀_solv : Group.IsSolvable K₀ :=
    Group.isSolvable_of_ker_le_range K₁.subtype π_ab fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have hAmb_solv : Group.IsSolvable PhilipHallQuotient :=
    Group.isSolvable_of_ker_le_range K₀.subtype π_n fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have hQ₁_comm : ∀ a b : K₀ ⧸ K₁, a * b = b * a := by
    intro a b
    apply QuotientGroup.kerLift_injective π_ab
    rw [map_mul, map_mul, mul_comm]
  let : CommGroup (K₀ ⧸ K₁) := { (inferInstance : Group (K₀ ⧸ K₁)) with mul_comm := hQ₁_comm }
  let : TopologicalSpace (K₀ ⧸ K₁) := ⊥
  have : DiscreteTopology (K₀ ⧸ K₁) := ⟨rfl⟩
  have hK₀_sofic : Group.IsSofic K₀ :=
    Group.isSofic_of_normal_amenable_quotient K₁ inferInstance
  have hQ₀_comm : ∀ a b : PhilipHallQuotient ⧸ K₀, a * b = b * a := by
    intro a b
    apply QuotientGroup.kerLift_injective π_n
    rw [map_mul, map_mul, mul_comm]
  let : CommGroup (PhilipHallQuotient ⧸ K₀) :=
    { (inferInstance : Group (PhilipHallQuotient ⧸ K₀)) with mul_comm := hQ₀_comm }
  let : TopologicalSpace (PhilipHallQuotient ⧸ K₀) := ⊥
  have : DiscreteTopology (PhilipHallQuotient ⧸ K₀) := ⟨rfl⟩
  have hAmb_sofic : Group.IsSofic PhilipHallQuotient :=
    Group.isSofic_of_normal_amenable_quotient K₀ hK₀_sofic
  -- Step 2: form `G = ⟨u, v, t⟩` and construct the `2`-divisible central elements `z k ∈ G`.
  let u : PhilipHallQuotient := ⟨1, 0, 0, 0⟩
  let v : PhilipHallQuotient := ⟨0, 1, 0, 0⟩
  let t : PhilipHallQuotient := ⟨0, 0, 0, 1⟩
  let G : Subgroup PhilipHallQuotient := Subgroup.closure ({u, v, t} : Set PhilipHallQuotient)
  have huG : u ∈ G := Subgroup.subset_closure (by simp)
  have hvG : v ∈ G := Subgroup.subset_closure (by simp)
  have htG : t ∈ G := Subgroup.subset_closure (by simp)
  have ht_pow : ∀ k : ℕ, t ^ k = ⟨0, 0, 0, k⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih]
      ext <;> simp [t]
  have ht_zpow : ∀ k : ℤ, t ^ k = ⟨0, 0, 0, k⟩ := by
    intro k
    cases k with
    | ofNat n => exact ht_pow n
    | negSucc n =>
      rw [zpow_negSucc, ht_pow (n + 1)]
      ext <;> simp [Int.negSucc_eq]
  let z : ℕ → PhilipHallQuotient := fun k ↦ ⟨0, 0, QuotientAddGroup.mk ((2 : ℚ) ^ (-(k : ℤ))), 0⟩
  have hz_mem : ∀ k : ℕ, z k ∈ G := by
    intro k
    let wk : PhilipHallQuotient := t ^ (k : ℤ) * u * t ^ (-(k : ℤ))
    have hwk_mem : wk ∈ G := G.mul_mem (G.mul_mem (G.zpow_mem htG _) huG) (G.zpow_mem htG _)
    have hwk_eq : wk = ⟨(2 : ℚ) ^ (-(k : ℤ)), 0, 0, 0⟩ := by
      dsimp only [wk]
      rw [ht_zpow, ht_zpow]
      ext <;> simp [u]
    have hcomm : wk * v * wk⁻¹ * v⁻¹ = z k := by
      rw [hwk_eq]
      ext <;> simp [v, z]
    rw [← hcomm]
    exact G.mul_mem (G.mul_mem (G.mul_mem hwk_mem hvG) (G.inv_mem hwk_mem)) (G.inv_mem hvG)
  have hz_pow : ∀ (k m : ℕ),
      (z k) ^ m = ⟨0, 0, QuotientAddGroup.mk ((m : ℚ) * (2 : ℚ) ^ (-(k : ℤ))), 0⟩ := by
    intro k m
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext <;> simp [z, add_mul, add_comm]
  have hz1_ne : z 1 ≠ 1 := by
    intro h1
    have hc : (QuotientAddGroup.mk ((2 : ℚ) ^ (-1 : ℤ)) :
        ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 := congrArg PhilipHallQuotient.c h1
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hc
    rcases hc with ⟨m, hm⟩
    have hm' : (m : ℚ) = (2 : ℚ) ^ (-1 : ℤ) := by simpa using hm
    have h2m : (2 : ℚ) * (m : ℚ) = 1 := by
      rw [hm']
      norm_num
    have h2mZ : (2 : ℤ) * m = 1 := by exact_mod_cast h2m
    omega
  have hz1_sq : (z 1) ^ 2 = 1 := by
    rw [hz_pow]
    ext <;> simp only [Nat.cast_ofNat, Nat.cast_one, one_a, one_b, one_c, one_n]
    rw [QuotientAddGroup.eq_zero_iff]
    have hval : (2 : ℚ) * (2 : ℚ) ^ (-1 : ℤ) = 1 := by norm_num
    rw [hval]
    exact AddSubgroup.mem_zmultiples (1 : ℚ)
  have hz_step : ∀ r : ℕ, (z (r + 1)) ^ (2 ^ r) = z 1 := by
    intro r
    rw [hz_pow]
    ext <;> simp only [z, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    congr 1
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have hr : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := Nat.cast_add_one r
    rw [hr, neg_add, zpow_add₀ h2, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ h2, add_neg_cancel,
      zpow_zero, one_mul]
  let S_G : Set G := {(⟨u, huG⟩ : G), ⟨v, hvG⟩, ⟨t, htG⟩}
  have hS_G : Subgroup.closure S_G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Subgroup.closure_induction (fun y hy ↦ ?_) (one_mem _)
      (fun a b _ _ ha hb ↦ mul_mem ha hb) (fun a _ ha ↦ inv_mem ha) hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp [S_G])
    · exact Subgroup.subset_closure (by simp [S_G])
    · exact Subgroup.subset_closure (by simp [S_G])
  -- Step 3: deduce failure of residual finiteness (hence non-P-stability) by pigeonhole.
  refine ⟨G, inferInstance, Group.fg_iff.mpr ⟨S_G, hS_G, Set.toFinite _⟩,
    inferInstance, hAmb_sofic.subgroup G,
    not_isPStable_of_isSofic_not_residuallyFinite (hAmb_sofic.subgroup G) fun hRF ↦ ?_⟩
  let z1G : G := ⟨z 1, hz_mem 1⟩
  have hz1G_ne : z1G ≠ 1 := fun h ↦ hz1_ne (congrArg Subtype.val h)
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem z1G hz1G_ne
  let φ : G →* G ⧸ N.toSubgroup := QuotientGroup.mk' N.toSubgroup
  have hφ : φ z1G ≠ 1 := fun h1 ↦ hN ((QuotientGroup.eq_one_iff _).mp h1)
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨r₁, r₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun r : ℕ ↦ φ ⟨z (r + 1), hz_mem (r + 1)⟩
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ hne.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  have h1 : φ z1G = φ ⟨z (r₁ + 1), hz_mem (r₁ + 1)⟩ ^ (2 ^ r₁) := by
    rw [← map_pow]
    congr 1
    exact Subtype.ext (hz_step r₁).symm
  have h2 : φ z1G = φ ⟨z (r₂ + 1), hz_mem (r₂ + 1)⟩ ^ (2 ^ r₂) := by
    rw [← map_pow]
    congr 1
    exact Subtype.ext (hz_step r₂).symm
  have hpow_even : φ z1G ^ (2 ^ (r₂ - r₁)) = 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
    rw [hd, pow_succ', pow_mul]
    have hsq1 : φ z1G ^ 2 = 1 := by
      rw [← map_pow]
      have hsub : z1G ^ 2 = 1 := Subtype.ext hz1_sq
      rw [hsub, map_one]
    rw [hsq1, one_pow]
  apply hφ
  calc φ z1G
    _ = φ ⟨z (r₂ + 1), hz_mem (r₂ + 1)⟩ ^ (2 ^ r₂) := h2
    _ = φ ⟨z (r₁ + 1), hz_mem (r₁ + 1)⟩ ^ (2 ^ r₂) := by rw [heq]
    _ = φ ⟨z (r₁ + 1), hz_mem (r₁ + 1)⟩ ^ (2 ^ r₁ * 2 ^ (r₂ - r₁)) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    _ = (φ ⟨z (r₁ + 1), hz_mem (r₁ + 1)⟩ ^ (2 ^ r₁)) ^ (2 ^ (r₂ - r₁)) := pow_mul _ _ _
    _ = φ z1G ^ (2 ^ (r₂ - r₁)) := by rw [← h1]
    _ = 1 := hpow_even

end FreeFiniteAndFreeProduct

end Group
