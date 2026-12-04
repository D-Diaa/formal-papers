/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Perm.HighlyHomogeneous.Transitivity

import PaperLib.GroupTheory.Perm.HighlyHomogeneous.CyclicLift

/-!
# Cameron's Classification of Highly Homogeneous Infinite Permutation Groups

This module completes P. J. Cameron's 1976 classification theorem
(`PaperLib.Equiv.Perm.cameron_highlyHomogeneous_classification`) for highly homogeneous subgroups
`G ≤ Equiv.Perm S` on an infinite discrete space `S`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Separation Relation Lift** (`PaperLib.Equiv.Perm.separation_case_of_stab_betweennessAut`): if
   `G` is highly homogeneous and `stabSubgroup G x₀` is `2`-transitive and preserves and is dense
   in `Aut({x // x ≠ x₀}, B')` for a dense linear betweenness `B'`, then `G` preserves and is
   dense in `Aut(S, R)` for the corresponding dense separation relation `R`.
2. **Cameron's Classification Theorem**
   (`PaperLib.Equiv.Perm.cameron_highlyHomogeneous_classification`): combining the
   non-`2`-transitive case, the `2`-transitive betweenness case, the two stabilizer lifts, and the
   high-transitivity induction (`k ≥ 4`), every highly homogeneous subgroup `G ≤ Equiv.Perm S` on
   an infinite discrete space `S` falls into one of the five canonical dense classes.

## Main results

- `PaperLib.Equiv.Perm.separation_case_of_stab_betweennessAut`: stabilizer lift from a dense
  linear betweenness on `S \ {x₀}` to a dense separation relation on `S`.
- `PaperLib.Equiv.Perm.cameron_highlyHomogeneous_classification`: Cameron's five-way
  classification of highly homogeneous subgroups of `Equiv.Perm S` for infinite discrete `S`.

## References

- P. J. Cameron, *Transitivity of permutation groups on unordered sets*, Math. Z. **148** (1976),
  95–107, `doi:10.1007/bf01214702`.
- P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series, Cambridge University Press, 1990, `doi:10.1017/cbo9780511549809`.
- D. Macpherson, *A survey of homogeneous structures*, Discrete Math. **311** (2011), 1599–1634,
  `doi:10.1016/j.disc.2011.01.024`.

## Tags

permutation groups, highly homogeneous, oligomorphic, Cameron classification
-/

public section

open MulAction Equiv Equiv.Perm

namespace PaperLib.Equiv.Perm

section SeparationLift

private lemma cut_map_of_side_preserving_antitone {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (z₀ : {x : S // x ≠ x₀}) (g₁ : Perm S)
    (hg₁0 : g₁ x₀ = z₀.1) (hg₁z : g₁ z₀.1 = x₀)
    (hLL : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt ⟨g₁ a.1, ha'⟩ z₀)
    (hRR : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt z₀ ⟨g₁ a.1, ha'⟩)
    (hantiL : ∀ a b : {x : S // x ≠ x₀}, lo'.lt a z₀ → lo'.lt b z₀ → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩)
    (hantiR : ∀ a b : {x : S // x ≠ x₀}, lo'.lt z₀ a → lo'.lt z₀ b → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩) :
    ∀ u v : {x : S // x ≠ x₀},
      @Order.linearCyclicOrder S (liftWithBot x₀ lo') z₀.1 (g₁ u.1) (g₁ v.1) ↔ lo'.lt v u := by
  intro u v
  have hu_ne : g₁ u.1 ≠ z₀.1 := fun h ↦ u.2 (g₁.injective (h.trans hg₁0.symm))
  have hv_ne : g₁ v.1 ≠ z₀.1 := fun h ↦ v.2 (g₁.injective (h.trans hg₁0.symm))
  rw [liftWithBot_cyclic_base_z₀ x₀ lo' z₀ ⟨g₁ u.1, hu_ne⟩ ⟨g₁ v.1, hv_ne⟩]
  have hne_of_lt : ∀ w : {x : S // x ≠ x₀}, lo'.lt w z₀ → g₁ w.1 ≠ x₀ := fun w hw h ↦
    @lt_irrefl _ lo'.toPreorder z₀ (Subtype.ext (g₁.injective (h.trans hg₁z.symm)) ▸ hw)
  have hne_of_gt : ∀ w : {x : S // x ≠ x₀}, lo'.lt z₀ w → g₁ w.1 ≠ x₀ := fun w hw h ↦
    @lt_irrefl _ lo'.toPreorder z₀ (Subtype.ext (g₁.injective (h.trans hg₁z.symm)) ▸ hw)
  rcases @lt_trichotomy _ lo' u z₀ with huL | huEq | huR <;>
    rcases @lt_trichotomy _ lo' v z₀ with hvL | hvEq | hvR
  · have hu' := hne_of_lt u huL; have hv' := hne_of_lt v hvL
    have h1 := hLL u huL hu'; have h2 := hLL v hvL hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · rcases @lt_trichotomy _ lo' v u with hvu | rfl | huv
        · exact hvu
        · exact absurd h (@lt_irrefl _ lo'.toPreorder _)
        · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ (hantiL u v huL hvL huv hu' hv'))
    · exact fun hvu ↦ Or.inr (Or.inr
        ⟨hu', hv', Or.inr (Or.inr ⟨h1, h2, hantiL v u hvL huL hvu hv' hu'⟩)⟩)
  · subst hvEq
    have hu' := hne_of_lt u huL; have h1 := hLL u huL hu'
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, hq', _⟩)
      · exact absurd h hu'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd hg₁z hq'
    · intro hlt; exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ huL)
  · have hu' := hne_of_lt u huL; have hv' := hne_of_gt v hvR
    have h1 := hLL u huL hu'; have h2 := hRR v hvR hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h2)
    · intro hlt
      exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ (@lt_trans _ lo'.toPreorder _ _ _ huL hvR))
  · subst huEq
    have hv' := hne_of_lt v hvL
    exact ⟨fun _ ↦ hvL, fun _ ↦ Or.inl ⟨hg₁z, hv', hLL v hvL hv'⟩⟩
  · subst huEq; subst hvEq
    constructor
    · rintro (⟨_, hq', _⟩ | ⟨_, hp', _⟩ | ⟨hp', _⟩)
      · exact absurd hg₁z hq'
      · exact absurd hg₁z hp'
      · exact absurd hg₁z hp'
    · intro h; exact absurd h (@lt_irrefl _ lo'.toPreorder _)
  · subst huEq
    have hv' := hne_of_gt v hvR; have h2 := hRR v hvR hv'
    constructor
    · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨hp', _⟩)
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h2)
      · exact absurd h hv'
      · exact absurd hg₁z hp'
    · intro hlt; exact absurd hlt (@lt_asymm _ lo'.toPreorder _ _ hvR)
  · have hu' := hne_of_gt u huR; have hv' := hne_of_lt v hvL
    exact ⟨fun _ ↦ @lt_trans _ lo'.toPreorder _ _ _ hvL huR,
      fun _ ↦ Or.inr (Or.inr ⟨hu', hv', Or.inl ⟨hRR u huR hu', hLL v hvL hv'⟩⟩)⟩
  · subst hvEq
    have hu' := hne_of_gt u huR
    exact ⟨fun _ ↦ huR, fun _ ↦ Or.inr (Or.inl ⟨hg₁z, hu', hRR u huR hu'⟩)⟩
  · have hu' := hne_of_gt u huR; have hv' := hne_of_gt v hvR
    have h1 := hRR u huR hu'; have h2 := hRR v hvR hv'
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩⟩)
      · exact absurd h hu'
      · exact absurd h hv'
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h2)
      · rcases @lt_trichotomy _ lo' v u with hvu | rfl | huv
        · exact hvu
        · exact absurd h (@lt_irrefl _ lo'.toPreorder _)
        · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ (hantiR u v huR hvR huv hu' hv'))
      · exact absurd h (@lt_asymm _ lo'.toPreorder _ _ h1)
    · exact fun hvu ↦ Or.inr (Or.inr
        ⟨hu', hv', Or.inr (Or.inl ⟨h1, h2, hantiR v u hvR huR hvu hv' hu'⟩)⟩)

private lemma strictMono_map_ordered_triple {α : Type*} (lo' : LinearOrder α)
    {σ : Perm α} (hsm : @StrictMono _ _ lo'.toPreorder lo'.toPreorder σ)
    {x₀ x₁ x₂ y₀ y₁ y₂ : α} (h01 : lo'.lt x₀ x₁) (h12 : lo'.lt x₁ x₂)
    (h01' : lo'.lt y₀ y₁) (h12' : lo'.lt y₁ y₂)
    (hs0 : σ x₀ = y₀ ∨ σ x₀ = y₁ ∨ σ x₀ = y₂)
    (hs1 : σ x₁ = y₀ ∨ σ x₁ = y₁ ∨ σ x₁ = y₂)
    (hs2 : σ x₂ = y₀ ∨ σ x₂ = y₁ ∨ σ x₂ = y₂) :
    σ x₀ = y₀ ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ := by
  have hx01 : x₀ ≠ x₁ := fun h ↦ @lt_irrefl _ lo'.toPreorder _ (h ▸ h01)
  have hx12 : x₁ ≠ x₂ := fun h ↦ @lt_irrefl _ lo'.toPreorder _ (h ▸ h12)
  have hx02 : x₀ ≠ x₂ :=
    fun h ↦ @lt_irrefl _ lo'.toPreorder _ (h ▸ @lt_trans _ lo'.toPreorder _ _ _ h01 h12)
  have hy02 : lo'.lt y₀ y₂ := @lt_trans _ lo'.toPreorder _ _ _ h01' h12'
  have h1 := hsm h01
  have h2 := hsm h12
  rcases hs0 with hs0 | hs0 | hs0 <;> rcases hs1 with hs1 | hs1 | hs1 <;>
    rcases hs2 with hs2 | hs2 | hs2
  all_goals first
    | exact ⟨hs0, hs1, hs2⟩
    | exact absurd (σ.injective (hs0.trans hs1.symm)) hx01
    | exact absurd (σ.injective (hs0.trans hs2.symm)) hx02
    | exact absurd (σ.injective (hs1.trans hs2.symm)) hx12
    | exact False.elim (@lt_asymm _ lo'.toPreorder _ _ h01' (hs0 ▸ hs1 ▸ h1))
    | exact False.elim (@lt_asymm _ lo'.toPreorder _ _ hy02 (hs0 ▸ hs1 ▸ h1))
    | exact False.elim (@lt_asymm _ lo'.toPreorder _ _ h12' (hs0 ▸ hs1 ▸ h1))
    | exact False.elim (@lt_asymm _ lo'.toPreorder _ _ h12' (hs1 ▸ hs2 ▸ h2))
    | exact False.elim (@lt_asymm _ lo'.toPreorder _ _ hy02 (hs1 ▸ hs2 ▸ h2))

private lemma ord_square_orbit_same_side {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (hd : @DenselyOrdered _ lo'.toLT)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ a b : {x : S // x ≠ x₀})
    (hside : (lo'.lt a z₀ ∧ lo'.lt b z₀) ∨ (lo'.lt z₀ a ∧ lo'.lt z₀ b)) :
    ∃ σ ∈ G_ord, σ z₀ = z₀ ∧ (σ * σ) a = b := by
  classical
  have hstep_lt : ∀ p q : {x : S // x ≠ x₀},
      (lo'.lt p q ∧ lo'.lt q z₀) ∨ (lo'.lt z₀ p ∧ lo'.lt p q) →
      ∃ σ ∈ G_ord, σ z₀ = z₀ ∧ (σ * σ) p = q := by
    intro p q hpq
    have hpq_lt : lo'.lt p q := hpq.elim And.left And.right
    obtain ⟨c, hpc, hcq⟩ := @exists_between _ lo'.toLT hd p q hpq_lt
    have hpc_ne : p ≠ c := fun h ↦ @lt_irrefl _ lo'.toPreorder p (h ▸ hpc)
    have hcq_ne : c ≠ q := fun h ↦ @lt_irrefl _ lo'.toPreorder c (h ▸ hcq)
    have hz_ne : z₀ ≠ p ∧ z₀ ≠ c ∧ z₀ ≠ q := by
      rcases hpq with ⟨hpq', hqz⟩ | ⟨hzp, _⟩
      · have hpz := @lt_trans _ lo'.toPreorder _ _ _ hpq' hqz
        have hcz := @lt_trans _ lo'.toPreorder _ _ _ hcq hqz
        exact ⟨fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hpz),
          fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hcz),
          fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hqz)⟩
      · have hzc := @lt_trans _ lo'.toPreorder _ _ _ hzp hpc
        have hzq := @lt_trans _ lo'.toPreorder _ _ _ hzc hcq
        exact ⟨fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hzp),
          fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hzc),
          fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hzq)⟩
    have hcard : ({p, c, z₀} : Finset _).card = ({c, q, z₀} : Finset _).card := by
      rw [Finset.card_insert_of_notMem (by simp [hpc_ne, hz_ne.1.symm]),
        Finset.card_pair hz_ne.2.1.symm,
        Finset.card_insert_of_notMem (by simp [hcq_ne, hz_ne.2.1.symm]),
        Finset.card_pair hz_ne.2.2.symm]
    obtain ⟨⟨σ, hσ⟩, hσeq⟩ := hG_ord_hh {p, c, z₀} {c, q, z₀} hcard
    have hsm := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' σ).mp (hG_ord_le hσ)
    have hmem_of : ∀ x ∈ ({p, c, z₀} : Finset _), σ x ∈ ({c, q, z₀} : Finset _) := fun x hx ↦
      hσeq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
    have hsp := hmem_of p (by simp)
    have hsc := hmem_of c (by simp)
    have hsz := hmem_of z₀ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsp hsc hsz
    have htriple : σ p = c ∧ σ c = q ∧ σ z₀ = z₀ := by
      rcases hpq with ⟨_, hqz⟩ | ⟨hzp, _⟩
      · have hcz : lo'.lt c z₀ := @lt_trans _ lo'.toPreorder _ _ _ hcq hqz
        exact strictMono_map_ordered_triple lo' hsm hpc hcz hcq hqz hsp hsc hsz
      · have hzc : lo'.lt z₀ c := @lt_trans _ lo'.toPreorder _ _ _ hzp hpc
        have rot : ∀ {w : {x : S // x ≠ x₀}},
            w = c ∨ w = q ∨ w = z₀ → w = z₀ ∨ w = c ∨ w = q :=
          fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim (Or.inr ∘ Or.inr) Or.inl)
        have h := strictMono_map_ordered_triple lo' hsm hzp hpc hzc hcq
          (rot hsz) (rot hsp) (rot hsc)
        exact ⟨h.2.1, h.2.2, h.1⟩
    exact ⟨σ, hσ, htriple.2.2, by change σ (σ p) = q; rw [htriple.1, htriple.2.1]⟩
  rcases @lt_trichotomy _ lo' a b with hab | rfl | hba
  · exact hstep_lt a b
      (hside.elim (fun ⟨_, hb⟩ ↦ Or.inl ⟨hab, hb⟩) (fun ⟨ha, _⟩ ↦ Or.inr ⟨ha, hab⟩))
  · exact ⟨1, G_ord.one_mem, rfl, rfl⟩
  · obtain ⟨σ, hσ, hσz, hσba⟩ :=
      hstep_lt b a (hside.elim (fun ⟨ha, _⟩ ↦ Or.inl ⟨hba, ha⟩) (fun ⟨_, hb⟩ ↦ Or.inr ⟨hb, hba⟩))
    refine ⟨σ⁻¹, G_ord.inv_mem hσ, by simpa using congrArg (⇑(σ⁻¹)) hσz.symm, ?_⟩
    have : (σ * σ)⁻¹ a = b := by simpa using congrArg (⇑((σ * σ)⁻¹)) hσba.symm
    simpa [mul_inv_rev] using this

private lemma conj_same_side_of_swap {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀}) (hd : @DenselyOrdered _ lo'.toLT)
    {G : Subgroup (Perm S)}
    (hG_stab_dir : ∀ τ ∈ stabSubgroup G x₀, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le_stab : G_ord ≤ stabSubgroup G x₀)
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ : {x : S // x ≠ x₀})
    {φ : Perm S} (hφG : φ ∈ G) (hφ0 : φ x₀ = z₀.1) (hφz : φ z₀.1 = x₀)
    {a b : {x : S // x ≠ x₀}}
    (hside : (lo'.lt a z₀ ∧ lo'.lt b z₀) ∨ (lo'.lt z₀ a ∧ lo'.lt z₀ b))
    (ha' : φ a.1 ≠ x₀) (hb' : φ b.1 ≠ x₀) :
    (lo'.lt ⟨φ a.1, ha'⟩ z₀ ∧ lo'.lt ⟨φ b.1, hb'⟩ z₀) ∨
      (lo'.lt z₀ ⟨φ a.1, ha'⟩ ∧ lo'.lt z₀ ⟨φ b.1, hb'⟩) := by
  obtain ⟨σ, hσ, hσz, hσab⟩ :=
    ord_square_orbit_same_side x₀ lo' hd hG_ord_hh hG_ord_le z₀ a b hside
  let ψ := φ * Order.extendFixingPoint x₀ σ * φ⁻¹
  have hψG : ψ ∈ G :=
    G.mul_mem (G.mul_mem hφG (mem_stabSubgroup_iff.mp (hG_ord_le_stab hσ))) (G.inv_mem hφG)
  have hψ0 : ψ x₀ = x₀ := by
    change φ (Order.extendFixingPoint x₀ σ (φ⁻¹ x₀)) = x₀
    rw [show φ⁻¹ x₀ = z₀.1 by simpa using congrArg (⇑(φ⁻¹)) hφz.symm,
      Order.extendFixingPoint_apply_ne x₀ σ z₀.2, congrArg Subtype.val hσz, hφz]
  have hψz : ψ z₀.1 = z₀.1 := by
    change φ (Order.extendFixingPoint x₀ σ (φ⁻¹ z₀.1)) = z₀.1
    rw [show φ⁻¹ z₀.1 = x₀ by simpa using congrArg (⇑(φ⁻¹)) hφ0.symm,
      Order.extendFixingPoint_apply_self, hφ0]
  let τ₁ := restrictFixingPoint x₀ ψ hψ0
  have hτ₂_sm : @StrictMono _ _ lo'.toPreorder lo'.toPreorder (τ₁ * τ₁) := by
    rcases hG_stab_dir τ₁ (restrictFixingPoint_mem_stabSubgroup hψG hψ0) with h | h
    · exact fun p q hpq ↦ h (h hpq)
    · exact fun p q hpq ↦ h (h hpq)
  have hτ₁z : τ₁ z₀ = z₀ := Subtype.ext hψz
  have hτ₂z : (τ₁ * τ₁) z₀ = z₀ := by change τ₁ (τ₁ z₀) = z₀; rw [hτ₁z, hτ₁z]
  have hτ₂ab : (τ₁ * τ₁) ⟨φ a.1, ha'⟩ = ⟨φ b.1, hb'⟩ := Subtype.ext (by
    have hψ2 : (ψ * ψ) (φ a.1) = φ b.1 := by
      have : ψ * ψ = φ * Order.extendFixingPoint x₀ (σ * σ) * φ⁻¹ := by
        rw [map_mul]; simp only [ψ]; group
      rw [this]; change φ (Order.extendFixingPoint x₀ (σ * σ) (φ⁻¹ (φ a.1))) = φ b.1
      rw [coe_inv, Equiv.symm_apply_apply,
        Order.extendFixingPoint_apply_ne x₀ (σ * σ) a.2, congrArg Subtype.val hσab]
    exact hψ2)
  rcases @lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀ with h | he | h
  · exact Or.inl ⟨h, hτ₂ab ▸ hτ₂z ▸ hτ₂_sm h⟩
  · exact absurd (congrArg Subtype.val he) (fun h' ↦ a.2 (φ.injective (h'.trans hφ0.symm)))
  · exact Or.inr ⟨h, hτ₂ab ▸ hτ₂z ▸ hτ₂_sm h⟩

private lemma sides_dichotomy_of_swap {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀})
    (hd : @DenselyOrdered _ lo'.toLT) (hM : @NoMaxOrder _ lo'.toLT)
    {G : Subgroup (Perm S)}
    (hG_stab_dir : ∀ τ ∈ stabSubgroup G x₀, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le_stab : G_ord ≤ stabSubgroup G x₀)
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ : {x : S // x ≠ x₀})
    {φ : Perm S} (hφG : φ ∈ G) (hφ0 : φ x₀ = z₀.1) (hφz : φ z₀.1 = x₀) :
    ((∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀) ∧
     (∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩)) ∨
    ((∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩) ∧
     (∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀)) := by
  obtain ⟨b₀, hb₀⟩ := @exists_gt _ lo'.toLT hM z₀
  have hb₀_ne : b₀ ≠ z₀ := fun h ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hb₀)
  have hφb_ne : φ b₀.1 ≠ x₀ := fun h ↦ hb₀_ne (Subtype.ext (φ.injective (h.trans hφz.symm)))
  have hφinv0 : φ⁻¹ x₀ = z₀.1 := by simpa using congrArg (⇑(φ⁻¹)) hφz.symm
  have hφinvz : φ⁻¹ z₀.1 = x₀ := by simpa using congrArg (⇑(φ⁻¹)) hφ0.symm
  have h_no_same : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha',
      ((lo'.lt ⟨φ b₀.1, hφb_ne⟩ z₀ ∧ lo'.lt ⟨φ a.1, ha'⟩ z₀) ∨
       (lo'.lt z₀ ⟨φ b₀.1, hφb_ne⟩ ∧ lo'.lt z₀ ⟨φ a.1, ha'⟩)) → False := fun a ha ha' hs ↦ by
    rcases conj_same_side_of_swap x₀ lo' hd hG_stab_dir hG_ord_hh hG_ord_le_stab hG_ord_le z₀
        (G.inv_mem hφG) hφinv0 hφinvz hs (by simpa using b₀.2) (by simpa using a.2) with
        ⟨h1, _⟩ | ⟨_, h2⟩
    · have hsub : (⟨φ⁻¹ (φ b₀.1), by simpa using b₀.2⟩ : {x : S // x ≠ x₀}) = b₀ :=
        Subtype.ext (φ.symm_apply_apply b₀.1)
      rw [hsub] at h1; exact @lt_asymm _ lo'.toPreorder _ _ hb₀ h1
    · have hsub : (⟨φ⁻¹ (φ a.1), by simpa using a.2⟩ : {x : S // x ≠ x₀}) = a :=
        Subtype.ext (φ.symm_apply_apply a.1)
      rw [hsub] at h2; exact @lt_asymm _ lo'.toPreorder _ _ ha h2
  rcases @lt_trichotomy _ lo' ⟨φ b₀.1, hφb_ne⟩ z₀ with hφbL | he | hφbR
  · left
    refine ⟨fun a ha ha' ↦ (conj_same_side_of_swap x₀ lo' hd hG_stab_dir hG_ord_hh hG_ord_le_stab
        hG_ord_le z₀ hφG hφ0 hφz (Or.inr ⟨hb₀, ha⟩) hφb_ne ha').resolve_right
        (fun ⟨h1, _⟩ ↦ @lt_asymm _ lo'.toPreorder _ _ hφbL h1) |>.2, fun a ha ha' ↦ ?_⟩
    rcases @lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀ with hL | he' | hR
    · exact False.elim (h_no_same a ha ha' (Or.inl ⟨hφbL, hL⟩))
    · exact absurd (congrArg Subtype.val he') (fun h' ↦ a.2 (φ.injective (h'.trans hφ0.symm)))
    · exact hR
  · exact absurd (congrArg Subtype.val he) (fun h' ↦ b₀.2 (φ.injective (h'.trans hφ0.symm)))
  · right
    refine ⟨fun a ha ha' ↦ (conj_same_side_of_swap x₀ lo' hd hG_stab_dir hG_ord_hh hG_ord_le_stab
        hG_ord_le z₀ hφG hφ0 hφz (Or.inr ⟨hb₀, ha⟩) hφb_ne ha').resolve_left
        (fun ⟨h1, _⟩ ↦ @lt_asymm _ lo'.toPreorder _ _ hφbR h1) |>.2, fun a ha ha' ↦ ?_⟩
    rcases @lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ z₀ with hL | he' | hR
    · exact hL
    · exact absurd (congrArg Subtype.val he') (fun h' ↦ a.2 (φ.injective (h'.trans hφ0.symm)))
    · exact False.elim (h_no_same a ha ha' (Or.inr ⟨hφbR, hR⟩))

private lemma fivefold_conj_setup {S : Type*} (x₀ : S) (lo' : LinearOrder {x : S // x ≠ x₀})
    {G : Subgroup (Perm S)}
    (hG_stab_dir : ∀ τ ∈ stabSubgroup G x₀, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le_stab : G_ord ≤ stabSubgroup G x₀)
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ : {x : S // x ≠ x₀})
    {φ : Perm S} (hφG : φ ∈ G) (hφ0 : φ x₀ = z₀.1) (hφz : φ z₀.1 = x₀)
    {a b : {x : S // x ≠ x₀}} (hza : lo'.lt z₀ a) (hab : lo'.lt a b)
    (ha' : φ a.1 ≠ x₀) :
    ∃ (t s : Perm {x : S // x ≠ x₀}) (τf : Perm {x : S // x ≠ x₀})
      (hv1_ne : φ⁻¹ (t⁻¹ b).1 ≠ x₀) (hv0_ne : φ⁻¹ (t⁻¹ z₀).1 ≠ x₀),
      t z₀ = a ∧ s ⟨φ a.1, ha'⟩ = z₀ ∧
      @StrictMono _ _ lo'.toPreorder lo'.toPreorder s ∧
      lo'.lt z₀ (t⁻¹ b) ∧ lo'.lt (t⁻¹ z₀) z₀ ∧
      (@StrictMono _ _ lo'.toPreorder lo'.toPreorder τf ∨
        @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τf) ∧
      (∀ hsz_ne : φ (s z₀).1 ≠ x₀, τf z₀ = ⟨φ (s z₀).1, hsz_ne⟩) ∧
      τf ⟨φ⁻¹ (t⁻¹ z₀).1, hv0_ne⟩ = z₀ ∧
      (∀ hb' : φ b.1 ≠ x₀, ∀ hsb_ne : φ (s ⟨φ b.1, hb'⟩).1 ≠ x₀,
        τf ⟨φ⁻¹ (t⁻¹ b).1, hv1_ne⟩ = ⟨φ (s ⟨φ b.1, hb'⟩).1, hsb_ne⟩) := by
  obtain ⟨⟨t, ht⟩, htz⟩ := hG_ord_hh.isPretransitive.exists_smul_eq z₀ a
  change t z₀ = a at htz
  obtain ⟨⟨s, hs⟩, hsb⟩ := hG_ord_hh.isPretransitive.exists_smul_eq ⟨φ a.1, ha'⟩ z₀
  change s ⟨φ a.1, ha'⟩ = z₀ at hsb
  have ht_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' t).mp (hG_ord_le ht)
  have hs_m := (@Order.mem_orderAutSubgroup_iff_strictMono _ lo' s).mp (hG_ord_le hs)
  let f := φ * Order.extendFixingPoint x₀ s * φ * Order.extendFixingPoint x₀ t * φ
  have hfG : f ∈ G := G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hφG
    (mem_stabSubgroup_iff.mp (hG_ord_le_stab hs))) hφG)
    (mem_stabSubgroup_iff.mp (hG_ord_le_stab ht))) hφG
  have hfx₀ : f x₀ = x₀ := by
    change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t (φ x₀)))) = x₀
    rw [hφ0, Order.extendFixingPoint_apply_ne x₀ t z₀.2, congrArg Subtype.val htz,
      Order.extendFixingPoint_apply_ne x₀ s ha', congrArg Subtype.val hsb, hφz]
  let τf := restrictFixingPoint x₀ f hfx₀
  have hτf_dir := hG_stab_dir τf (restrictFixingPoint_mem_stabSubgroup hfG hfx₀)
  have htinv_R : lo'.lt z₀ (t⁻¹ b) := by
    by_contra hle; rcases (@lt_trichotomy _ lo' z₀ (t⁻¹ b)).resolve_left hle with he | hlt
    · exact @lt_irrefl _ lo'.toPreorder a
        ((htz.symm.trans ((congrArg (⇑t) he).trans (t.apply_symm_apply b))) ▸ hab)
    · have h1 := ht_m hlt
      rw [htz, coe_inv, Equiv.apply_symm_apply] at h1
      exact @lt_asymm _ lo'.toPreorder _ _ hab h1
  have htinv_L : lo'.lt (t⁻¹ z₀) z₀ := by
    by_contra hge; rcases (@lt_trichotomy _ lo' (t⁻¹ z₀) z₀).resolve_left hge with he | hgt
    · have heq : a = z₀ :=
        htz.symm.trans ((congrArg (⇑t) he.symm).trans (t.apply_symm_apply z₀))
      exact @lt_irrefl _ lo'.toPreorder z₀ (heq ▸ hza)
    · have h1 := ht_m hgt
      rw [htz, coe_inv, Equiv.apply_symm_apply] at h1
      exact @lt_asymm _ lo'.toPreorder _ _ hza h1
  have hv1_ne : φ⁻¹ (t⁻¹ b).1 ≠ x₀ := fun h ↦ by
    have h1 : t⁻¹ b = z₀ := Subtype.ext (by simpa [hφ0] using congrArg (⇑φ) h)
    rw [h1] at htinv_R
    exact @lt_irrefl _ lo'.toPreorder z₀ htinv_R
  have hv0_ne : φ⁻¹ (t⁻¹ z₀).1 ≠ x₀ := fun h ↦ by
    have h1 : t⁻¹ z₀ = z₀ := Subtype.ext (by simpa [hφ0] using congrArg (⇑φ) h)
    rw [h1] at htinv_L
    exact @lt_irrefl _ lo'.toPreorder z₀ htinv_L
  refine ⟨t, s, τf, hv1_ne, hv0_ne, htz, hsb, hs_m, htinv_R, htinv_L, hτf_dir, ?_, ?_, ?_⟩
  · intro hsz_ne
    refine Subtype.ext ?_
    change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t (φ z₀.1)))) = _
    rw [hφz, Order.extendFixingPoint_apply_self, hφ0,
      Order.extendFixingPoint_apply_ne x₀ s z₀.2]
  · refine Subtype.ext ?_
    change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t
      (φ (φ⁻¹ (t⁻¹ z₀).1))))) = z₀.1
    rw [coe_inv, Equiv.apply_symm_apply,
      Order.extendFixingPoint_apply_ne x₀ t (t⁻¹ z₀).2,
      show (t ⟨(t⁻¹ z₀).1, (t⁻¹ z₀).2⟩).1 = z₀.1 from
        congrArg Subtype.val (t.apply_symm_apply z₀), hφz,
      Order.extendFixingPoint_apply_self, hφ0]
  · intro hb' hsb_ne
    refine Subtype.ext ?_
    change φ (Order.extendFixingPoint x₀ s (φ (Order.extendFixingPoint x₀ t
      (φ (φ⁻¹ (t⁻¹ b).1))))) = _
    rw [coe_inv, Equiv.apply_symm_apply,
      Order.extendFixingPoint_apply_ne x₀ t (t⁻¹ b).2,
      show (t ⟨(t⁻¹ b).1, (t⁻¹ b).2⟩).1 = b.1 from
        congrArg Subtype.val (t.apply_symm_apply b),
      Order.extendFixingPoint_apply_ne x₀ s hb']

private lemma swap_mono_right_of_side_swap {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀})
    {G : Subgroup (Perm S)}
    (hG_stab_dir : ∀ τ ∈ stabSubgroup G x₀, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le_stab : G_ord ≤ stabSubgroup G x₀)
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ : {x : S // x ≠ x₀})
    {φ : Perm S} (hφG : φ ∈ G) (hφ0 : φ x₀ = z₀.1) (hφz : φ z₀.1 = x₀)
    (hRL : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀)
    (hLR : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩) :
    ∀ a b : {x : S // x ≠ x₀}, lo'.lt z₀ a → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨φ a.1, ha'⟩ ⟨φ b.1, hb'⟩ := by
  intro a b hza hab ha' hb'
  by_contra hnot
  have hba : lo'.lt ⟨φ b.1, hb'⟩ ⟨φ a.1, ha'⟩ :=
    (@lt_trichotomy _ lo' ⟨φ b.1, hb'⟩ ⟨φ a.1, ha'⟩).resolve_right (fun h ↦ h.elim
      (fun he ↦ @lt_irrefl _ lo'.toPreorder a
        (Subtype.ext (φ.injective (congrArg Subtype.val he)) ▸ hab))
      hnot)
  obtain ⟨t, s, τf, hv1_ne, hv0_ne, _, hsb, hs_m, htinv_R, htinv_L, hτf_dir,
      hfz_eq, hfv0, hfv1_eq⟩ :=
    fivefold_conj_setup x₀ lo' hG_stab_dir hG_ord_hh hG_ord_le_stab hG_ord_le
      z₀ hφG hφ0 hφz hza hab ha'
  let v₁ : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ b).1, hv1_ne⟩
  have hv1_L : lo'.lt v₁ z₀ := by
    by_contra hge; rcases (@lt_trichotomy _ lo' v₁ z₀).resolve_left hge with he | hgt
    · exact (t⁻¹ b).2 (by simpa [v₁, hφz] using congrArg (⇑φ) (congrArg Subtype.val he))
    · have h1 := hRL v₁ hgt (by simpa [v₁] using (t⁻¹ b).2)
      have hsub : (⟨φ v₁.1, by simpa [v₁] using (t⁻¹ b).2⟩ : {x : S // x ≠ x₀}) =
          t⁻¹ b := Subtype.ext (φ.apply_symm_apply (t⁻¹ b).1)
      exact @lt_asymm _ lo'.toPreorder _ _ htinv_R (hsub ▸ h1)
  let v₀ : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ z₀).1, hv0_ne⟩
  have hv0_R : lo'.lt z₀ v₀ := by
    by_contra hle; rcases (@lt_trichotomy _ lo' z₀ v₀).resolve_left hle with he | hlt
    · exact (t⁻¹ z₀).2 (by simpa [v₀, hφz] using congrArg (⇑φ) (congrArg Subtype.val he).symm)
    · have h1 := hLR v₀ hlt (by simpa [v₀] using (t⁻¹ z₀).2)
      have hsub : (⟨φ v₀.1, by simpa [v₀] using (t⁻¹ z₀).2⟩ : {x : S // x ≠ x₀}) =
          t⁻¹ z₀ := Subtype.ext (φ.apply_symm_apply (t⁻¹ z₀).1)
      exact @lt_asymm _ lo'.toPreorder _ _ htinv_L (hsub ▸ h1)
  have hfz_L : lo'.lt (τf z₀) z₀ := by
    have hsz_R : lo'.lt z₀ (s z₀) := by have h1 := hs_m (hRL a hza ha'); rwa [hsb] at h1
    have hsz_ne : φ (s z₀).1 ≠ x₀ := fun h ↦ by
      have hs := Subtype.ext (φ.injective (h.trans hφz.symm))
      rw [hs] at hsz_R
      exact @lt_irrefl _ lo'.toPreorder z₀ hsz_R
    exact (hfz_eq hsz_ne).symm ▸ hRL (s z₀) hsz_R hsz_ne
  have hfv1_R : lo'.lt z₀ (τf v₁) := by
    have hsb_L : lo'.lt (s ⟨φ b.1, hb'⟩) z₀ := by have h1 := hs_m hba; rwa [hsb] at h1
    have hsb_ne : φ (s ⟨φ b.1, hb'⟩).1 ≠ x₀ := fun h ↦ @lt_irrefl _ lo'.toPreorder z₀
      (Subtype.ext (φ.injective (h.trans hφz.symm)) ▸ hsb_L)
    exact (hfv1_eq hb' hsb_ne).symm ▸ hLR (s ⟨φ b.1, hb'⟩) hsb_L hsb_ne
  rcases hτf_dir with hsm | hsa
  · exact @lt_asymm _ lo'.toPreorder _ _
      (@lt_trans _ lo'.toPreorder _ _ _ hfz_L hfv1_R) (hsm hv1_L)
  · exact @lt_asymm _ lo'.toPreorder _ _ (hfv0 ▸ hfz_L) (hsa hv0_R)

private lemma swap_anti_right_of_side_pres {S : Type*} (x₀ : S)
    (lo' : LinearOrder {x : S // x ≠ x₀})
    {G : Subgroup (Perm S)}
    (hG_stab_dir : ∀ τ ∈ stabSubgroup G x₀, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ)
    {G_ord : Subgroup (Perm {x : S // x ≠ x₀})}
    (hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀})
    (hG_ord_le_stab : G_ord ≤ stabSubgroup G x₀)
    (hG_ord_le : G_ord ≤ @Order.orderAutSubgroup _ lo')
    (z₀ : {x : S // x ≠ x₀})
    {φ : Perm S} (hφG : φ ∈ G) (hφ0 : φ x₀ = z₀.1) (hφz : φ z₀.1 = x₀)
    (hRR : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt z₀ ⟨φ a.1, ha'⟩)
    (hLL : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt ⟨φ a.1, ha'⟩ z₀) :
    ∀ a b : {x : S // x ≠ x₀}, lo'.lt z₀ a → lo'.lt a b →
      ∀ ha' hb', lo'.lt ⟨φ b.1, hb'⟩ ⟨φ a.1, ha'⟩ := by
  intro a b hza hab ha' hb'
  by_contra hnot
  have hba : lo'.lt ⟨φ a.1, ha'⟩ ⟨φ b.1, hb'⟩ :=
    (@lt_trichotomy _ lo' ⟨φ a.1, ha'⟩ ⟨φ b.1, hb'⟩).resolve_right (fun h ↦ h.elim
      (fun he ↦ @lt_irrefl _ lo'.toPreorder a
        (Subtype.ext (φ.injective (congrArg Subtype.val he)) ▸ hab))
      hnot)
  obtain ⟨t, s, τf, hv1_ne, hv0_ne, _, hsb, hs_m, htinv_R, htinv_L, hτf_dir,
      hfz_eq, hfv0, hfv1_eq⟩ :=
    fivefold_conj_setup x₀ lo' hG_stab_dir hG_ord_hh hG_ord_le_stab hG_ord_le
      z₀ hφG hφ0 hφz hza hab ha'
  let v₀ : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ z₀).1, hv0_ne⟩
  have hv0_L : lo'.lt v₀ z₀ := by
    by_contra hge; rcases (@lt_trichotomy _ lo' v₀ z₀).resolve_left hge with he | hgt
    · exact (t⁻¹ z₀).2 (by simpa [v₀, hφz] using congrArg (⇑φ) (congrArg Subtype.val he))
    · have h1 := hRR v₀ hgt (by simpa [v₀] using (t⁻¹ z₀).2)
      have hsub : (⟨φ v₀.1, by simpa [v₀] using (t⁻¹ z₀).2⟩ : {x : S // x ≠ x₀}) =
          t⁻¹ z₀ := Subtype.ext (φ.apply_symm_apply (t⁻¹ z₀).1)
      exact @lt_asymm _ lo'.toPreorder _ _ htinv_L (hsub ▸ h1)
  let v₁ : {x : S // x ≠ x₀} := ⟨φ⁻¹ (t⁻¹ b).1, hv1_ne⟩
  have hv1_R : lo'.lt z₀ v₁ := by
    by_contra hle; rcases (@lt_trichotomy _ lo' z₀ v₁).resolve_left hle with he | hlt
    · exact (t⁻¹ b).2 (by simpa [v₁, hφz] using congrArg (⇑φ) (congrArg Subtype.val he).symm)
    · have h1 := hLL v₁ hlt (by simpa [v₁] using (t⁻¹ b).2)
      have hsub : (⟨φ v₁.1, by simpa [v₁] using (t⁻¹ b).2⟩ : {x : S // x ≠ x₀}) =
          t⁻¹ b := Subtype.ext (φ.apply_symm_apply (t⁻¹ b).1)
      exact @lt_asymm _ lo'.toPreorder _ _ htinv_R (hsub ▸ h1)
  have hfz_L : lo'.lt (τf z₀) z₀ := by
    have hsz_L : lo'.lt (s z₀) z₀ := by have h1 := hs_m (hRR a hza ha'); rwa [hsb] at h1
    have hsz_ne : φ (s z₀).1 ≠ x₀ := fun h ↦ by
      have hs := Subtype.ext (φ.injective (h.trans hφz.symm))
      rw [hs] at hsz_L
      exact @lt_irrefl _ lo'.toPreorder z₀ hsz_L
    exact (hfz_eq hsz_ne).symm ▸ hLL (s z₀) hsz_L hsz_ne
  have hfv1_R : lo'.lt z₀ (τf v₁) := by
    have hsb_R : lo'.lt z₀ (s ⟨φ b.1, hb'⟩) := by have h1 := hs_m hba; rwa [hsb] at h1
    have hsb_ne : φ (s ⟨φ b.1, hb'⟩).1 ≠ x₀ := fun h ↦ @lt_irrefl _ lo'.toPreorder z₀
      (Subtype.ext (φ.injective (h.trans hφz.symm)) ▸ hsb_R)
    exact (hfv1_eq hb' hsb_ne).symm ▸ hRR (s ⟨φ b.1, hb'⟩) hsb_R hsb_ne
  rcases hτf_dir with hsm | hsa
  · have h1 := hsm hv0_L; rw [hfv0] at h1
    exact @lt_asymm _ lo'.toPreorder _ _ hfz_L h1
  · exact @lt_asymm _ lo'.toPreorder _ _
      (@lt_trans _ lo'.toPreorder _ _ _ hfz_L hfv1_R) (hsa hv1_R)

/-- Separation relation lift from `Aut({x // x ≠ x₀}, B')` to `Aut(S, R)`. -/
theorem separation_case_of_stab_betweennessAut
    {S : Type*} [Infinite S] [TopologicalSpace S] [DiscreteTopology S]
    {G : Subgroup (Perm S)} (hG : IsHighlyHomogeneous G S) (x₀ : S)
    {B' : {x : S // x ≠ x₀} → {x : S // x ≠ x₀} → {x : S // x ≠ x₀} → Prop}
    (hB'_dense : Order.IsDenseLinearBetweenness B')
    (hstab_hh : IsHighlyHomogeneous (stabSubgroup G x₀) {x : S // x ≠ x₀})
    (hstab_2t : IsMultiplyPretransitive (stabSubgroup G x₀) {x : S // x ≠ x₀} 2)
    (hstab_le : stabSubgroup G x₀ ≤ Order.betweennessAutSubgroup B')
    (hstab_dense : IsDenseInSubgroup (stabSubgroup G x₀) (Order.betweennessAutSubgroup B')) :
    ∃ R : S → S → S → S → Prop, Order.IsDenseSeparation R ∧ G ≤ Order.separationAutSubgroup R ∧
      IsDenseInSubgroup G (Order.separationAutSubgroup R) := by
  classical
  -- Step 1: Adjoin `x₀` at the bottom of `lo'` to form `R` and transfer the stabilizer of `x₀`.
  obtain ⟨lo', hd, hm, hM, rfl⟩ := hB'_dense
  let lo := liftWithBot x₀ lo'
  let R := @Order.linearSeparation S lo
  obtain ⟨hd_lo, hM_lo⟩ := liftWithBot_dense_noMax x₀ lo' hd hm hM
  have hcutB_eq :
      Order.betweennessAutSubgroup (@Order.linearBetweenness _ (@Order.cutLinearOrder S lo x₀)) =
      Order.betweennessAutSubgroup (@Order.linearBetweenness _ lo') := by
    ext τ; simp only [Order.mem_betweennessAutSubgroup_iff, Order.linearBetweenness_iff,
      cutLinearOrder_liftWithBot_lt]
  have hmap := hcutB_eq ▸ @Order.map_extendFixingPoint_betweennessAutSubgroup S lo x₀
  have hstab_sep : ∀ g ∈ G, g x₀ = x₀ → g ∈ Order.separationAutSubgroup R := fun g hg hgx ↦ by
    have hmem : g ∈ Order.separationAutSubgroup R ⊓ MulAction.stabilizer (Perm S) x₀ :=
      hmap ▸ ⟨restrictFixingPoint x₀ g hgx, hstab_le (restrictFixingPoint_mem_stabSubgroup hg hgx),
        extendFixingPoint_restrictFixingPoint x₀ g hgx⟩
    exact hmem.1
  let G_stab := stabSubgroup G x₀
  have hinf : Infinite {x : S // x ≠ x₀} := infinite_ne_subtype x₀
  have hG_stab_dir : ∀ τ ∈ G_stab, @StrictMono _ _ lo'.toPreorder lo'.toPreorder τ ∨
      @StrictAnti _ _ lo'.toPreorder lo'.toPreorder τ := fun τ hτ ↦
    (@Order.mem_betweennessAutSubgroup_iff_strictMono_or_strictAnti _ lo' τ).mp (hstab_le hτ)
  let G_ord := G_stab ⊓ @Order.orderAutSubgroup _ lo'
  have hG_ord_hh : IsHighlyHomogeneous G_ord {x : S // x ≠ x₀} :=
    @orderAut_inf_isHighlyHomogeneous_of_betweennessAut _ hinf G_stab hstab_hh hstab_2t lo' hstab_le
  -- Step 2: Show every `g ∈ G` preserves `R` by reducing `g x₀ ≠ x₀` to a basepoint swap `g₁`.
  have hG_le : G ≤ Order.separationAutSubgroup R := by
    intro g hg; by_cases hgx : g x₀ = x₀; · exact hstab_sep g hg hgx
    have hgx_inv : g⁻¹ x₀ ≠ x₀ := fun h ↦ hgx (by simpa using (congrArg g h).symm)
    let z₀ : {x : S // x ≠ x₀} := ⟨g⁻¹ x₀, hgx_inv⟩
    obtain ⟨⟨u, hu⟩, huy⟩ := hG_ord_hh.isPretransitive.exists_smul_eq ⟨g x₀, hgx⟩ z₀
    have huG := mem_stabSubgroup_iff.mp hu.1
    let g₁ : Perm S := Order.extendFixingPoint x₀ u * g
    have hg₁G : g₁ ∈ G := G.mul_mem huG hg
    have hg₁0 : g₁ x₀ = z₀.1 := by
      change Order.extendFixingPoint x₀ u (g x₀) = z₀.1
      rw [Order.extendFixingPoint_apply_ne x₀ u hgx]; exact congrArg Subtype.val huy
    have hg₁z : g₁ z₀.1 = x₀ := by
      change Order.extendFixingPoint x₀ u (g (g⁻¹ x₀)) = x₀
      simp [Order.extendFixingPoint_apply_self]
    have hg₁inv0 : g₁⁻¹ x₀ = z₀.1 := by simpa using congrArg (⇑(g₁⁻¹)) hg₁z.symm
    have hg₁invz : g₁⁻¹ z₀.1 = x₀ := by simpa using congrArg (⇑(g₁⁻¹)) hg₁0.symm
    have hg₁_sep : g₁ ∈ Order.separationAutSubgroup R := by
      rw [@Order.mem_separationAutSubgroup_iff_preserves_or_reverses_cyclic S lo]
      rcases sides_dichotomy_of_swap x₀ lo' hd hM hG_stab_dir hG_ord_hh
          (fun _ h ↦ h.1) (fun _ h ↦ h.2) z₀ hg₁G hg₁0 hg₁z with
          ⟨hRL, hLR⟩ | ⟨hRR, hLL⟩
      · left
        have hRL_inv : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt ⟨g₁⁻¹ a.1, ha'⟩ z₀ :=
          fun a ha ha' ↦ by
            by_contra hge
            rcases (@lt_trichotomy _ lo' ⟨g₁⁻¹ a.1, ha'⟩ z₀).resolve_left hge with he | hR
            · exact a.2 (by simpa [hg₁z] using congrArg (⇑g₁) (congrArg Subtype.val he))
            · have h1 := hRL ⟨g₁⁻¹ a.1, ha'⟩ hR (by simpa using a.2)
              have hsub : (⟨g₁ (g₁⁻¹ a.1), by simpa using a.2⟩ : {x : S // x ≠ x₀}) = a :=
                Subtype.ext (g₁.apply_symm_apply a.1)
              exact @lt_asymm _ lo'.toPreorder _ _ ha (hsub ▸ h1)
        have hLR_inv : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt z₀ ⟨g₁⁻¹ a.1, ha'⟩ :=
          fun a ha ha' ↦ by
            by_contra hle
            rcases (@lt_trichotomy _ lo' z₀ ⟨g₁⁻¹ a.1, ha'⟩).resolve_left hle with he | hL
            · exact a.2 (by simpa [hg₁z] using congrArg (⇑g₁) (congrArg Subtype.val he).symm)
            · have h1 := hLR ⟨g₁⁻¹ a.1, ha'⟩ hL (by simpa using a.2)
              have hsub : (⟨g₁ (g₁⁻¹ a.1), by simpa using a.2⟩ : {x : S // x ≠ x₀}) = a :=
                Subtype.ext (g₁.apply_symm_apply a.1)
              exact @lt_asymm _ lo'.toPreorder _ _ ha (hsub ▸ h1)
        have hmonoR := swap_mono_right_of_side_swap x₀ lo' hG_stab_dir hG_ord_hh
          (fun _ h ↦ h.1) (fun _ h ↦ h.2) z₀ hg₁G hg₁0 hg₁z hRL hLR
        have hmonoR_inv := swap_mono_right_of_side_swap x₀ lo' hG_stab_dir hG_ord_hh
          (fun _ h ↦ h.1) (fun _ h ↦ h.2) z₀ (G.inv_mem hg₁G) hg₁inv0 hg₁invz hRL_inv hLR_inv
        have hmonoL : ∀ a b : {x : S // x ≠ x₀}, lo'.lt a z₀ → lo'.lt b z₀ → lo'.lt a b →
            ∀ ha' hb', lo'.lt ⟨g₁ a.1, ha'⟩ ⟨g₁ b.1, hb'⟩ := fun a b _ hb hab ha' hb' ↦ by
          by_contra hnot
          have hba : lo'.lt ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩ :=
            (@lt_trichotomy _ lo' ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩).resolve_right (fun h ↦ h.elim
              (fun he ↦ @lt_irrefl _ lo'.toPreorder a
                (Subtype.ext (g₁.injective (congrArg Subtype.val he)) ▸ hab))
              hnot)
          have h1 := hmonoR_inv ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩ (hLR b hb hb') hba
            (by simpa using b.2) (by simpa using a.2)
          have hsub1 : (⟨g₁⁻¹ (g₁ b.1), by simpa using b.2⟩ : {x : S // x ≠ x₀}) = b :=
            Subtype.ext (g₁.symm_apply_apply b.1)
          have hsub2 : (⟨g₁⁻¹ (g₁ a.1), by simpa using a.2⟩ : {x : S // x ≠ x₀}) = a :=
            Subtype.ext (g₁.symm_apply_apply a.1)
          rw [hsub1, hsub2] at h1
          exact @lt_asymm _ lo'.toPreorder _ _ hab h1
        have hcut := cyclicOrder_of_cut_map x₀ lo' z₀ g₁ false hg₁0
          (cut_map_of_side_swapping_monotone x₀ lo' z₀ g₁ hg₁0 hg₁z hRL hLR hmonoL
            (fun a b ha _ hab ha' hb' ↦ hmonoR a b ha hab ha' hb'))
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        exact hcut
      · right
        have hantiR := swap_anti_right_of_side_pres x₀ lo' hG_stab_dir hG_ord_hh
          (fun _ h ↦ h.1) (fun _ h ↦ h.2) z₀ hg₁G hg₁0 hg₁z hRR hLL
        obtain ⟨a₀, ha₀⟩ := @exists_lt _ lo'.toLT hm z₀
        obtain ⟨b₀, hb₀⟩ := @exists_gt _ lo'.toLT hM z₀
        obtain ⟨⟨δ, hδ⟩, hδ1, hδ2⟩ := is_two_pretransitive_iff.mp hstab_2t
          (fun h : a₀ = z₀ ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ ha₀))
          (fun h : b₀ = z₀ ↦ @lt_irrefl _ lo'.toPreorder z₀ (h ▸ hb₀))
        have hδ_anti : @StrictAnti _ _ lo'.toPreorder lo'.toPreorder δ := by
          rcases hG_stab_dir δ hδ with hsm | hsa
          · exfalso
            exact @lt_asymm _ lo'.toPreorder _ _ (show lo'.lt (δ z₀) (δ a₀) by
              rw [show δ a₀ = b₀ from hδ1, show δ z₀ = z₀ from hδ2]; exact hb₀) (hsm ha₀)
          · exact hsa
        let φ' := Order.extendFixingPoint x₀ δ * g₁ * Order.extendFixingPoint x₀ δ⁻¹
        have hφ'G : φ' ∈ G := G.mul_mem (G.mul_mem (mem_stabSubgroup_iff.mp hδ) hg₁G)
          (mem_stabSubgroup_iff.mp (G_stab.inv_mem hδ))
        have hδz : δ z₀ = z₀ := hδ2
        have hδinvz : δ⁻¹ z₀ = z₀ := by simpa using congrArg (⇑(δ⁻¹)) hδz.symm
        have hφ'0 : φ' x₀ = z₀.1 := by
          change Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ x₀)) = z₀.1
          rw [Order.extendFixingPoint_apply_self, hg₁0,
            Order.extendFixingPoint_apply_ne x₀ δ z₀.2, congrArg Subtype.val hδz]
        have hφ'z : φ' z₀.1 = x₀ := by
          change Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ z₀.1)) = x₀
          rw [Order.extendFixingPoint_apply_ne x₀ δ⁻¹ z₀.2, congrArg Subtype.val hδinvz, hg₁z,
            Order.extendFixingPoint_apply_self]
        have hδinv_anti : @StrictAnti _ _ lo'.toPreorder lo'.toPreorder (⇑(δ⁻¹)) := fun p q hpq ↦ by
          by_contra hle; rcases @lt_trichotomy _ lo' (δ⁻¹ q) (δ⁻¹ p) with h | he | h
          · exact hle h
          · have hqp : q = p := by simpa using congrArg (⇑δ) he
            exact @lt_irrefl _ lo'.toPreorder p (hqp ▸ hpq)
          · exact @lt_asymm _ lo'.toPreorder _ _ hpq (by simpa using hδ_anti h)
        have hRR' : ∀ a : {x : S // x ≠ x₀}, lo'.lt z₀ a → ∀ ha', lo'.lt z₀ ⟨φ' a.1, ha'⟩ := by
          intro a ha ha'
          have h1 : lo'.lt (δ⁻¹ a) z₀ := by have h := hδinv_anti ha; rwa [hδinvz] at h
          have hne : g₁ (δ⁻¹ a).1 ≠ x₀ := fun h ↦ by
            have heq : δ⁻¹ a = z₀ := Subtype.ext (g₁.injective (h.trans hg₁z.symm))
            rw [heq] at h1; exact @lt_irrefl _ lo'.toPreorder z₀ h1
          have h2 : lo'.lt ⟨g₁ (δ⁻¹ a).1, hne⟩ z₀ := hLL (δ⁻¹ a) h1 hne
          have h3 : lo'.lt z₀ (δ ⟨g₁ (δ⁻¹ a).1, hne⟩) := by have h := hδ_anti h2; rwa [hδz] at h
          have hval : (δ ⟨g₁ (δ⁻¹ a).1, hne⟩).1 = φ' a.1 := by
            change (δ ⟨g₁ (δ⁻¹ a).1, hne⟩).1 =
              Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ a.1))
            rw [Order.extendFixingPoint_apply_ne x₀ δ⁻¹ a.2,
              Order.extendFixingPoint_apply_ne x₀ δ hne]
          have hsub : δ ⟨g₁ (δ⁻¹ a).1, hne⟩ = (⟨φ' a.1, ha'⟩ : {x : S // x ≠ x₀}) :=
            Subtype.ext hval
          exact hsub ▸ h3
        have hLL' : ∀ a : {x : S // x ≠ x₀}, lo'.lt a z₀ → ∀ ha', lo'.lt ⟨φ' a.1, ha'⟩ z₀ := by
          intro a ha ha'
          have h1 : lo'.lt z₀ (δ⁻¹ a) := by have h := hδinv_anti ha; rwa [hδinvz] at h
          have hne : g₁ (δ⁻¹ a).1 ≠ x₀ := fun h ↦ by
            have heq : δ⁻¹ a = z₀ := Subtype.ext (g₁.injective (h.trans hg₁z.symm))
            rw [heq] at h1; exact @lt_irrefl _ lo'.toPreorder z₀ h1
          have h2 : lo'.lt z₀ ⟨g₁ (δ⁻¹ a).1, hne⟩ := hRR (δ⁻¹ a) h1 hne
          have h3 : lo'.lt (δ ⟨g₁ (δ⁻¹ a).1, hne⟩) z₀ := by have h := hδ_anti h2; rwa [hδz] at h
          have hval : (δ ⟨g₁ (δ⁻¹ a).1, hne⟩).1 = φ' a.1 := by
            change (δ ⟨g₁ (δ⁻¹ a).1, hne⟩).1 =
              Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ a.1))
            rw [Order.extendFixingPoint_apply_ne x₀ δ⁻¹ a.2,
              Order.extendFixingPoint_apply_ne x₀ δ hne]
          have hsub : δ ⟨g₁ (δ⁻¹ a).1, hne⟩ = (⟨φ' a.1, ha'⟩ : {x : S // x ≠ x₀}) :=
            Subtype.ext hval
          exact hsub ▸ h3
        have hantiR' := swap_anti_right_of_side_pres x₀ lo' hG_stab_dir hG_ord_hh
          (fun _ h ↦ h.1) (fun _ h ↦ h.2) z₀ hφ'G hφ'0 hφ'z hRR' hLL'
        have hantiL : ∀ a b : {x : S // x ≠ x₀}, lo'.lt a z₀ → lo'.lt b z₀ → lo'.lt a b →
            ∀ ha' hb', lo'.lt ⟨g₁ b.1, hb'⟩ ⟨g₁ a.1, ha'⟩ := fun a b ha hb hab ha' hb' ↦ by
          have h0 : lo'.lt z₀ (δ a) := by have h := hδ_anti ha; rwa [hδz] at h
          have h1 : lo'.lt z₀ (δ b) := by have h := hδ_anti hb; rwa [hδz] at h
          have h2 : lo'.lt (δ b) (δ a) := hδ_anti hab
          have hφa : φ' (δ a).1 ≠ x₀ := fun h ↦ by
            have heq : δ a = z₀ := Subtype.ext (φ'.injective (h.trans hφ'z.symm))
            rw [heq] at h0; exact @lt_irrefl _ lo'.toPreorder z₀ h0
          have hφb : φ' (δ b).1 ≠ x₀ := fun h ↦ by
            have heq : δ b = z₀ := Subtype.ext (φ'.injective (h.trans hφ'z.symm))
            rw [heq] at h1; exact @lt_irrefl _ lo'.toPreorder z₀ h1
          have h3 := hantiR' (δ b) (δ a) h1 h2 hφb hφa
          have heqa : (⟨φ' (δ a).1, hφa⟩ : {x : S // x ≠ x₀}) = δ ⟨g₁ a.1, ha'⟩ := Subtype.ext (by
            change Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ (δ a).1)) = _
            rw [Order.extendFixingPoint_apply_ne x₀ δ⁻¹ (δ a).2,
              show (δ⁻¹ ⟨(δ a).1, (δ a).2⟩).1 = a.1 from
                congrArg Subtype.val (δ.symm_apply_apply a),
              Order.extendFixingPoint_apply_ne x₀ δ ha'])
          have heqb : (⟨φ' (δ b).1, hφb⟩ : {x : S // x ≠ x₀}) = δ ⟨g₁ b.1, hb'⟩ := Subtype.ext (by
            change Order.extendFixingPoint x₀ δ (g₁ (Order.extendFixingPoint x₀ δ⁻¹ (δ b).1)) = _
            rw [Order.extendFixingPoint_apply_ne x₀ δ⁻¹ (δ b).2,
              show (δ⁻¹ ⟨(δ b).1, (δ b).2⟩).1 = b.1 from
                congrArg Subtype.val (δ.symm_apply_apply b),
              Order.extendFixingPoint_apply_ne x₀ δ hb'])
          rw [heqa, heqb] at h3
          simpa using hδinv_anti h3
        have hcut := cyclicOrder_of_cut_map x₀ lo' z₀ g₁ true hg₁0
          (cut_map_of_side_preserving_antitone x₀ lo' z₀ g₁ hg₁0 hg₁z hLL hRR hantiL
            (fun a b ha _ hab ha' hb' ↦ hantiR a b ha hab ha' hb'))
        simp only [↓reduceIte] at hcut
        exact hcut
    have hu_sep := hstab_sep _ huG (Order.extendFixingPoint_apply_self x₀ u)
    simpa [g₁] using (Order.separationAutSubgroup R).mul_mem
      ((Order.separationAutSubgroup R).inv_mem hu_sep) hg₁_sep
  -- Step 3: Transfer topological density from the point stabilizer to `G`.
  exact ⟨R, ⟨lo, hd_lo, Or.inr hM_lo, rfl⟩, hG_le,
    dense_in_aut_of_stab_dense hG.isPretransitive hG_le x₀ hmap hstab_dense hstab_le⟩

end SeparationLift

section ClassificationTheorem

/-- **Cameron's Classification of Highly Homogeneous Infinite Permutation Groups (1976)**:
every highly homogeneous subgroup `G ≤ Equiv.Perm S` on an infinite discrete space `S` is dense
in one of five canonical closed subgroups:
1. `Equiv.Perm S` (equivalently `G` is highly transitive on `S`);
2. `Aut(S, ≤)` for a dense unbounded linear order `≤` on `S`;
3. `Aut(S, B)` for a dense linear betweenness relation `B` on `S`;
4. `Aut(S, K)` for a dense cyclic order `K` on `S`;
5. `Aut(S, R)` for a dense separation relation `R` on `S`. -/
theorem cameron_highlyHomogeneous_classification
    {S : Type*} [Infinite S] [TopologicalSpace S] [DiscreteTopology S]
    (G : Subgroup (Perm S)) (hG : IsHighlyHomogeneous G S) :
    Dense (G : Set (Perm S)) ∨
    (∃ (lo : LinearOrder S),
      @DenselyOrdered S lo.toLT ∧ @NoMinOrder S lo.toLT ∧ @NoMaxOrder S lo.toLT ∧
      G ≤ @Order.orderAutSubgroup S lo ∧
      IsDenseInSubgroup G (@Order.orderAutSubgroup S lo)) ∨
    (∃ B : S → S → S → Prop,
      Order.IsDenseLinearBetweenness B ∧ G ≤ Order.betweennessAutSubgroup B ∧
      IsDenseInSubgroup G (Order.betweennessAutSubgroup B)) ∨
    (∃ K : S → S → S → Prop,
      Order.IsDenseCyclicOrder K ∧ G ≤ Order.cyclicAutSubgroup K ∧
      IsDenseInSubgroup G (Order.cyclicAutSubgroup K)) ∨
    (∃ R : S → S → S → S → Prop,
      Order.IsDenseSeparation R ∧ G ≤ Order.separationAutSubgroup R ∧
      IsDenseInSubgroup G (Order.separationAutSubgroup R)) := by
  -- Step 1: Split on whether `G` is `2`-transitive on `S`.
  by_cases h2t : IsMultiplyPretransitive G S 2
  · -- Step 2: Extract a 5-ary Ramsey-canonical sequence and branch on `H₃`.
    obtain ⟨φ, hcan⟩ := exists_ramseySubseq_le hG (Infinite.natEmbedding S) 5
    let y := φ.toEmbedding.trans (Infinite.natEmbedding S)
    obtain ⟨H₂, hy₂⟩ := hcan 2 (by omega); obtain ⟨H₃, hy₃⟩ := hcan 3 (by omega)
    obtain ⟨H₄, hy₄⟩ := hcan 4 (by omega); obtain ⟨H₅, hy₅⟩ := hcan 5 (by omega)
    have h2_top : H₂ = ⊤ := (hy₂.isMultiplyPretransitive_iff hG).mp h2t
    have ht₂ : IsPretransitive H₂ (Fin 2) :=
      ⟨fun a b ↦ ⟨⟨swap a b, h2_top ▸ Subgroup.mem_top _⟩, by simp⟩⟩
    by_cases ht₃ : IsPretransitive H₃ (Fin 3)
    · -- Step 3: When `H₃` is transitive, analyze the induced point stabilizer `G₁ = G_{x₀}`.
      let x₀ := y 0; let G₁ := stabSubgroup G x₀
      have hinf₁ : Infinite {x : S // x ≠ x₀} := infinite_ne_subtype x₀
      have hG₁_hh : IsHighlyHomogeneous G₁ {x : S // x ≠ x₀} :=
        stabSubgroup_isHighlyHomogeneous hG hy₂ hy₃ ht₂ ht₃ x₀
      by_cases h1_2t : IsMultiplyPretransitive G₁ {x : S // x ≠ x₀} 2
      · obtain ⟨φ₁, hcan₁⟩ := exists_ramseySubseq_le hG₁_hh (shiftTailEmb y) 3
        obtain ⟨H'₃, hy'₃⟩ := hcan₁ 3 (by omega)
        by_cases ht'₃ : IsPretransitive H'₃ (Fin 3)
        · left
          rw [dense_iff_isHighlyTransitive]
          exact isHighlyTransitive_of_four_pretransitive hG
            (isMultiplyPretransitive_four_of_stab_three hG hy₂ hy₃ hy₄ hy₅ ht₂ ht₃ hy'₃ ht'₃)
        · have hfix' : ∀ π ∈ H'₃, π 1 = 1 :=
            (intransitive_ramsey_dichotomy hG₁_hh (by omega) hy'₃ ht'₃).resolve_left
              (not_not.mpr h1_2t) hy'₃
          obtain ⟨B', hB'_dense, hstab_le, hstab_dense⟩ :=
            @denseBetweenness_of_two_pretransitive_fixes_one _ hinf₁ _ _ G₁ hG₁_hh h1_2t _ H'₃
              hy'₃ hfix'
          right; right; right; right
          exact separation_case_of_stab_betweennessAut hG x₀ hB'_dense hG₁_hh h1_2t hstab_le
            hstab_dense
      · obtain ⟨lo', hd, hm, hM, hstab_le, hstab_dense⟩ :=
          @denseLinearOrder_of_not_two_pretransitive _ hinf₁ _ _ G₁ hG₁_hh h1_2t
        right; right; right; left
        exact cyclic_case_of_stab_orderAut hG x₀ lo' hd hm hM hG₁_hh hstab_le hstab_dense
    · have hfix : ∀ π ∈ H₃, π 1 = 1 :=
        (intransitive_ramsey_dichotomy hG (by omega) hy₃ ht₃).resolve_left (not_not.mpr h2t) hy₃
      right; right; left
      exact denseBetweenness_of_two_pretransitive_fixes_one hG h2t hy₃ hfix
  · right; left
    exact denseLinearOrder_of_not_two_pretransitive hG h2t

end ClassificationTheorem

end PaperLib.Equiv.Perm
