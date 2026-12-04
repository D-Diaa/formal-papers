/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Sharp Upper Bounds for Relative Commutativity Degrees

For a finite group `G` and a subgroup `H : Subgroup G`, the relative commutativity degree
`Group.relCommProb H ⊤` admits an averaging representation over `G` in terms of the intersections
`H ⊓ Subgroup.centralizer {g}`, leading to the sharp upper bound
`Group.relCommProb H ⊤ ≤ (1 + ((Subgroup.centralizer (H : Set G)).index : ℚ)⁻¹) / 2`.
Equality at the threshold `3 / 4` holds if and only if both `Subgroup.centralizer (H : Set G)` has
index `2` in `G` and `(Subgroup.center G).subgroupOf H` has index `2` in `H`, which in particular
forces `H` to be commutative and—under the structural condition
`Subgroup.centralizer (H : Set G) ≤ H ⊔ Subgroup.center G`—implies `(Subgroup.center G).index = 4`
and `⁅H, (⊤ : Subgroup G)⁆ = commutator G` of cardinality `2`.

All results are proved under standard Lean axioms.

## Main results

- **Averaging formula, upper bounds, and direct products**:
  `Group.relCommProb_top_eq_sum_centralizer_inf`,
  `Group.relCommProb_top_le_half_one_add_centralizer`,
  `Group.relCommProb_top_le_half_one_add_inv_index_centralizer`,
  `Group.relCommProb_top_le_half_one_add_union_center_of_le`,
  `Group.relCommProb_prod_top`.
- **Characterization of `relCommProb H ⊤ = 3 / 4` and structural consequences**:
  `Group.relCommProb_top_eq_three_fourths_iff`,
  `Group.isMulCommutative_of_relCommProb_top_eq_three_fourths`,
  `Group.index_center_eq_four_of_relCommProb_top_eq_three_fourths`,
  `Group.commutator_top_eq_commutator_of_relCommProb_top_eq_three_fourths`.
- **Concrete computations and sharpness witnesses**:
  `DihedralGroup.relCommProb_zpowers_r_four`,
  `DihedralGroup.relCommProb_closure_r2_s_four`,
  `DihedralGroup.relCommProb_closure_r2_sr_four`,
  `Equiv.Perm.relCommProb_zpowers_swap_fin_three`,
  `Equiv.Perm.relCommProb_alternatingGroup_fin_three`,
  `Group.relCommProb_dihedralFour_prod_permThree`.

## References

- A. Erfanian, R. Rezaei, and F. G. Russo (2010), *Relative $n$-isoclinism classes and relative
  $n$-th nilpotency degree of finite groups*, `arXiv:1003.2306v3`.
- W. H. Gustafson (1973), *What is the probability that two group elements commute?*

## Tags

group theory, relative commutativity degree, centralizer, commutator subgroup
-/

public section

open scoped BigOperators commutatorElement

/-! ### Private auxiliary lemmas -/

private lemma inf_centralizer_singleton_eq_self {G : Type*} [Group G] (H : Subgroup G)
    {g : G} (hg : g ∈ Subgroup.centralizer (H : Set G)) :
    H ⊓ Subgroup.centralizer ({g} : Set G) = H :=
  inf_eq_left.mpr fun h hh ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hg h hh)

private lemma card_inf_div_card_eq_inv_relIndex {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) :
    (Nat.card ↥(H ⊓ K) : ℚ) / (Nat.card H : ℚ) = ((K.subgroupOf H).index : ℚ)⁻¹ := by
  have hlag : (K.subgroupOf H).index * Nat.card ↥(H ⊓ K) = Nat.card H := by
    change K.relIndex H * Nat.card ↥(H ⊓ K) = Nat.card H
    simpa only [inf_comm] using Subgroup.relIndex_mul_card K H
  have hidx_pos : (0 : ℚ) < ((K.subgroupOf H).index : ℚ) :=
    Nat.cast_pos.mpr (Subgroup.index_pos (H := K.subgroupOf H))
  have hH_pos : (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hlagQ : ((K.subgroupOf H).index : ℚ) * (Nat.card ↥(H ⊓ K) : ℚ) = (Nat.card H : ℚ) := by
    exact_mod_cast hlag
  field_simp [hH_pos.ne', hidx_pos.ne']
  linarith

private lemma card_filter_mem_subgroup_eq {G : Type*} [Group G] [Fintype G]
    (C : Subgroup G) [DecidablePred (· ∈ C)] :
    (Finset.univ.filter (· ∈ C)).card = Nat.card ↥C := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_filter_mem_subgroup_add_compl {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (C : Subgroup G) [DecidablePred (· ∈ C)] :
    (Finset.univ.filter (· ∈ C)).card + (Finset.univ.filter (· ∈ C))ᶜ.card = Nat.card G := by
  rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl,
    Finset.card_univ, Nat.card_eq_fintype_card]

private lemma card_inf_centralizer_div_le_half_of_not_mem {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {g : G} (hg : g ∉ Subgroup.centralizer (H : Set G)) :
    (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) ≤ 1 / 2 := by
  rw [card_inf_div_card_eq_inv_relIndex]
  have hne_top : (Subgroup.centralizer ({g} : Set G)).subgroupOf H ≠ ⊤ := by
    intro htop
    apply hg
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hmem : (⟨h, hh⟩ : H) ∈ (Subgroup.centralizer ({g} : Set G)).subgroupOf H := by
      rw [htop]; trivial
    exact Subgroup.mem_centralizer_singleton_iff.mp hmem
  have hidx_ge : 2 ≤ ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index := by
    have hpos : 0 < ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index :=
      Subgroup.index_pos
    have hne1 : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).index ≠ 1 :=
      mt Subgroup.index_eq_one.mp hne_top
    omega
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hidx_ge)

private lemma mem_or_inv_mul_mem_of_index_eq_two {G : Type*} [Group G] {C : Subgroup G}
    (hC : C.index = 2) {g₀ : G} (hg₀ : g₀ ∉ C) (g : G) :
    g ∈ C ∨ g₀⁻¹ * g ∈ C := by
  classical
  have hfin : Finite (G ⧸ C) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hC]; decide)
  let _ := Fintype.ofFinite (G ⧸ C)
  have hcard : Fintype.card (G ⧸ C) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC]
  have hne : ((1 : G) : G ⧸ C) ≠ (g₀ : G ⧸ C) := fun h ↦ by
    have hmem : (1 : G)⁻¹ * g₀ ∈ C := QuotientGroup.eq.mp h
    rw [inv_one, one_mul] at hmem
    exact hg₀ hmem
  have hs : ({((1 : G) : G ⧸ C), (g₀ : G ⧸ C)} : Finset (G ⧸ C)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have hmem : (g : G ⧸ C) ∈ ({((1 : G) : G ⧸ C), (g₀ : G ⧸ C)} : Finset (G ⧸ C)) := by
    rw [hs]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · have hm : (1 : G)⁻¹ * g ∈ C := QuotientGroup.eq.mp h1.symm
    rw [inv_one, one_mul] at hm
    exact Or.inl hm
  · exact Or.inr (QuotientGroup.eq.mp (Finset.mem_singleton.mp h2).symm)

private lemma inf_centralizer_eq_inf_center_of_index_centralizer_eq_two {G : Type*} [Group G]
    (H : Subgroup G) (hC : (Subgroup.centralizer (H : Set G)).index = 2)
    {g : G} (hg : g ∉ Subgroup.centralizer (H : Set G)) :
    H ⊓ Subgroup.centralizer ({g} : Set G) = H ⊓ Subgroup.center G := by
  refine le_antisymm (fun x hx ↦ ⟨hx.1, Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩)
    (inf_le_inf_left H fun x hx ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hx g).symm)
  have hxg : x * g = g * x := Subgroup.mem_centralizer_singleton_iff.mp hx.2
  rcases mem_or_inv_mul_mem_of_index_eq_two hC hg y with hy | hgy
  · exact (Subgroup.mem_centralizer_iff.mp hy x hx.1).symm
  · have hc : x * (g⁻¹ * y) = g⁻¹ * y * x := Subgroup.mem_centralizer_iff.mp hgy x hx.1
    calc
      y * x = g * (g⁻¹ * y * x) := by simp [mul_assoc]
      _ = g * (x * (g⁻¹ * y)) := by rw [hc]
      _ = (g * x) * (g⁻¹ * y) := by rw [mul_assoc]
      _ = (x * g) * (g⁻¹ * y) := by rw [hxg]
      _ = x * y := by simp [mul_assoc]

/-! ### Averaging formula, sharp upper bounds, and direct products -/

namespace Group

section RelativeDegreeBounds

variable {G : Type*} [Group G]

/-- Averaging formula for `Group.relCommProb H ⊤`: it equals the mean over `g : G` of the ratio
`Nat.card ↥(H ⊓ Subgroup.centralizer {g}) / Nat.card H`. -/
theorem relCommProb_top_eq_sum_centralizer_inf [Fintype G] (H : Subgroup G) :
    Group.relCommProb H ⊤ =
      (∑ g : G, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ)) /
        (Nat.card G : ℚ) := by
  have heqv :
      {p : H × (⊤ : Subgroup G) // Commute (p.1 : G) (p.2 : G)} ≃
        Σ g : G, ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) :=
    { toFun := fun p ↦
        ⟨(p.1.2 : G), ⟨(p.1.1 : G), p.1.1.2,
          Subgroup.mem_centralizer_singleton_iff.mpr p.2.eq⟩⟩
      invFun := fun q ↦
        ⟨(⟨q.2.1, q.2.2.1⟩, ⟨q.1, trivial⟩),
          Subgroup.mem_centralizer_singleton_iff.mp q.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Group.relCommProb_def, Nat.card_congr heqv, Nat.card_sigma, Nat.cast_sum,
    Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv, ← div_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Sharp centralizer upper bound for `Group.relCommProb H ⊤` in a finite group:
`Group.relCommProb H ⊤ ≤ (1 + |C_G(H)| / |G|) / 2`. -/
theorem relCommProb_top_le_half_one_add_centralizer [Finite G] (H : Subgroup G) :
    Group.relCommProb H ⊤ ≤
      (1 + (Nat.card ↥(Subgroup.centralizer (H : Set G)) : ℚ) / (Nat.card G : ℚ)) / 2 := by
  classical
  let _ := Fintype.ofFinite G
  rw [relCommProb_top_eq_sum_centralizer_inf]
  set C := Subgroup.centralizer (H : Set G)
  set s : Finset G := Finset.univ.filter (· ∈ C)
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hH_pos : (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  -- Step 1: Bound each summand by `1` on `C` and by `1 / 2` off `C`.
  have hterm : ∀ g : G,
      (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) ≤
        if g ∈ C then (1 : ℚ) else 1 / 2 := by
    intro g
    split_ifs with hg
    · rw [inf_centralizer_singleton_eq_self H hg, div_self hH_pos.ne']
    · exact card_inf_centralizer_div_le_half_of_not_mem H hg
  -- Step 2: Sum over `s` and `sᶜ` using `|s| = |C|` and `|s| + |sᶜ| = |G|`.
  have hsum :
      ∑ g : G, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) ≤
        ((Nat.card G : ℚ) + (Nat.card ↥C : ℚ)) / 2 := by
    calc
      ∑ g : G, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ)
          ≤ ∑ g : G, if g ∈ C then (1 : ℚ) else 1 / 2 :=
        Finset.sum_le_sum fun g _ ↦ hterm g
      _ = ∑ _g ∈ s, (1 : ℚ) + ∑ _g ∈ sᶜ, (1 / 2 : ℚ) := by
        rw [← Finset.sum_add_sum_compl s]
        congr 1
        · refine Finset.sum_congr rfl fun g hg ↦ ?_
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mp hg).2 hnot
        · refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hnot : g ∉ C := fun hmem ↦
            (Finset.mem_compl.mp hg) (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hmem⟩)
          exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
      _ = (s.card : ℚ) + ((sᶜ).card : ℚ) / 2 := by
        simp [div_eq_mul_inv, mul_comm]
      _ = ((Nat.card G : ℚ) + (Nat.card ↥C : ℚ)) / 2 := by
        have hscard : s.card = Nat.card ↥C := card_filter_mem_subgroup_eq C
        have hcompl : (s.card : ℚ) + ((sᶜ).card : ℚ) = (Nat.card G : ℚ) := by
          exact_mod_cast card_filter_mem_subgroup_add_compl C
        rw [← hscard]
        linarith
  -- Step 3: Divide by `|G| > 0`.
  calc
    (∑ g : G, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ)) /
        (Nat.card G : ℚ)
        ≤ (((Nat.card G : ℚ) + (Nat.card ↥C : ℚ)) / 2) / (Nat.card G : ℚ) :=
      div_le_div_of_nonneg_right hsum hG_pos.le
    _ = (1 + (Nat.card ↥C : ℚ) / (Nat.card G : ℚ)) / 2 := by
      field_simp [hG_pos.ne']

/-- Index form of the sharp centralizer upper bound:
`Group.relCommProb H ⊤ ≤ (1 + ([G : C_G(H)])⁻¹) / 2`. -/
theorem relCommProb_top_le_half_one_add_inv_index_centralizer [Finite G] (H : Subgroup G) :
    Group.relCommProb H ⊤ ≤ (1 + ((Subgroup.centralizer (H : Set G)).index : ℚ)⁻¹) / 2 := by
  have hlag : (Subgroup.centralizer (H : Set G)).index *
      Nat.card ↥(Subgroup.centralizer (H : Set G)) = Nat.card G :=
    Subgroup.index_mul_card (Subgroup.centralizer (H : Set G))
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hidx_pos : (0 : ℚ) < ((Subgroup.centralizer (H : Set G)).index : ℚ) :=
    Nat.cast_pos.mpr Subgroup.index_pos
  have hratio :
      (Nat.card ↥(Subgroup.centralizer (H : Set G)) : ℚ) / (Nat.card G : ℚ) =
        ((Subgroup.centralizer (H : Set G)).index : ℚ)⁻¹ := by
    have hlagQ : ((Subgroup.centralizer (H : Set G)).index : ℚ) *
        (Nat.card ↥(Subgroup.centralizer (H : Set G)) : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast hlag
    field_simp [hG_pos.ne', hidx_pos.ne']
    linarith
  simpa only [hratio] using relCommProb_top_le_half_one_add_centralizer H

/-- Upper bound for `Group.relCommProb H ⊤` when `C_G(H)` is contained in `Z(G) ∪ Z(H)`. -/
theorem relCommProb_top_le_half_one_add_union_center_of_le [Finite G] (H : Subgroup G)
    (hle : (Subgroup.centralizer (H : Set G) : Set G) ⊆
      (Subgroup.center G : Set G) ∪ ((Subgroup.center H).map H.subtype : Set G)) :
    Group.relCommProb H ⊤ ≤
      (1 + (Nat.card ↥((Subgroup.center G : Set G) ∪
        ((Subgroup.center H).map H.subtype : Set G)) : ℚ) / (Nat.card G : ℚ)) / 2 := by
  have hcard :
      Nat.card ↥(Subgroup.centralizer (H : Set G)) ≤
        Nat.card ↥((Subgroup.center G : Set G) ∪ ((Subgroup.center H).map H.subtype : Set G)) :=
    Nat.card_le_card_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)
  have hG_nonneg : (0 : ℚ) ≤ (Nat.card G : ℚ) := Nat.cast_nonneg _
  refine (relCommProb_top_le_half_one_add_centralizer H).trans ?_
  have hdiv :
      (Nat.card ↥(Subgroup.centralizer (H : Set G)) : ℚ) / (Nat.card G : ℚ) ≤
        (Nat.card ↥((Subgroup.center G : Set G) ∪
          ((Subgroup.center H).map H.subtype : Set G)) : ℚ) / (Nat.card G : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) hG_nonneg
  linarith

/-- Multiplicativity of `Group.relCommProb · ⊤` under direct products of groups. -/
theorem relCommProb_prod_top {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    Group.relCommProb (H₁.prod H₂) (⊤ : Subgroup (G₁ × G₂)) =
      Group.relCommProb H₁ ⊤ * Group.relCommProb H₂ ⊤ := by
  have heqv :
      {p : ↥(H₁.prod H₂) × (⊤ : Subgroup (G₁ × G₂)) // Commute (p.1 : G₁ × G₂) (p.2 : G₁ × G₂)} ≃
        {p : H₁ × (⊤ : Subgroup G₁) // Commute (p.1 : G₁) (p.2 : G₁)} ×
          {p : H₂ × (⊤ : Subgroup G₂) // Commute (p.1 : G₂) (p.2 : G₂)} :=
    { toFun := fun p ↦
        (⟨(⟨p.1.1.1.1, p.1.1.2.1⟩, ⟨p.1.2.1.1, trivial⟩),
            congrArg Prod.fst p.2.eq⟩,
         ⟨(⟨p.1.1.1.2, p.1.1.2.2⟩, ⟨p.1.2.1.2, trivial⟩),
            congrArg Prod.snd p.2.eq⟩)
      invFun := fun q ↦
        ⟨(⟨(q.1.1.1.1, q.2.1.1.1), ⟨q.1.1.1.2, q.2.1.1.2⟩⟩,
          ⟨(q.1.1.2.1, q.2.1.2.1), trivial⟩),
          Prod.ext q.1.2.eq q.2.2.eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hH : Nat.card ↥(H₁.prod H₂) = Nat.card H₁ * Nat.card H₂ := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have htop : Nat.card ↥(⊤ : Subgroup (G₁ × G₂)) =
      Nat.card ↥(⊤ : Subgroup G₁) * Nat.card ↥(⊤ : Subgroup G₂) := by
    rw [Nat.card_congr (Subgroup.topEquiv (G := G₁ × G₂)).toEquiv,
      Nat.card_congr (Subgroup.topEquiv (G := G₁)).toEquiv,
      Nat.card_congr (Subgroup.topEquiv (G := G₂)).toEquiv, Nat.card_prod]
  rw [Group.relCommProb_def, Group.relCommProb_def, Group.relCommProb_def,
    Nat.card_congr heqv, Nat.card_prod, hH, htop, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  ring

/-! ### Exact characterization of `relCommProb H ⊤ = 3 / 4` -/

private lemma relCommProb_top_eq_of_index_centralizer_eq_two [Finite G] (H : Subgroup G)
    (hC : (Subgroup.centralizer (H : Set G)).index = 2) :
    Group.relCommProb H ⊤ = (1 + (((Subgroup.center G).subgroupOf H).index : ℚ)⁻¹) / 2 := by
  classical
  let _ := Fintype.ofFinite G
  rw [relCommProb_top_eq_sum_centralizer_inf]
  set C := Subgroup.centralizer (H : Set G)
  set s : Finset G := Finset.univ.filter (· ∈ C)
  have hH_pos : (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hC_pos : (0 : ℚ) < (Nat.card ↥C : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hlag : 2 * Nat.card ↥C = Nat.card G := by
    simpa only [hC] using Subgroup.index_mul_card C
  have hscard : s.card = Nat.card ↥C := card_filter_mem_subgroup_eq C
  have hcompl_card : (sᶜ).card = Nat.card ↥C := by
    have hnat : s.card + (sᶜ).card = Nat.card G := card_filter_mem_subgroup_add_compl C
    omega
  have hsum :
      ∑ g : G, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) =
        (Nat.card ↥C : ℚ) * (1 + (((Subgroup.center G).subgroupOf H).index : ℚ)⁻¹) := by
    rw [← Finset.sum_add_sum_compl s]
    have hsum_s :
        ∑ g ∈ s, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) =
          (Nat.card ↥C : ℚ) := by
      have hconst : ∀ g ∈ s,
          (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) = 1 := by
        intro g hg
        rw [inf_centralizer_singleton_eq_self H (Finset.mem_filter.mp hg).2, div_self hH_pos.ne']
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, hscard]
    have hsum_sc :
        ∑ g ∈ sᶜ, (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) =
          (Nat.card ↥C : ℚ) * (((Subgroup.center G).subgroupOf H).index : ℚ)⁻¹ := by
      have hconst : ∀ g ∈ sᶜ,
          (Nat.card ↥(H ⊓ Subgroup.centralizer ({g} : Set G)) : ℚ) / (Nat.card H : ℚ) =
            (((Subgroup.center G).subgroupOf H).index : ℚ)⁻¹ := by
        intro g hg
        have hnot : g ∉ C := fun hmem ↦
          (Finset.mem_compl.mp hg) (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hmem⟩)
        rw [inf_centralizer_eq_inf_center_of_index_centralizer_eq_two H hC hnot,
          card_inf_div_card_eq_inv_relIndex]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcompl_card]
    rw [hsum_s, hsum_sc]
    ring
  rw [hsum, ← hlag, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hC_pos.ne']

/-- Exact characterization of the `3 / 4` relative commutativity degree threshold: in a finite
group `G`, `Group.relCommProb H ⊤ = 3 / 4` iff both `[G : C_G(H)] = 2` and
`[H : H ∩ Z(G)] = 2`. -/
theorem relCommProb_top_eq_three_fourths_iff [Finite G] (H : Subgroup G) :
    Group.relCommProb H ⊤ = 3 / 4 ↔
      (Subgroup.centralizer (H : Set G)).index = 2 ∧
        ((Subgroup.center G).subgroupOf H).index = 2 := by
  refine ⟨fun h34 ↦ ?_, fun ⟨hC, hZ⟩ ↦ ?_⟩
  · -- Step 1: Deduce `[G : C_G(H)] ≤ 2` from the centralizer bound, excluding index `1`.
    have hle := relCommProb_top_le_half_one_add_inv_index_centralizer H
    rw [h34] at hle
    have hinv : (1 / 2 : ℚ) ≤ ((Subgroup.centralizer (H : Set G)).index : ℚ)⁻¹ := by linarith
    have hidx_pos : 0 < (Subgroup.centralizer (H : Set G)).index := Subgroup.index_pos
    have hidx_le : (Subgroup.centralizer (H : Set G)).index ≤ 2 := by
      have hposQ : (0 : ℚ) < ((Subgroup.centralizer (H : Set G)).index : ℚ) :=
        Nat.cast_pos.mpr hidx_pos
      rw [le_inv_comm₀ (by norm_num) hposQ] at hinv
      norm_num at hinv
      exact hinv
    have hidx_ne1 : (Subgroup.centralizer (H : Set G)).index ≠ 1 := by
      intro h1
      have htop : Subgroup.centralizer (H : Set G) = ⊤ := Subgroup.index_eq_one.mp h1
      have hcomm : ⁅H, (⊤ : Subgroup G)⁆ = ⊥ := by
        rw [eq_bot_iff, Subgroup.commutator_le]
        intro a ha b _
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
        have hb : b ∈ Subgroup.centralizer (H : Set G) := by rw [htop]; trivial
        exact Subgroup.mem_centralizer_iff.mp hb a ha
      have hprob1 : Group.relCommProb H ⊤ = 1 := (Group.relCommProb_eq_one_iff H ⊤).mpr hcomm
      linarith
    have hC : (Subgroup.centralizer (H : Set G)).index = 2 := by omega
    -- Step 2: Evaluate the exact index-2 formula to pin `[H : H ∩ Z(G)] = 2`.
    have hformula := relCommProb_top_eq_of_index_centralizer_eq_two H hC
    rw [h34] at hformula
    have hZ_inv : (((Subgroup.center G).subgroupOf H).index : ℚ)⁻¹ = 1 / 2 := by linarith
    have hZ_q : (((Subgroup.center G).subgroupOf H).index : ℚ) = 2 := by
      rw [inv_eq_iff_eq_inv] at hZ_inv
      norm_num at hZ_inv
      exact hZ_inv
    exact ⟨hC, by exact_mod_cast hZ_q⟩
  · rw [relCommProb_top_eq_of_index_centralizer_eq_two H hC, hZ]
    norm_num

/-- Every subgroup `H` of a finite group `G` satisfying `Group.relCommProb H ⊤ = 3 / 4` is
abelian. -/
theorem isMulCommutative_of_relCommProb_top_eq_three_fourths [Finite G] (H : Subgroup G)
    (h : Group.relCommProb H ⊤ = 3 / 4) : IsMulCommutative H := by
  have hZ : ((Subgroup.center G).subgroupOf H).index = 2 :=
    (relCommProb_top_eq_three_fourths_iff H).mp h |>.2
  have hne_top : (Subgroup.center G).subgroupOf H ≠ ⊤ := fun htop ↦ by
    have h1 : ((Subgroup.center G).subgroupOf H).index = 1 := Subgroup.index_eq_one.mpr htop
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H, x₀ ∉ (Subgroup.center G).subgroupOf H := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hcomm_mem : ∀ z ∈ (Subgroup.center G).subgroupOf H, ∀ y : H, z * y = y * z := by
    intro z hz y
    ext
    exact (Subgroup.mem_center_iff.mp hz (y : G)).symm
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  rcases mem_or_inv_mul_mem_of_index_eq_two hZ hx₀ a with ha | hxa
  · exact hcomm_mem a ha b
  · rcases mem_or_inv_mul_mem_of_index_eq_two hZ hx₀ b with hb | hxb
    · exact (hcomm_mem b hb a).symm
    · have ha_eq : a = x₀ * (x₀⁻¹ * a) := by simp
      have hb_eq : b = x₀ * (x₀⁻¹ * b) := by simp
      calc
        a * b = x₀ * (x₀⁻¹ * a) * (x₀ * (x₀⁻¹ * b)) := by rw [← ha_eq, ← hb_eq]
        _ = x₀ * ((x₀⁻¹ * a) * x₀) * (x₀⁻¹ * b) := by simp only [mul_assoc]
        _ = x₀ * (x₀ * (x₀⁻¹ * a)) * (x₀⁻¹ * b) := by rw [hcomm_mem _ hxa x₀]
        _ = x₀ * x₀ * ((x₀⁻¹ * a) * (x₀⁻¹ * b)) := by simp only [mul_assoc]
        _ = x₀ * x₀ * ((x₀⁻¹ * b) * (x₀⁻¹ * a)) := by rw [hcomm_mem _ hxa (x₀⁻¹ * b)]
        _ = x₀ * (x₀ * (x₀⁻¹ * b)) * (x₀⁻¹ * a) := by simp only [mul_assoc]
        _ = x₀ * ((x₀⁻¹ * b) * x₀) * (x₀⁻¹ * a) := by rw [← hcomm_mem _ hxb x₀]
        _ = x₀ * (x₀⁻¹ * b) * (x₀ * (x₀⁻¹ * a)) := by simp only [mul_assoc]
        _ = b * a := by rw [← ha_eq, ← hb_eq]

/-- If `Group.relCommProb H ⊤ = 3 / 4` and `C_G(H) ≤ H ⊔ Z(G)`, then `[G : Z(G)] = 4`. -/
theorem index_center_eq_four_of_relCommProb_top_eq_three_fourths [Finite G] (H : Subgroup G)
    (h : Group.relCommProb H ⊤ = 3 / 4)
    (hC : Subgroup.centralizer (H : Set G) ≤ H ⊔ Subgroup.center G) :
    (Subgroup.center G).index = 4 := by
  have ⟨hC_idx, hZ_idx⟩ := (relCommProb_top_eq_three_fourths_iff H).mp h
  have hH_comm : IsMulCommutative H :=
    isMulCommutative_of_relCommProb_top_eq_three_fourths H h
  have hH_le_C : H ≤ Subgroup.centralizer (H : Set G) := fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      congrArg Subtype.val (hH_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hZ_le_C : Subgroup.center G ≤ Subgroup.centralizer (H : Set G) := fun z hz ↦
    Subgroup.mem_centralizer_iff.mpr fun y _ ↦ Subgroup.mem_center_iff.mp hz y
  have hC_eq : Subgroup.centralizer (H : Set G) = H ⊔ Subgroup.center G :=
    le_antisymm hC (sup_le hH_le_C hZ_le_C)
  have hrel : (Subgroup.center G).relIndex (H ⊔ Subgroup.center G) = 2 := by
    have e := QuotientGroup.quotientInfEquivProdNormalQuotient H (Subgroup.center G)
    have hcard : Nat.card (H ⧸ (Subgroup.center G).subgroupOf H) =
        Nat.card
          (↥(H ⊔ Subgroup.center G) ⧸
            (Subgroup.center G).subgroupOf (H ⊔ Subgroup.center G)) :=
      Nat.card_congr e.toEquiv
    rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at hcard
    rw [Subgroup.relIndex, ← hcard, hZ_idx]
  have hmul : (Subgroup.center G).relIndex (Subgroup.centralizer (H : Set G)) *
      (Subgroup.centralizer (H : Set G)).index = (Subgroup.center G).index :=
    Subgroup.relIndex_mul_index hZ_le_C
  rw [hC_eq, hrel] at hmul
  rw [← hC_eq, hC_idx] at hmul
  omega

/-- If `Group.relCommProb H ⊤ = 3 / 4` and `C_G(H) ≤ H ⊔ Z(G)`, then `⁅H, ⊤⁆ = commutator G` and
`Nat.card ↥⁅H, ⊤⁆ = 2`. -/
theorem commutator_top_eq_commutator_of_relCommProb_top_eq_three_fourths [Finite G]
    (H : Subgroup G) (h : Group.relCommProb H ⊤ = 3 / 4)
    (hC : Subgroup.centralizer (H : Set G) ≤ H ⊔ Subgroup.center G) :
    ⁅H, (⊤ : Subgroup G)⁆ = commutator G ∧ Nat.card ↥⁅H, (⊤ : Subgroup G)⁆ = 2 := by
  have hZ4 : (Subgroup.center G).index = 4 :=
    index_center_eq_four_of_relCommProb_top_eq_three_fourths H h hC
  have hG2 : Nat.card ↥(commutator G) = 2 :=
    Subgroup.card_commutator_eq_two_of_index_center_eq_four hZ4
  have hle : ⁅H, (⊤ : Subgroup G)⁆ ≤ commutator G := by
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have hne_bot : ⁅H, (⊤ : Subgroup G)⁆ ≠ ⊥ := by
    intro hbot
    have h1 : Group.relCommProb H ⊤ = 1 := (Group.relCommProb_eq_one_iff H ⊤).mpr hbot
    linarith
  have hdvd : Nat.card ↥⁅H, (⊤ : Subgroup G)⁆ ∣ 2 :=
    hG2 ▸ Subgroup.card_dvd_of_le hle
  have hgt1 : 1 < Nat.card ↥⁅H, (⊤ : Subgroup G)⁆ :=
    (Subgroup.one_lt_card_iff_ne_bot _).mpr hne_bot
  have hcard_le : Nat.card ↥⁅H, (⊤ : Subgroup G)⁆ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hcard2 : Nat.card ↥⁅H, (⊤ : Subgroup G)⁆ = 2 := by omega
  have heq : ⁅H, (⊤ : Subgroup G)⁆ = commutator G :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hG2, hcard2])
  exact ⟨heq, hcard2⟩

end RelativeDegreeBounds

end Group

/-! ### Concrete computations and sharpness witnesses -/

private lemma relCommProb_top_eq_of_mem_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (P : G → Prop) [DecidablePred P] (hP : ∀ x, x ∈ H ↔ P x) :
    Group.relCommProb H ⊤ =
      ((Finset.univ.filter fun p : G × G ↦ P p.1 ∧ p.1 * p.2 = p.2 * p.1).card : ℚ) /
        (((Finset.univ.filter P).card : ℚ) * (Fintype.card G : ℚ)) := by
  have heqv :
      {p : H × (⊤ : Subgroup G) // Commute (p.1 : G) (p.2 : G)} ≃
        {p : G × G // P p.1 ∧ p.1 * p.2 = p.2 * p.1} :=
    { toFun := fun p ↦ ⟨((p.1.1 : G), (p.1.2 : G)), (hP _).mp p.1.1.2, p.2.eq⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, (hP _).mpr q.2.1⟩, ⟨q.1.2, trivial⟩), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hH : Nat.card H = (Finset.univ.filter P).card := by
    have eH : ↥H ≃ {x : G // P x} :=
      { toFun := fun x ↦ ⟨x.1, (hP _).mp x.2⟩
        invFun := fun y ↦ ⟨y.1, (hP _).mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnum : Nat.card {p : H × (⊤ : Subgroup G) // Commute (p.1 : G) (p.2 : G)} =
      (Finset.univ.filter fun p : G × G ↦ P p.1 ∧ p.1 * p.2 = p.2 * p.1).card := by
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Group.relCommProb_def, hnum, hH,
    Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv, Nat.card_eq_fintype_card]

private lemma relCommProb_dihedralFour_eq_three_fourths (H : Subgroup (DihedralGroup 4))
    (P : DihedralGroup 4 → Prop) [DecidablePred P]
    (h1 : P 1) (hmul : ∀ {a b : DihedralGroup 4}, P a → P b → P (a * b))
    (hinv : ∀ {a : DihedralGroup 4}, P a → P a⁻¹)
    (hle : H ≤ ({ carrier := {x | P x}, one_mem' := h1, mul_mem' := hmul, inv_mem' := hinv } :
      Subgroup (DihedralGroup 4)))
    (hmem : ∀ x, P x → x ∈ H)
    (hcomm : (Finset.univ.filter fun p : DihedralGroup 4 × DihedralGroup 4 ↦
        P p.1 ∧ p.1 * p.2 = p.2 * p.1).card = 24)
    (hcard : (Finset.univ.filter P).card = 4) :
    Group.relCommProb H ⊤ = 3 / 4 := by
  rw [relCommProb_top_eq_of_mem_iff H P fun x ↦ ⟨fun hx ↦ hle hx, hmem x⟩, hcomm, hcard,
    show Fintype.card (DihedralGroup 4) = 8 by decide]
  norm_num

private lemma relCommProb_dihedralFour_closure_r2_sr_eq_three_fourths (k : ZMod 4)
    (hk_mul : DihedralGroup.sr k * DihedralGroup.r 2 = DihedralGroup.sr (k + 2))
    (P : DihedralGroup 4 → Prop) [DecidablePred P]
    (hP_def : ∀ x, P x ↔
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨
        x = DihedralGroup.sr k ∨ x = DihedralGroup.sr (k + 2))
    (h1 : P 1) (hmul : ∀ {a b : DihedralGroup 4}, P a → P b → P (a * b))
    (hinv : ∀ {a : DihedralGroup 4}, P a → P a⁻¹)
    (hcomm : (Finset.univ.filter fun p : DihedralGroup 4 × DihedralGroup 4 ↦
        P p.1 ∧ p.1 * p.2 = p.2 * p.1).card = 24)
    (hcard : (Finset.univ.filter P).card = 4) :
    Group.relCommProb
        (Subgroup.closure
          ({DihedralGroup.r 2, DihedralGroup.sr k} : Set (DihedralGroup 4)))
        ⊤ =
      3 / 4 := by
  refine relCommProb_dihedralFour_eq_three_fourths _ P h1 hmul hinv
    ((Subgroup.closure_le _).mpr fun x hx ↦ (hP_def x).mpr (by
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))))
    (fun x hx ↦ ?_) hcomm hcard
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈
      Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr k} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (Or.inl rfl)
  have hsr : DihedralGroup.sr k ∈
      Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr k} : Set (DihedralGroup 4)) :=
    Subgroup.subset_closure (Or.inr rfl)
  rcases (hP_def x).mp hx with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact hr2
  · exact hsr
  · rw [← hk_mul]
    exact Subgroup.mul_mem _ hsr hr2

namespace DihedralGroup

/-- The rotation subgroup `⟨r 1⟩` of `DihedralGroup 4` has `relCommProb H ⊤ = 3 / 4`. -/
theorem relCommProb_zpowers_r_four :
    Group.relCommProb (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) ⊤ = 3 / 4 := by
  let P : DihedralGroup 4 → Prop := fun x ↦
    x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 1 ∨
      x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 3
  refine relCommProb_dihedralFour_eq_three_fourths _ P (by decide) (by decide) (by decide)
    (Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl))) (fun x hx ↦ ?_) (by decide) (by decide)
  rcases hx with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
  · change DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 1 ∈ _
    exact Subgroup.mul_mem _ (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  · change (DihedralGroup.r (1 : ZMod 4))⁻¹ ∈ _
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

/-- The Klein four subgroup `⟨r 2, sr 0⟩` of `DihedralGroup 4` has `relCommProb H ⊤ = 3 / 4`. -/
theorem relCommProb_closure_r2_s_four :
    Group.relCommProb
        (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr 0} : Set (DihedralGroup 4))) ⊤ =
      3 / 4 :=
  relCommProb_dihedralFour_closure_r2_sr_eq_three_fourths 0 (by decide)
    (fun x ↦
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨
        x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2)
    (fun _ ↦ Iff.rfl) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Klein four subgroup `⟨r 2, sr 1⟩` of `DihedralGroup 4` has `relCommProb H ⊤ = 3 / 4`. -/
theorem relCommProb_closure_r2_sr_four :
    Group.relCommProb
        (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr 1} : Set (DihedralGroup 4))) ⊤ =
      3 / 4 :=
  relCommProb_dihedralFour_closure_r2_sr_eq_three_fourths 1 (by decide)
    (fun x ↦
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨
        x = DihedralGroup.sr 1 ∨ x = DihedralGroup.sr 3)
    (fun _ ↦ Iff.rfl) (by decide) (by decide) (by decide) (by decide) (by decide)

end DihedralGroup

namespace Equiv.Perm

/-- The subgroup `⟨swap 0 1⟩` of `Equiv.Perm (Fin 3)` has `relCommProb H ⊤ = 2 / 3`. -/
theorem relCommProb_zpowers_swap_fin_three :
    Group.relCommProb (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ⊤ = 2 / 3 := by
  let P : Equiv.Perm (Fin 3) → Prop := fun x ↦ x = 1 ∨ x = Equiv.swap 0 1
  let K : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {x | P x}
      one_mem' := Or.inl rfl
      mul_mem' := by decide
      inv_mem' := by decide }
  have hle : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≤ K :=
    (Subgroup.zpowers_le (H := K)).mpr (Or.inr rfl)
  have hmem : ∀ x : Equiv.Perm (Fin 3),
      x ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔ P x := by
    intro x
    refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  rw [relCommProb_top_eq_of_mem_iff _ P hmem]
  have h1 : (Finset.univ.filter fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      P p.1 ∧ p.1 * p.2 = p.2 * p.1).card = 8 := by decide
  have h2 : (Finset.univ.filter P).card = 2 := by decide
  have h3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [h1, h2, h3]
  norm_num

/-- The alternating subgroup `alternatingGroup (Fin 3)` of `Equiv.Perm (Fin 3)` has
`relCommProb H ⊤ = 2 / 3`. -/
theorem relCommProb_alternatingGroup_fin_three :
    Group.relCommProb (alternatingGroup (Fin 3)) ⊤ = 2 / 3 := by
  rw [relCommProb_top_eq_of_mem_iff _ (fun x : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign x = 1)
    fun _ ↦ Equiv.Perm.mem_alternatingGroup]
  have h1 : (Finset.univ.filter fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      Equiv.Perm.sign p.1 = 1 ∧ p.1 * p.2 = p.2 * p.1).card = 12 := by decide
  have h2 : (Finset.univ.filter fun x : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign x = 1).card = 3 := by
    decide
  have h3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [h1, h2, h3]
  norm_num

end Equiv.Perm

namespace Group

/-- Direct-product sharpness witness: `⟨r 1⟩ × ⊥ ≤ DihedralGroup 4 × Equiv.Perm (Fin 3)` has
`relCommProb H ⊤ = 3 / 4`, illustrating that `C_G(H) ≤ H ⊔ Z(G)` cannot be omitted from the
center-index-`4` theorem. -/
theorem relCommProb_dihedralFour_prod_permThree :
    relCommProb
        ((Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))).prod
          (⊥ : Subgroup (Equiv.Perm (Fin 3)))) ⊤ =
      3 / 4 := by
  rw [relCommProb_prod_top, DihedralGroup.relCommProb_zpowers_r_four, relCommProb_bot_left,
    mul_one]

end Group
