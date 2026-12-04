/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.FixedSubgroup

import TauCeti.GroupTheory.FixedSubgroup.Factorization

/-!
# Descent of Subgroup Complements, Bruhat Partitions, and Semidirect Products

Let `F : G →* G` be an endomorphism of a group `G`. Whenever elements of a subset of `G` admit
unique factorizations through `F`-invariant subgroups (and `F`-fixed middle representatives),
uniqueness forces each factor of an `F`-fixed product to be individually fixed by `F`. Building on
`TauCeti.fixedSubgroup` and `Subgroup.mul_singleton_mul_inter_fixedSubgroup`, this module
establishes three structural decomposition theorems for fixed subgroups without requiring
surjectivity or finiteness of `F`:

1. **Disjoint subgroup products and internal complement descent**: for `F`-invariant subgroups
   `H, K ≤ G` with `Disjoint H K`, a product `h * k` (`h ∈ H`, `k ∈ K`) lies in `fixedSubgroup F`
   if and only if both factors lie in `fixedSubgroup F`, identifying `(H * K) ∩ fixedSubgroup F`
   with `(H ⊓ fixedSubgroup F) * (K ⊓ fixedSubgroup F)` with unique coordinates. Consequently,
   internal complements (`Subgroup.IsComplement' H K`) descend to internal complements
   `(H.subgroupOf (fixedSubgroup F)).IsComplement' (K.subgroupOf (fixedSubgroup F))` in
   `fixedSubgroup F`, multiplying `Nat.card` cardinalities unconditionally (and integer orders when
   `fixedSubgroup F` is finite).
2. **Bruhat cell partition descent and Steinberg order formula**: for an indexed family of
   `F`-invariant subgroups `U : W → Subgroup G`, an `F`-invariant subgroup `B ≤ G`, and `F`-fixed
   representatives `n : W → G` with `Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom)`, each
   fixed cell carries an explicit coordinate bijection `PaperLib.Subgroup.fixedCellEquiv`. When the
   cells `(U w : Set G) * {n w} * (B : Set G)` are pairwise disjoint and cover `G`, the fixed cells
   are pairwise disjoint and cover `fixedSubgroup F`, yielding an explicit disjoint-union bijection
   `PaperLib.Subgroup.bruhatFixedSubgroupEquiv` and Steinberg's order formula
   `Nat.card ↥(fixedSubgroup F) =
   ∑ w, Nat.card ↥(U w ⊓ fixedSubgroup F) * Nat.card ↥(B ⊓ fixedSubgroup F)`.
3. **External semidirect products**: for compatible endomorphisms `fN : N →* N` and `fQ : Q →* Q`
   defining `SemidirectProduct.map fN fQ h` on `N ⋊[φ] Q`, membership in
   `fixedSubgroup (SemidirectProduct.map fN fQ h)` is coordinatewise, the action `φ` restricts
   computably to `PaperLib.SemidirectProduct.fixedSubgroupAction`, and coordinatewise restriction
   defines a computable group isomorphism `PaperLib.SemidirectProduct.fixedSubgroupMapMulEquiv`
   onto `↥(fixedSubgroup fN) ⋊[PaperLib.SemidirectProduct.fixedSubgroupAction φ fN fQ h]
   ↥(fixedSubgroup fQ)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Subgroup.fixedCellEquiv`: coordinate bijection
  `↥(U ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F) ≃
  ↥(((U ⊓ fixedSubgroup F : Subgroup G) : Set G) * {n} *
    ((B ⊓ fixedSubgroup F : Subgroup G) : Set G))` on a fixed Bruhat cell.
* `PaperLib.Subgroup.bruhatFixedSubgroupEquiv`: disjoint-union bijection
  `(Σ w : W, ↥(U w ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) ≃ ↥(fixedSubgroup F)`.
* `PaperLib.SemidirectProduct.fixedSubgroupAction`: restricted action homomorphism
  `↥(fixedSubgroup fQ) →* MulAut ↥(fixedSubgroup fN)`.
* `PaperLib.SemidirectProduct.fixedSubgroupMapMulEquiv`: computable group isomorphism between
  `↥(fixedSubgroup (SemidirectProduct.map fN fQ h))` and the semidirect product of fixed subgroups.

## Main results

* `PaperLib.Subgroup.mul_mem_fixedSubgroup_iff_of_disjoint`,
  `PaperLib.Subgroup.mul_inter_fixedSubgroup_of_disjoint`,
  `PaperLib.Subgroup.existsUnique_fixed_mul_of_disjoint`: fixed-point descent and unique
  factorization for pointwise products of disjoint `F`-invariant subgroups.
* `PaperLib.Subgroup.IsComplement'.subgroupOf_fixedSubgroup`,
  `PaperLib.Subgroup.IsComplement'.natCard_fixedSubgroup_eq_mul`: descent of internal subgroup
  complements and cardinality factorization to `fixedSubgroup F`.
* `PaperLib.Subgroup.iUnion_mul_singleton_mul_inter_fixedSubgroup`,
  `PaperLib.Subgroup.iUnion_fixed_cells_eq_fixedSubgroup`,
  `PaperLib.Subgroup.pairwise_disjoint_fixed_cells`,
  `PaperLib.Subgroup.natCard_fixedSubgroup_eq_sum_bruhat`: Bruhat cell partition descent and
  Steinberg's order formula for `fixedSubgroup F`.
* `PaperLib.SemidirectProduct.map_eq_self_iff`,
  `PaperLib.SemidirectProduct.mem_fixedSubgroup_map_iff`,
  `PaperLib.SemidirectProduct.coe_fixedSubgroupAction_apply`,
  `PaperLib.SemidirectProduct.coe_fixedSubgroupAction_symm_apply`,
  `PaperLib.SemidirectProduct.coe_left_fixedSubgroupMapMulEquiv_apply`,
  `PaperLib.SemidirectProduct.coe_right_fixedSubgroupMapMulEquiv_apply`,
  `PaperLib.SemidirectProduct.coe_fixedSubgroupMapMulEquiv_symm_apply`: coordinatewise
  characterization and evaluation lemmas for fixed subgroups of external semidirect products.

## References

* R. Steinberg, *Lectures on Chevalley Groups* (2016), University Lecture Series 66, Chapter 11,
  Theorem 33, doi:10.1090/ulect/066, ISBN 978-1-4704-3105-1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–6,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

fixed subgroup, subgroup complement, Bruhat decomposition, Steinberg order formula,
semidirect product
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib

namespace Subgroup

variable {G : Type*} [Group G]

/-! ### Disjoint Subgroup Products and Internal Complement Descent -/

section DisjointProduct

variable (H K : _root_.Subgroup G) (F : G →* G)
  (hH : ∀ h ∈ H, F h ∈ H) (hK : ∀ k ∈ K, F k ∈ K) (hdisj : Disjoint H K)

include hH hK hdisj

/-- If `H` and `K` are disjoint `F`-invariant subgroups of `G`, then for `h ∈ H` and `k ∈ K` the
product `h * k` lies in `fixedSubgroup F` if and only if both `h` and `k` lie in
`fixedSubgroup F`. -/
theorem mul_mem_fixedSubgroup_iff_of_disjoint (h : H) (k : K) :
    (h : G) * k ∈ fixedSubgroup F ↔
      (h : G) ∈ fixedSubgroup F ∧ (k : G) ∈ fixedSubgroup F := by
  constructor
  · intro hx
    have heq : F (h : G) * F (k : G) = (h : G) * k := by
      simpa only [map_mul] using mem_fixedSubgroup.mp hx
    have hp := _root_.Subgroup.mul_injective_of_disjoint hdisj
      (a₁ := (⟨F h, hH h h.property⟩, ⟨F k, hK k k.property⟩)) (a₂ := (h, k)) heq
    exact ⟨mem_fixedSubgroup.mpr (congrArg (fun p : H × K ↦ (p.1 : G)) hp),
      mem_fixedSubgroup.mpr (congrArg (fun p : H × K ↦ (p.2 : G)) hp)⟩
  · rintro ⟨hh, hk⟩
    exact mul_mem hh hk

/-- For disjoint `F`-invariant subgroups `H` and `K`, intersecting their pointwise product `H * K`
with `fixedSubgroup F` yields the pointwise product `(H ⊓ fixedSubgroup F) * (K ⊓ fixedSubgroup F)`
of their fixed intersections. -/
theorem mul_inter_fixedSubgroup_of_disjoint :
    ((H : Set G) * (K : Set G)) ∩ (fixedSubgroup F : Set G) =
      ((H ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) *
        ((K ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) := by
  ext g
  simp only [← Set.image2_mul, Set.mem_inter_iff, Set.mem_image2]
  constructor
  · rintro ⟨⟨h, hh, k, hk, rfl⟩, hfix⟩
    obtain ⟨hhf, hkf⟩ :=
      (mul_mem_fixedSubgroup_iff_of_disjoint H K F hH hK hdisj ⟨h, hh⟩ ⟨k, hk⟩).mp hfix
    exact ⟨h, ⟨hh, hhf⟩, k, ⟨hk, hkf⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hhf⟩, k, ⟨hk, hkf⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩,
      (mul_mem_fixedSubgroup_iff_of_disjoint H K F hH hK hdisj ⟨h, hh⟩ ⟨k, hk⟩).mpr ⟨hhf, hkf⟩⟩

/-- Every `F`-fixed element of the pointwise product `H * K` of disjoint `F`-invariant subgroups
`H` and `K` admits a unique factorization `(h, k)` with `h ∈ H ⊓ fixedSubgroup F` and
`k ∈ K ⊓ fixedSubgroup F`. -/
theorem existsUnique_fixed_mul_of_disjoint {g : G}
    (hg : g ∈ (H : Set G) * (K : Set G)) (hfix : F g = g) :
    ∃! p : ↥(H ⊓ fixedSubgroup F) × ↥(K ⊓ fixedSubgroup F), (p.1 : G) * p.2 = g := by
  have hmem : g ∈ ((H ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) *
      ((K ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) :=
    (mul_inter_fixedSubgroup_of_disjoint H K F hH hK hdisj).subset ⟨hg, mem_fixedSubgroup.mpr hfix⟩
  simp only [← Set.image2_mul, Set.mem_image2] at hmem
  obtain ⟨h, hh, k, hk, rfl⟩ := hmem
  refine ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl, fun q hq ↦ ?_⟩
  have hp := _root_.Subgroup.mul_injective_of_disjoint hdisj
    (a₁ := (⟨q.1, q.1.property.1⟩, ⟨q.2, q.2.property.1⟩))
    (a₂ := (⟨h, hh.1⟩, ⟨k, hk.1⟩)) hq
  exact Prod.ext
    (Subtype.ext (congrArg (fun p : H × K ↦ (p.1 : G)) hp))
    (Subtype.ext (congrArg (fun p : H × K ↦ (p.2 : G)) hp))

end DisjointProduct

section ComplementDescent

variable {H K : _root_.Subgroup G} {F : G →* G}

/-- If `H` and `K` are `F`-invariant internal complements in `G`, then their restrictions to
`fixedSubgroup F` are internal complements in `fixedSubgroup F`. -/
theorem IsComplement'.subgroupOf_fixedSubgroup (hHK : H.IsComplement' K)
    (hH : ∀ h ∈ H, F h ∈ H) (hK : ∀ k ∈ K, F k ∈ K) :
    (H.subgroupOf (fixedSubgroup F)).IsComplement' (K.subgroupOf (fixedSubgroup F)) := by
  rw [_root_.Subgroup.isComplement'_def, _root_.Subgroup.isComplement_iff_existsUnique]
  intro g
  have hg : (g : G) ∈ (H : Set G) * (K : Set G) := by
    rw [hHK.mul_eq]
    exact Set.mem_univ _
  obtain ⟨⟨h, k⟩, hmul, hunique⟩ :=
    existsUnique_fixed_mul_of_disjoint H K F hH hK hHK.disjoint hg g.property
  refine ⟨(⟨⟨h.1, h.2.2⟩, h.2.1⟩, ⟨⟨k.1, k.2.2⟩, k.2.1⟩), Subtype.ext hmul, ?_⟩
  rintro ⟨h', k'⟩ hmul'
  have heq := hunique (⟨h'.1.1, h'.2, h'.1.2⟩, ⟨k'.1.1, k'.2, k'.1.2⟩)
    (congrArg Subtype.val hmul')
  exact Prod.ext
    (Subtype.ext (Subtype.ext (congrArg (fun p ↦ (p.1 : G)) heq)))
    (Subtype.ext (Subtype.ext (congrArg (fun p ↦ (p.2 : G)) heq)))

/-- If `H` and `K` are `F`-invariant internal complements in `G`, then the `Nat.card` cardinality
of `fixedSubgroup F` equals the product of the `Nat.card` cardinalities of `H ⊓ fixedSubgroup F`
and `K ⊓ fixedSubgroup F` (in particular giving genuine group order factorization when
`fixedSubgroup F` is finite, and `0 = 0` when infinite). -/
theorem IsComplement'.natCard_fixedSubgroup_eq_mul
    (hHK : H.IsComplement' K) (hH : ∀ h ∈ H, F h ∈ H) (hK : ∀ k ∈ K, F k ∈ K) :
    Nat.card ↥(fixedSubgroup F) =
      Nat.card ↥(H ⊓ fixedSubgroup F) * Nat.card ↥(K ⊓ fixedSubgroup F) := by
  rw [← (IsComplement'.subgroupOf_fixedSubgroup hHK hH hK).card_mul_card]
  have eH : ↥(H.subgroupOf (fixedSubgroup F)) ≃* ↥(H ⊓ fixedSubgroup F) :=
    (_root_.Subgroup.inf_subgroupOf_right H (fixedSubgroup F)).symm ▸
      _root_.Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ fixedSubgroup F ≤ fixedSubgroup F)
  have eK : ↥(K.subgroupOf (fixedSubgroup F)) ≃* ↥(K ⊓ fixedSubgroup F) :=
    (_root_.Subgroup.inf_subgroupOf_right K (fixedSubgroup F)).symm ▸
      _root_.Subgroup.subgroupOfEquivOfLe (inf_le_right : K ⊓ fixedSubgroup F ≤ fixedSubgroup F)
  rw [Nat.card_congr eH.toEquiv, Nat.card_congr eK.toEquiv]

end ComplementDescent

/-! ### Bruhat Cell Partition Descent and Steinberg Order Formula -/

section SingleBruhatCell

variable (U B : _root_.Subgroup G) {n : G} (F : G →* G)
  (h : Disjoint U (B.map (MulAut.conj n).toMonoidHom))

private lemma mem_fixedCell_of_pair (p : ↥(U ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) :
    (p.1 : G) * n * p.2 ∈
      ((U ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n} *
        ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) :=
  Set.mul_mem_mul (Set.mul_mem_mul p.1.property (Set.mem_singleton n)) p.2.property

/-- For subgroups `U` and `B` and an element `n` such that `U` meets `n B n⁻¹` trivially,
multiplication `(u, b) ↦ u * n * b` is a bijection from
`↥(U ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)` onto the fixed Bruhat cell
`((U ⊓ fixedSubgroup F : Set G) * {n} * (B ⊓ fixedSubgroup F : Set G))`. -/
noncomputable def fixedCellEquiv :
    ↥(U ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F) ≃
      ↥(((U ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n} *
        ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G)) :=
  Equiv.ofBijective (fun p ↦ ⟨(p.1 : G) * n * p.2, mem_fixedCell_of_pair U B F p⟩) <| by
    refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
    · have hinj := U.mul_mul_injective_of_disjoint B h
        (a₁ := (⟨p.1, p.1.property.1⟩, ⟨p.2, p.2.property.1⟩))
        (a₂ := (⟨q.1, q.1.property.1⟩, ⟨q.2, q.2.property.1⟩))
        (congrArg Subtype.val hpq)
      exact Prod.ext
        (Subtype.ext (congrArg (fun r : U × B ↦ (r.1 : G)) hinj))
        (Subtype.ext (congrArg (fun r : U × B ↦ (r.2 : G)) hinj))
    · obtain ⟨_, ⟨u, hu, _, rfl, rfl⟩, b, hb, hxb⟩ := Set.mem_mul.mp x.property
      exact ⟨(⟨u, hu⟩, ⟨b, hb⟩), Subtype.ext hxb⟩

/-- Coercion to `G` of `PaperLib.Subgroup.fixedCellEquiv` evaluates to `(p.1 : G) * n * p.2`. -/
@[simp↓, grind =]
theorem coe_fixedCellEquiv_apply (p : ↥(U ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) :
    (fixedCellEquiv U B F h p : G) = (p.1 : G) * n * p.2 := by
  rfl

end SingleBruhatCell

section BruhatFamily

variable {W : Type*} (U : W → _root_.Subgroup G) (B : _root_.Subgroup G) (n : W → G) (F : G →* G)

/-- Intersecting a union of Bruhat cells `⋃ w, U w * {n w} * B` (with `F`-invariant `U w`, `B`,
`F`-fixed `n w`, and `U w` disjoint from `n w B (n w)⁻¹`) with `fixedSubgroup F` yields the union
of the corresponding fixed cells `⋃ w, (U w ⊓ fixedSubgroup F) * {n w} * (B ⊓ fixedSubgroup F)`. -/
theorem iUnion_mul_singleton_mul_inter_fixedSubgroup
    (hU : ∀ w, ∀ u ∈ U w, F u ∈ U w) (hB : ∀ b ∈ B, F b ∈ B) (hn : ∀ w, F (n w) = n w)
    (hdisj : ∀ w, Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom)) :
    (⋃ w : W, (U w : Set G) * {n w} * (B : Set G)) ∩ (fixedSubgroup F : Set G) =
      ⋃ w : W, ((U w ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n w} *
        ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) := by
  rw [Set.iUnion_inter]
  exact Set.iUnion_congr fun w ↦
    (U w).mul_singleton_mul_inter_fixedSubgroup B F (hU w) hB (hn w) (hdisj w)

/-- If the Bruhat cells `U w * {n w} * B` cover `G`, then the fixed Bruhat cells
`(U w ⊓ fixedSubgroup F) * {n w} * (B ⊓ fixedSubgroup F)` cover `fixedSubgroup F`. -/
theorem iUnion_fixed_cells_eq_fixedSubgroup
    (hU : ∀ w, ∀ u ∈ U w, F u ∈ U w) (hB : ∀ b ∈ B, F b ∈ B) (hn : ∀ w, F (n w) = n w)
    (hdisj : ∀ w, Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom))
    (hcov : (⋃ w : W, (U w : Set G) * {n w} * (B : Set G)) = Set.univ) :
    (⋃ w : W, ((U w ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n w} *
      ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G)) = (fixedSubgroup F : Set G) := by
  rw [← iUnion_mul_singleton_mul_inter_fixedSubgroup U B n F hU hB hn hdisj, hcov, Set.univ_inter]

/-- Pairwise disjointness of Bruhat cells `U w * {n w} * B` descends to pairwise disjointness of
the fixed cells `(U w ⊓ fixedSubgroup F) * {n w} * (B ⊓ fixedSubgroup F)`. -/
theorem pairwise_disjoint_fixed_cells
    (hpair : Pairwise fun w₁ w₂ ↦
      Disjoint ((U w₁ : Set G) * {n w₁} * (B : Set G)) ((U w₂ : Set G) * {n w₂} * (B : Set G))) :
    Pairwise fun w₁ w₂ ↦
      Disjoint
        (((U w₁ ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n w₁} *
          ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G))
        (((U w₂ ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n w₂} *
          ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G)) :=
  fun w₁ w₂ hne ↦ (hpair hne).mono
    (Set.mul_subset_mul
      (Set.mul_subset_mul (inf_le_left : U w₁ ⊓ fixedSubgroup F ≤ U w₁) Set.Subset.rfl)
      (inf_le_left : B ⊓ fixedSubgroup F ≤ B))
    (Set.mul_subset_mul
      (Set.mul_subset_mul (inf_le_left : U w₂ ⊓ fixedSubgroup F ≤ U w₂) Set.Subset.rfl)
      (inf_le_left : B ⊓ fixedSubgroup F ≤ B))

private lemma mul_singleton_mul_fixed_mem_fixedSubgroup
    (hn : ∀ w, F (n w) = n w) (x : Σ w : W, ↥(U w ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) :
    (x.2.1 : G) * n x.1 * x.2.2 ∈ fixedSubgroup F := by
  rw [mem_fixedSubgroup, map_mul, map_mul,
    mem_fixedSubgroup.mp x.2.1.property.2, hn x.1, mem_fixedSubgroup.mp x.2.2.property.2]

/-- Given a pairwise disjoint Bruhat cell partition `⋃ w, U w * {n w} * B = Set.univ` of `G` with
`F`-invariant `U w`, `B`, `F`-fixed `n w`, and `Disjoint (U w) (n w B (n w)⁻¹)`, the map
`⟨w, (u, b)⟩ ↦ u * n w * b` is a bijection from
`Σ w : W, ↥(U w ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)` onto `↥(fixedSubgroup F)`. -/
noncomputable def bruhatFixedSubgroupEquiv
    (hU : ∀ w, ∀ u ∈ U w, F u ∈ U w) (hB : ∀ b ∈ B, F b ∈ B) (hn : ∀ w, F (n w) = n w)
    (hdisj : ∀ w, Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom))
    (hpair : Pairwise fun w₁ w₂ ↦
      Disjoint ((U w₁ : Set G) * {n w₁} * (B : Set G)) ((U w₂ : Set G) * {n w₂} * (B : Set G)))
    (hcov : (⋃ w : W, (U w : Set G) * {n w} * (B : Set G)) = Set.univ) :
    (Σ w : W, ↥(U w ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) ≃ ↥(fixedSubgroup F) :=
  Equiv.ofBijective
    (fun x ↦ ⟨(x.2.1 : G) * n x.1 * x.2.2, mul_singleton_mul_fixed_mem_fixedSubgroup U B n F hn x⟩)
    <| by
      refine ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
      · -- Injectivity: pairwise disjointness identifies the cell index, then cell uniqueness fixes
        -- the coordinates.
        have hval : (x.2.1 : G) * n x.1 * x.2.2 = (y.2.1 : G) * n y.1 * y.2.2 :=
          congrArg Subtype.val hxy
        have hw : x.1 = y.1 := by
          by_contra hne
          have hx_cell : (x.2.1 : G) * n x.1 * x.2.2 ∈
              (U x.1 : Set G) * {n x.1} * (B : Set G) :=
            Set.mul_mem_mul (Set.mul_mem_mul x.2.1.property.1 (Set.mem_singleton _))
              x.2.2.property.1
          have hy_cell : (x.2.1 : G) * n x.1 * x.2.2 ∈
              (U y.1 : Set G) * {n y.1} * (B : Set G) := by
            rw [hval]
            exact Set.mul_mem_mul (Set.mul_mem_mul y.2.1.property.1 (Set.mem_singleton _))
              y.2.2.property.1
          exact Set.disjoint_left.mp (hpair hne) hx_cell hy_cell
        rcases x with ⟨w, px⟩
        rcases y with ⟨w', py⟩
        dsimp only at hw hval
        subst hw
        have hinj := (U w).mul_mul_injective_of_disjoint B (hdisj w)
          (a₁ := (⟨px.1, px.1.property.1⟩, ⟨px.2, px.2.property.1⟩))
          (a₂ := (⟨py.1, py.1.property.1⟩, ⟨py.2, py.2.property.1⟩)) hval
        refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
        · exact Subtype.ext (congrArg (fun r : U w × B ↦ (r.1 : G)) hinj)
        · exact Subtype.ext (congrArg (fun r : U w × B ↦ (r.2 : G)) hinj)
      · -- Surjectivity: the descended fixed Bruhat cells cover `fixedSubgroup F`.
        have hg_mem : (g : G) ∈ ⋃ w : W,
            ((U w ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) * {n w} *
              ((B ⊓ fixedSubgroup F : _root_.Subgroup G) : Set G) := by
          rw [iUnion_fixed_cells_eq_fixedSubgroup U B n F hU hB hn hdisj hcov]
          exact g.property
        obtain ⟨w, _, ⟨u, hu, _, rfl, rfl⟩, b, hb, hgb⟩ := Set.mem_iUnion.mp hg_mem
        exact ⟨⟨w, (⟨u, hu⟩, ⟨b, hb⟩)⟩, Subtype.ext hgb⟩

/-- Coercion to `G` of `PaperLib.Subgroup.bruhatFixedSubgroupEquiv` evaluates to
`(x.2.1 : G) * n x.1 * x.2.2`. -/
@[simp, grind =]
theorem coe_bruhatFixedSubgroupEquiv_apply
    (hU : ∀ w, ∀ u ∈ U w, F u ∈ U w) (hB : ∀ b ∈ B, F b ∈ B) (hn : ∀ w, F (n w) = n w)
    (hdisj : ∀ w, Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom))
    (hpair : Pairwise fun w₁ w₂ ↦
      Disjoint ((U w₁ : Set G) * {n w₁} * (B : Set G)) ((U w₂ : Set G) * {n w₂} * (B : Set G)))
    (hcov : (⋃ w : W, (U w : Set G) * {n w} * (B : Set G)) = Set.univ)
    (x : Σ w : W, ↥(U w ⊓ fixedSubgroup F) × ↥(B ⊓ fixedSubgroup F)) :
    (bruhatFixedSubgroupEquiv U B n F hU hB hn hdisj hpair hcov x : G) =
      (x.2.1 : G) * n x.1 * x.2.2 := by
  rfl

/-- **Steinberg order formula** for Bruhat cell descent: if a finite family `(U w * {n w} * B)` of
pairwise disjoint Bruhat cells covers `G` with `F`-invariant `U w`, `B`, `F`-fixed `n w`, and
`Disjoint (U w) (n w B (n w)⁻¹)`, and if `fixedSubgroup F` is finite, then
`Nat.card ↥(fixedSubgroup F) =
∑ w, Nat.card ↥(U w ⊓ fixedSubgroup F) * Nat.card ↥(B ⊓ fixedSubgroup F)`. -/
theorem natCard_fixedSubgroup_eq_sum_bruhat [Fintype W] [Finite ↥(fixedSubgroup F)]
    (hU : ∀ w, ∀ u ∈ U w, F u ∈ U w) (hB : ∀ b ∈ B, F b ∈ B) (hn : ∀ w, F (n w) = n w)
    (hdisj : ∀ w, Disjoint (U w) (B.map (MulAut.conj (n w)).toMonoidHom))
    (hpair : Pairwise fun w₁ w₂ ↦
      Disjoint ((U w₁ : Set G) * {n w₁} * (B : Set G)) ((U w₂ : Set G) * {n w₂} * (B : Set G)))
    (hcov : (⋃ w : W, (U w : Set G) * {n w} * (B : Set G)) = Set.univ) :
    Nat.card ↥(fixedSubgroup F) =
      ∑ w : W, Nat.card ↥(U w ⊓ fixedSubgroup F) * Nat.card ↥(B ⊓ fixedSubgroup F) := by
  have hfinU (w : W) : Finite ↥(U w ⊓ fixedSubgroup F) :=
    Finite.of_injective _
      (_root_.Subgroup.inclusion_injective (inf_le_right : U w ⊓ fixedSubgroup F ≤ _))
  have hfinB : Finite ↥(B ⊓ fixedSubgroup F) :=
    Finite.of_injective _
      (_root_.Subgroup.inclusion_injective (inf_le_right : B ⊓ fixedSubgroup F ≤ _))
  rw [← Nat.card_congr (bruhatFixedSubgroupEquiv U B n F hU hB hn hdisj hpair hcov),
    Nat.card_sigma]
  simp only [Nat.card_prod]

end BruhatFamily

end Subgroup

/-! ### Fixed Subgroup of an External Semidirect Product -/

namespace SemidirectProduct

section FixedSubgroup

variable {N Q : Type*} [Group N] [Group Q]
  (φ : Q →* MulAut N) (fN : N →* N) (fQ : Q →* Q)

/-- `SemidirectProduct.map fN fQ h` fixes `x : N ⋊[φ] Q` if and only if `fN` fixes `x.left` and
`fQ` fixes `x.right`. -/
theorem map_eq_self_iff
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN) {x : N ⋊[φ] Q} :
    _root_.SemidirectProduct.map fN fQ h x = x ↔ fN x.left = x.left ∧ fQ x.right = x.right := by
  rw [_root_.SemidirectProduct.ext_iff, _root_.SemidirectProduct.map_left,
    _root_.SemidirectProduct.map_right]

/-- An element `x` of `N ⋊[φ] Q` lies in `fixedSubgroup (SemidirectProduct.map fN fQ h)` if and
only if `x.left ∈ fixedSubgroup fN` and `x.right ∈ fixedSubgroup fQ`. -/
theorem mem_fixedSubgroup_map_iff
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN) {x : N ⋊[φ] Q} :
    x ∈ fixedSubgroup (_root_.SemidirectProduct.map fN fQ h) ↔
      x.left ∈ fixedSubgroup fN ∧ x.right ∈ fixedSubgroup fQ := by
  rw [mem_fixedSubgroup, map_eq_self_iff, mem_fixedSubgroup, mem_fixedSubgroup]

private lemma map_fixedSubgroup_mem
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (q : ↥(fixedSubgroup fQ)) (n : ↥(fixedSubgroup fN)) :
    φ (q : Q) (n : N) ∈ fixedSubgroup fN := by
  have hqn := DFunLike.congr_fun (h (q : Q)) (n : N)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hqn
  rw [mem_fixedSubgroup, hqn, mem_fixedSubgroup.mp q.property, mem_fixedSubgroup.mp n.property]

/-- Given `φ : Q →* MulAut N` and compatible endomorphisms `fN : N →* N` and `fQ : Q →* Q`,
every `q ∈ fixedSubgroup fQ` acts by an automorphism commuting with `fN` and therefore restricts
computably to an automorphism of `↥(fixedSubgroup fN)`, defining the restricted action
homomorphism `↥(fixedSubgroup fQ) →* MulAut ↥(fixedSubgroup fN)`. -/
def fixedSubgroupAction
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN) :
    ↥(fixedSubgroup fQ) →* MulAut ↥(fixedSubgroup fN) where
  toFun q :=
    { toFun := fun n ↦ ⟨φ (q : Q) (n : N), map_fixedSubgroup_mem φ fN fQ h q n⟩
      invFun := fun n ↦ ⟨φ ((q⁻¹ : ↥(fixedSubgroup fQ)) : Q) (n : N),
        map_fixedSubgroup_mem φ fN fQ h q⁻¹ n⟩
      left_inv := fun n ↦ Subtype.ext (by simp)
      right_inv := fun n ↦ Subtype.ext (by simp)
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (map_mul (φ (q : Q)) (n₁ : N) (n₂ : N)) }
  map_one' := MulEquiv.ext fun n ↦ Subtype.ext (by simp)
  map_mul' q₁ q₂ := MulEquiv.ext fun n ↦ Subtype.ext (by simp)

/-- Coercion to `N` of `PaperLib.SemidirectProduct.fixedSubgroupAction` agrees with `φ`. -/
@[simp, grind =]
theorem coe_fixedSubgroupAction_apply
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (q : ↥(fixedSubgroup fQ)) (n : ↥(fixedSubgroup fN)) :
    (fixedSubgroupAction φ fN fQ h q n : N) = φ (q : Q) (n : N) := by
  rfl

/-- Coercion to `N` of the inverse of `PaperLib.SemidirectProduct.fixedSubgroupAction q` agrees
with `(φ q).symm`. -/
@[simp, grind =]
theorem coe_fixedSubgroupAction_symm_apply
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (q : ↥(fixedSubgroup fQ)) (n : ↥(fixedSubgroup fN)) :
    ((fixedSubgroupAction φ fN fQ h q).symm n : N) = (φ (q : Q)).symm (n : N) := by
  change (φ (q : Q)⁻¹) (n : N) = (φ (q : Q)).symm (n : N)
  rw [map_inv]
  rfl

/-- Coordinatewise restriction defines a computable group isomorphism from the fixed subgroup of
`SemidirectProduct.map fN fQ h` on `N ⋊[φ] Q` onto the external semidirect product
`↥(fixedSubgroup fN) ⋊[PaperLib.SemidirectProduct.fixedSubgroupAction φ fN fQ h]
↥(fixedSubgroup fQ)`. -/
def fixedSubgroupMapMulEquiv
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN) :
    ↥(fixedSubgroup (_root_.SemidirectProduct.map fN fQ h)) ≃*
      ↥(fixedSubgroup fN) ⋊[fixedSubgroupAction φ fN fQ h] ↥(fixedSubgroup fQ) where
  toFun x :=
    ⟨⟨x.1.left, ((mem_fixedSubgroup_map_iff φ fN fQ h).mp x.2).1⟩,
     ⟨x.1.right, ((mem_fixedSubgroup_map_iff φ fN fQ h).mp x.2).2⟩⟩
  invFun y :=
    ⟨⟨y.left.1, y.right.1⟩, (mem_fixedSubgroup_map_iff φ fN fQ h).mpr ⟨y.left.2, y.right.2⟩⟩
  left_inv _ := by
    ext <;> rfl
  right_inv _ := by
    ext <;> rfl
  map_mul' _ _ := by
    ext <;> simp

/-- The `left` coordinate of `PaperLib.SemidirectProduct.fixedSubgroupMapMulEquiv` coerces to the
ambient `left` coordinate. -/
@[simp, grind =]
theorem coe_left_fixedSubgroupMapMulEquiv_apply
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (x : ↥(fixedSubgroup (_root_.SemidirectProduct.map fN fQ h))) :
    ((fixedSubgroupMapMulEquiv φ fN fQ h x).left : N) = (x : N ⋊[φ] Q).left := by
  rfl

/-- The `right` coordinate of `PaperLib.SemidirectProduct.fixedSubgroupMapMulEquiv` coerces to the
ambient `right` coordinate. -/
@[simp, grind =]
theorem coe_right_fixedSubgroupMapMulEquiv_apply
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (x : ↥(fixedSubgroup (_root_.SemidirectProduct.map fN fQ h))) :
    ((fixedSubgroupMapMulEquiv φ fN fQ h x).right : Q) = (x : N ⋊[φ] Q).right := by
  rfl

/-- The inverse of `PaperLib.SemidirectProduct.fixedSubgroupMapMulEquiv` coerces to the ambient
semidirect product pair `⟨y.left, y.right⟩`. -/
@[simp, grind =]
theorem coe_fixedSubgroupMapMulEquiv_symm_apply
    (h : ∀ q : Q, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN)
    (y : ↥(fixedSubgroup fN) ⋊[fixedSubgroupAction φ fN fQ h] ↥(fixedSubgroup fQ)) :
    ((fixedSubgroupMapMulEquiv φ fN fQ h).symm y : N ⋊[φ] Q) = ⟨(y.left : N), (y.right : Q)⟩ := by
  rfl

end FixedSubgroup

section NonVacuity

-- Concrete non-vacuity witness on `Multiplicative ℤ ⋊[1] Multiplicative ℤ` with inversion on the
-- first factor and identity on the second, showing `fixedSubgroupMapMulEquiv` instantiates with a
-- genuinely `[Nontrivial]` fixed subgroup.
example :
    ∃ (φ : Multiplicative ℤ →* MulAut (Multiplicative ℤ))
      (fN fQ : Multiplicative ℤ →* Multiplicative ℤ)
      (h : ∀ q : Multiplicative ℤ, fN.comp (φ q).toMonoidHom = (φ (fQ q)).toMonoidHom.comp fN),
      Nontrivial ↥(fixedSubgroup (_root_.SemidirectProduct.map fN fQ h)) ∧
        Nonempty (↥(fixedSubgroup (_root_.SemidirectProduct.map fN fQ h)) ≃*
          ↥(fixedSubgroup fN) ⋊[fixedSubgroupAction φ fN fQ h] ↥(fixedSubgroup fQ)) := by
  refine ⟨1, invMonoidHom, MonoidHom.id (Multiplicative ℤ), fun _ ↦ rfl, ?_,
    ⟨fixedSubgroupMapMulEquiv _ _ _ _⟩⟩
  refine ⟨⟨1, map_one _⟩, ⟨_root_.SemidirectProduct.inr (Multiplicative.ofAdd 1), rfl⟩, ?_⟩
  intro h_eq
  have h_right : (0 : ℤ) = 1 :=
    congrArg (fun z ↦ Multiplicative.toAdd z.val.right) h_eq
  exact zero_ne_one h_right

end NonVacuity

end SemidirectProduct

end PaperLib
