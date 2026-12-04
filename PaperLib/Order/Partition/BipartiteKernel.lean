/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.BipartitePairing
public import PaperLib.Order.Partition.Coarsening
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.BigOperators

/-!
# Kernel-Compatible Bipartite Pairings and Label-Preserving Permutations

This module develops the refinement decomposition of bipartite (color-alternating) pairings
(`Finpartition.IsBipartitePairing`) below a coarser partition `P` and, in particular, below the
kernel partition `Finpartition.ker idx` of an index tuple `idx : ι → β`. Restriction to coarse
blocks and juxtaposition (`Finpartition.bind`) assemble into a canonical equivalence between
bipartite pairings refining `P` and families of bipartite pairings on the individual blocks of `P`,
yielding multiplicative enumeration formulas and block-weight factorizations. On balanced disjoint
sums `Fin k ⊕ Fin k` colored by `Sum.elim (fun _ ↦ false) (fun _ ↦ true)`, bipartite pairings are
placed in explicit bijection with `Equiv.Perm (Fin k)`, identifying kernel-compatible bipartite
pairings under `Sum.elim i j` with label-preserving permutations `{σ // ∀ r, i (σ r) = j r}`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Finpartition.bipartitePairingLeEquiv`: canonical equivalence between bipartite pairings of `s`
  refining `P` and dependent families of bipartite pairings on the blocks `B ∈ P.parts`.
- `Finpartition.bipartitePairingLeKerEquiv`: specialization of `bipartitePairingLeEquiv` to the
  kernel partition `Finpartition.ker idx`.
- `Finpartition.bipartitePairingEquivCongr`: bijection between kernel-compatible bipartite
  pairings induced by a color- and label-intertwining bijection `e : ι ≃ κ`.
- `Finpartition.bipartitePairingSumEquivPerm`: canonical bijection between bipartite pairings of
  `Fin k ⊕ Fin k` and `Equiv.Perm (Fin k)`.
- `Finpartition.bipartitePairingSumLeKerEquivPerm`: restriction of `bipartitePairingSumEquivPerm`
  to kernel-compatible bipartite pairings under `Sum.elim i j` and label-preserving permutations
  `{σ : Equiv.Perm (Fin k) // ∀ r, i (σ r) = j r}`.

## Main results

- `Finpartition.IsBipartitePairing.restrict_of_le`, `Finpartition.isBipartitePairing_bind`,
  `Finpartition.bipartitePairingLeEquiv_apply`, `Finpartition.bipartitePairingLeEquiv_symm_apply`,
  `Finpartition.bipartitePairingLeKerEquiv_apply`,
  `PaperLib.Finpartition.bipartitePairingLeKerEquiv_symm_apply`: restriction, juxtaposition, and
  evaluation formulas for refinement equivalences.
- `Finpartition.card_filter_isBipartitePairing_le`,
  `Finpartition.card_filter_isBipartitePairing_le_ker`,
  `Finpartition.card_filter_isBipartitePairing_le_ker_eq_prod_image`,
  `Finpartition.sum_prod_isBipartitePairing_le_ker`: multiplicative cardinality and block-product
  factorizations across coarse blocks and tuple fibers.
- `PaperLib.Finpartition.bipartitePairingEquivCongr_apply_parts`,
  `PaperLib.Finpartition.bipartitePairingEquivCongr_symm_apply_parts`,
  `PaperLib.Finpartition.bipartitePairingSumEquivPerm_apply_eq_iff`,
  `PaperLib.Finpartition.bipartitePairingSumEquivPerm_symm_apply_parts`,
  `PaperLib.Finpartition.bipartitePairingSumLeKerEquivPerm_apply_coe`,
  `PaperLib.Finpartition.bipartitePairingSumLeKerEquivPerm_symm_apply_coe`,
  `Finpartition.card_filter_isBipartitePairing_sum_le_ker`: explicit characterization and
  cardinality identity for label-preserving permutations on `Fin k ⊕ Fin k`.
- `Finpartition.card_filter_isBipartitePairing_sum_le_ker_fin_two`,
  `Finpartition.forall_not_isBipartitePairing_sum_le_ker_disjoint_fin_one`: positive (`2! = 2` on
  `Fin 2 ⊕ Fin 2`) and disjoint-label vanishing (`0` on `Fin 1 ⊕ Fin 1`) examples.

## References

- P. Tarrago and M. Weber, *Unitary Easy Quantum Groups: The Free Case and the Group Case*,
  International Mathematics Research Notices (2016), `doi:10.1093/imrn/rnw185`.
- B. Collins and P. Śniady, *Integration with Respect to the Haar Measure on Unitary, Orthogonal
  and Symplectic Group*, Communications in Mathematical Physics **264** (2006), no. 3, 773–795,
  `doi:10.1007/s00220-006-1554-3`.
- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics, vol. 49, Cambridge University Press, 2012, `ISBN 978-1-107-60262-5`.

## Tags

Finpartition, bipartite pairing, kernel partition, block factorization, symmetric group
-/

public section

open Finset
open scoped Nat

namespace Finpartition

section RefinementFactorization

variable {α : Type*} [DecidableEq α]

private lemma mem_parts_restrict_iff_of_le {s : Finset α} {Q P : Finpartition s} (hQP : Q ≤ P)
    {B : Finset α} (hB : B ∈ P.parts) {D : Finset α} :
    D ∈ (Q.restrict (P.le hB)).parts ↔ D ∈ Q.parts ∧ D ⊆ B := by
  rw [parts_restrict, mem_erase, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨hDne, E, hEQ, rfl⟩
    obtain ⟨B', hB', hEB'⟩ := hQP hEQ
    have hBB' : B' = B := by
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hDne
      obtain ⟨hxE, hxB⟩ := mem_inter.mp hx
      exact disjoint_left.mp (P.disjoint hB' hB hne) (hEB' hxE) hxB
    subst hBB'
    rw [inter_eq_left.mpr hEB']
    exact ⟨hEQ, hEB'⟩
  · rintro ⟨hDQ, hDB⟩
    refine ⟨Q.ne_bot hDQ, D, hDQ, inter_eq_left.mpr hDB⟩

/-- Restricting a bipartite pairing `Q` along a coarser partition `P` (`Q ≤ P`) to any coarse block
`B ∈ P.parts` produces a bipartite pairing of `B`. -/
theorem IsBipartitePairing.restrict_of_le {c : α → Bool} {s : Finset α} {Q P : Finpartition s}
    (hQ : Q.IsBipartitePairing c) (hQP : Q ≤ P) {B : Finset α} (hB : B ∈ P.parts) :
    (Q.restrict (P.le hB)).IsBipartitePairing c := by
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr fun D hD ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact isPairing_iff.mp hQ.isPairing D ((mem_parts_restrict_iff_of_le hQP hB).mp hD).1
  · exact hQ.color_ne_of_mem_parts ((mem_parts_restrict_iff_of_le hQP hB).mp hxy).1

/-- A juxtaposition `P.bind R` of partitions `R B hB : Finpartition B` across the blocks of `P` is
a bipartite pairing if and only if each block partition `R B hB` is a bipartite pairing. -/
theorem isBipartitePairing_bind {c : α → Bool} {s : Finset α} (P : Finpartition s)
    (R : ∀ B ∈ P.parts, Finpartition B) :
    (P.bind R).IsBipartitePairing c ↔ ∀ B (hB : B ∈ P.parts), (R B hB).IsBipartitePairing c := by
  refine ⟨fun h B hB ↦ ?_, fun h ↦ ?_⟩
  · rw [← restrict_bind (P := P) (Q := R) hB]
    exact h.restrict_of_le (bind_le P R) hB
  · rw [isBipartitePairing_iff]
    refine ⟨isPairing_iff.mpr fun D hD ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨B, hB, hDR⟩ := mem_bind.mp hD
      exact isPairing_iff.mp (h B hB).isPairing D hDR
    · obtain ⟨B, hB, hxyR⟩ := mem_bind.mp hxy
      exact (h B hB).color_ne_of_mem_parts hxyR

/-- Equivalence between bipartite pairings of `s` refining a partition `P` and families of
bipartite pairings on each coarse block `B ∈ P.parts`. -/
def bipartitePairingLeEquiv (c : α → Bool) {s : Finset α} (P : Finpartition s) :
    {Q : Finpartition s // Q.IsBipartitePairing c ∧ Q ≤ P} ≃
      ∀ B : P.parts, {S : Finpartition B.1 // S.IsBipartitePairing c} where
  toFun Q B := ⟨Q.1.restrict (P.le B.2), Q.2.1.restrict_of_le Q.2.2 B.2⟩
  invFun R := ⟨P.bind (fun B hB ↦ (R ⟨B, hB⟩).1),
    (isBipartitePairing_bind P _).mpr (fun B hB ↦ (R ⟨B, hB⟩).2), bind_le P _⟩
  left_inv Q := Subtype.ext (bind_restrict Q.2.2)
  right_inv R := funext fun B ↦
    Subtype.ext (restrict_bind (P := P) (Q := fun C hC ↦ (R ⟨C, hC⟩).1) B.2)

/-- Forward evaluation of `Finpartition.bipartitePairingLeEquiv` via `Finpartition.restrict`. -/
@[simp, grind =]
theorem bipartitePairingLeEquiv_apply (c : α → Bool) {s : Finset α} (P : Finpartition s)
    (Q : {Q : Finpartition s // Q.IsBipartitePairing c ∧ Q ≤ P}) (B : P.parts) :
    (bipartitePairingLeEquiv c P Q B).1 = Q.1.restrict (P.le B.2) := by
  rfl

/-- Inverse evaluation of `Finpartition.bipartitePairingLeEquiv` via `Finpartition.bind`. -/
@[simp, grind =]
theorem bipartitePairingLeEquiv_symm_apply (c : α → Bool) {s : Finset α} (P : Finpartition s)
    (R : ∀ B : P.parts, {S : Finpartition B.1 // S.IsBipartitePairing c}) :
    ((bipartitePairingLeEquiv c P).symm R).1 = P.bind (fun B hB ↦ (R ⟨B, hB⟩).1) := by
  rfl

/-- The number of bipartite pairings of `s` refining `P` factors as the product over `B ∈ P.parts`
of the numbers of bipartite pairings of `B`. -/
theorem card_filter_isBipartitePairing_le (c : α → Bool) {s : Finset α} (P : Finpartition s) :
    #(univ.filter fun Q : Finpartition s ↦ Q.IsBipartitePairing c ∧ Q ≤ P) =
      ∏ B ∈ P.parts, #(univ.filter fun S : Finpartition B ↦ S.IsBipartitePairing c) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (bipartitePairingLeEquiv c P), Fintype.card_pi]
  simp_rw [Fintype.card_subtype]
  exact prod_coe_sort P.parts fun B ↦
    #(univ.filter fun S : Finpartition B ↦ S.IsBipartitePairing c)

end RefinementFactorization

section KernelSpecialization

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Equivalence between bipartite pairings of `univ : Finset ι` refining `ker idx` and families of
bipartite pairings on the kernel blocks `K ∈ (ker idx).parts`. -/
def bipartitePairingLeKerEquiv (c : ι → Bool) (idx : ι → β) :
    {Q : Finpartition (univ : Finset ι) // Q.IsBipartitePairing c ∧ Q ≤ ker idx} ≃
      ∀ K : (ker idx).parts, {S : Finpartition K.1 // S.IsBipartitePairing c} :=
  bipartitePairingLeEquiv c (ker idx)

/-- Forward evaluation of `Finpartition.bipartitePairingLeKerEquiv` on a kernel block. -/
@[simp, grind =]
theorem bipartitePairingLeKerEquiv_apply (c : ι → Bool) (idx : ι → β)
    (Q : {Q : Finpartition (univ : Finset ι) // Q.IsBipartitePairing c ∧ Q ≤ ker idx})
    (K : (ker idx).parts) :
    (bipartitePairingLeKerEquiv c idx Q K).1 = Q.1.restrict ((ker idx).le K.2) := by
  rfl

end KernelSpecialization

end Finpartition

namespace PaperLib.Finpartition

open _root_.Finpartition in
/-- Inverse evaluation of `Finpartition.bipartitePairingLeKerEquiv` via `Finpartition.bind`. -/
@[simp, grind =]
theorem bipartitePairingLeKerEquiv_symm_apply {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (c : ι → Bool) (idx : ι → β)
    (R : ∀ K : (ker idx).parts, {S : Finpartition K.1 // S.IsBipartitePairing c}) :
    ((bipartitePairingLeKerEquiv c idx).symm R).1 =
      (ker idx).bind (fun K hK ↦ (R ⟨K, hK⟩).1) := by
  rfl

end PaperLib.Finpartition

namespace Finpartition

section KernelSpecialization

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The number of bipartite pairings of `univ : Finset ι` refining `ker idx` equals the product
over all kernel blocks `K ∈ (ker idx).parts` of the numbers of bipartite pairings of `K`. -/
theorem card_filter_isBipartitePairing_le_ker (c : ι → Bool) (idx : ι → β) :
    #(univ.filter fun Q : Finpartition (univ : Finset ι) ↦
        Q.IsBipartitePairing c ∧ Q ≤ ker idx) =
      ∏ K ∈ (ker idx).parts, #(univ.filter fun S : Finpartition K ↦ S.IsBipartitePairing c) :=
  card_filter_isBipartitePairing_le c (ker idx)

/-- Fiberwise formula for the number of bipartite pairings of `univ : Finset ι` refining
`ker idx`, expressed as a product over `b ∈ univ.image idx` of the bipartite pairing counts on the
fibers `univ.filter (fun x ↦ idx x = b)`. -/
theorem card_filter_isBipartitePairing_le_ker_eq_prod_image (c : ι → Bool) (idx : ι → β) :
    #(univ.filter fun Q : Finpartition (univ : Finset ι) ↦
        Q.IsBipartitePairing c ∧ Q ≤ ker idx) =
      ∏ b ∈ univ.image idx,
        #(univ.filter fun S : Finpartition (univ.filter fun x : ι ↦ idx x = b) ↦
          S.IsBipartitePairing c) := by
  rw [card_filter_isBipartitePairing_le_ker]
  have himg : (ker idx).parts =
      (univ.image idx).image (fun b : β ↦ univ.filter fun x : ι ↦ idx x = b) := by
    ext K
    simp only [mem_parts_ker_iff, mem_image, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨idx x, ⟨x, rfl⟩, ?_⟩
      ext y
      simp [eq_comm]
    · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      ext y
      simp [eq_comm]
  have hinj : Set.InjOn (fun b : β ↦ univ.filter fun x : ι ↦ idx x = b) (univ.image idx) := by
    intro b₁ hb₁ b₂ _ heq
    obtain ⟨x, -, rfl⟩ := mem_image.mp (mem_coe.mp hb₁)
    have hx : x ∈ univ.filter (fun y : ι ↦ idx y = idx x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
    dsimp only at heq
    rw [heq] at hx
    exact (mem_filter.mp hx).2
  rw [himg, prod_image hinj]

private lemma sum_filter_univ_eq_sum_subtype {γ R₀ : Type*} [Fintype γ] [AddCommMonoid R₀]
    (p : γ → Prop) [DecidablePred p] (f : γ → R₀) :
    (∑ x ∈ univ.filter p, f x) = ∑ x : {x : γ // p x}, f x.1 := by
  rw [← sum_coe_sort (univ.filter p)]
  exact Fintype.sum_equiv
    { toFun x := ⟨x.1, (mem_filter.mp x.2).2⟩
      invFun x := ⟨x.1, mem_filter.mpr ⟨mem_univ x.1, x.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    _ _ fun _ ↦ rfl

/-- Multiplicative block-weight sum-product factorization for bipartite pairings refining
`ker idx`: summing `∏ D ∈ Q.parts, w D` over bipartite pairings `Q ≤ ker idx` factors as the
product over `K ∈ (ker idx).parts` of the corresponding sums on `K`. -/
theorem sum_prod_isBipartitePairing_le_ker {R₀ : Type*} [CommSemiring R₀]
    (c : ι → Bool) (idx : ι → β) (w : Finset ι → R₀) :
    (∑ Q ∈ univ.filter (fun Q : Finpartition (univ : Finset ι) ↦
        Q.IsBipartitePairing c ∧ Q ≤ ker idx), ∏ D ∈ Q.parts, w D) =
      ∏ K ∈ (ker idx).parts,
        ∑ S ∈ univ.filter (fun S : Finpartition K ↦ S.IsBipartitePairing c),
          ∏ D ∈ S.parts, w D := by
  -- Step 1: Pass to the subtype sum and transport along `bipartitePairingLeKerEquiv`.
  let Sub := {Q : Finpartition (univ : Finset ι) // Q.IsBipartitePairing c ∧ Q ≤ ker idx}
  rw [sum_filter_univ_eq_sum_subtype
      (fun Q : Finpartition (univ : Finset ι) ↦ Q.IsBipartitePairing c ∧ Q ≤ ker idx)
      (fun Q ↦ ∏ D ∈ Q.parts, w D),
    ← Equiv.sum_comp (bipartitePairingLeKerEquiv c idx).symm (fun Q : Sub ↦ ∏ D ∈ Q.1.parts, w D)]
  -- Step 2: Factor the block-weight product over the disjoint union of parts of `ker idx`.
  have hparts : ∀ F : ∀ K : (ker idx).parts, {S : Finpartition K.1 // S.IsBipartitePairing c},
      ∏ D ∈ ((bipartitePairingLeKerEquiv c idx).symm F).1.parts, w D =
        ∏ K : (ker idx).parts, ∏ D ∈ (F K).1.parts, w D := by
    intro F
    change ∏ D ∈ ((ker idx).parts.attach.biUnion fun K ↦ (F K).1.parts), w D = _
    rw [prod_biUnion]
    · rfl
    · intro K₁ _ K₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro D hD₁ hD₂
      obtain ⟨x, hx⟩ := (F K₁).1.nonempty_of_mem_parts hD₁
      exact disjoint_left.mp ((ker idx).disjoint K₁.2 K₂.2 (Subtype.coe_injective.ne hne))
        ((F K₁).1.le hD₁ hx) ((F K₂).1.le hD₂ hx)
  simp_rw [hparts]
  -- Step 3: Apply sum-product distributivity over the fiberwise product and convert back.
  rw [← Fintype.prod_sum
      (fun (K : (ker idx).parts) (S : {S : Finpartition K.1 // S.IsBipartitePairing c}) ↦
        ∏ D ∈ S.1.parts, w D),
    ← prod_coe_sort (ker idx).parts (fun K ↦
      ∑ S ∈ univ.filter (fun S : Finpartition K ↦ S.IsBipartitePairing c), ∏ D ∈ S.parts, w D)]
  refine prod_congr rfl fun K _ ↦ ?_
  exact (sum_filter_univ_eq_sum_subtype
    (fun S : Finpartition K.1 ↦ S.IsBipartitePairing c) (fun S ↦ ∏ D ∈ S.parts, w D)).symm

end KernelSpecialization

section TransportAndPermutations

private def mapEquivUniv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (P : Finpartition (univ : Finset ι)) : Finpartition (univ : Finset κ) where
  parts := P.parts.image (fun B ↦ B.image e)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    rintro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp (mem_coe.mp hD₁)
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp (mem_coe.mp hD₂)
    refine disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
    obtain ⟨x₂, hx₂, hx_eq⟩ := mem_image.mp hy₂
    obtain rfl : x₁ = x₂ := e.injective hx_eq.symm
    have hBne : B₁ ≠ B₂ := fun hEq ↦ hne (by subst hEq; rfl)
    exact disjoint_left.mp (P.disjoint hB₁ hB₂ hBne) hx₁ hx₂
  sup_parts := by
    ext y
    simp only [sup_eq_biUnion, mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
    obtain ⟨B, hB, hyB⟩ := P.exists_mem (mem_univ (e.symm y))
    exact ⟨B.image e, ⟨B, hB, rfl⟩, mem_image.mpr ⟨e.symm y, hyB, e.apply_symm_apply y⟩⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, image_eq_empty]
    rintro ⟨B, hB, rfl⟩
    exact P.ne_bot hB rfl

private lemma mapEquivUniv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (P : Finpartition (univ : Finset ι)) :
    mapEquivUniv e.symm (mapEquivUniv e P) = P := by
  ext B
  simp only [mapEquivUniv, mem_image]
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
    have heq : (B₀.image e).image e.symm = B₀ := by
      ext x
      simp
    rwa [heq]
  · refine ⟨B.image e, ⟨B, hB, rfl⟩, ?_⟩
    ext x
    simp

private lemma isBipartitePairing_mapEquivUniv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {e : ι ≃ κ} {c₁ : ι → Bool} {c₂ : κ → Bool}
    (hc : ∀ x, c₂ (e x) = c₁ x) {P : Finpartition (univ : Finset ι)}
    (hP : P.IsBipartitePairing c₁) :
    (mapEquivUniv e P).IsBipartitePairing c₂ := by
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr fun D hD ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
    rw [card_image_of_injective B e.injective]
    exact isPairing_iff.mp hP.isPairing B hB
  · obtain ⟨B, hB, hEq⟩ := mem_image.mp hy
    have hy₁ : e.symm y₁ ∈ B := by
      have hm : y₁ ∈ B.image e := hEq ▸ mem_insert_self y₁ {y₂}
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
      simpa using hx
    have hy₂ : e.symm y₂ ∈ B := by
      have hm : y₂ ∈ B.image e := hEq ▸ mem_insert_of_mem (mem_singleton_self y₂)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
      simpa using hx
    have hne : e.symm y₁ ≠ e.symm y₂ := by
      intro hEqSymm
      have hsame : y₁ = y₂ := e.symm.injective hEqSymm
      subst hsame
      have hcard : #(B.image e) = 2 := by
        rw [card_image_of_injective B e.injective]
        exact isPairing_iff.mp hP.isPairing B hB
      rw [hEq] at hcard
      simp at hcard
    have hc_ne := hP.color_ne_of_mem_block hB hy₁ hy₂ hne
    rwa [← hc (e.symm y₁), ← hc (e.symm y₂), e.apply_symm_apply, e.apply_symm_apply] at hc_ne

private lemma mapEquivUniv_le_ker {ι κ β : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq β] {e : ι ≃ κ} {idx₁ : ι → β} {idx₂ : κ → β}
    (hidx : ∀ x, idx₂ (e x) = idx₁ x) {P : Finpartition (univ : Finset ι)}
    (hP : P ≤ ker idx₁) :
    mapEquivUniv e P ≤ ker idx₂ := by
  rw [le_ker_iff] at hP ⊢
  intro D hD y₁ hy₁ y₂ hy₂
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
  obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hy₂
  rw [hidx x₁, hidx x₂]
  exact hP B hB x₁ hx₁ x₂ hx₂

/-- Bijection between kernel-compatible bipartite pairings on `ι` and on `κ` induced by a
color- and label-intertwining equivalence `e : ι ≃ κ`. -/
def bipartitePairingEquivCongr {ι κ β : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq β] (e : ι ≃ κ) {c₁ : ι → Bool} {c₂ : κ → Bool}
    {idx₁ : ι → β} {idx₂ : κ → β} (hc : ∀ x, c₂ (e x) = c₁ x)
    (hidx : ∀ x, idx₂ (e x) = idx₁ x) :
    {P : Finpartition (univ : Finset ι) // P.IsBipartitePairing c₁ ∧ P ≤ ker idx₁} ≃
      {Q : Finpartition (univ : Finset κ) // Q.IsBipartitePairing c₂ ∧ Q ≤ ker idx₂} where
  toFun P := ⟨mapEquivUniv e P.1, isBipartitePairing_mapEquivUniv hc P.2.1,
    mapEquivUniv_le_ker hidx P.2.2⟩
  invFun Q := ⟨mapEquivUniv e.symm Q.1,
    isBipartitePairing_mapEquivUniv (fun y ↦ by rw [← hc (e.symm y), e.apply_symm_apply]) Q.2.1,
    mapEquivUniv_le_ker (fun y ↦ by rw [← hidx (e.symm y), e.apply_symm_apply]) Q.2.2⟩
  left_inv P := Subtype.ext (mapEquivUniv_symm_apply e P.1)
  right_inv Q := Subtype.ext (mapEquivUniv_symm_apply e.symm Q.1)

end TransportAndPermutations

end Finpartition

namespace PaperLib.Finpartition

open _root_.Finpartition in
/-- Parts of the transported pairing `bipartitePairingEquivCongr e hc hidx P` are the images under
`e` of the parts of `P`. -/
@[simp, grind =]
theorem bipartitePairingEquivCongr_apply_parts {ι κ β : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq β] (e : ι ≃ κ) {c₁ : ι → Bool} {c₂ : κ → Bool}
    {idx₁ : ι → β} {idx₂ : κ → β} (hc : ∀ x, c₂ (e x) = c₁ x)
    (hidx : ∀ x, idx₂ (e x) = idx₁ x)
    (P : {P : Finpartition (univ : Finset ι) // P.IsBipartitePairing c₁ ∧ P ≤ ker idx₁}) :
    (bipartitePairingEquivCongr e hc hidx P).1.parts = P.1.parts.image (fun B ↦ B.image e) := by
  rfl

open _root_.Finpartition in
/-- Parts of the inverse transported pairing `(bipartitePairingEquivCongr e hc hidx).symm Q` are
the images under `e.symm` of the parts of `Q`. -/
@[simp, grind =]
theorem bipartitePairingEquivCongr_symm_apply_parts {ι κ β : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq β] (e : ι ≃ κ) {c₁ : ι → Bool} {c₂ : κ → Bool}
    {idx₁ : ι → β} {idx₂ : κ → β} (hc : ∀ x, c₂ (e x) = c₁ x)
    (hidx : ∀ x, idx₂ (e x) = idx₁ x)
    (Q : {Q : Finpartition (univ : Finset κ) // Q.IsBipartitePairing c₂ ∧ Q ≤ ker idx₂}) :
    ((bipartitePairingEquivCongr e hc hidx).symm Q).1.parts =
      Q.1.parts.image (fun B ↦ B.image e.symm) := by
  rfl

end PaperLib.Finpartition

namespace Finpartition

section TransportAndPermutations

private def sumPermPartition {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Finpartition (univ : Finset (Fin k ⊕ Fin k)) where
  parts := univ.image (fun r : Fin k ↦ ({Sum.inl (σ r), Sum.inr r} : Finset (Fin k ⊕ Fin k)))
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    rintro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨r₁, -, rfl⟩ := mem_image.mp (mem_coe.mp hD₁)
    obtain ⟨r₂, -, rfl⟩ := mem_image.mp (mem_coe.mp hD₂)
    have hr : r₁ ≠ r₂ := fun hEq ↦ hne (by subst hEq; rfl)
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases mem_insert.mp hz₁ with rfl | hz₁' <;> rcases mem_insert.mp hz₂ with hEq | hz₂'
    · exact hr (σ.injective (Sum.inl.inj hEq))
    · exact Sum.inl_ne_inr (mem_singleton.mp hz₂')
    · exact Sum.inr_ne_inl ((mem_singleton.mp hz₁').symm.trans hEq)
    · exact hr (Sum.inr.inj ((mem_singleton.mp hz₁').symm.trans (mem_singleton.mp hz₂')))
  sup_parts := by
    ext z
    simp only [sup_eq_biUnion, mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    rcases z with q | r
    · exact ⟨{Sum.inl (σ (σ.symm q)), Sum.inr (σ.symm q)}, ⟨σ.symm q, rfl⟩, by simp⟩
    · exact ⟨{Sum.inl (σ r), Sum.inr r}, ⟨r, rfl⟩, by simp⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_univ, true_and]
    rintro ⟨r, hEq⟩
    exact insert_ne_empty _ _ hEq

private lemma isBipartitePairing_sumPermPartition {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (sumPermPartition σ).IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) := by
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr fun D hD ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := mem_image.mp hD
    exact card_pair Sum.inl_ne_inr
  · obtain ⟨r, -, hEq⟩ := mem_image.mp hxy
    have hx : x ∈ ({Sum.inl (σ r), Sum.inr r} : Finset (Fin k ⊕ Fin k)) :=
      hEq ▸ mem_insert_self x {y}
    have hy : y ∈ ({Sum.inl (σ r), Sum.inr r} : Finset (Fin k ⊕ Fin k)) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hne : x ≠ y := by
      rintro rfl
      have hcard := congrArg Finset.card hEq
      rw [card_pair Sum.inl_ne_inr] at hcard
      simp at hcard
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (hne rfl).elim
    · rw [mem_singleton.mp hy']
      simp
    · rw [mem_singleton.mp hx']
      simp
    · exact (hne ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm)).elim

private lemma existsUnique_inr_partner {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k ⊕ Fin k))}
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) (q : Fin k) :
    ∃! r : Fin k, {Sum.inl q, Sum.inr r} ∈ P.parts := by
  obtain ⟨y, ⟨hyf, hxy⟩, huniq⟩ :=
    hP.existsUnique_true_partner (mem_univ (Sum.inl q)) rfl
  rcases y with q' | r
  · have hcy := (mem_filter.mp hyf).2
    simp at hcy
  · refine ⟨r, hxy, fun r' hr' ↦ ?_⟩
    have heq := huniq (Sum.inr r') ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hr'⟩
    exact Sum.inr.inj heq

private noncomputable def inrPartnerFun {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k ⊕ Fin k)))
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) (q : Fin k) :
    Fin k :=
  (existsUnique_inr_partner hP q).choose

private lemma inrPartnerFun_mem_parts {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k ⊕ Fin k)))
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) (q : Fin k) :
    {Sum.inl q, Sum.inr (inrPartnerFun P hP q)} ∈ P.parts :=
  (existsUnique_inr_partner hP q).choose_spec.1

private lemma inrPartnerFun_injective {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k ⊕ Fin k)))
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) :
    Function.Injective (inrPartnerFun P hP) := by
  intro q₁ q₂ hEq
  have h₁ := inrPartnerFun_mem_parts P hP q₁
  have h₂ := inrPartnerFun_mem_parts P hP q₂
  rw [hEq] at h₁
  have hblk := P.eq_of_mem_parts h₁ h₂
    (mem_insert_of_mem (mem_singleton_self _))
    (mem_insert_of_mem (mem_singleton_self _))
  have hmem : Sum.inl q₁ ∈ ({Sum.inl q₂, Sum.inr (inrPartnerFun P hP q₂)} :
      Finset (Fin k ⊕ Fin k)) :=
    hblk ▸ mem_insert_self _ _
  simpa using hmem

private noncomputable def permOfBipartiteSum {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k ⊕ Fin k)))
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) :
    Equiv.Perm (Fin k) :=
  (Equiv.ofBijective (inrPartnerFun P hP)
    (Finite.injective_iff_bijective.mp (inrPartnerFun_injective P hP))).symm

private lemma sumPermPartition_permOfBipartiteSum {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k ⊕ Fin k)))
    (hP : P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))) :
    sumPermPartition (permOfBipartiteSum P hP) = P := by
  let e := Equiv.ofBijective (inrPartnerFun P hP)
    (Finite.injective_iff_bijective.mp (inrPartnerFun_injective P hP))
  have hmem : ∀ r : Fin k, {Sum.inl (e.symm r), Sum.inr r} ∈ P.parts := by
    intro r
    have he : e (e.symm r) = r := e.apply_symm_apply r
    have h0 : {Sum.inl (e.symm r), Sum.inr (e (e.symm r))} ∈ P.parts :=
      inrPartnerFun_mem_parts P hP (e.symm r)
    rwa [he] at h0
  refine eq_of_le_of_card_parts_le ?_ ?_
  · intro D hD
    obtain ⟨r, -, rfl⟩ := mem_image.mp hD
    exact ⟨{Sum.inl (e.symm r), Sum.inr r}, hmem r, le_rfl⟩
  · have h1 :=
      (isBipartitePairing_sumPermPartition (permOfBipartiteSum P hP)).isPairing.card_eq_two_mul
    have h2 := hP.isPairing.card_eq_two_mul
    omega

private lemma permOfBipartiteSum_sumPermPartition {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permOfBipartiteSum (sumPermPartition σ) (isBipartitePairing_sumPermPartition σ) = σ := by
  ext r
  let τ := permOfBipartiteSum (sumPermPartition σ) (isBipartitePairing_sumPermPartition σ)
  have hEq := sumPermPartition_permOfBipartiteSum (sumPermPartition σ)
    (isBipartitePairing_sumPermPartition σ)
  have hmem : {Sum.inl (τ r), Sum.inr r} ∈ (sumPermPartition σ).parts := by
    rw [← hEq]
    exact mem_image.mpr ⟨r, mem_univ r, rfl⟩
  obtain ⟨r', -, hr'⟩ := mem_image.mp hmem
  have hinr : Sum.inr r ∈ ({Sum.inl (σ r'), Sum.inr r'} : Finset (Fin k ⊕ Fin k)) :=
    hr' ▸ mem_insert_of_mem (mem_singleton_self _)
  have hrr : r = r' := by simpa using hinr
  subst hrr
  have hinl : Sum.inl (τ r) ∈ ({Sum.inl (σ r), Sum.inr r} : Finset (Fin k ⊕ Fin k)) :=
    hr' ▸ mem_insert_self _ _
  have hEqFin : τ r = σ r := by simpa using hinl
  exact congrArg Fin.val hEqFin

/-- Canonical bijection between bipartite pairings of `Fin k ⊕ Fin k` (with left summand colored
`false` and right summand colored `true`) and permutations `Equiv.Perm (Fin k)`, sending `σ` to
the pairing with blocks `{Sum.inl (σ r), Sum.inr r}` (`r : Fin k`). -/
noncomputable def bipartitePairingSumEquivPerm (k : ℕ) :
    {P : Finpartition (univ : Finset (Fin k ⊕ Fin k)) //
      P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))} ≃ Equiv.Perm (Fin k) where
  toFun P := permOfBipartiteSum P.1 P.2
  invFun σ := ⟨sumPermPartition σ, isBipartitePairing_sumPermPartition σ⟩
  left_inv P := Subtype.ext (sumPermPartition_permOfBipartiteSum P.1 P.2)
  right_inv σ := permOfBipartiteSum_sumPermPartition σ

end TransportAndPermutations

end Finpartition

namespace PaperLib.Finpartition

open _root_.Finpartition in
/-- Parts of `(bipartitePairingSumEquivPerm k).symm σ` are precisely the pairs
`{Sum.inl (σ r), Sum.inr r}` for `r : Fin k`. -/
@[simp, grind =]
theorem bipartitePairingSumEquivPerm_symm_apply_parts {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ((bipartitePairingSumEquivPerm k).symm σ).1.parts =
      univ.image (fun r : Fin k ↦ ({Sum.inl (σ r), Sum.inr r} : Finset (Fin k ⊕ Fin k))) := by
  rfl

open _root_.Finpartition in
/-- `bipartitePairingSumEquivPerm k P r = q` if and only if
`{Sum.inl q, Sum.inr r} ∈ P.1.parts`. -/
theorem bipartitePairingSumEquivPerm_apply_eq_iff {k : ℕ}
    (P : {P : Finpartition (univ : Finset (Fin k ⊕ Fin k)) //
      P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true))})
    {r q : Fin k} :
    bipartitePairingSumEquivPerm k P r = q ↔ {Sum.inl q, Sum.inr r} ∈ P.1.parts := by
  have hsymm :
      (bipartitePairingSumEquivPerm k).symm (bipartitePairingSumEquivPerm k P) = P :=
    (bipartitePairingSumEquivPerm k).left_inv P
  have hparts :
      P.1.parts = univ.image (fun r' : Fin k ↦
        ({Sum.inl (bipartitePairingSumEquivPerm k P r'), Sum.inr r'} :
          Finset (Fin k ⊕ Fin k))) := by
    conv_lhs => rw [← hsymm, bipartitePairingSumEquivPerm_symm_apply_parts]
  constructor
  · rintro rfl
    rw [hparts]
    exact mem_image.mpr ⟨r, mem_univ r, rfl⟩
  · intro hmem
    rw [hparts] at hmem
    obtain ⟨r', -, hr'⟩ := mem_image.mp hmem
    have hinr : Sum.inr r ∈
        ({Sum.inl (bipartitePairingSumEquivPerm k P r'), Sum.inr r'} : Finset (Fin k ⊕ Fin k)) :=
      hr' ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain rfl : r = r' := by simpa using hinr
    have hinl : Sum.inl (bipartitePairingSumEquivPerm k P r) ∈
        ({Sum.inl q, Sum.inr r} : Finset (Fin k ⊕ Fin k)) :=
      hr'.symm ▸ mem_insert_self _ _
    simpa using hinl

end PaperLib.Finpartition

namespace Finpartition

section TransportAndPermutations

private lemma sumPermPartition_le_ker_iff {k : ℕ} {β : Type*} [DecidableEq β]
    (i j : Fin k → β) (σ : Equiv.Perm (Fin k)) :
    sumPermPartition σ ≤ ker (Sum.elim i j) ↔ ∀ r : Fin k, i (σ r) = j r := by
  rw [le_ker_iff]
  refine ⟨fun h r ↦ ?_, fun h D hD x hx y hy ↦ ?_⟩
  · have hD : {Sum.inl (σ r), Sum.inr r} ∈ (sumPermPartition σ).parts :=
      mem_image.mpr ⟨r, mem_univ r, rfl⟩
    exact h _ hD (Sum.inl (σ r)) (mem_insert_self _ _) (Sum.inr r)
      (mem_insert_of_mem (mem_singleton_self _))
  · obtain ⟨r, -, rfl⟩ := mem_image.mp hD
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · rfl
    · rw [mem_singleton.mp hy']
      exact h r
    · rw [mem_singleton.mp hx']
      exact (h r).symm
    · rw [mem_singleton.mp hx', mem_singleton.mp hy']

/-- Canonical bijection between kernel-compatible bipartite pairings of `Fin k ⊕ Fin k` under
`Sum.elim i j` and label-preserving permutations `{σ : Equiv.Perm (Fin k) // ∀ r, i (σ r) = j r}`.
-/
noncomputable def bipartitePairingSumLeKerEquivPerm {k : ℕ} {β : Type*} [DecidableEq β]
    (i j : Fin k → β) :
    {P : Finpartition (univ : Finset (Fin k ⊕ Fin k)) //
      P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
        P ≤ ker (Sum.elim i j)} ≃
      {σ : Equiv.Perm (Fin k) // ∀ r : Fin k, i (σ r) = j r} where
  toFun P := ⟨permOfBipartiteSum P.1 P.2.1, by
    rw [← sumPermPartition_le_ker_iff, sumPermPartition_permOfBipartiteSum]
    exact P.2.2⟩
  invFun σ := ⟨sumPermPartition σ.1, isBipartitePairing_sumPermPartition σ.1,
    (sumPermPartition_le_ker_iff i j σ.1).mpr σ.2⟩
  left_inv P := Subtype.ext (sumPermPartition_permOfBipartiteSum P.1 P.2.1)
  right_inv σ := Subtype.ext (permOfBipartiteSum_sumPermPartition σ.1)

end TransportAndPermutations

end Finpartition

namespace PaperLib.Finpartition

open _root_.Finpartition in
/-- The underlying permutation of `bipartitePairingSumLeKerEquivPerm i j P` agrees with
`bipartitePairingSumEquivPerm k ⟨P.1, P.2.1⟩`. -/
@[simp, grind =]
theorem bipartitePairingSumLeKerEquivPerm_apply_coe {k : ℕ} {β : Type*} [DecidableEq β]
    (i j : Fin k → β)
    (P : {P : Finpartition (univ : Finset (Fin k ⊕ Fin k)) //
      P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
        P ≤ ker (Sum.elim i j)}) :
    (bipartitePairingSumLeKerEquivPerm i j P).1 =
      bipartitePairingSumEquivPerm k ⟨P.1, P.2.1⟩ := by
  rfl

open _root_.Finpartition in
/-- The underlying partition of `(bipartitePairingSumLeKerEquivPerm i j).symm σ` agrees with
`(bipartitePairingSumEquivPerm k).symm σ.1`. -/
@[simp, grind =]
theorem bipartitePairingSumLeKerEquivPerm_symm_apply_coe {k : ℕ} {β : Type*} [DecidableEq β]
    (i j : Fin k → β) (σ : {σ : Equiv.Perm (Fin k) // ∀ r : Fin k, i (σ r) = j r}) :
    ((bipartitePairingSumLeKerEquivPerm i j).symm σ).1 =
      ((bipartitePairingSumEquivPerm k).symm σ.1).1 := by
  rfl

end PaperLib.Finpartition

namespace Finpartition

section TransportAndPermutations

/-- The number of bipartite pairings of `Fin k ⊕ Fin k` refining `ker (Sum.elim i j)` equals the
number of permutations `σ : Equiv.Perm (Fin k)` satisfying `∀ r, i (σ r) = j r`. -/
theorem card_filter_isBipartitePairing_sum_le_ker {k : ℕ} {β : Type*} [DecidableEq β]
    (i j : Fin k → β) :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin k ⊕ Fin k)) ↦
        P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
          P ≤ ker (Sum.elim i j)) =
      #(univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ r : Fin k, i (σ r) = j r) := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (bipartitePairingSumLeKerEquivPerm i j)

end TransportAndPermutations

section Examples

/-- Positive example on `Fin 2 ⊕ Fin 2`: when `i` and `j` are constant equal labels, all `2! = 2`
bipartite pairings refine `ker (Sum.elim i j)`. -/
theorem card_filter_isBipartitePairing_sum_le_ker_fin_two :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 2)) ↦
        P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
          P ≤ ker (Sum.elim (fun _ : Fin 2 ↦ (0 : ℕ)) (fun _ : Fin 2 ↦ (0 : ℕ)))) = 2 := by
  rw [card_filter_isBipartitePairing_sum_le_ker]
  decide

/-- Disjoint-label vanishing example on `Fin 1 ⊕ Fin 1`: when `i = fun _ ↦ 0` and `j = fun _ ↦ 1`
have disjoint ranges, zero bipartite pairings refine `ker (Sum.elim i j)`. -/
theorem forall_not_isBipartitePairing_sum_le_ker_disjoint_fin_one
    (P : Finpartition (univ : Finset (Fin 1 ⊕ Fin 1))) :
    ¬ (P.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
        P ≤ ker (Sum.elim (fun _ : Fin 1 ↦ (0 : ℕ)) (fun _ : Fin 1 ↦ (1 : ℕ)))) := by
  intro h
  have hpos : 0 < #(univ.filter fun Q : Finpartition (univ : Finset (Fin 1 ⊕ Fin 1)) ↦
      Q.IsBipartitePairing (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) ∧
        Q ≤ ker (Sum.elim (fun _ : Fin 1 ↦ (0 : ℕ)) (fun _ : Fin 1 ↦ (1 : ℕ)))) :=
    card_pos.mpr ⟨P, mem_filter.mpr ⟨mem_univ P, h⟩⟩
  rw [card_filter_isBipartitePairing_sum_le_ker] at hpos
  exact absurd hpos (by decide)

end Examples

end Finpartition
