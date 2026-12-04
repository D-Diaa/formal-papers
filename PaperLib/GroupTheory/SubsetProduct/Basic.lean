module

public import PaperLib.GroupTheory.Factorization.Basic

import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Pointwise Subset Products, Normalizer Intersections, and Coset-Index Preservation

This module develops reusable group-theoretic lemmas on pointwise products of subsets and subgroups
(`open scoped Pointwise`):

1. **Subset modular law**: whenever a subset `S : Set G` is closed under left multiplication by
   `Subgroup.closure U` (equivalently, `S` is a union of right cosets of `Subgroup.closure U`),
   `U * (S ∩ T) = S ∩ (U * T)`, together with its right-handed dual, subgroup specializations, and
   the Dedekind modular join law `A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ C` for commuting subgroups `A, B` with
   `A ≤ C`.
2. **Normalizer-rectified subgroup intersections**: although the pointwise product `(H : Set M) * K`
   of two subgroups need not be a subgroup, intersecting it with a third subgroup `G` that
   normalizes `H` (or `K`) yields a genuine subgroup `G.infMul H K hG ≤ G` (and its symmetric
   right-normalizer counterpart `G.infMulRight H K hG ≤ G`).
3. **Permuting-subgroup index preservation**: for subgroups `H ≤ G` and `N` permuting with both `G`
   and `H` such that `G ⊓ N ≤ H` (equivalently `G ⊓ N = H ⊓ N`), the canonical coset map
   `G ⧸ H.subgroupOf G → ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)` is a bijection, giving unconditional
   cardinal and relative-index equality `H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)` and convenient
   normalizer and normality specializations.
4. **Coset bijections under surjective homomorphisms**: explicit coset bijections
   `G ⧸ K.comap f ≃ H ⧸ K` and
   `↥(L.comap f) ⧸ (K.comap f).subgroupOf (L.comap f) ≃ L ⧸ K.subgroupOf L`
   for surjective homomorphisms `f : G →* H`, generalizing index preservation to unconditional
   cardinal and relative-index equalities `(K.comap f).relIndex (L.comap f) = K.relIndex L`.
5. **Domain-authentic `[Nontrivial]` witnesses**: concrete positive and sharpness witnesses on
   `Equiv.Perm (Fin 3)` and `DihedralGroup 4`.

## Main declarations

- **Subset modular law**: `Subgroup.closure_mul_subset_iff_forall`,
  `Subgroup.closure_mul_subset_iff_mul_eq`, `Subgroup.closure_mul_subset_iff_mem_and_inv_mem`,
  `Subgroup.closure_mul_subset_iff_exists_biUnion_mul_singleton`,
  `Subgroup.closure_mul_subset_tfae`, `Subgroup.mul_inter_eq_inter_mul_of_closure_mul_subset`,
  `Subgroup.mul_inter_eq_inter_mul_of_forall_mem_closure`,
  `Subgroup.mul_closure_subset_iff_forall`,
  `Subgroup.inter_mul_eq_inter_mul_of_mul_closure_subset`,
  `Subgroup.inter_mul_eq_inter_mul_of_forall_mem_closure`,
  `Subgroup.coe_mul_inter_eq_of_le`, `Subgroup.inter_mul_coe_eq_of_le`,
  `Subgroup.commute_coe_inf_of_le_of_commute`, `Subgroup.sup_inf_eq_inf_sup_of_commute`,
  `Subgroup.inf_sup_eq_sup_inf_of_commute`.
- **Normalizer-rectified product intersections**: `Subgroup.infMul`, `Subgroup.infMul_def`,
  `Subgroup.coe_infMul`, `Subgroup.mem_infMul_iff`, `Subgroup.mem_infMul_iff_exists`,
  `Subgroup.infMul_le_left`, `Subgroup.inf_le_infMul_left`, `Subgroup.inf_le_infMul_right`,
  `Subgroup.infMul_eq_inf_sup_of_commute`, `Subgroup.infMulRight`, `Subgroup.infMulRight_def`,
  `Subgroup.coe_infMulRight`, `Subgroup.mem_infMulRight_iff`,
  `Subgroup.mem_infMulRight_iff_exists`, `Subgroup.infMulRight_le_left`,
  `Subgroup.inf_le_infMulRight_left`, `Subgroup.inf_le_infMulRight_right`,
  `Subgroup.infMulRight_eq_inf_sup_of_commute`, `Subgroup.infMul_eq_infMulRight`.
- **Permuting-subgroup index preservation**: `Subgroup.quotientSupToQuotientSup`,
  `Subgroup.quotientSupToQuotientSup_def`, `Subgroup.quotientSupToQuotientSup_mk`,
  `Subgroup.quotientSupToQuotientSup_surjective_of_commute`,
  `Subgroup.quotientSupToQuotientSup_injective_of_commute`,
  `Subgroup.quotientSupToQuotientSup_bijective_of_commute`,
  `Subgroup.quotientSubgroupOfSupEquiv`, `Subgroup.quotientSubgroupOfSupEquiv_def`,
  `Subgroup.quotientSubgroupOfSupEquiv_apply`, `Subgroup.quotientSubgroupOfSupEquiv_mk`,
  `Subgroup.cardinal_mk_quotient_sup_eq_of_commute`, `Subgroup.relIndex_sup_eq_of_commute`,
  `Subgroup.relIndex_sup_eq_of_commute_of_inf_eq`, `Subgroup.relIndex_sup_eq_of_le_normalizer`,
  `Subgroup.relIndex_sup_eq_of_le_normalizer_right`, `Subgroup.relIndex_sup_eq_of_normal`.
- **Surjective-homomorphism coset bijections and relative indices**:
  `Subgroup.quotientComapToQuotient`, `Subgroup.quotientComapToQuotient_def`,
  `Subgroup.quotientComapToQuotient_mk`, `Subgroup.quotientComapToQuotient_injective`,
  `Subgroup.surjective_quotientComapToQuotient_iff`,
  `Subgroup.bijective_quotientComapToQuotient_iff`, `Subgroup.quotientComapEquivOfSurjective`,
  `Subgroup.quotientComapEquivOfSurjective_def`, `Subgroup.quotientComapEquivOfSurjective_apply`,
  `Subgroup.quotientComapEquivOfSurjective_mk`, `Subgroup.quotientComapEquivOfSurjective_symm_mk`,
  `Subgroup.cardinal_mk_quotient_comap_of_surjective`, `Subgroup.index_comap_eq_of_surjective`,
  `Subgroup.quotientComapSubgroupOfEquivOfSurjective`,
  `Subgroup.quotientComapSubgroupOfEquivOfSurjective_def`,
  `Subgroup.quotientComapSubgroupOfEquivOfSurjective_mk`,
  `Subgroup.relIndex_comap_comap_of_surjective`.
- **Domain-authentic witnesses**: `Subgroup.perm_fin_three_modular_law_witness`,
  `Subgroup.perm_fin_three_modular_law_sharpness_witness`,
  `Subgroup.dihedralGroup_four_infMul_nonSubgroup_product_witness`,
  `Subgroup.dihedralGroup_four_relIndex_sup_witness`,
  `Subgroup.dihedralGroup_four_relIndex_sup_sharpness_witness`.
-/

public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Modular Law for Group Subsets -/

section ModularLaw

variable {G : Type*} [Group G]

/-- Left invariance `(closure U : Set G) * S ⊆ S` holds if and only if `u * s ∈ S` for all
`u ∈ closure U` and `s ∈ S`. -/
@[to_additive
  /-- Left invariance `(closure U : Set G) + S ⊆ S` holds if and only if `u + s ∈ S` for all
  `u ∈ closure U` and `s ∈ S`. -/]
theorem closure_mul_subset_iff_forall (U S : Set G) :
    (closure U : Set G) * S ⊆ S ↔ ∀ u ∈ closure U, ∀ s ∈ S, u * s ∈ S := by
  refine ⟨fun h u hu s hs ↦ h ⟨u, hu, s, hs, rfl⟩, ?_⟩
  rintro h _ ⟨u, hu, s, hs, rfl⟩
  exact h u hu s hs

/-- Since `1 ∈ closure U`, left inclusion `(closure U : Set G) * S ⊆ S` is equivalent to equality
`(closure U : Set G) * S = S`. -/
@[to_additive
  /-- Since `0 ∈ closure U`, left inclusion `(closure U : Set G) + S ⊆ S` is equivalent to equality
  `(closure U : Set G) + S = S`. -/]
theorem closure_mul_subset_iff_mul_eq (U S : Set G) :
    (closure U : Set G) * S ⊆ S ↔ (closure U : Set G) * S = S := by
  refine ⟨fun h ↦ Set.Subset.antisymm h fun s hs ↦ ⟨1, (closure U).one_mem, s, hs, one_mul s⟩,
    fun h ↦ h.subset⟩

/-- Left invariance under `closure U` holds if and only if `S` is closed under left multiplication
by `u` and `u⁻¹` for every generator `u ∈ U`. -/
@[to_additive
  /-- Left invariance under `closure U` holds if and only if `S` is closed under left addition by
  `u` and `-u` for every generator `u ∈ U`. -/]
theorem closure_mul_subset_iff_mem_and_inv_mem (U S : Set G) :
    (closure U : Set G) * S ⊆ S ↔ ∀ u ∈ U, ∀ s ∈ S, u * s ∈ S ∧ u⁻¹ * s ∈ S := by
  rw [closure_mul_subset_iff_forall]
  refine ⟨fun h u hu s hs ↦
      ⟨h u (subset_closure hu) s hs, h u⁻¹ (inv_mem (subset_closure hu)) s hs⟩,
    fun h u hu s hs ↦ ?_⟩
  have hconj : ∀ w ∈ closure U, ∀ t ∈ S, w * t ∈ S ∧ w⁻¹ * t ∈ S := by
    intro w hw
    induction hw using closure_induction with
    | mem a ha => exact h a ha
    | one => exact fun t ht ↦ by simpa using ht
    | mul a b _ _ iha ihb =>
      intro t ht
      refine ⟨by simpa [mul_assoc] using (iha (b * t) (ihb t ht).1).1,
        by simpa [mul_inv_rev, mul_assoc] using (ihb (a⁻¹ * t) (iha t ht).2).2⟩
    | inv a _ iha =>
      intro t ht
      exact ⟨(iha t ht).2, by simpa using (iha t ht).1⟩
  exact (hconj u hu s hs).1

/-- Left invariance `(closure U : Set G) * S ⊆ S` holds if and only if `S` is a union of right
cosets of `closure U`. -/
@[to_additive
  /-- Left invariance `(closure U : Set G) + S ⊆ S` holds if and only if `S` is a union of right
  cosets of `closure U`. -/]
theorem closure_mul_subset_iff_exists_biUnion_mul_singleton (U S : Set G) :
    (closure U : Set G) * S ⊆ S ↔ ∃ I : Set G, S = ⋃ s ∈ I, (closure U : Set G) * {s} := by
  refine ⟨fun h ↦ ⟨S, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_mul, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ⟨x, hx, 1, (closure U).one_mem, x, rfl, one_mul x⟩, ?_⟩
    rintro ⟨s, hs, u, hu, y, hy, hmul⟩
    rw [hy] at hmul
    exact h ⟨u, hu, s, hs, hmul⟩
  · rintro ⟨I, rfl⟩ _ ⟨u, hu, _, hx, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_mul, Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨s, hsI, v, hv, y, hy, hmul⟩
    rw [hy] at hmul
    exact ⟨s, hsI, u * v, (closure U).mul_mem hu hv, s, rfl, by rw [mul_assoc, hmul]⟩

/-- Five-way equivalence characterizing left `closure U`-invariance of a subset `S : Set G`. -/
theorem closure_mul_subset_tfae (U S : Set G) :
    List.TFAE
      [(closure U : Set G) * S ⊆ S,
        (closure U : Set G) * S = S,
        ∀ u ∈ closure U, ∀ s ∈ S, u * s ∈ S,
        ∀ u ∈ U, ∀ s ∈ S, u * s ∈ S ∧ u⁻¹ * s ∈ S,
        ∃ I : Set G, S = ⋃ s ∈ I, (closure U : Set G) * {s}] := by
  tfae_have 1 ↔ 2 := closure_mul_subset_iff_mul_eq U S
  tfae_have 1 ↔ 3 := closure_mul_subset_iff_forall U S
  tfae_have 1 ↔ 4 := closure_mul_subset_iff_mem_and_inv_mem U S
  tfae_have 1 ↔ 5 := closure_mul_subset_iff_exists_biUnion_mul_singleton U S
  tfae_finish

/-- **Modular law for group subsets (left form)**: if `S` is closed under left multiplication by
`Subgroup.closure U`, then `U * (S ∩ T) = S ∩ (U * T)` for every `T : Set G`. -/
@[to_additive
  /-- **Modular law for additive group subsets (left form)**: if `S` is closed under left addition
  by `AddSubgroup.closure U`, then `U + (S ∩ T) = S ∩ (U + T)` for every `T : Set G`. -/]
theorem mul_inter_eq_inter_mul_of_closure_mul_subset {S T U : Set G}
    (hS : (closure U : Set G) * S ⊆ S) :
    U * (S ∩ T) = S ∩ (U * T) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, t, ⟨htS, htT⟩, rfl⟩
    exact ⟨hS ⟨u, subset_closure hu, t, htS, rfl⟩, ⟨u, hu, t, htT, rfl⟩⟩
  · rintro x ⟨hxS, u, hu, t, htT, rfl⟩
    have htS : t ∈ S := by
      have hmem : u⁻¹ * (u * t) ∈ S := hS ⟨u⁻¹, inv_mem (subset_closure hu), u * t, hxS, rfl⟩
      simpa using hmem
    exact ⟨u, hu, t, ⟨htS, htT⟩, rfl⟩

/-- Pointwise-hypothesis form of the left subset modular law: if `u * s ∈ S` for all
`u ∈ closure U` and `s ∈ S`, then `U * (S ∩ T) = S ∩ (U * T)`. -/
@[to_additive
  /-- Pointwise-hypothesis form of the left additive subset modular law. -/]
theorem mul_inter_eq_inter_mul_of_forall_mem_closure {S T U : Set G}
    (hS : ∀ u ∈ closure U, ∀ s ∈ S, u * s ∈ S) :
    U * (S ∩ T) = S ∩ (U * T) :=
  mul_inter_eq_inter_mul_of_closure_mul_subset ((closure_mul_subset_iff_forall U S).mpr hS)

/-- Right invariance `S * (closure U : Set G) ⊆ S` holds if and only if `s * u ∈ S` for all
`s ∈ S` and `u ∈ closure U`. -/
@[to_additive
  /-- Right invariance `S + (closure U : Set G) ⊆ S` holds if and only if `s + u ∈ S` for all
  `s ∈ S` and `u ∈ closure U`. -/]
theorem mul_closure_subset_iff_forall (S U : Set G) :
    S * (closure U : Set G) ⊆ S ↔ ∀ s ∈ S, ∀ u ∈ closure U, s * u ∈ S := by
  refine ⟨fun h s hs u hu ↦ h ⟨s, hs, u, hu, rfl⟩, ?_⟩
  rintro h _ ⟨s, hs, u, hu, rfl⟩
  exact h s hs u hu

/-- **Modular law for group subsets (right form)**: if `S` is closed under right multiplication by
`Subgroup.closure U`, then `(S ∩ T) * U = S ∩ (T * U)` for every `T : Set G`. -/
@[to_additive
  /-- **Modular law for additive group subsets (right form)**: if `S` is closed under right addition
  by `AddSubgroup.closure U`, then `(S ∩ T) + U = S ∩ (T + U)` for every `T : Set G`. -/]
theorem inter_mul_eq_inter_mul_of_mul_closure_subset {S T U : Set G}
    (hS : S * (closure U : Set G) ⊆ S) :
    (S ∩ T) * U = S ∩ (T * U) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ⟨htS, htT⟩, u, hu, rfl⟩
    exact ⟨hS ⟨t, htS, u, subset_closure hu, rfl⟩, ⟨t, htT, u, hu, rfl⟩⟩
  · rintro x ⟨hxS, t, htT, u, hu, rfl⟩
    have htS : t ∈ S := by
      have hmem : (t * u) * u⁻¹ ∈ S := hS ⟨t * u, hxS, u⁻¹, inv_mem (subset_closure hu), rfl⟩
      simpa using hmem
    exact ⟨t, ⟨htS, htT⟩, u, hu, rfl⟩

/-- Pointwise-hypothesis form of the right subset modular law: if `s * u ∈ S` for all `s ∈ S` and
`u ∈ closure U`, then `(S ∩ T) * U = S ∩ (T * U)`. -/
@[to_additive
  /-- Pointwise-hypothesis form of the right additive subset modular law. -/]
theorem inter_mul_eq_inter_mul_of_forall_mem_closure {S T U : Set G}
    (hS : ∀ s ∈ S, ∀ u ∈ closure U, s * u ∈ S) :
    (S ∩ T) * U = S ∩ (T * U) :=
  inter_mul_eq_inter_mul_of_mul_closure_subset ((mul_closure_subset_iff_forall S U).mpr hS)

/-- Subgroup specialization of the left subset modular law: if `U ≤ K`, then
`(U : Set G) * ((K : Set G) ∩ T) = (K : Set G) ∩ ((U : Set G) * T)` for every `T : Set G`. -/
@[to_additive
  /-- Subgroup specialization of the left additive subset modular law: if `U ≤ K`, then
  `(U : Set G) + ((K : Set G) ∩ T) = (K : Set G) ∩ ((U : Set G) + T)`. -/]
theorem coe_mul_inter_eq_of_le {U K : Subgroup G} (hUK : U ≤ K) (T : Set G) :
    (U : Set G) * ((K : Set G) ∩ T) = (K : Set G) ∩ ((U : Set G) * T) := by
  refine mul_inter_eq_inter_mul_of_closure_mul_subset ?_
  rw [closure_eq]
  rintro _ ⟨u, hu, k, hk, rfl⟩
  exact K.mul_mem (hUK hu) hk

/-- Subgroup specialization of the right subset modular law: if `U ≤ K`, then
`((K : Set G) ∩ T) * (U : Set G) = (K : Set G) ∩ (T * (U : Set G))` for every `T : Set G`. -/
@[to_additive
  /-- Subgroup specialization of the right additive subset modular law: if `U ≤ K`, then
  `((K : Set G) ∩ T) + (U : Set G) = (K : Set G) ∩ (T + (U : Set G))`. -/]
theorem inter_mul_coe_eq_of_le {U K : Subgroup G} (hUK : U ≤ K) (T : Set G) :
    ((K : Set G) ∩ T) * (U : Set G) = (K : Set G) ∩ (T * (U : Set G)) := by
  refine inter_mul_eq_inter_mul_of_mul_closure_subset ?_
  rw [closure_eq]
  rintro _ ⟨k, hk, u, hu, rfl⟩
  exact K.mul_mem hk (hUK hu)

/-- If `A ≤ C` and `A` permutes with `B`, then `A` also permutes with `B ⊓ C`. -/
@[to_additive /-- If `A ≤ C` and `A` permutes with `B`, then `A` also permutes with `B ⊓ C`. -/]
theorem commute_coe_inf_of_le_of_commute {A B C : Subgroup G} (hAC : A ≤ C)
    (hAB : Commute (A : Set G) (B : Set G)) :
    Commute (A : Set G) (↑(B ⊓ C) : Set G) := by
  refine (exists_subgroup_coe_eq_mul_iff_commute A (B ⊓ C)).mp ⟨(A ⊔ B) ⊓ C, ?_⟩
  rw [coe_inf, (coe_sup_eq_mul_iff_commute A B).mpr hAB, Set.inter_comm,
    ← coe_mul_inter_eq_of_le hAC (B : Set G), Set.inter_comm, coe_inf]

/-- **Dedekind modular law for permuting subgroups (left form)**: if `A ≤ C` and `A` permutes with
`B`, then `A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ C`. -/
@[to_additive
  /-- **Dedekind modular law for permuting additive subgroups (left form)**: if `A ≤ C` and `A`
  permutes with `B`, then `A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ C`. -/]
theorem sup_inf_eq_inf_sup_of_commute {A B C : Subgroup G} (hAC : A ≤ C)
    (hAB : Commute (A : Set G) (B : Set G)) :
    A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ C := by
  apply SetLike.coe_injective
  rw [(coe_sup_eq_mul_iff_commute A (B ⊓ C)).mpr (commute_coe_inf_of_le_of_commute hAC hAB),
    coe_inf, Set.inter_comm, coe_mul_inter_eq_of_le hAC (B : Set G), Set.inter_comm,
    ← (coe_sup_eq_mul_iff_commute A B).mpr hAB, coe_inf]

/-- **Dedekind modular law for permuting subgroups (right form)**: if `C ≤ A` and `B` permutes with
`C`, then `(A ⊓ B) ⊔ C = A ⊓ (B ⊔ C)`. -/
@[to_additive
  /-- **Dedekind modular law for permuting additive subgroups (right form)**: if `C ≤ A` and `B`
  permutes with `C`, then `(A ⊓ B) ⊔ C = A ⊓ (B ⊔ C)`. -/]
theorem inf_sup_eq_sup_inf_of_commute {A B C : Subgroup G} (hCA : C ≤ A)
    (hBC : Commute (B : Set G) (C : Set G)) :
    (A ⊓ B) ⊔ C = A ⊓ (B ⊔ C) := by
  rw [sup_comm, inf_comm A B, sup_inf_eq_inf_sup_of_commute hCA hBC.symm, sup_comm, inf_comm]

end ModularLaw

/-! ### 2. Intersection of a Normalizing Subgroup with a Pointwise Product -/

section ProductMeetNormalizer

variable {M : Type*} [Group M]

/-- Given subgroups `G, H, K ≤ M` such that `G ≤ normalizer (H : Set M)`, the intersection
`(G : Set M) ∩ ((H : Set M) * (K : Set M))` is a subgroup of `M` (contained in `G`), even when
`(H : Set M) * (K : Set M)` is not itself a subgroup. -/
@[to_additive
  /-- Given additive subgroups `G, H, K ≤ M` such that `G ≤ normalizer (H : Set M)`, the
  intersection `(G : Set M) ∩ ((H : Set M) + (K : Set M))` is an additive subgroup of `M`
  (contained in `G`). -/]
def infMul (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) : Subgroup M where
  carrier := (G : Set M) ∩ ((H : Set M) * (K : Set M))
  one_mem' := ⟨G.one_mem, ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩⟩
  mul_mem' := by
    rintro g g' ⟨hgG, h, hh, k, hk, rfl⟩ ⟨hg'G, h', hh', k', hk', rfl⟩
    refine ⟨G.mul_mem hgG hg'G, ?_⟩
    have hconj : (h * k) * h' * (h * k)⁻¹ ∈ H :=
      (mem_normalizer_iff.mp (hG hgG) h').mp hh'
    refine ⟨(h * k * h' * (h * k)⁻¹) * h, H.mul_mem hconj hh, k * k', K.mul_mem hk hk', ?_⟩
    simp [mul_assoc]
  inv_mem' := by
    rintro g ⟨hgG, h, hh, k, hk, rfl⟩
    refine ⟨G.inv_mem hgG, ?_⟩
    have hconj : (h * k)⁻¹ * h⁻¹ * (h * k) ∈ H := by
      have hinv := (mem_normalizer_iff.mp (hG (G.inv_mem hgG)) h⁻¹).mp (H.inv_mem hh)
      simpa using hinv
    refine ⟨(h * k)⁻¹ * h⁻¹ * (h * k), hconj, k⁻¹, K.inv_mem hk, ?_⟩
    simp [mul_assoc]

/-- Explicit carrier formula for `Subgroup.infMul`. -/
@[to_additive /-- Explicit carrier formula for `AddSubgroup.infAdd`. -/]
theorem infMul_def (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) :
    (G.infMul H K hG).carrier = (G : Set M) ∩ ((H : Set M) * (K : Set M)) := by
  rw [infMul]

@[to_additive (attr := simp, grind =)]
theorem coe_infMul (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) :
    (G.infMul H K hG : Set M) = (G : Set M) ∩ ((H : Set M) * (K : Set M)) :=
  infMul_def G H K hG

@[to_additive (attr := simp, grind =)]
theorem mem_infMul_iff (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) {x : M} :
    x ∈ G.infMul H K hG ↔ x ∈ G ∧ x ∈ (H : Set M) * (K : Set M) := by
  rw [← SetLike.mem_coe, coe_infMul, Set.mem_inter_iff, SetLike.mem_coe]

/-- Existential membership characterization of `Subgroup.infMul`. -/
@[to_additive /-- Existential membership characterization of `AddSubgroup.infAdd`. -/]
theorem mem_infMul_iff_exists (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) {x : M} :
    x ∈ G.infMul H K hG ↔ x ∈ G ∧ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  rw [mem_infMul_iff, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- `G.infMul H K hG` is a subgroup of `G`. -/
@[to_additive /-- `G.infAdd H K hG` is an additive subgroup of `G`. -/]
theorem infMul_le_left (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) :
    G.infMul H K hG ≤ G := fun _ hx ↦ (mem_infMul_iff G H K hG).mp hx |>.1

/-- `G ⊓ H` is contained in `G.infMul H K hG`. -/
@[to_additive /-- `G ⊓ H` is contained in `G.infAdd H K hG`. -/]
theorem inf_le_infMul_left (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) :
    G ⊓ H ≤ G.infMul H K hG := fun x ⟨hxG, hxH⟩ ↦
  (mem_infMul_iff G H K hG).mpr ⟨hxG, ⟨x, hxH, 1, K.one_mem, mul_one x⟩⟩

/-- `G ⊓ K` is contained in `G.infMul H K hG`. -/
@[to_additive /-- `G ⊓ K` is contained in `G.infAdd H K hG`. -/]
theorem inf_le_infMul_right (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M)) :
    G ⊓ K ≤ G.infMul H K hG := fun x ⟨hxG, hxK⟩ ↦
  (mem_infMul_iff G H K hG).mpr ⟨hxG, ⟨1, H.one_mem, x, hxK, one_mul x⟩⟩

/-- When `H` and `K` permute, `G.infMul H K hG` coincides with the lattice meet `G ⊓ (H ⊔ K)`. -/
@[to_additive
  /-- When `H` and `K` permute, `G.infAdd H K hG` coincides with the lattice meet `G ⊓ (H ⊔ K)`. -/]
theorem infMul_eq_inf_sup_of_commute (G H K : Subgroup M) (hG : G ≤ normalizer (H : Set M))
    (hHK : Commute (H : Set M) (K : Set M)) :
    G.infMul H K hG = G ⊓ (H ⊔ K) := by
  apply SetLike.coe_injective
  rw [coe_infMul, coe_inf, (coe_sup_eq_mul_iff_commute H K).mpr hHK]

/-- Symmetric right-normalizer counterpart of `Subgroup.infMul`: when `G ≤ normalizer (K : Set M)`,
the intersection `(G : Set M) ∩ ((H : Set M) * (K : Set M))` is a subgroup of `M` contained in
`G`. -/
@[to_additive
  /-- Symmetric right-normalizer counterpart of `AddSubgroup.infAdd`: when
  `G ≤ normalizer (K : Set M)`, `(G : Set M) ∩ ((H : Set M) + (K : Set M))` is an additive subgroup
  of `M` contained in `G`. -/]
def infMulRight (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) : Subgroup M where
  carrier := (G : Set M) ∩ ((H : Set M) * (K : Set M))
  one_mem' := ⟨G.one_mem, ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩⟩
  mul_mem' := by
    rintro g g' ⟨hgG, h, hh, k, hk, rfl⟩ ⟨hg'G, h', hh', k', hk', rfl⟩
    refine ⟨G.mul_mem hgG hg'G, ?_⟩
    have hconj : (h' * k')⁻¹ * k * (h' * k') ∈ K := by
      have hinv := (mem_normalizer_iff.mp (hG (G.inv_mem hg'G)) k).mp hk
      simpa using hinv
    refine ⟨h * h', H.mul_mem hh hh', k' * ((h' * k')⁻¹ * k * (h' * k')), K.mul_mem hk' hconj, ?_⟩
    simp [mul_assoc]
  inv_mem' := by
    rintro g ⟨hgG, h, hh, k, hk, rfl⟩
    refine ⟨G.inv_mem hgG, ?_⟩
    have hconj : (h * k) * k⁻¹ * (h * k)⁻¹ ∈ K :=
      (mem_normalizer_iff.mp (hG hgG) k⁻¹).mp (K.inv_mem hk)
    refine ⟨h⁻¹, H.inv_mem hh, (h * k) * k⁻¹ * (h * k)⁻¹, hconj, ?_⟩
    simp [mul_assoc]

/-- Explicit carrier formula for `Subgroup.infMulRight`. -/
@[to_additive /-- Explicit carrier formula for `AddSubgroup.infAddRight`. -/]
theorem infMulRight_def (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) :
    (G.infMulRight H K hG).carrier = (G : Set M) ∩ ((H : Set M) * (K : Set M)) := by
  rw [infMulRight]

@[to_additive (attr := simp, grind =)]
theorem coe_infMulRight (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) :
    (G.infMulRight H K hG : Set M) = (G : Set M) ∩ ((H : Set M) * (K : Set M)) :=
  infMulRight_def G H K hG

@[to_additive (attr := simp, grind =)]
theorem mem_infMulRight_iff (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) {x : M} :
    x ∈ G.infMulRight H K hG ↔ x ∈ G ∧ x ∈ (H : Set M) * (K : Set M) := by
  rw [← SetLike.mem_coe, coe_infMulRight, Set.mem_inter_iff, SetLike.mem_coe]

/-- Existential membership characterization of `Subgroup.infMulRight`. -/
@[to_additive /-- Existential membership characterization of `AddSubgroup.infAddRight`. -/]
theorem mem_infMulRight_iff_exists (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) {x : M} :
    x ∈ G.infMulRight H K hG ↔ x ∈ G ∧ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  rw [mem_infMulRight_iff, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- `G.infMulRight H K hG` is a subgroup of `G`. -/
@[to_additive /-- `G.infAddRight H K hG` is an additive subgroup of `G`. -/]
theorem infMulRight_le_left (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) :
    G.infMulRight H K hG ≤ G := fun _ hx ↦ (mem_infMulRight_iff G H K hG).mp hx |>.1

/-- `G ⊓ H` is contained in `G.infMulRight H K hG`. -/
@[to_additive /-- `G ⊓ H` is contained in `G.infAddRight H K hG`. -/]
theorem inf_le_infMulRight_left (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) :
    G ⊓ H ≤ G.infMulRight H K hG := fun x ⟨hxG, hxH⟩ ↦
  (mem_infMulRight_iff G H K hG).mpr ⟨hxG, ⟨x, hxH, 1, K.one_mem, mul_one x⟩⟩

/-- `G ⊓ K` is contained in `G.infMulRight H K hG`. -/
@[to_additive /-- `G ⊓ K` is contained in `G.infAddRight H K hG`. -/]
theorem inf_le_infMulRight_right (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M)) :
    G ⊓ K ≤ G.infMulRight H K hG := fun x ⟨hxG, hxK⟩ ↦
  (mem_infMulRight_iff G H K hG).mpr ⟨hxG, ⟨1, H.one_mem, x, hxK, one_mul x⟩⟩

/-- When `H` and `K` permute, `G.infMulRight H K hG` coincides with `G ⊓ (H ⊔ K)`. -/
@[to_additive
  /-- When `H` and `K` permute, `G.infAddRight H K hG` coincides with `G ⊓ (H ⊔ K)`. -/]
theorem infMulRight_eq_inf_sup_of_commute (G H K : Subgroup M) (hG : G ≤ normalizer (K : Set M))
    (hHK : Commute (H : Set M) (K : Set M)) :
    G.infMulRight H K hG = G ⊓ (H ⊔ K) := by
  apply SetLike.coe_injective
  rw [coe_infMulRight, coe_inf, (coe_sup_eq_mul_iff_commute H K).mpr hHK]

/-- When `G` normalizes both `H` and `K`, `G.infMul H K hGH` and `G.infMulRight H K hGK` define the
same subgroup. -/
@[to_additive
  /-- When `G` normalizes both `H` and `K`, `G.infAdd H K hGH` and `G.infAddRight H K hGK` define
  the same additive subgroup. -/]
theorem infMul_eq_infMulRight (G H K : Subgroup M) (hGH : G ≤ normalizer (H : Set M))
    (hGK : G ≤ normalizer (K : Set M)) :
    G.infMul H K hGH = G.infMulRight H K hGK := by
  apply SetLike.coe_injective
  rw [coe_infMul, coe_infMulRight]

end ProductMeetNormalizer

/-! ### 3. Permuting Subgroups and Index Preservation under Pointwise Product -/

section ProductPreservesIndex

variable {M : Type*} [Group M]

/-- Canonical coset map `G ⧸ H.subgroupOf G → ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)` sending the
left coset `g (H ⊓ G)` to `g (H ⊔ N)`. -/
@[to_additive
  /-- Canonical coset map `G ⧸ H.addSubgroupOf G → ↥(G ⊔ N) ⧸ (H ⊔ N).addSubgroupOf (G ⊔ N)` sending
  `g + (H ⊓ G)` to `g + (H ⊔ N)`. -/]
def quotientSupToQuotientSup (G H N : Subgroup M) :
    G ⧸ H.subgroupOf G → ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N) :=
  Quotient.map' (inclusion (le_sup_left : G ≤ G ⊔ N)) fun g₁ g₂ h ↦ by
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf] at h ⊢
    exact mem_sup_left h

/-- Explicit `Quotient.map'` formula for `Subgroup.quotientSupToQuotientSup`. -/
@[to_additive /-- Explicit `Quotient.map'` formula for `AddSubgroup.quotientSupToQuotientSup`. -/]
theorem quotientSupToQuotientSup_def (G H N : Subgroup M) :
    quotientSupToQuotientSup G H N =
      Quotient.map' (inclusion (le_sup_left : G ≤ G ⊔ N)) fun g₁ g₂ h ↦ by
        rw [QuotientGroup.leftRel_apply, mem_subgroupOf] at h ⊢
        exact mem_sup_left h := by
  rw [quotientSupToQuotientSup]

@[to_additive (attr := simp, grind =)]
theorem quotientSupToQuotientSup_mk (G H N : Subgroup M) (g : G) :
    quotientSupToQuotientSup G H N (g : G ⧸ H.subgroupOf G) =
      (inclusion (le_sup_left : G ≤ G ⊔ N) g : ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)) := by
  rw [quotientSupToQuotientSup_def]
  rfl

/-- Whenever `G` and `N` permute, `quotientSupToQuotientSup G H N` is surjective. -/
@[to_additive /-- Whenever `G` and `N` permute, `quotientSupToQuotientSup G H N` is surjective. -/]
theorem quotientSupToQuotientSup_surjective_of_commute {G H N : Subgroup M}
    (hGN : Commute (G : Set M) (N : Set M)) :
    Function.Surjective (quotientSupToQuotientSup G H N) := by
  intro q
  induction q using Quotient.inductionOn' with | h x =>
  have hx : (x : M) ∈ (G : Set M) * (N : Set M) := by
    rw [← (coe_sup_eq_mul_iff_commute G N).mpr hGN]
    exact x.2
  rcases Set.mem_mul.mp hx with ⟨g, hg, n, hn, hgn⟩
  refine ⟨((⟨g, hg⟩ : G) : G ⧸ H.subgroupOf G), ?_⟩
  rw [quotientSupToQuotientSup_mk]
  apply QuotientGroup.eq.mpr
  rw [mem_subgroupOf]
  have heq : (g : M)⁻¹ * (x : M) = n := by rw [← hgn]; simp
  change (g : M)⁻¹ * (x : M) ∈ H ⊔ N
  rw [heq]
  exact mem_sup_right hn

/-- Whenever `H ≤ G`, `H` and `N` permute, and `G ⊓ N ≤ H`, `quotientSupToQuotientSup G H N` is
injective. -/
@[to_additive
  /-- Whenever `H ≤ G`, `H` and `N` permute, and `G ⊓ N ≤ H`, `quotientSupToQuotientSup G H N` is
  injective. -/]
theorem quotientSupToQuotientSup_injective_of_commute {G H N : Subgroup M} (hHG : H ≤ G)
    (hHN : Commute (H : Set M) (N : Set M)) (hinf : G ⊓ N ≤ H) :
    Function.Injective (quotientSupToQuotientSup G H N) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn' with | h g₁ =>
  induction q₂ using Quotient.inductionOn' with | h g₂ =>
  rw [quotientSupToQuotientSup_mk, quotientSupToQuotientSup_mk] at hq
  have hmem : (g₁ : M)⁻¹ * (g₂ : M) ∈ H ⊔ N := by
    simpa [mem_subgroupOf] using QuotientGroup.eq.mp hq
  rw [← SetLike.mem_coe, (coe_sup_eq_mul_iff_commute H N).mpr hHN] at hmem
  rcases Set.mem_mul.mp hmem with ⟨h, hh, n, hn, hhn⟩
  have hnG : n ∈ G := by
    have heq : n = h⁻¹ * ((g₁ : M)⁻¹ * (g₂ : M)) := by rw [← hhn]; simp
    rw [heq]
    exact G.mul_mem (G.inv_mem (hHG hh)) (G.mul_mem (G.inv_mem g₁.2) g₂.2)
  have hnH : n ∈ H := hinf ⟨hnG, hn⟩
  apply QuotientGroup.eq.mpr
  rw [mem_subgroupOf]
  change (g₁ : M)⁻¹ * (g₂ : M) ∈ H
  rw [← hhn]
  exact H.mul_mem hh hnH

/-- Whenever `H ≤ G`, `N` permutes with both `G` and `H`, and `G ⊓ N ≤ H`,
`quotientSupToQuotientSup G H N` is bijective. -/
@[to_additive
  /-- Whenever `H ≤ G`, `N` permutes with both `G` and `H`, and `G ⊓ N ≤ H`,
  `quotientSupToQuotientSup G H N` is bijective. -/]
theorem quotientSupToQuotientSup_bijective_of_commute {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) :
    Function.Bijective (quotientSupToQuotientSup G H N) :=
  ⟨quotientSupToQuotientSup_injective_of_commute hHG hHN hinf,
    quotientSupToQuotientSup_surjective_of_commute hGN⟩

/-- Bundled coset bijection `G ⧸ H.subgroupOf G ≃ ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)` induced by
`H ≤ G`, permuting subgroups `(G, N)` and `(H, N)`, and `G ⊓ N ≤ H`. -/
@[to_additive
  /-- Bundled coset bijection `G ⧸ H.addSubgroupOf G ≃ ↥(G ⊔ N) ⧸ (H ⊔ N).addSubgroupOf (G ⊔ N)`
  induced by `H ≤ G`, permuting additive subgroups `(G, N)` and `(H, N)`, and `G ⊓ N ≤ H`. -/]
noncomputable def quotientSubgroupOfSupEquiv {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) :
    G ⧸ H.subgroupOf G ≃ ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N) :=
  Equiv.ofBijective (quotientSupToQuotientSup G H N)
    (quotientSupToQuotientSup_bijective_of_commute hHG hGN hHN hinf)

/-- Explicit unfolding formula for `Subgroup.quotientSubgroupOfSupEquiv`. -/
@[to_additive /-- Explicit unfolding formula for `AddSubgroup.quotientAddSubgroupOfSupEquiv`. -/]
theorem quotientSubgroupOfSupEquiv_def {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) :
    quotientSubgroupOfSupEquiv hHG hGN hHN hinf =
      Equiv.ofBijective (quotientSupToQuotientSup G H N)
        (quotientSupToQuotientSup_bijective_of_commute hHG hGN hHN hinf) := by
  rw [quotientSubgroupOfSupEquiv]

@[to_additive (attr := simp, grind =)]
theorem quotientSubgroupOfSupEquiv_apply {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) (q : G ⧸ H.subgroupOf G) :
    quotientSubgroupOfSupEquiv hHG hGN hHN hinf q = quotientSupToQuotientSup G H N q := by
  rw [quotientSubgroupOfSupEquiv_def, Equiv.ofBijective_apply]

/-- Evaluating `Subgroup.quotientSubgroupOfSupEquiv` on the left coset of `g : G` gives the left
coset of `inclusion le_sup_left g` modulo `(H ⊔ N).subgroupOf (G ⊔ N)`. -/
@[to_additive
  /-- Evaluating `AddSubgroup.quotientAddSubgroupOfSupEquiv` on the left coset of `g : G`. -/]
theorem quotientSubgroupOfSupEquiv_mk {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) (g : G) :
    quotientSubgroupOfSupEquiv hHG hGN hHN hinf (g : G ⧸ H.subgroupOf G) =
      (inclusion (le_sup_left : G ≤ G ⊔ N) g : ↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)) := by
  simp

/-- Unconditional cardinal equality of coset spaces under permuting-subgroup products. -/
@[to_additive
  /-- Unconditional cardinal equality of coset spaces under permuting additive subgroup sums. -/]
theorem cardinal_mk_quotient_sup_eq_of_commute {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) :
    Cardinal.mk (G ⧸ H.subgroupOf G) = Cardinal.mk (↥(G ⊔ N) ⧸ (H ⊔ N).subgroupOf (G ⊔ N)) :=
  Cardinal.mk_congr (quotientSubgroupOfSupEquiv hHG hGN hHN hinf)

/-- **Index preservation under permuting-subgroup products**: if `H ≤ G`, `N` permutes with both
`G` and `H`, and `G ⊓ N ≤ H`, then `[G : H] = [G ⊔ N : H ⊔ N]` unconditionally in `ℕ`. -/
@[to_additive
  /-- **Index preservation under permuting additive subgroup sums**: if `H ≤ G`, `N` permutes with
  both `G` and `H`, and `G ⊓ N ≤ H`, then `[G : H] = [G ⊔ N : H ⊔ N]` unconditionally in `ℕ`. -/]
theorem relIndex_sup_eq_of_commute {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : Commute (G : Set M) (N : Set M)) (hHN : Commute (H : Set M) (N : Set M))
    (hinf : G ⊓ N ≤ H) :
    H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
  Nat.card_congr (quotientSubgroupOfSupEquiv hHG hGN hHN hinf)

/-- Set-equality and `G ⊓ N = H ⊓ N` form of `Subgroup.relIndex_sup_eq_of_commute`. -/
@[to_additive
  /-- Set-equality and `G ⊓ N = H ⊓ N` form of `AddSubgroup.relIndex_sup_eq_of_commute`. -/]
theorem relIndex_sup_eq_of_commute_of_inf_eq {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : (G : Set M) * (N : Set M) = (N : Set M) * (G : Set M))
    (hHN : (H : Set M) * (N : Set M) = (N : Set M) * (H : Set M))
    (hinf : G ⊓ N = H ⊓ N) :
    H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
  relIndex_sup_eq_of_commute hHG hGN hHN (hinf.trans_le inf_le_left)

/-- Normalizer specialization: if `H ≤ G`, `N` normalizes both `G` and `H`, and `G ⊓ N ≤ H`, then
`H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/
@[to_additive
  /-- Normalizer specialization: if `H ≤ G`, `N` normalizes both `G` and `H`, and `G ⊓ N ≤ H`, then
  `H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/]
theorem relIndex_sup_eq_of_le_normalizer {G H N : Subgroup M} (hHG : H ≤ G)
    (hNG : N ≤ normalizer (G : Set M)) (hNH : N ≤ normalizer (H : Set M)) (hinf : G ⊓ N ≤ H) :
    H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
  relIndex_sup_eq_of_commute hHG (commute_coe_of_le_normalizer_left hNG)
    (commute_coe_of_le_normalizer_left hNH) hinf

/-- Right-normalizer specialization: if `H ≤ G`, `G` normalizes `N`, and `G ⊓ N ≤ H`, then
`H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/
@[to_additive
  /-- Right-normalizer specialization: if `H ≤ G`, `G` normalizes `N`, and `G ⊓ N ≤ H`, then
  `H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/]
theorem relIndex_sup_eq_of_le_normalizer_right {G H N : Subgroup M} (hHG : H ≤ G)
    (hGN : G ≤ normalizer (N : Set M)) (hinf : G ⊓ N ≤ H) :
    H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
  relIndex_sup_eq_of_commute hHG (commute_coe_of_le_normalizer_right hGN)
    (commute_coe_of_le_normalizer_right (hHG.trans hGN)) hinf

/-- Normal-subgroup specialization: if `N ◁ M`, `H ≤ G`, and `G ⊓ N ≤ H`, then
`H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/
@[to_additive
  /-- Normal-subgroup specialization: if `N ◁ M`, `H ≤ G`, and `G ⊓ N ≤ H`, then
  `H.relIndex G = (H ⊔ N).relIndex (G ⊔ N)`. -/]
theorem relIndex_sup_eq_of_normal {G H N : Subgroup M} [N.Normal] (hHG : H ≤ G)
    (hinf : G ⊓ N ≤ H) :
    H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
  relIndex_sup_eq_of_le_normalizer_right hHG le_normalizer_of_normal hinf

end ProductPreservesIndex

/-! ### 4. Coset Bijections and Index Preservation under Surjective Homomorphisms -/

section SurjectiveComapIndex

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Canonical coset map `G ⧸ K.comap f → H ⧸ K` induced by a group homomorphism `f : G →* H`,
sending `g (f⁻¹(K))` to `f(g) K`. -/
@[to_additive
  /-- Canonical coset map `G ⧸ K.comap f → H ⧸ K` induced by an additive group homomorphism
  `f : G →+ H`, sending `g + f⁻¹(K)` to `f(g) + K`. -/]
def quotientComapToQuotient (f : G →* H) (K : Subgroup H) : G ⧸ K.comap f → H ⧸ K :=
  Quotient.map' f fun x y h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mem_comap, map_mul, map_inv] using h

/-- Explicit `Quotient.map'` formula for `Subgroup.quotientComapToQuotient`. -/
@[to_additive /-- Explicit `Quotient.map'` formula for `AddSubgroup.quotientComapToQuotient`. -/]
theorem quotientComapToQuotient_def (f : G →* H) (K : Subgroup H) :
    quotientComapToQuotient f K =
      Quotient.map' f fun x y h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        simpa [mem_comap, map_mul, map_inv] using h := by
  rw [quotientComapToQuotient]

@[to_additive (attr := simp, grind =)]
theorem quotientComapToQuotient_mk (f : G →* H) (K : Subgroup H) (g : G) :
    quotientComapToQuotient f K (g : G ⧸ K.comap f) = (f g : H ⧸ K) := by
  rw [quotientComapToQuotient_def]
  rfl

/-- `Subgroup.quotientComapToQuotient f K` is unconditionally injective for every homomorphism
`f : G →* H` and subgroup `K ≤ H`. -/
@[to_additive
  /-- `AddSubgroup.quotientComapToQuotient f K` is unconditionally injective for every additive
  homomorphism `f : G →+ H` and additive subgroup `K ≤ H`. -/]
theorem quotientComapToQuotient_injective (f : G →* H) (K : Subgroup H) :
    Function.Injective (quotientComapToQuotient f K) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn' with | h g₁ =>
  induction q₂ using Quotient.inductionOn' with | h g₂ =>
  rw [quotientComapToQuotient_mk, quotientComapToQuotient_mk] at hq
  apply QuotientGroup.eq.mpr
  simpa [mem_comap, map_mul, map_inv] using QuotientGroup.eq.mp hq

/-- `quotientComapToQuotient f K` is surjective onto `H ⧸ K` if and only if `f.range` and `K` form
a global factorization of `H` (`H = f(G) K`). -/
@[to_additive
  /-- `quotientComapToQuotient f K` is surjective onto `H ⧸ K` if and only if `f.range` and `K`
  form a global additive factorization of `H` (`H = f(G) + K`). -/]
theorem surjective_quotientComapToQuotient_iff (f : G →* H) (K : Subgroup H) :
    Function.Surjective (quotientComapToQuotient f K) ↔ f.range.IsFactorization K := by
  rw [isFactorization_iff_exists_mul_eq]
  refine ⟨fun hsurj h ↦ ?_, fun hfact q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj (h : H ⧸ K)
    induction q using Quotient.inductionOn' with | h g =>
    rw [quotientComapToQuotient_mk] at hq
    have hk : (f g)⁻¹ * h ∈ K := QuotientGroup.eq.mp hq
    exact ⟨f g, ⟨g, rfl⟩, (f g)⁻¹ * h, hk, mul_inv_cancel_left (f g) h⟩
  · induction q using Quotient.inductionOn' with | h h =>
    obtain ⟨_, ⟨g, rfl⟩, k, hk, hgk⟩ := hfact h
    refine ⟨(g : G ⧸ K.comap f), ?_⟩
    rw [quotientComapToQuotient_mk]
    apply QuotientGroup.eq.mpr
    have heq : (f g)⁻¹ * h = k := by rw [← hgk]; simp
    exact heq ▸ hk

/-- `quotientComapToQuotient f K` is bijective if and only if `f.range` and `K` factor `H`. -/
@[to_additive
  /-- `quotientComapToQuotient f K` is bijective if and only if `f.range` and `K` factor `H`. -/]
theorem bijective_quotientComapToQuotient_iff (f : G →* H) (K : Subgroup H) :
    Function.Bijective (quotientComapToQuotient f K) ↔ f.range.IsFactorization K :=
  ⟨fun h ↦ (surjective_quotientComapToQuotient_iff f K).mp h.2,
    fun h ↦ ⟨quotientComapToQuotient_injective f K,
      (surjective_quotientComapToQuotient_iff f K).mpr h⟩⟩

/-- Bundled coset bijection `G ⧸ K.comap f ≃ H ⧸ K` induced by a surjective homomorphism
`f : G →* H`. -/
@[to_additive
  /-- Bundled coset bijection `G ⧸ K.comap f ≃ H ⧸ K` induced by a surjective additive homomorphism
  `f : G →+ H`. -/]
noncomputable def quotientComapEquivOfSurjective {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) : G ⧸ K.comap f ≃ H ⧸ K :=
  Equiv.ofBijective (quotientComapToQuotient f K) <|
    (bijective_quotientComapToQuotient_iff f K).mpr <|
      isFactorization_iff_exists_mul_eq.mpr fun h ↦ by
        obtain ⟨g, rfl⟩ := hf h
        exact ⟨f g, ⟨g, rfl⟩, 1, K.one_mem, mul_one (f g)⟩

/-- Explicit unfolding formula for `Subgroup.quotientComapEquivOfSurjective`. -/
@[to_additive /-- Explicit unfolding formula for `AddSubgroup.quotientComapEquivOfSurjective`. -/]
theorem quotientComapEquivOfSurjective_def {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) :
    quotientComapEquivOfSurjective hf K =
      Equiv.ofBijective (quotientComapToQuotient f K)
        ((bijective_quotientComapToQuotient_iff f K).mpr <|
          isFactorization_iff_exists_mul_eq.mpr fun h ↦ by
            obtain ⟨g, rfl⟩ := hf h
            exact ⟨f g, ⟨g, rfl⟩, 1, K.one_mem, mul_one (f g)⟩) := by
  rw [quotientComapEquivOfSurjective]

@[to_additive (attr := simp, grind =)]
theorem quotientComapEquivOfSurjective_apply {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) (q : G ⧸ K.comap f) :
    quotientComapEquivOfSurjective hf K q = quotientComapToQuotient f K q := by
  rw [quotientComapEquivOfSurjective_def, Equiv.ofBijective_apply]

/-- Evaluating `Subgroup.quotientComapEquivOfSurjective` on `(g : G ⧸ K.comap f)` yields
`(f g : H ⧸ K)`. -/
@[to_additive
  /-- Evaluating `AddSubgroup.quotientComapEquivOfSurjective` on `(g : G ⧸ K.comap f)` yields
  `(f g : H ⧸ K)`. -/]
theorem quotientComapEquivOfSurjective_mk {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) (g : G) :
    quotientComapEquivOfSurjective hf K (g : G ⧸ K.comap f) = (f g : H ⧸ K) := by
  simp

/-- The inverse of `Subgroup.quotientComapEquivOfSurjective` maps `(f g : H ⧸ K)` back to
`(g : G ⧸ K.comap f)`. -/
@[to_additive
  /-- The inverse of `AddSubgroup.quotientComapEquivOfSurjective` maps `(f g : H ⧸ K)` back to
  `(g : G ⧸ K.comap f)`. -/]
theorem quotientComapEquivOfSurjective_symm_mk {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) (g : G) :
    (quotientComapEquivOfSurjective hf K).symm (f g : H ⧸ K) = (g : G ⧸ K.comap f) := by
  rw [← quotientComapEquivOfSurjective_mk hf K g]
  exact (quotientComapEquivOfSurjective hf K).symm_apply_apply _

/-- Unconditional cardinal index equality under a surjective group homomorphism. -/
@[to_additive
  /-- Unconditional cardinal index equality under a surjective additive homomorphism. -/]
theorem cardinal_mk_quotient_comap_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (K : Subgroup H) :
    Cardinal.lift.{v} (Cardinal.mk (G ⧸ K.comap f)) =
      Cardinal.lift.{u} (Cardinal.mk (H ⧸ K)) :=
  Cardinal.lift_mk_eq'.mpr ⟨quotientComapEquivOfSurjective hf K⟩

/-- Surjective homomorphisms preserve subgroup index: `(K.comap f).index = K.index`. -/
@[to_additive /-- Surjective additive homomorphisms preserve subgroup index. -/]
theorem index_comap_eq_of_surjective {f : G →* H} (hf : Function.Surjective f) (K : Subgroup H) :
    (K.comap f).index = K.index :=
  Nat.card_congr (quotientComapEquivOfSurjective hf K)

/-- Relative coset bijection
`↥(L.comap f) ⧸ (K.comap f).subgroupOf (L.comap f) ≃ L ⧸ K.subgroupOf L` induced by a surjective
homomorphism `f : G →* H`, for arbitrary subgroups `K, L ≤ H` (without assuming `K ≤ L`). -/
@[to_additive
  /-- Relative coset bijection
  `↥(L.comap f) ⧸ (K.comap f).addSubgroupOf (L.comap f) ≃ L ⧸ K.addSubgroupOf L` induced by a
  surjective additive homomorphism `f : G →+ H`. -/]
noncomputable def quotientComapSubgroupOfEquivOfSurjective {f : G →* H}
    (hf : Function.Surjective f) (K L : Subgroup H) :
    ↥(L.comap f) ⧸ (K.comap f).subgroupOf (L.comap f) ≃ L ⧸ K.subgroupOf L :=
  let res : ↥(L.comap f) →* L :=
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
  have hres : Function.Surjective res := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  (Quotient.congr (Equiv.refl ↥(L.comap f)) fun a b ↦ by
    change QuotientGroup.leftRel ((K.comap f).subgroupOf (L.comap f)) a b ↔
      QuotientGroup.leftRel ((K.subgroupOf L).comap res) a b
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf, mem_comap, res]).trans
    (quotientComapEquivOfSurjective hres (K.subgroupOf L))

/-- Explicit characterization of `Subgroup.quotientComapSubgroupOfEquivOfSurjective` on cosets. -/
@[to_additive
  /-- Explicit characterization of `AddSubgroup.quotientComapAddSubgroupOfEquivOfSurjective` on
  cosets. -/]
theorem quotientComapSubgroupOfEquivOfSurjective_def {f : G →* H}
    (hf : Function.Surjective f) (K L : Subgroup H) (x : ↥(L.comap f)) :
    quotientComapSubgroupOfEquivOfSurjective hf K L
        (x : ↥(L.comap f) ⧸ (K.comap f).subgroupOf (L.comap f)) =
      ((⟨f x.1, x.2⟩ : L) : L ⧸ K.subgroupOf L) := by
  rw [quotientComapSubgroupOfEquivOfSurjective]
  rfl

@[to_additive (attr := simp, grind =)]
theorem quotientComapSubgroupOfEquivOfSurjective_mk {f : G →* H}
    (hf : Function.Surjective f) (K L : Subgroup H) (x : ↥(L.comap f)) :
    quotientComapSubgroupOfEquivOfSurjective hf K L
        (x : ↥(L.comap f) ⧸ (K.comap f).subgroupOf (L.comap f)) =
      ((⟨f x.1, x.2⟩ : L) : L ⧸ K.subgroupOf L) :=
  quotientComapSubgroupOfEquivOfSurjective_def hf K L x

/-- **Relative-index preservation under surjective homomorphisms**: for any surjective homomorphism
`f : G →* H` and any subgroups `K, L ≤ H` (without assuming `K ≤ L`),
`(K.comap f).relIndex (L.comap f) = K.relIndex L`. -/
@[to_additive
  /-- **Relative-index preservation under surjective additive homomorphisms**: for any surjective
  `f : G →+ H` and any `K, L ≤ H`, `(K.comap f).relIndex (L.comap f) = K.relIndex L`. -/]
theorem relIndex_comap_comap_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (K L : Subgroup H) :
    (K.comap f).relIndex (L.comap f) = K.relIndex L :=
  Nat.card_congr (quotientComapSubgroupOfEquivOfSurjective hf K L)

end SurjectiveComapIndex

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Domain-authentic non-subgroup witness for the subset modular law on `Equiv.Perm (Fin 3)`:
taking the singleton generator set `U = {(0 1)}`, the 4-element union of two right cosets
`S = {1, (0 1), (1 2), (0 1)(1 2)}` (which is not a subgroup of $S_3$ since $4 \nmid 6$), and
`T = {1, (0 2)}`, we have `(closure U : Set _) * S ⊆ S`, `U * (S ∩ T) = S ∩ (U * T)`, and
`U * (S ∩ T)` is nonempty. -/
theorem perm_fin_three_modular_law_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let U : Set (Equiv.Perm (Fin 3)) := {σ}
      let S : Set (Equiv.Perm (Fin 3)) := {1, σ, τ, σ * τ}
      let T : Set (Equiv.Perm (Fin 3)) := {1, ρ}
      (closure U : Set (Equiv.Perm (Fin 3))) * S ⊆ S ∧
        U * (S ∩ T) = S ∩ (U * T) ∧ (U * (S ∩ T)).Nonempty := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let U : Set (Equiv.Perm (Fin 3)) := {σ}
  let S : Set (Equiv.Perm (Fin 3)) := {1, σ, τ, σ * τ}
  let T : Set (Equiv.Perm (Fin 3)) := {1, ρ}
  have hS : (closure U : Set (Equiv.Perm (Fin 3))) * S ⊆ S := by
    rw [closure_mul_subset_iff_mem_and_inv_mem]
    intro u hu s hs
    simp only [U, Set.mem_singleton_iff] at hu
    subst hu
    have hσinv : σ⁻¹ = σ := by decide
    have hσsq : σ * σ = 1 := by decide
    have hσστ : σ * (σ * τ) = τ := by decide
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl (mul_one σ)), Or.inr (Or.inl (by simp [hσinv]))⟩
    · exact ⟨Or.inl hσsq, Or.inl (by simp [hσinv, hσsq])⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr (by rw [hσinv])))⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hσστ)), Or.inr (Or.inr (Or.inl (by rw [hσinv, hσστ])))⟩
  refine ⟨inferInstance, hS, mul_inter_eq_inter_mul_of_closure_mul_subset hS, ?_⟩
  exact ⟨σ, ⟨σ, rfl, 1, ⟨Or.inl rfl, Or.inl rfl⟩, mul_one σ⟩⟩

/-- Sharpness witness for the subset modular law on `Equiv.Perm (Fin 3)`: without
`(closure U : Set _) * S ⊆ S`, `U * (S ∩ T)` can be strictly smaller than `S ∩ (U * T)`. -/
theorem perm_fin_three_modular_law_sharpness_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let U : Set (Equiv.Perm (Fin 3)) := {σ}
      let S : Set (Equiv.Perm (Fin 3)) := {1}
      let T : Set (Equiv.Perm (Fin 3)) := {σ}
      ¬ ((closure U : Set (Equiv.Perm (Fin 3))) * S ⊆ S) ∧
        U * (S ∩ T) ≠ S ∩ (U * T) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ1 : σ ≠ 1 := by decide
  have hσsq : σ * σ = 1 := by decide
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hsub
    have hmem : σ ∈ ({1} : Set (Equiv.Perm (Fin 3))) :=
      hsub ⟨σ, subset_closure (Set.mem_singleton σ), 1, rfl, mul_one σ⟩
    exact hσ1 (Set.mem_singleton_iff.mp hmem)
  · intro heq
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ ({1} : Set _) ∩ (({σ} : Set _) * ({σ} : Set _)) :=
      ⟨rfl, ⟨σ, rfl, σ, rfl, hσsq⟩⟩
    rw [← heq] at h1
    rcases h1 with ⟨u, _, t, ⟨ht1, htσ⟩, _⟩
    exact hσ1 (htσ.symm.trans ht1)

private lemma natCard_zpowers_r2 :
    Nat.card (zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 2 := by
  have hmem : ∀ x : DihedralGroup 4, x ∈ zpowers (DihedralGroup.r 2) ↔
      x = 1 ∨ x = DihedralGroup.r 2 := fun _ ↦ mem_zpowers_iff_of_sq_eq_one (by decide)
  have hbij : Function.Bijective (fun b : Bool ↦
      (⟨if b then DihedralGroup.r 2 else 1, by cases b <;> simp [hmem]⟩ :
        zpowers (DihedralGroup.r 2 : DihedralGroup 4))) :=
    ⟨fun a b hab ↦ by
      have hval := congrArg Subtype.val hab
      cases a <;> cases b <;> first | rfl | (exfalso; dsimp only at hval; revert hval; decide),
      fun ⟨x, hx⟩ ↦ by
        rcases (hmem x).mp hx with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Domain-authentic witness on `DihedralGroup 4` ($D_8$): for `H = ⟨sr 0⟩`, `K = ⟨sr 1⟩`, and
`G = ⟨r 2, sr 0⟩`, `H * K` is NOT the carrier of any subgroup of $D_8$, yet `G ≤ normalizer H`
(with `H < G`) and `G.infMul H K hG` is a nontrivial proper subgroup of `G`. -/
theorem dihedralGroup_four_infMul_nonSubgroup_product_witness :
    Nontrivial (DihedralGroup 4) ∧
      let G : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
      let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
      let K : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 1)
      (¬ ∃ L : Subgroup (DihedralGroup 4),
          (L : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))) ∧
        H < G ∧
        ∃ hG : G ≤ normalizer (H : Set (DihedralGroup 4)),
          G.infMul H K hG ≠ ⊥ ∧ G.infMul H K hG < G := by
  let G : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
  let K : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 1)
  have hH_mem : ∀ x : DihedralGroup 4, x ∈ H ↔ x = 1 ∨ x = DihedralGroup.sr 0 := fun _ ↦
    mem_zpowers_iff_of_sq_eq_one (by decide)
  have hK_mem : ∀ x : DihedralGroup 4, x ∈ K ↔ x = 1 ∨ x = DihedralGroup.sr 1 := fun _ ↦
    mem_zpowers_iff_of_sq_eq_one (by decide)
  have hnot_sub : ¬ ∃ L : Subgroup (DihedralGroup 4),
      (L : Set (DihedralGroup 4)) = (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) := by
    rw [exists_subgroup_coe_eq_mul_iff_commute]
    intro hcomm
    have hmem : DihedralGroup.sr 0 * DihedralGroup.sr 1 ∈
        (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) := by
      rw [← hcomm.eq]
      exact Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
    rcases Set.mem_mul.mp hmem with ⟨k, hk, h, hh, hkh⟩
    rcases (hK_mem k).mp hk with rfl | rfl <;> rcases (hH_mem h).mp hh with rfl | rfl <;>
      revert hkh <;> decide
  have hHG : H ≤ G := zpowers_le.mpr (subset_closure (Or.inr rfl))
  have hr2_notH : (DihedralGroup.r 2 : DihedralGroup 4) ∉ H := by
    rw [hH_mem]; decide
  have hHltG : H < G := lt_of_le_of_ne hHG fun heq ↦
    hr2_notH (heq ▸ subset_closure (Or.inl rfl))
  have hGnorm : G ≤ normalizer (H : Set (DihedralGroup 4)) := by
    rw [closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_normalizer_iff]
    intro x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl <;>
      · simp only [hH_mem]
        rcases x with i | i <;> fin_cases i <;> decide
  have hne_bot : G.infMul H K hGnorm ≠ ⊥ := by
    intro hbot
    have hmem : DihedralGroup.sr 0 ∈ G.infMul H K hGnorm :=
      inf_le_infMul_left G H K hGnorm ⟨subset_closure (Or.inr rfl), mem_zpowers _⟩
    have h1 : (DihedralGroup.sr 0 : DihedralGroup 4) = 1 := mem_bot.mp (hbot ▸ hmem)
    revert h1; decide
  have hltG : G.infMul H K hGnorm < G := by
    refine lt_of_le_of_ne (infMul_le_left G H K hGnorm) fun heq ↦ ?_
    have hr2 : DihedralGroup.r 2 ∈ G.infMul H K hGnorm := by
      rw [heq]
      exact subset_closure (Or.inl rfl)
    have hmem : DihedralGroup.r 2 ∈ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) :=
      ((mem_infMul_iff G H K hGnorm).mp hr2).2
    rcases Set.mem_mul.mp hmem with ⟨h, hh, k, hk, hhk⟩
    rcases (hH_mem h).mp hh with rfl | rfl <;> rcases (hK_mem k).mp hk with rfl | rfl <;>
      revert hhk <;> decide
  exact ⟨inferInstance, hnot_sub, hHltG, hGnorm, hne_bot, hltG⟩

/-- Domain-authentic non-vacuity witness for index preservation under permuting-subgroup products
on `DihedralGroup 4` ($D_8$): with `G = ⟨r 1⟩` (order $4$), `H = ⟨r 2⟩` (order $2$), and
`N = ⟨r 2, sr 0⟩` (order $4$), we have `H < G`, `N ≠ ⊥`, `G ⊓ N ≠ ⊥`, `G ⊓ N = H ⊓ N`,
`Commute (G : Set _) (N : Set _)`, `Commute (H : Set _) (N : Set _)`, and
`H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) = 2`. -/
theorem dihedralGroup_four_relIndex_sup_witness :
    Nontrivial (DihedralGroup 4) ∧
      let G : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
      let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
      let N : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
      H < G ∧ N ≠ ⊥ ∧ G ⊓ N ≠ ⊥ ∧ G ⊓ N = H ⊓ N ∧
        Commute (G : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) ∧
        Commute (H : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) ∧
        H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) ∧ H.relIndex G = 2 := by
  let G : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
  let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
  let N : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
  have hr2G : (DihedralGroup.r 2 : DihedralGroup 4) ∈ G := by
    have hsq : (DihedralGroup.r 1 : DihedralGroup 4) ^ (2 : ℕ) = DihedralGroup.r 2 := by decide
    exact hsq ▸ npow_mem_zpowers (DihedralGroup.r 1) 2
  have hH_mem : ∀ x : DihedralGroup 4, x ∈ H ↔ x = 1 ∨ x = DihedralGroup.r 2 := fun _ ↦
    mem_zpowers_iff_of_sq_eq_one (by decide)
  have hG_mem : ∀ x : DihedralGroup 4, x ∈ G ↔ ∃ i : ZMod 4, x = DihedralGroup.r i := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases hx with ⟨k, rfl⟩
      exact ⟨k, by simp⟩
    · subst hi
      have hi' : DihedralGroup.r i = (DihedralGroup.r 1 : DihedralGroup 4) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      exact hi' ▸ npow_mem_zpowers (DihedralGroup.r 1) i.val
  have hHG : H ≤ G := zpowers_le.mpr hr2G
  have hHltG : H < G := lt_of_le_of_ne hHG fun heq ↦ by
    have hr1 : (DihedralGroup.r 1 : DihedralGroup 4) ∈ H := heq ▸ mem_zpowers _
    rw [hH_mem] at hr1; revert hr1; decide
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ by
    have h1 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 :=
      mem_bot.mp (hbot ▸ subset_closure (Or.inl rfl))
    revert h1; decide
  have hr2N : (DihedralGroup.r 2 : DihedralGroup 4) ∈ N := subset_closure (Or.inl rfl)
  have hHN_le : H ≤ N := zpowers_le.mpr hr2N
  have hGN_ne_bot : G ⊓ N ≠ ⊥ := fun hbot ↦ by
    have h1 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 :=
      mem_bot.mp (hbot ▸ (show DihedralGroup.r 2 ∈ G ⊓ N from ⟨hr2G, hr2N⟩))
    revert h1; decide
  have hN_sub : ∀ x : DihedralGroup 4, x ∈ N →
      x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul a b _ _ iha ihb =>
      rcases iha with rfl | rfl | rfl | rfl <;> rcases ihb with rfl | rfl | rfl | rfl <;> decide
    | inv a _ iha =>
      rcases iha with rfl | rfl | rfl | rfl <;> decide
  have hinf : G ⊓ N = H ⊓ N := by
    refine le_antisymm ?_ (inf_le_inf_right N hHG)
    rintro x ⟨hxG, hxN⟩
    refine ⟨?_, hxN⟩
    change x ∈ H
    rw [hH_mem]
    rcases hN_sub x hxN with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rcases (hG_mem _).mp hxG with ⟨i, hi⟩; cases hi
    · exfalso; rcases (hG_mem _).mp hxG with ⟨i, hi⟩; cases hi
  have hGN_comm : Commute (G : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) :=
    dihedralGroup_four_isFactorization_not_disjoint_witness.2.1.commute_coe
  have hHN_comm : Commute (H : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) := by
    rw [← coe_sup_eq_mul_iff_commute, sup_eq_right.mpr hHN_le]
    refine Set.Subset.antisymm (fun x hx ↦ ⟨1, H.one_mem, x, hx, one_mul x⟩) ?_
    rintro _ ⟨h, hh, n, hn, rfl⟩
    exact N.mul_mem (hHN_le hh) hn
  have hrel_eq : H.relIndex G = (H ⊔ N).relIndex (G ⊔ N) :=
    relIndex_sup_eq_of_commute_of_inf_eq hHG hGN_comm.eq hHN_comm.eq hinf
  have hcardG : Nat.card G = 4 := by
    have hbij : Function.Bijective
        (fun i : ZMod 4 ↦ (⟨DihedralGroup.r i, (hG_mem _).mpr ⟨i, rfl⟩⟩ : G)) :=
      ⟨fun i j hij ↦ by simpa using congrArg Subtype.val hij,
        fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := (hG_mem x).mp hx; ⟨i, Subtype.ext hi.symm⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zmod]
  have hidx2 : H.relIndex G = 2 := by
    have hlag := Subgroup.card_mul_index (H.subgroupOf G)
    have hsub : Nat.card ↥(H.subgroupOf G) = 2 := by
      rw [Nat.card_congr (subgroupOfEquivOfLe hHG).toEquiv]
      exact natCard_zpowers_r2
    have hrel : (H.subgroupOf G).index = H.relIndex G := rfl
    rw [hrel, hsub, hcardG] at hlag
    omega
  exact ⟨inferInstance, hHltG, hN_ne_bot, hGN_ne_bot, hinf, hGN_comm, hHN_comm, hrel_eq, hidx2⟩

/-- Sharpness counterexample on `DihedralGroup 4` ($D_8$) showing that `G ⊓ N = H ⊓ N` cannot be
dropped from `Subgroup.relIndex_sup_eq_of_commute`: with `G = ⊤`, `H = ⟨r 2⟩`, and `N = ⟨sr 0⟩`,
we have `H < G`, `H ≠ ⊥`, `N ≠ ⊥`, `Commute G N`, and `Commute H N`, yet `G ⊓ N ≠ H ⊓ N` and
`H.relIndex G = 4 ≠ 2 = (H ⊔ N).relIndex (G ⊔ N)`. -/
theorem dihedralGroup_four_relIndex_sup_sharpness_witness :
    Nontrivial (DihedralGroup 4) ∧
      let G : Subgroup (DihedralGroup 4) := ⊤
      let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
      let N : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
      H < G ∧ H ≠ ⊥ ∧ N ≠ ⊥ ∧
        Commute (G : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) ∧
        Commute (H : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) ∧
        G ⊓ N ≠ H ⊓ N ∧ H.relIndex G ≠ (H ⊔ N).relIndex (G ⊔ N) := by
  let G : Subgroup (DihedralGroup 4) := ⊤
  let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
  let N : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
  have hH_mem : ∀ x : DihedralGroup 4, x ∈ H ↔ x = 1 ∨ x = DihedralGroup.r 2 := fun _ ↦
    mem_zpowers_iff_of_sq_eq_one (by decide)
  have hN_mem : ∀ x : DihedralGroup 4, x ∈ N ↔ x = 1 ∨ x = DihedralGroup.sr 0 := fun _ ↦
    mem_zpowers_iff_of_sq_eq_one (by decide)
  have hHltG : H < G := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ H := htop ▸ mem_top _
    rw [hH_mem] at hmem; revert hmem; decide
  have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ by
    have h1 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 := mem_bot.mp (hbot ▸ mem_zpowers _)
    revert h1; decide
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ by
    have h1 : (DihedralGroup.sr 0 : DihedralGroup 4) = 1 := mem_bot.mp (hbot ▸ mem_zpowers _)
    revert h1; decide
  have hGN_comm : Commute (G : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) := by
    rw [commute_iff_eq, coe_top]
    ext x
    simp only [Set.mem_mul, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ ⟨1, N.one_mem, x, one_mul x⟩, fun _ ↦ ⟨x, 1, N.one_mem, mul_one x⟩⟩
  have hHN_comm : Commute (H : Set (DihedralGroup 4)) (N : Set (DihedralGroup 4)) := by
    refine commute_coe_of_le_normalizer_left ?_
    rw [zpowers_le, mem_normalizer_iff]
    intro x
    simp only [hH_mem]
    rcases x with i | i <;> fin_cases i <;> decide
  have hinf_ne : G ⊓ N ≠ H ⊓ N := fun heq ↦ by
    have hmem : DihedralGroup.sr 0 ∈ H ⊓ N := heq ▸ ⟨mem_top _, mem_zpowers _⟩
    have hH : DihedralGroup.sr 0 ∈ H := hmem.1
    rw [hH_mem] at hH; revert hH; decide
  have hcardHN : Nat.card ↥(H ⊔ N) = 4 := by
    have hmem_sup : ∀ x : DihedralGroup 4, x ∈ H ⊔ N ↔
        x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
      intro x
      rw [← SetLike.mem_coe, (coe_sup_eq_mul_iff_commute H N).mpr hHN_comm, Set.mem_mul]
      simp only [SetLike.mem_coe, hH_mem, hN_mem]
      rcases x with i | i <;> fin_cases i <;> decide
    have hbij : Function.Bijective (fun k : Fin 4 ↦
        (⟨match k with
          | 0 => 1
          | 1 => DihedralGroup.r 2
          | 2 => DihedralGroup.sr 0
          | 3 => DihedralGroup.sr 2,
          by fin_cases k <;> simp [hmem_sup]⟩ : ↥(H ⊔ N))) :=
      ⟨fun a b hab ↦ by
        have hval := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;>
          first | rfl | (exfalso; dsimp only at hval; revert hval; decide),
        fun ⟨x, hx⟩ ↦ by
          rcases (hmem_sup x).mp hx with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardD8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hidx1 : H.relIndex G = 4 := by
    rw [relIndex_top_right]
    have hlag := Subgroup.card_mul_index H
    rw [natCard_zpowers_r2, hcardD8] at hlag
    omega
  have hidx2 : (H ⊔ N).relIndex (G ⊔ N) = 2 := by
    rw [top_sup_eq, relIndex_top_right]
    have hlag := Subgroup.card_mul_index (H ⊔ N)
    rw [hcardHN, hcardD8] at hlag
    omega
  refine ⟨inferInstance, hHltG, hH_ne_bot, hN_ne_bot, hGN_comm, hHN_comm, hinf_ne, ?_⟩
  change H.relIndex G ≠ (H ⊔ N).relIndex (G ⊔ N)
  rw [hidx1, hidx2]
  decide

end Witnesses

end Subgroup
