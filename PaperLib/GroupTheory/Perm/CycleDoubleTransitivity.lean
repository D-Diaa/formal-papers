/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Cycle Double Transitivity, Single-Overlap Commutators, and Coprime Cycle Isolation

Elementary permutation-group reductions for finite primitive groups containing cycles or isolated
prime cycle factors, following H. Wielandt (*Finite Permutation Groups*, 1964, Sections 8 and 13),
J. D. Dixon and B. Mortimer (*Permutation Groups*, 1996, Sections 2.1 and 3.3), and G. A. Jones
(2014). All results are proved unconditionally under standard Lean axioms:

1. **Wielandt Theorem 13.1 — Unconditional `2`-pretransitivity from arbitrary cycles**:
   Any finite primitive permutation group `G ≤ Equiv.Perm α` containing an arbitrary cycle `γ`
   (with no primality hypothesis on `γ.support.card`) fixing at least two points
   (`γ.support.card + 2 ≤ Fintype.card α`) acts `2`-pretransitively on `α`. Hence every point
   stabilizer `MulAction.stabilizer G a` acts pretransitively on `SubMulAction.ofStabilizer G a`,
   and `Fintype.card α * (Fintype.card α - 1)` divides `Nat.card G`.
2. **Wielandt–Marggraff single-overlap cycle commutator `3`-cycle theorem**:
   Whenever two permutations (and in particular two cycles) `γ, δ : Equiv.Perm α` have supports
   meeting in a single point `{p}`, their commutator `⁅γ, δ⁆ = γ * δ * γ⁻¹ * δ⁻¹` equals
   `Equiv.swap p (δ p) * Equiv.swap p (γ p)`, sends `δ p ↦ p ↦ γ p ↦ δ p` while fixing every
   point outside `{p, γ p, δ p}`, and has support `{p, γ p, δ p}`. Consequently, if a primitive
   group `G` contains a cycle `γ` admitting a `G`-conjugate whose support meets `γ.support` in a
   single point, then `G` contains a `3`-cycle and therefore contains `alternatingGroup α` across
   all finite degrees (and equals `⊤` when `γ.support.card` is even).
3. **Coprime prime-cycle power isolation criterion**:
   If `c` is a cycle factor of `g : Equiv.Perm α`, raising `g` to the product `m` of the lengths
   of all other cycle factors of `g` annihilates `g * c⁻¹` and satisfies `g ^ m = c ^ m`. When
   `c.support.card` is coprime to every other cycle length of `g`, `g ^ m` is a single cycle with
   support `c.support`; if moreover `G` is primitive, `g ∈ G`, `c.support.card` is prime, and
   `c.support.card + 3 ≤ Fintype.card α`, Jordan's prime-cycle theorem implies
   `alternatingGroup α ≤ G`.
4. **Concrete closed ground producers on `Fin 7`**:
   Two explicit `4`-cycles `(0 1 2 3)` and `(3 4 5 6)` on `Fin 7` whose supports intersect solely
   at `3`, their `3`-cycle commutator `(4 3 0)`, primitivity of the subgroup they generate,
   containment of `alternatingGroup (Fin 7)`, and generation of `⊤ : Subgroup (Equiv.Perm (Fin 7))`.

## Main definitions

* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity.finSevenFourCycleLeft`: explicit `4`-cycle
  `(0 1 2 3)` on `Fin 7`.
* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity.finSevenFourCycleRight`: explicit `4`-cycle
  `(3 4 5 6)` on `Fin 7`.
* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity.finSevenOverlapCommutator`: single-overlap
  commutator `⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆` on `Fin 7`.

## Main results

* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity` (Section 1 — Wielandt Theorem 13.1):
  `isTwoPretransitive_of_isPreprimitive_isCycle`, `isTwoPretransitive_of_isCycle_natCard`,
  `isTwoPretransitive_of_isCycle_add_three_le`,
  `exists_smul_eq_of_ne_of_isPreprimitive_isCycle`,
  `isPretransitive_ofStabilizer_of_isCycle`, `card_mul_pred_dvd_natCard_of_isCycle`,
  `card_mul_pred_dvd_card_of_isCycle`: `2`-pretransitivity, punctured stabilizer transitivity,
  and order divisibility from arbitrary cycles.
* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity` (Section 2 — Marggraff–Wielandt):
  `nodup_of_support_inter_eq_singleton`, `commutator_eq_swap_mul_swap_of_inter_singleton`,
  `commutator_eq_threeCycle_of_isCycle_inter_eq`, `commutator_apply_of_isCycle_inter_singleton`,
  `support_commutator_of_isCycle_inter_singleton`, `isThreeCycle_commutator_of_inter_singleton`,
  `isThreeCycle_commutator_of_card_inter_eq_one`, `commutator_conj_mem_and_isThreeCycle`,
  `exists_isThreeCycle_mem_of_conj_inter_card_one`,
  `alternatingGroup_le_of_isThreeCycle_all_card`, `alternatingGroup_le_of_isCycle_conj_inter_one`,
  `eq_top_of_even_isCycle_conj_inter_card_one`: single-overlap commutator `3`-cycle theorem and
  alternating/symmetric group generation criteria.
* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity` (Section 3 — coprime power isolation):
  `pow_prod_erase_cycleFactorsFinset_eq`, `isCycle_pow_of_mem_cycleFactorsFinset_of_coprime`,
  `isTwoPretransitive_of_cycleFactor_coprime`,
  `alternatingGroup_le_of_prime_cycleFactor_coprime`,
  `alternatingGroup_le_of_prime_cycleFactor_not_dvd`: coprime cycle-factor isolation and Jordan
  prime-cycle applications.
* `PaperLib.GroupTheory.Perm.CycleDoubleTransitivity` (Section 4 — `Fin 7` producers):
  `isPreprimitive_closure_finSevenFourCycles`, `alternatingGroup_le_closure_finSevenFourCycles`,
  `closure_finSevenFourCycles_eq_top`: primitivity, alternating-group containment, and
  symmetric-group generation on `Fin 7`.

## References

* [H. Wielandt, *Finite Permutation Groups*][Wielandt-1964] (1964), Academic Press, New York,
  Sections 8 and 13, Theorems 13.1, 13.3, and 13.9, ISBN 978-0-12-749650-4.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Sections 2.1 and 3.3.
* G. A. Jones, *Primitive permutation groups containing a cycle*, Bull. Aust. Math. Soc. 89(1),
  2014, 159–165, Corollary 1.3.

## Tags

permutation group, cycle, double transitivity, commutator, three-cycle, alternating group
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.Perm.CycleDoubleTransitivity

/-! ### 1. Wielandt Theorem 13.1: Unconditional `2`-Pretransitivity from Arbitrary Cycles -/

/-- **Wielandt Theorem 13.1** (H. Wielandt, *Finite Permutation Groups*, 1964, Theorem 13.1):
if `G ≤ Equiv.Perm α` acts preprimitively on a finite type `α` and contains an arbitrary cycle `γ`
fixing at least `2` points (`γ.support.card + 2 ≤ Fintype.card α`, with no primality assumption on
`γ.support.card`), then `G` acts `2`-pretransitively on `α`. -/
theorem isTwoPretransitive_of_isPreprimitive_isCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Fintype.card α) :
    MulAction.IsMultiplyPretransitive G α 2 := by
  have h2 : 2 ≤ γ.support.card := hcyc.two_le_card_support
  have hsn : ((γ.support : Set α)ᶜ).ncard = (Fintype.card α - γ.support.card - 1) + 1 := by
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
    omega
  have hsn' : (Fintype.card α - γ.support.card - 1) + 2 < Nat.card α := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact hG.is_two_pretransitive hsn hsn' (Equiv.Perm.isPretransitive_of_isCycle_mem hcyc hγ)

/-- `Nat.card` form of Wielandt's unconditional `2`-pretransitivity theorem: a finite primitive
subgroup `G ≤ Equiv.Perm α` containing a cycle `γ` with `γ.support.card + 2 ≤ Nat.card α` acts
`2`-pretransitively on `α`. -/
theorem isTwoPretransitive_of_isCycle_natCard
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Nat.card α) :
    MulAction.IsMultiplyPretransitive G α 2 := by
  rw [Nat.card_eq_fintype_card] at hlen
  exact isTwoPretransitive_of_isPreprimitive_isCycle hG hγ hcyc hlen

/-- Unconditional `2`-pretransitivity under Jones's three-fixed-point threshold
`γ.support.card + 3 ≤ Fintype.card α`, valid for cycles of arbitrary length without any primality
hypothesis. -/
theorem isTwoPretransitive_of_isCycle_add_three_le
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    MulAction.IsMultiplyPretransitive G α 2 :=
  isTwoPretransitive_of_isPreprimitive_isCycle hG hγ hcyc (by omega)

/-- Point-stabilizer transitivity on the punctured domain: if `G ≤ Equiv.Perm α` is primitive and
contains a cycle `γ` fixing at least `2` points, then for every `a : α` and all `x ≠ a`, `y ≠ a`,
some `g ∈ G` fixes `a` and maps `x` to `y`. -/
theorem exists_smul_eq_of_ne_of_isPreprimitive_isCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Fintype.card α)
    {a x y : α} (hx : x ≠ a) (hy : y ≠ a) :
    ∃ g ∈ G, g a = a ∧ g x = y := by
  have h2 : MulAction.IsMultiplyPretransitive G α 2 :=
    isTwoPretransitive_of_isPreprimitive_isCycle hG hγ hcyc hlen
  obtain ⟨g, hga, hgx⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hx.symm hy.symm
  exact ⟨g.1, g.2, hga, hgx⟩

/-- Point-stabilizer pretransitivity on `SubMulAction.ofStabilizer G a`: under the hypotheses of
Wielandt's Theorem 13.1, for every `a : α` the point stabilizer `MulAction.stabilizer G a` acts
pretransitively on the complement `{a}ᶜ` packaged as `SubMulAction.ofStabilizer G a`. -/
theorem isPretransitive_ofStabilizer_of_isCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Fintype.card α) (a : α) :
    MulAction.IsPretransitive (MulAction.stabilizer G a) (SubMulAction.ofStabilizer G a) := by
  rw [MulAction.isPretransitive_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hxa : x ≠ a := (SubMulAction.mem_ofStabilizer_iff G a).mp hx
  have hya : y ≠ a := (SubMulAction.mem_ofStabilizer_iff G a).mp hy
  obtain ⟨g, hgG, hga, hgx⟩ :=
    exists_smul_eq_of_ne_of_isPreprimitive_isCycle hG hγ hcyc hlen hxa hya
  have hg_stab : (⟨g, hgG⟩ : G) ∈ MulAction.stabilizer G a :=
    MulAction.mem_stabilizer_iff.mpr hga
  refine ⟨⟨⟨g, hgG⟩, hg_stab⟩, ?_⟩
  ext
  exact hgx

/-- Order divisibility in `Nat.card` form from Wielandt's Theorem 13.1: if `G ≤ Equiv.Perm α` is
primitive and contains a cycle `γ` with `γ.support.card + 2 ≤ Fintype.card α`, then
`Fintype.card α * (Fintype.card α - 1)` divides `Nat.card G`. -/
theorem card_mul_pred_dvd_natCard_of_isCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Fintype.card α) :
    Fintype.card α * (Fintype.card α - 1) ∣ Nat.card G := by
  have h2 : MulAction.IsMultiplyPretransitive G α 2 :=
    isTwoPretransitive_of_isPreprimitive_isCycle hG hγ hcyc hlen
  have hge2 : 2 ≤ γ.support.card := hcyc.two_le_card_support
  have hcard2 : Fintype.card (Fin 2) ≤ Fintype.card α := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard2
  have horb : MulAction.orbit G u = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ h2.exists_smul_eq u v
  have hquot : Nat.card (G ⧸ MulAction.stabilizer G u) = Nat.card (Fin 2 ↪ α) := by
    rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G u)]
    exact Nat.card_congr ((Set.equivOfEq horb).trans (Equiv.Set.univ (Fin 2 ↪ α)))
  have hdesc : Nat.card (Fin 2 ↪ α) = Fintype.card α * (Fintype.card α - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  have hidx : (MulAction.stabilizer G u).index = Fintype.card α * (Fintype.card α - 1) := by
    rw [Subgroup.index_eq_card, hquot, hdesc]
  refine ⟨Nat.card (MulAction.stabilizer G u), ?_⟩
  rw [← hidx, Subgroup.index_mul_card]

/-- Order divisibility in `Fintype.card` form from Wielandt's Theorem 13.1: if `G ≤ Equiv.Perm α`
is primitive and contains a cycle `γ` with `γ.support.card + 2 ≤ Fintype.card α`, then
`Fintype.card α * (Fintype.card α - 1)` divides `Fintype.card G`. -/
theorem card_mul_pred_dvd_card_of_isCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} [Fintype G]
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 2 ≤ Fintype.card α) :
    Fintype.card α * (Fintype.card α - 1) ∣ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card (α := G)]
  exact card_mul_pred_dvd_natCard_of_isCycle hG hγ hcyc hlen

/-! ### 2. Wielandt–Marggraff Single-Overlap Cycle Commutator `3`-Cycle Theorem -/

private lemma inv_apply_mem_support {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x : α} (hx : x ∈ σ.support) : σ⁻¹ x ∈ σ.support := by
  rw [← Equiv.Perm.support_inv] at hx ⊢
  exact Equiv.Perm.apply_mem_support.mpr hx

private lemma inv_apply_ne_of_ne_apply {α : Type*}
    {σ : Equiv.Perm α} {x y : α} (h : x ≠ σ y) : σ⁻¹ x ≠ y :=
  fun hxy ↦ h (by rw [← hxy, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])

private lemma apply_eq_self_of_inter_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {γ δ : Equiv.Perm α} {p z : α} (hinter : γ.support ∩ δ.support = {p})
    (hzγ : z ∈ γ.support) (hzp : z ≠ p) : δ z = z ∧ δ⁻¹ z = z := by
  have hz_not_δ : z ∉ δ.support := fun hzδ ↦
    hzp (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hzγ, hzδ⟩))
  exact ⟨Equiv.Perm.notMem_support.mp hz_not_δ,
    Equiv.Perm.notMem_support.mp (by rwa [Equiv.Perm.support_inv])⟩

private lemma eq_top_of_alternatingGroup_le_of_sign_eq_neg_one
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (halt : alternatingGroup α ≤ G) {γ : Equiv.Perm α} (hγ : γ ∈ G)
    (hsign : Equiv.Perm.sign γ = -1) : G = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  by_cases hσ : Equiv.Perm.sign σ = 1
  · exact halt (Equiv.Perm.mem_alternatingGroup.mpr hσ)
  · have hσ_neg : Equiv.Perm.sign σ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hσ
    have hmem_alt : σ * γ⁻¹ ∈ G :=
      halt (Equiv.Perm.mem_alternatingGroup.mpr (by simp [hσ_neg, hsign]))
    have hmem : σ * γ⁻¹ * γ ∈ G := G.mul_mem hmem_alt hγ
    rwa [inv_mul_cancel_right] at hmem

/-- Pairwise distinctness of `p`, `γ p`, and `δ p` whenever the supports of two permutations
`γ, δ : Equiv.Perm α` intersect in the singleton `{p}`. -/
lemma nodup_of_support_inter_eq_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hinter : γ.support ∩ δ.support = {p}) :
    p ≠ γ p ∧ p ≠ δ p ∧ δ p ≠ γ p := by
  have hp_mem : p ∈ γ.support ∩ δ.support := hinter ▸ Finset.mem_singleton_self p
  have hpγ : p ∈ γ.support := (Finset.mem_inter.mp hp_mem).1
  have hpδ : p ∈ δ.support := (Finset.mem_inter.mp hp_mem).2
  have hp_ne_γ : p ≠ γ p := (Equiv.Perm.mem_support.mp hpγ).symm
  have hp_ne_δ : p ≠ δ p := (Equiv.Perm.mem_support.mp hpδ).symm
  refine ⟨hp_ne_γ, hp_ne_δ, fun hδγ ↦ ?_⟩
  have hmem_inter : δ p ∈ γ.support ∩ δ.support := Finset.mem_inter.mpr
    ⟨hδγ ▸ Equiv.Perm.apply_mem_support.mpr hpγ, Equiv.Perm.apply_mem_support.mpr hpδ⟩
  exact hp_ne_δ (Finset.mem_singleton.mp (hinter ▸ hmem_inter)).symm

/-- **Marggraff–Wielandt single-overlap commutator factorization** for general permutations:
if `γ, δ : Equiv.Perm α` satisfy `γ.support ∩ δ.support = {p}`, then their commutator
`⁅γ, δ⁆ = γ * δ * γ⁻¹ * δ⁻¹` equals `Equiv.swap p (δ p) * Equiv.swap p (γ p)`. -/
theorem commutator_eq_swap_mul_swap_of_inter_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hinter : γ.support ∩ δ.support = {p}) :
    ⁅γ, δ⁆ = Equiv.swap p (δ p) * Equiv.swap p (γ p) := by
  obtain ⟨hp_ne_γ, hp_ne_δ, hδ_ne_γ⟩ := nodup_of_support_inter_eq_singleton hinter
  have hinter' : δ.support ∩ γ.support = {p} := by rwa [Finset.inter_comm]
  have hp_mem : p ∈ γ.support ∩ δ.support := hinter ▸ Finset.mem_singleton_self p
  have hpγ : p ∈ γ.support := (Finset.mem_inter.mp hp_mem).1
  have hpδ : p ∈ δ.support := (Finset.mem_inter.mp hp_mem).2
  ext x
  rw [commutatorElement_def]
  simp only [Equiv.Perm.mul_apply]
  -- Step 1: evaluate at `x = δ p`
  by_cases hxδp : x = δ p
  · subst hxδp
    have hδ_fix := (apply_eq_self_of_inter_singleton hinter (inv_apply_mem_support hpγ)
      (inv_apply_ne_of_ne_apply hp_ne_γ)).1
    simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    rw [← Equiv.Perm.coe_inv, hδ_fix, Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
      Equiv.swap_apply_of_ne_of_ne hp_ne_δ.symm hδ_ne_γ, Equiv.swap_apply_right]
  -- Step 2: evaluate at `x = p`
  · rcases eq_or_ne x p with rfl | hxp
    · have hγ_fix := (apply_eq_self_of_inter_singleton hinter' (inv_apply_mem_support hpδ)
        (inv_apply_ne_of_ne_apply hp_ne_δ)).2
      rw [hγ_fix]
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_ne_γ.symm hδ_ne_γ.symm]
    -- Step 3: evaluate at `x = γ p`
    · by_cases hxγp : x = γ p
      · subst hxγp
        have hδ_fix := (apply_eq_self_of_inter_singleton hinter
          (Equiv.Perm.apply_mem_support.mpr hpγ) hp_ne_γ.symm).2
        have hγ_fix := (apply_eq_self_of_inter_singleton hinter'
          (Equiv.Perm.apply_mem_support.mpr hpδ) hp_ne_δ.symm).1
        rw [hδ_fix]
        simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hγ_fix, Equiv.swap_apply_right, Equiv.swap_apply_left]
      -- Step 4: evaluate at `x ∉ {p, γ p, δ p}`
      · rw [Equiv.swap_apply_of_ne_of_ne hxp hxγp, Equiv.swap_apply_of_ne_of_ne hxp hxδp]
        by_cases hx_in_δ : x ∈ δ.support
        · have hγ_fix_inv := (apply_eq_self_of_inter_singleton hinter'
            (inv_apply_mem_support hx_in_δ) (inv_apply_ne_of_ne_apply hxδp)).2
          have hγ_fix := (apply_eq_self_of_inter_singleton hinter' hx_in_δ hxp).1
          rw [hγ_fix_inv]
          simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hγ_fix]
        · have hδinvx_eq : δ⁻¹ x = x :=
            Equiv.Perm.notMem_support.mp (by rwa [Equiv.Perm.support_inv])
          rw [hδinvx_eq]
          by_cases hx_in_γ : x ∈ γ.support
          · have hδ_fix := (apply_eq_self_of_inter_singleton hinter
              (inv_apply_mem_support hx_in_γ) (inv_apply_ne_of_ne_apply hxγp)).1
            rw [hδ_fix]
            simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
          · have hγinvx_eq : γ⁻¹ x = x :=
              Equiv.Perm.notMem_support.mp (by rwa [Equiv.Perm.support_inv])
            rw [hγinvx_eq, Equiv.Perm.notMem_support.mp hx_in_δ,
              Equiv.Perm.notMem_support.mp hx_in_γ]

/-- **Wielandt–Marggraff single-overlap cycle commutator identity** (Wielandt, 1964, Section 13;
Marggraff, 1892): if two cycles `γ, δ : Equiv.Perm α` have supports meeting in the singleton `{p}`,
then `⁅γ, δ⁆ = Equiv.swap p (δ p) * Equiv.swap p (γ p)`. -/
theorem commutator_eq_threeCycle_of_isCycle_inter_eq
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hγ : γ.IsCycle) (hδ : δ.IsCycle) (hinter : γ.support ∩ δ.support = {p}) :
    ⁅γ, δ⁆ = Equiv.swap p (δ p) * Equiv.swap p (γ p) := by
  have hp_mem : p ∈ γ.support ∩ δ.support := hinter ▸ Finset.mem_singleton_self p
  have hpγ : γ p ≠ p := Equiv.Perm.mem_support.mp (Finset.mem_inter.mp hp_mem).1
  have hpδ : δ p ≠ p := Equiv.Perm.mem_support.mp (Finset.mem_inter.mp hp_mem).2
  rw [← hγ.cycleOf_eq hpγ, ← hδ.cycleOf_eq hpδ]
  have hinter_cyc : (γ.cycleOf p).support ∩ (δ.cycleOf p).support = {p} := by
    rwa [hγ.cycleOf_eq hpγ, hδ.cycleOf_eq hpδ]
  simpa only [Equiv.Perm.cycleOf_apply_self] using
    commutator_eq_swap_mul_swap_of_inter_singleton hinter_cyc

/-- Pointwise evaluation of the single-overlap cycle commutator `⁅γ, δ⁆`: when `γ` and `δ` are
cycles with `γ.support ∩ δ.support = {p}`, `⁅γ, δ⁆` sends `δ p ↦ p ↦ γ p ↦ δ p` and fixes every
point outside `{p, γ p, δ p}`. -/
theorem commutator_apply_of_isCycle_inter_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hγ : γ.IsCycle) (hδ : δ.IsCycle) (hinter : γ.support ∩ δ.support = {p}) :
    (⁅γ, δ⁆) (δ p) = p ∧ (⁅γ, δ⁆) p = γ p ∧ (⁅γ, δ⁆) (γ p) = δ p ∧
      ∀ x : α, x ∉ ({p, γ p, δ p} : Finset α) → (⁅γ, δ⁆) x = x := by
  obtain ⟨hp_ne_γ, hp_ne_δ, hδ_ne_γ⟩ := nodup_of_support_inter_eq_singleton hinter
  rw [commutator_eq_threeCycle_of_isCycle_inter_eq hγ hδ hinter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp_ne_δ.symm hδ_ne_γ,
      Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hp_ne_γ.symm hδ_ne_γ.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.2]

/-- Support of the single-overlap cycle commutator: if `γ` and `δ` are cycles whose supports meet
solely at `{p}`, then `(⁅γ, δ⁆).support = {p, γ p, δ p}`. -/
theorem support_commutator_of_isCycle_inter_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hγ : γ.IsCycle) (hδ : δ.IsCycle) (hinter : γ.support ∩ δ.support = {p}) :
    (⁅γ, δ⁆).support = {p, γ p, δ p} := by
  obtain ⟨hp_ne_γ, hp_ne_δ, hδ_ne_γ⟩ := nodup_of_support_inter_eq_singleton hinter
  obtain ⟨h_δp, h_p, h_γp, h_out⟩ :=
    commutator_apply_of_isCycle_inter_singleton hγ hδ hinter
  ext x
  rw [Equiv.Perm.mem_support]
  constructor
  · intro hx
    by_contra hx_not
    exact hx (h_out x hx_not)
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [h_p]
      exact hp_ne_γ.symm
    · rw [h_γp]
      exact hδ_ne_γ
    · rw [h_δp]
      exact hp_ne_δ

/-- If two cycles `γ, δ : Equiv.Perm α` satisfy `γ.support ∩ δ.support = {p}`, then their
commutator `⁅γ, δ⁆` is a `3`-cycle. -/
theorem isThreeCycle_commutator_of_inter_singleton
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α} {p : α}
    (hγ : γ.IsCycle) (hδ : δ.IsCycle) (hinter : γ.support ∩ δ.support = {p}) :
    (⁅γ, δ⁆).IsThreeCycle := by
  obtain ⟨hp_ne_γ, hp_ne_δ, hδ_ne_γ⟩ := nodup_of_support_inter_eq_singleton hinter
  rw [commutator_eq_threeCycle_of_isCycle_inter_eq hγ hδ hinter]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hp_ne_δ hp_ne_γ hδ_ne_γ

/-- **Wielandt–Marggraff single-overlap cycle commutator `3`-cycle theorem**: if two cycles
`γ, δ : Equiv.Perm α` have supports intersecting in a set of cardinality `1`, then `⁅γ, δ⁆` is a
`3`-cycle. -/
theorem isThreeCycle_commutator_of_card_inter_eq_one
    {α : Type*} [Fintype α] [DecidableEq α] {γ δ : Equiv.Perm α}
    (hγ : γ.IsCycle) (hδ : δ.IsCycle) (hcard : (γ.support ∩ δ.support).card = 1) :
    (⁅γ, δ⁆).IsThreeCycle := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  exact isThreeCycle_commutator_of_inter_singleton hγ hδ hp

/-- If `γ ∈ G` is a cycle, `g ∈ G`, and `(γ.support ∩ (g * γ * g⁻¹).support).card = 1`, then the
commutator `⁅γ, g * γ * g⁻¹⁆` belongs to `G` and is a `3`-cycle. -/
theorem commutator_conj_mem_and_isThreeCycle
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    {γ g : Equiv.Perm α} (hγ : γ ∈ G) (hcyc : γ.IsCycle) (hg : g ∈ G)
    (hcard : (γ.support ∩ (g * γ * g⁻¹).support).card = 1) :
    ⁅γ, g * γ * g⁻¹⁆ ∈ G ∧ (⁅γ, g * γ * g⁻¹⁆).IsThreeCycle := by
  have hconj_mem : g * γ * g⁻¹ ∈ G := G.mul_mem (G.mul_mem hg hγ) (G.inv_mem hg)
  have hcomm_mem : ⁅γ, g * γ * g⁻¹⁆ ∈ G := by
    rw [commutatorElement_def]
    exact G.mul_mem (G.mul_mem (G.mul_mem hγ hconj_mem) (G.inv_mem hγ)) (G.inv_mem hconj_mem)
  exact ⟨hcomm_mem,
    isThreeCycle_commutator_of_card_inter_eq_one hcyc hcyc.conj hcard⟩

/-- Existential conjugate single-overlap `3`-cycle extraction: if `γ ∈ G` is a cycle and some
`g ∈ G` satisfies `(γ.support ∩ (g * γ * g⁻¹).support).card = 1`, then `G` contains a `3`-cycle
(explicitly `⁅γ, g * γ * g⁻¹⁆`). -/
theorem exists_isThreeCycle_mem_of_conj_inter_card_one
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    {γ : Equiv.Perm α} (hγ : γ ∈ G) (hcyc : γ.IsCycle)
    (hex : ∃ g ∈ G, (γ.support ∩ (g * γ * g⁻¹).support).card = 1) :
    ∃ τ ∈ G, τ.IsThreeCycle := by
  obtain ⟨g, hg, hcard⟩ := hex
  obtain ⟨hmem, h3⟩ := commutator_conj_mem_and_isThreeCycle hγ hcyc hg hcard
  exact ⟨⁅γ, g * γ * g⁻¹⁆, hmem, h3⟩

/-- **Jordan's `3`-cycle theorem across all finite cardinalities** (Wielandt, 1964, Theorem 13.3):
for every finite type `α` (without any lower bound on `Fintype.card α`), any preprimitive subgroup
`G ≤ Equiv.Perm α` containing a `3`-cycle contains `alternatingGroup α`. -/
theorem alternatingGroup_le_of_isThreeCycle_all_card
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) (hτ : ∃ τ ∈ G, τ.IsThreeCycle) :
    alternatingGroup α ≤ G := by
  obtain ⟨τ, hτG, hτ3⟩ := hτ
  exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG hτ3 hτG

/-- **Wielandt–Marggraff single-overlap alternating-group criterion**: if `G ≤ Equiv.Perm α` acts
preprimitively on a finite type `α`, `γ ∈ G` is a cycle, and there exists `g ∈ G` such that
`(γ.support ∩ (g * γ * g⁻¹).support).card = 1`, then `alternatingGroup α ≤ G`. -/
theorem alternatingGroup_le_of_isCycle_conj_inter_one
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G) (hcyc : γ.IsCycle)
    (hex : ∃ g ∈ G, (γ.support ∩ (g * γ * g⁻¹).support).card = 1) :
    alternatingGroup α ≤ G :=
  alternatingGroup_le_of_isThreeCycle_all_card hG
    (exists_isThreeCycle_mem_of_conj_inter_card_one hγ hcyc hex)

/-- Symmetric-group upgrade for even-length cycles with a single-overlap conjugate: if `G` acts
preprimitively on `α`, `γ ∈ G` is an even-length cycle (`Even γ.support.card`), and some `G`-
conjugate of `γ` meets `γ.support` in a single point, then `G = ⊤`. -/
theorem eq_top_of_even_isCycle_conj_inter_card_one
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Equiv.Perm α} (hγ : γ ∈ G) (hcyc : γ.IsCycle)
    (heven : Even γ.support.card)
    (hex : ∃ g ∈ G, (γ.support ∩ (g * γ * g⁻¹).support).card = 1) :
    G = ⊤ := by
  have halt : alternatingGroup α ≤ G :=
    alternatingGroup_le_of_isCycle_conj_inter_one hG hγ hcyc hex
  have hsign : Equiv.Perm.sign γ = -1 := by
    rw [hcyc.sign, heven.neg_one_pow]
  exact eq_top_of_alternatingGroup_le_of_sign_eq_neg_one halt hγ hsign

/-! ### 3. Coprime Prime-Cycle Power Isolation Criterion -/

/-- Raising a permutation `g : Equiv.Perm α` to the product of the support cardinalities of all
cycle factors of `g` distinct from a given cycle factor `c ∈ g.cycleFactorsFinset` kills the
complementary factor `g * c⁻¹` and yields the exact power `c ^ m`. -/
theorem pow_prod_erase_cycleFactorsFinset_eq
    {α : Type*} [Fintype α] [DecidableEq α] {g c : Equiv.Perm α}
    (hc : c ∈ g.cycleFactorsFinset) :
    g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card) =
      c ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card) := by
  let m : ℕ := ∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card
  have hdisj : Equiv.Perm.Disjoint (g * c⁻¹) c :=
    Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hkill : (g * c⁻¹) ^ m = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro k hk
    rw [Equiv.Perm.cycleType_def] at hk
    obtain ⟨d, hd_val, rfl⟩ := Multiset.mem_map.mp hk
    have hd_mem : d ∈ (g * c⁻¹).cycleFactorsFinset := Finset.mem_def.mpr hd_val
    rw [Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hc,
      Finset.sdiff_singleton_eq_erase] at hd_mem
    exact Finset.dvd_prod_of_mem (fun x : Equiv.Perm α ↦ x.support.card) hd_mem
  change g ^ m = c ^ m
  calc
    g ^ m = (g * c⁻¹ * c) ^ m := by rw [inv_mul_cancel_right]
    _ = (g * c⁻¹) ^ m * c ^ m := hdisj.commute.mul_pow m
    _ = c ^ m := by rw [hkill, one_mul]

/-- **Coprime cycle-factor power isolation**: if `c ∈ g.cycleFactorsFinset` has length
`c.support.card` coprime to `d.support.card` for every other cycle factor
`d ∈ g.cycleFactorsFinset` (`d ≠ c`), then raising `g` to
`m = ∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card` produces a single cycle `g ^ m` whose
support equals `c.support`. -/
theorem isCycle_pow_of_mem_cycleFactorsFinset_of_coprime
    {α : Type*} [Fintype α] [DecidableEq α] {g c : Equiv.Perm α}
    (hc : c ∈ g.cycleFactorsFinset)
    (hcop : ∀ d ∈ g.cycleFactorsFinset, d ≠ c → Nat.Coprime c.support.card d.support.card) :
    (g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card)).IsCycle ∧
      (g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card)).support = c.support := by
  let m : ℕ := ∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card
  have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hcop_m : Nat.Coprime c.support.card m :=
    Nat.Coprime.prod_right fun d hd ↦
      hcop d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
  have hpow_eq : g ^ m = c ^ m := pow_prod_erase_cycleFactorsFinset_eq hc
  have hcm_cyc : (c ^ m).IsCycle := by
    rw [hc_cyc.pow_iff, hc_cyc.orderOf]
    exact hcop_m.symm
  have hcm_supp : (c ^ m).support = c.support := by
    rw [hc_cyc.support_pow_eq_iff, hc_cyc.orderOf]
    intro hdvd
    have h1 : c.support.card = 1 := Nat.eq_one_of_dvd_coprimes hcop_m dvd_rfl hdvd
    have h2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
    omega
  change (g ^ m).IsCycle ∧ (g ^ m).support = c.support
  rw [hpow_eq]
  exact ⟨hcm_cyc, hcm_supp⟩

/-- Unconditional `2`-pretransitivity from an isolated coprime cycle factor fixing at least `2`
points: if `G ≤ Equiv.Perm α` is primitive, `g ∈ G`, and `c ∈ g.cycleFactorsFinset` has length
`c.support.card + 2 ≤ Fintype.card α` coprime to every other cycle length of `g`, then `G` acts
`2`-pretransitively on `α`. -/
theorem isTwoPretransitive_of_cycleFactor_coprime
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {g c : Equiv.Perm α}
    (hg : g ∈ G) (hc : c ∈ g.cycleFactorsFinset)
    (hlen : c.support.card + 2 ≤ Fintype.card α)
    (hcop : ∀ d ∈ g.cycleFactorsFinset, d ≠ c → Nat.Coprime c.support.card d.support.card) :
    MulAction.IsMultiplyPretransitive G α 2 := by
  obtain ⟨hpow_cyc, hpow_supp⟩ := isCycle_pow_of_mem_cycleFactorsFinset_of_coprime hc hcop
  have hpow_mem : g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card) ∈ G :=
    G.pow_mem hg (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card)
  refine isTwoPretransitive_of_isPreprimitive_isCycle hG hpow_mem hpow_cyc ?_
  rwa [hpow_supp]

/-- **Coprime prime-cycle power isolation theorem** (Wielandt, 1964, Section 13; Jordan, 1873):
if `G ≤ Equiv.Perm α` acts preprimitively on a finite type `α`, `g ∈ G`, and `c` is a cycle factor
of `g` of prime length `p = c.support.card` satisfying `p + 3 ≤ Fintype.card α` and coprime to the
length of every other cycle factor of `g`, then `alternatingGroup α ≤ G`. -/
theorem alternatingGroup_le_of_prime_cycleFactor_coprime
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {g c : Equiv.Perm α}
    (hg : g ∈ G) (hc : c ∈ g.cycleFactorsFinset)
    (hp : c.support.card.Prime) (hlen : c.support.card + 3 ≤ Fintype.card α)
    (hcop : ∀ d ∈ g.cycleFactorsFinset, d ≠ c → Nat.Coprime c.support.card d.support.card) :
    alternatingGroup α ≤ G := by
  obtain ⟨hpow_cyc, hpow_supp⟩ := isCycle_pow_of_mem_cycleFactorsFinset_of_coprime hc hcop
  have hpow_mem : g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card) ∈ G :=
    G.pow_mem hg (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card)
  have hlen_nat : c.support.card + 3 ≤ Nat.card α := by
    rwa [Nat.card_eq_fintype_card]
  have hcard_eq : (g ^ (∏ d ∈ g.cycleFactorsFinset.erase c, d.support.card)).support.card =
      c.support.card := congrArg Finset.card hpow_supp
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    hG hp hlen_nat hpow_cyc hcard_eq hpow_mem

/-- Prime non-divisibility form of the coprime prime-cycle isolation criterion: if `G` is
primitive, `g ∈ G`, and `c ∈ g.cycleFactorsFinset` has prime length `p` with `p + 3 ≤
Fintype.card α` such that `p` divides the length of no other cycle factor `d ≠ c` of `g`, then
`alternatingGroup α ≤ G`. -/
theorem alternatingGroup_le_of_prime_cycleFactor_not_dvd
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPreprimitive G α) {g c : Equiv.Perm α}
    (hg : g ∈ G) (hc : c ∈ g.cycleFactorsFinset)
    (hp : c.support.card.Prime) (hlen : c.support.card + 3 ≤ Fintype.card α)
    (hndvd : ∀ d ∈ g.cycleFactorsFinset, d ≠ c → ¬ c.support.card ∣ d.support.card) :
    alternatingGroup α ≤ G :=
  alternatingGroup_le_of_prime_cycleFactor_coprime hG hg hc hp hlen
    fun d hd hne ↦ hp.coprime_iff_not_dvd.mpr (hndvd d hd hne)

/-! ### 4. Concrete Ground Producers on `Fin 7` -/

/-- The explicit `4`-cycle `(0 1 2 3)` on `Fin 7` (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`, fixing `4, 5, 6`). -/
@[expose] def finSevenFourCycleLeft : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1

/-- Definitional expansion of `finSevenFourCycleLeft` as a product of three transpositions. -/
theorem finSevenFourCycleLeft_def :
    finSevenFourCycleLeft = Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 :=
  rfl

/-- The explicit `4`-cycle `(3 4 5 6)` on `Fin 7` (`3 ↦ 4 ↦ 5 ↦ 6 ↦ 3`, fixing `0, 1, 2`). -/
@[expose] def finSevenFourCycleRight : Equiv.Perm (Fin 7) :=
  Equiv.swap 3 6 * Equiv.swap 3 5 * Equiv.swap 3 4

/-- Definitional expansion of `finSevenFourCycleRight` as a product of three transpositions. -/
theorem finSevenFourCycleRight_def :
    finSevenFourCycleRight = Equiv.swap 3 6 * Equiv.swap 3 5 * Equiv.swap 3 4 :=
  rfl

/-- The commutator `⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆` on `Fin 7`, realizing the
`3`-cycle `4 ↦ 3 ↦ 0 ↦ 4` produced by the single-point overlap `{3}` of the two `4`-cycles. -/
@[expose] def finSevenOverlapCommutator : Equiv.Perm (Fin 7) :=
  ⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆

/-- Definitional equation for `finSevenOverlapCommutator`. -/
theorem finSevenOverlapCommutator_def :
    finSevenOverlapCommutator = ⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆ :=
  rfl

/-- `finSevenFourCycleLeft` maps the overlap point `3` to `0`. -/
@[scoped simp] theorem finSevenFourCycleLeft_apply_three :
    finSevenFourCycleLeft 3 = 0 := by
  decide

/-- `finSevenFourCycleRight` maps the overlap point `3` to `4`. -/
@[scoped simp] theorem finSevenFourCycleRight_apply_three :
    finSevenFourCycleRight 3 = 4 := by
  decide

/-- Support of `finSevenFourCycleLeft` is `{0, 1, 2, 3}`. -/
@[scoped simp] theorem support_finSevenFourCycleLeft :
    finSevenFourCycleLeft.support = {0, 1, 2, 3} := by
  ext x
  fin_cases x <;> decide

/-- Support of `finSevenFourCycleRight` is `{3, 4, 5, 6}`. -/
@[scoped simp] theorem support_finSevenFourCycleRight :
    finSevenFourCycleRight.support = {3, 4, 5, 6} := by
  ext x
  fin_cases x <;> decide

/-- Support of `finSevenOverlapCommutator` is `{0, 3, 4}`. -/
@[scoped simp] theorem support_finSevenOverlapCommutator :
    finSevenOverlapCommutator.support = {0, 3, 4} := by
  ext x
  fin_cases x <;> decide

/-- `finSevenFourCycleLeft` is a cyclic permutation of `Fin 7`. -/
theorem isCycle_finSevenFourCycleLeft : finSevenFourCycleLeft.IsCycle := by
  refine ⟨0, by decide, fun y hy ↦ ?_⟩
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  all_goals exact absurd (by decide) hy

/-- `finSevenFourCycleRight` is a cyclic permutation of `Fin 7`. -/
theorem isCycle_finSevenFourCycleRight : finSevenFourCycleRight.IsCycle := by
  refine ⟨3, by decide, fun y hy ↦ ?_⟩
  fin_cases y
  · exact absurd (by decide) hy
  · exact absurd (by decide) hy
  · exact absurd (by decide) hy
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

/-- The supports of `finSevenFourCycleLeft` and `finSevenFourCycleRight` intersect in the
singleton `{3}`. -/
theorem support_inter_finSevenFourCycles :
    finSevenFourCycleLeft.support ∩ finSevenFourCycleRight.support = {3} := by
  rw [support_finSevenFourCycleLeft, support_finSevenFourCycleRight]
  ext x
  fin_cases x <;> decide

/-- Single-point support overlap cardinality
`(finSevenFourCycleLeft.support ∩ finSevenFourCycleRight.support).card = 1`. -/
theorem card_support_inter_finSevenFourCycles :
    (finSevenFourCycleLeft.support ∩ finSevenFourCycleRight.support).card = 1 := by
  rw [support_inter_finSevenFourCycles, Finset.card_singleton]

/-- The commutator `⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆` is a `3`-cycle on `Fin 7`. -/
theorem isThreeCycle_commutator_finSevenFourCycles :
    (⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆).IsThreeCycle :=
  isThreeCycle_commutator_of_card_inter_eq_one
    isCycle_finSevenFourCycleLeft isCycle_finSevenFourCycleRight
    card_support_inter_finSevenFourCycles

/-- `finSevenOverlapCommutator` is a `3`-cycle on `Fin 7`. -/
theorem isThreeCycle_finSevenOverlapCommutator :
    finSevenOverlapCommutator.IsThreeCycle :=
  isThreeCycle_commutator_finSevenFourCycles

/-- The subgroup of `Equiv.Perm (Fin 7)` generated by `finSevenFourCycleLeft` and
`finSevenFourCycleRight` acts preprimitively on `Fin 7`. -/
theorem isPreprimitive_closure_finSevenFourCycles :
    MulAction.IsPreprimitive
      (Subgroup.closure
        ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7))))
      (Fin 7) := by
  let H : Subgroup (Equiv.Perm (Fin 7)) :=
    Subgroup.closure ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7)))
  have hL : finSevenFourCycleLeft ∈ H := Subgroup.subset_closure (by simp)
  have hR : finSevenFourCycleRight ∈ H := Subgroup.subset_closure (by simp)
  -- Step 1: exhibit explicit words in `H` carrying `0` to every point of `Fin 7`
  have hreach : ∀ y : Fin 7, ∃ g : H, g • (0 : Fin 7) = y := by
    intro y
    fin_cases y
    · exact ⟨1, rfl⟩
    · refine ⟨⟨finSevenFourCycleLeft, hL⟩, ?_⟩
      change finSevenFourCycleLeft 0 = 1
      decide
    · refine ⟨⟨finSevenFourCycleLeft ^ 2, H.pow_mem hL 2⟩, ?_⟩
      change (finSevenFourCycleLeft ^ 2) 0 = 2
      decide
    · refine ⟨⟨finSevenFourCycleLeft ^ 3, H.pow_mem hL 3⟩, ?_⟩
      change (finSevenFourCycleLeft ^ 3) 0 = 3
      decide
    · refine ⟨⟨finSevenFourCycleRight * finSevenFourCycleLeft ^ 3,
          H.mul_mem hR (H.pow_mem hL 3)⟩, ?_⟩
      change (finSevenFourCycleRight * finSevenFourCycleLeft ^ 3) 0 = 4
      decide
    · refine ⟨⟨finSevenFourCycleRight ^ 2 * finSevenFourCycleLeft ^ 3,
          H.mul_mem (H.pow_mem hR 2) (H.pow_mem hL 3)⟩, ?_⟩
      change (finSevenFourCycleRight ^ 2 * finSevenFourCycleLeft ^ 3) 0 = 5
      decide
    · refine ⟨⟨finSevenFourCycleRight ^ 3 * finSevenFourCycleLeft ^ 3,
          H.mul_mem (H.pow_mem hR 3) (H.pow_mem hL 3)⟩, ?_⟩
      change (finSevenFourCycleRight ^ 3 * finSevenFourCycleLeft ^ 3) 0 = 6
      decide
  -- Step 2: deduce transitivity and primitivity from prime degree `7`
  have htrans : MulAction.IsPretransitive H (Fin 7) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨gx, hgx⟩ := hreach x
    obtain ⟨gy, hgy⟩ := hreach y
    exact ⟨gy * gx⁻¹, by simp [mul_smul, ← hgx, hgy]⟩
  have hp7 : Nat.Prime (Nat.card (Fin 7)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  let _ : MulAction.IsPretransitive H (Fin 7) := htrans
  exact MulAction.IsPreprimitive.of_prime_card hp7

/-- The subgroup of `Equiv.Perm (Fin 7)` generated by `finSevenFourCycleLeft` and
`finSevenFourCycleRight` contains `alternatingGroup (Fin 7)`. -/
theorem alternatingGroup_le_closure_finSevenFourCycles :
    alternatingGroup (Fin 7) ≤
      Subgroup.closure
        ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7))) := by
  let H : Subgroup (Equiv.Perm (Fin 7)) :=
    Subgroup.closure ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7)))
  have hL : finSevenFourCycleLeft ∈ H := Subgroup.subset_closure (by simp)
  have hR : finSevenFourCycleRight ∈ H := Subgroup.subset_closure (by simp)
  have hcomm_mem : ⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆ ∈ H := by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hL hR) (H.inv_mem hL)) (H.inv_mem hR)
  exact alternatingGroup_le_of_isThreeCycle_all_card
    isPreprimitive_closure_finSevenFourCycles
    ⟨⁅finSevenFourCycleLeft, finSevenFourCycleRight⁆, hcomm_mem,
      isThreeCycle_commutator_finSevenFourCycles⟩

/-- Because `finSevenFourCycleLeft` is an odd permutation (`4`-cycle), `finSevenFourCycleLeft` and
`finSevenFourCycleRight` generate the full symmetric group `Equiv.Perm (Fin 7)`. -/
theorem closure_finSevenFourCycles_eq_top :
    Subgroup.closure ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7))) =
      ⊤ := by
  let H : Subgroup (Equiv.Perm (Fin 7)) :=
    Subgroup.closure ({finSevenFourCycleLeft, finSevenFourCycleRight} : Set (Equiv.Perm (Fin 7)))
  have halt : alternatingGroup (Fin 7) ≤ H := alternatingGroup_le_closure_finSevenFourCycles
  have hL : finSevenFourCycleLeft ∈ H := Subgroup.subset_closure (by simp)
  have hsignL : Equiv.Perm.sign finSevenFourCycleLeft = -1 := by
    rw [isCycle_finSevenFourCycleLeft.sign, support_finSevenFourCycleLeft]
    decide
  exact eq_top_of_alternatingGroup_le_of_sign_eq_neg_one halt hL hsignL

end PaperLib.GroupTheory.Perm.CycleDoubleTransitivity
