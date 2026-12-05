module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.GroupTheory.Complement.Local

import PaperLib.GroupTheory.Finite.Gaschutz.ComplementConjugacy
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Complement.Containment
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Operator-Invariant Complements and Non-Abelian Splitting Obstructions

Let `G` be a group, let `N ≤ M` be normal subgroups of `G`, and let `A ≤ G` complement `M` in `G`.
This module relates global complements of `N` in `G` to `A`-normalized local complements `K` of `N`
in `M`, establishing both the prime-power operator equivalence (without commutativity of `N` or
finiteness of `G`) and the coprime operator equivalence for abelian `N` (without finiteness of `G`).
We also construct Sambale's order-`48` central quotient `SambaleGroup`, whose normal quaternion
`2`-subgroup of order `8` admits a local complement of order `2` in a subgroup of coprime index `3`
yet admits no global complement, alongside the non-coprime abelian obstruction in
`Multiplicative (ZMod 4)`.

## Main declarations

* `PaperLib.Subgroup.IsLocalComplement.isComplement'_sup`,
  `PaperLib.Subgroup.IsLocalComplement.coe_sup_eq_mul_and_isComplement'_sup`,
  `PaperLib.Subgroup.exists_isComplement'_iff_isLocalComplement_of_isPGroup`,
  `PaperLib.Subgroup.exists_isComplement'_iff_isLocalComplement_of_coprime`: operator-invariant
  complements `K ⊔ A`, and prime-power and coprime operator equivalences.
* `PaperLib.Matrix.SpecialLinearGroup.cayley_hamilton_fin_two`,
  `PaperLib.Matrix.SpecialLinearGroup.orderOf_ne_twelve_zmod_three`,
  `PaperLib.Matrix.SpecialLinearGroup.sq_eq_one_iff_zmod_three`,
  `PaperLib.Matrix.SpecialLinearGroup.quaternionHom`,
  `PaperLib.Matrix.SpecialLinearGroup.quaternionSubgroup`,
  `PaperLib.Matrix.SpecialLinearGroup.quaternionSubgroupMulEquiv`: Cayley–Hamilton order bounds
  and the normal quaternion Sylow `2`-subgroup of `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.
* `PaperLib.Subgroup.sambaleCentralSubgroup`, `PaperLib.Subgroup.SambaleGroup`,
  `PaperLib.Subgroup.sambaleInlHom`, `PaperLib.Subgroup.sambaleNormalSubgroup`,
  `PaperLib.Subgroup.sambaleNormalSubgroupMulEquiv`, `PaperLib.Subgroup.sambaleAmbientSubgroup`,
  `PaperLib.Subgroup.sambaleLocalComplement`,
  `PaperLib.Subgroup.isLocalComplement_sambaleLocalComplement`,
  `PaperLib.Subgroup.not_exists_isComplement'_sambaleNormalSubgroup`,
  `PaperLib.Subgroup.sambaleGroup_nonabelian_splitting_obstruction`,
  `PaperLib.Subgroup.isLocalComplement_and_not_isComplement'_zpowers_zmod_four`: Sambale's
  non-abelian counterexample and the non-coprime abelian obstruction in `Multiplicative (ZMod 4)`.
-/

public section

open scoped Pointwise IsMulCommutative

/-! ### Operator-invariant complements in semidirect decompositions -/

namespace PaperLib.Subgroup

open _root_.Subgroup

private lemma orderOf_eq_two_of_sq {G : Type*} [Group G] {g : G} (hsq : g ^ 2 = 1) (hne : g ≠ 1) :
    orderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩; exact orderOf_eq_prime hsq hne

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {g x : G} (hsq : g ^ 2 = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ one_mem _) (fun hg ↦ hg ▸ mem_zpowers _)⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  rw [(Int.mul_ediv_add_emod k 2).symm, zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul]
  exact (Int.emod_two_eq_zero_or_one k).imp (fun h0 ↦ by rw [h0, zpow_zero])
    (fun h1 ↦ by rw [h1, zpow_one])

private lemma isLocalComplement_of_disjoint_and_card_mul {G : Type*} [Group G]
    {N K H : Subgroup G} [(N.subgroupOf H).Normal] [Finite H] (hNH : N ≤ H) (hKH : K ≤ H)
    (hdisj : Disjoint N K) (hcard : Nat.card N * Nat.card K = Nat.card H) :
    N.IsLocalComplement K H := by
  refine (isLocalComplement_iff_isComplement'_subgroupOf hNH hKH).mpr ?_
  have hdisj_sub : Disjoint (N.subgroupOf H) (K.subgroupOf H) := by
    rw [disjoint_iff] at hdisj ⊢
    rw [subgroupOf, subgroupOf, ← comap_inf, hdisj, comap_subtype, bot_subgroupOf]
  refine isComplement'_of_card_mul_and_disjoint ?_ hdisj_sub
  rwa [Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe hKH).toEquiv]

section OperatorInvariant

variable {G : Type*} [Group G]

private lemma le_normalizer_inf_of_le_of_normal {M A D : Subgroup G} [M.Normal] (hAD : A ≤ D) :
    A ≤ normalizer (D ⊓ M : Subgroup G) :=
  le_normalizer_iff.mpr fun a ha x hx ↦
    ⟨(mem_normalizer_iff.mp (le_normalizer (hAD ha)) x).mp hx.1, ‹M.Normal›.conj_mem x hx.2 a⟩

/-- If `A` complements `M` in `G`, `K` is a local complement of the normal subgroup `N` in `M`, and
`A` normalizes `K`, then `K ⊔ A` is a global complement of `N` in `G`. -/
theorem IsLocalComplement.isComplement'_sup {N M A K : Subgroup G} [N.Normal]
    (hKM : N.IsLocalComplement K M) (hMA : M.IsComplement' A) (hAK : A ≤ normalizer K) :
    N.IsComplement' (K ⊔ A) := by
  refine isLocalComplement_top_iff.mp ⟨eq_bot_iff.mpr fun x ⟨hxN, hxKA⟩ ↦ ?_, ?_⟩
  · obtain ⟨k, hk, a, ha, rfl⟩ := (mem_sup_of_right_le_normalizer_left hAK).mp hxKA
    have haM : a ∈ M := by
      simpa only [inv_mul_cancel_left] using
        M.mul_mem (M.inv_mem (hKM.right_le hk)) (hKM.left_le hxN)
    rw [hMA.disjoint.le_bot ⟨haM, ha⟩, mul_one] at hxN ⊢
    exact hKM.disjoint.le_bot ⟨hxN, hk⟩
  · rw [← sup_assoc, hKM.sup_eq, hMA.sup_eq_top]

/-- Elementwise conjugation form of operator-invariant complementation: if `M.IsComplement' A`,
`N.IsLocalComplement K M` with `[N.Normal]`, and `a * k * a⁻¹ ∈ K` for all `a ∈ A` and `k ∈ K`,
then `K ⊔ A` has carrier `(K : Set G) * (A : Set G)` and complements `N` in `G`. -/
theorem IsLocalComplement.coe_sup_eq_mul_and_isComplement'_sup {N M A K : Subgroup G} [N.Normal]
    (hKM : N.IsLocalComplement K M) (hMA : M.IsComplement' A)
    (hAK : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ ∈ K) :
    ((K ⊔ A : Subgroup G) : Set G) = (K : Set G) * (A : Set G) ∧ N.IsComplement' (K ⊔ A) :=
  have hAK' : A ≤ normalizer K := le_normalizer_iff.mpr hAK
  ⟨coe_mul_of_right_le_normalizer_left K A hAK', IsLocalComplement.isComplement'_sup hKM hMA hAK'⟩

/-- **Prime-power operator equivalence for complements.** Let `N ≤ M` be normal subgroups of a
group `G`, let `A` complement `M` in `G`, and let `p` be a prime such that `A` is a `p`-group and
`¬ p ∣ Nat.card N`. Then `N` admits a global complement in `G` if and only if `N` admits a local
complement `K` in `M` normalized by `A`, without commutativity of `N` or finiteness of `G`. -/
theorem exists_isComplement'_iff_isLocalComplement_of_isPGroup {N M A : Subgroup G}
    [N.Normal] [M.Normal] (hMA : M.IsComplement' A) (hNM : N ≤ M) {p : ℕ} [Fact p.Prime]
    (hAp : IsPGroup p A) (hpN : ¬ p ∣ Nat.card N) :
    (∃ D : Subgroup G, N.IsComplement' D) ↔
      ∃ K : Subgroup G, N.IsLocalComplement K M ∧ A ≤ normalizer K := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_,
    fun ⟨K, hKM, hAK⟩ ↦ ⟨K ⊔ A, IsLocalComplement.isComplement'_sup hKM hMA hAK⟩⟩
  obtain ⟨D', hD', hAD'⟩ := hD.exists_isComplement'_and_le_of_not_dvd_card hAp hpN
  exact ⟨D' ⊓ M, hD'.isLocalComplement_inf hNM, le_normalizer_inf_of_le_of_normal hAD'⟩

/-- **Coprime operator equivalence for complements of abelian normal subgroups.** Let `N ≤ M` be
normal subgroups of a group `G` with `N` abelian, let `A` complement `M` in `G`, and assume
`Nat.Coprime (Nat.card A) (Nat.card N)`. Then `N` admits a global complement in `G` if and only if
`N` admits a local complement `K` in `M` normalized by `A`, without finiteness of `G`. -/
theorem exists_isComplement'_iff_isLocalComplement_of_coprime {N M A : Subgroup G}
    [N.Normal] [M.Normal] [IsMulCommutative N] (hMA : M.IsComplement' A) (hNM : N ≤ M)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card N)) :
    (∃ D : Subgroup G, N.IsComplement' D) ↔
      ∃ K : Subgroup G, N.IsLocalComplement K M ∧ A ≤ normalizer K := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_,
    fun ⟨K, hKM, hAK⟩ ↦ ⟨K ⊔ A, IsLocalComplement.isComplement'_sup hKM hMA hAK⟩⟩
  let L : Subgroup G := N ⊔ A
  have hNL : N ≤ L := le_sup_left
  have hAL : A ≤ L := le_sup_right
  have hNA_bot : N ⊓ A = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right A hNM).trans (disjoint_iff.mp hMA.disjoint).le)
  have h₁ : (N.subgroupOf L).IsComplement' (A.subgroupOf L) :=
    IsLocalComplement.isComplement'_subgroupOf ⟨hNA_bot, rfl⟩
  have h₂ : (N.subgroupOf L).IsComplement' ((D ⊓ L).subgroupOf L) :=
    (hD.isLocalComplement_inf hNL).isComplement'_subgroupOf
  have : IsMulCommutative (N.subgroupOf L) :=
    ⟨⟨fun x y ↦ (subgroupOfEquivOfLe hNL).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hcopL : Nat.Coprime (N.subgroupOf L).index (Nat.card (N.subgroupOf L)) := by
    rwa [h₁.symm.index_eq_card, Nat.card_congr (subgroupOfEquivOfLe hAL).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hNL).toEquiv]
  obtain ⟨nL, hnL⟩ := IsComplement'.exists_mem_conjAct_smul_eq_of_coprime h₂ h₁ hcopL
  let n : G := ((nL : L) : G)
  have hAD' : A ≤ ConjAct.toConjAct n • D := fun a ha ↦ by
    have haL : (⟨a, hAL ha⟩ : L) ∈ A.subgroupOf L := ha
    rw [← hnL, mem_conjAct_smul_iff] at haL
    exact mem_conjAct_smul_iff.mpr haL.1
  exact ⟨(ConjAct.toConjAct n • D) ⊓ M, (IsComplement'.conjAct_smul hD n).isLocalComplement_inf hNM,
    le_normalizer_inf_of_le_of_normal hAD'⟩

end OperatorInvariant

section OperatorWitness

private lemma card_prod_bot {G H : Type*} [Group G] [Group H] (S : Subgroup G) :
    Nat.card (S.prod (⊥ : Subgroup H)) = Nat.card S := by
  rw [Nat.card_congr (prodEquiv S (⊥ : Subgroup H)).toEquiv, Nat.card_prod, card_bot, mul_one]

private lemma isLocalComplement_of_cards_three_two_six {G : Type*} [Group G] [Finite G]
    {N K M : Subgroup G} [N.Normal] (hNM : N ≤ M) (hKM : K ≤ M) (hN : Nat.card N = 3)
    (hK : Nat.card K = 2) (hM : Nat.card M = 6) : N.IsLocalComplement K M := by
  refine isLocalComplement_of_disjoint_and_card_mul hNM hKM (disjoint_iff.mpr (eq_bot_iff.mpr ?_))
    (by rw [hN, hK, hM])
  intro x ⟨hxN, hxK⟩
  have hx3 : x ^ 3 = 1 := congrArg Subtype.val
    (by simpa only [hN] using (pow_card_eq_one' (x := (⟨x, hxN⟩ : N))))
  have hx2 : x ^ 2 = 1 := congrArg Subtype.val
    (by simpa only [hK] using (pow_card_eq_one' (x := (⟨x, hxK⟩ : K))))
  exact (by group : x = x ^ 3 * (x ^ 2)⁻¹).trans (by rw [hx3, hx2]; simp)

/-- **Active nontrivial witness for operator-invariant complements.** In
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)` of order `12`, `N = alternatingGroup (Fin 3) × ⊥`,
`M = ⊤ × ⊥`, and `A = zpowers (swap 0 1, ofAdd 1)` satisfy `⊥ < N < M < ⊤`, `A ≠ ⊥`, `IsPGroup 2 A`,
`¬ 2 ∣ Nat.card N`, and `Nat.Coprime (Nat.card A) (Nat.card N)`; `K = zpowers (swap 0 1) × ⊥` is
normalized by `A` (giving global complement `K ⊔ A`), whereas `K' = zpowers (swap 0 2) × ⊥` is not.
-/
private theorem exists_perm_fin_three_prod_isLocalComplement_witness :
    ∃ (N M A K K' : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))),
      N.Normal ∧ M.Normal ∧ IsMulCommutative N ∧
      N ≠ ⊥ ∧ N < M ∧ M < ⊤ ∧ A ≠ ⊥ ∧ K ≠ ⊥ ∧
      M.IsComplement' A ∧ IsPGroup 2 A ∧ ¬ 2 ∣ Nat.card N ∧
      Nat.Coprime (Nat.card A) (Nat.card N) ∧
      N.IsLocalComplement K M ∧ A ≤ normalizer K ∧ N.IsComplement' (K ⊔ A) ∧
      N.IsLocalComplement K' M ∧ ¬ A ≤ normalizer K' := by
  let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)
  let N : Subgroup G := (alternatingGroup (Fin 3)).prod ⊥
  let M : Subgroup G := (⊤ : Subgroup (Equiv.Perm (Fin 3))).prod ⊥
  let a₀ : G := (Equiv.swap (0 : Fin 3) 1, Multiplicative.ofAdd 1)
  let A : Subgroup G := zpowers a₀
  let K : Subgroup G := (zpowers (Equiv.swap (0 : Fin 3) 1)).prod ⊥
  let K' : Subgroup G := (zpowers (Equiv.swap (0 : Fin 3) 2)).prod ⊥
  have hN_card : Nat.card N = 3 := by rw [card_prod_bot, Nat.card_eq_fintype_card]; decide
  have : IsCyclic N := isCyclic_of_prime_card hN_card
  have hM_card : Nat.card M = 6 := by rw [card_prod_bot, card_top, Nat.card_eq_fintype_card]; decide
  have ha₀_sq : a₀ ^ 2 = 1 := by decide
  have hA_card : Nat.card A = 2 :=
    (Nat.card_zpowers a₀).trans (orderOf_eq_two_of_sq ha₀_sq (by decide))
  have hG_card : Nat.card G = 12 := by dsimp only [G]; rw [Nat.card_eq_fintype_card]; decide
  have hMA_disj : Disjoint M A := disjoint_iff.mpr <| eq_bot_iff.mpr fun x ⟨hxM, hxA⟩ ↦ by
    rcases (mem_zpowers_iff_of_sq_eq_one ha₀_sq).mp hxA with rfl | rfl
    · rfl
    · exact absurd (mem_bot.mp hxM.2 : Multiplicative.ofAdd (1 : ZMod 2) = 1) (by decide)
  have hMA : M.IsComplement' A :=
    isComplement'_of_card_mul_and_disjoint (by rw [hM_card, hA_card, hG_card]) hMA_disj
  have hAp : IsPGroup 2 A := IsPGroup.of_card (n := 1) (by rw [hA_card, pow_one])
  have hK_card : Nat.card K = 2 := by
    rw [card_prod_bot, Nat.card_zpowers, orderOf_eq_two_of_sq (by decide) (by decide)]
  have hK'_card : Nat.card K' = 2 := by
    rw [card_prod_bot, Nat.card_zpowers, orderOf_eq_two_of_sq (by decide) (by decide)]
  have hNM : N ≤ M := prod_mono le_top le_rfl
  have hKM : N.IsLocalComplement K M :=
    isLocalComplement_of_cards_three_two_six hNM (prod_mono le_top le_rfl) hN_card hK_card hM_card
  have hK'M : N.IsLocalComplement K' M :=
    isLocalComplement_of_cards_three_two_six hNM (prod_mono le_top le_rfl) hN_card hK'_card hM_card
  have hAK : A ≤ normalizer K := le_normalizer_iff.mpr fun a ha k hk ↦ by
    obtain ⟨r, rfl⟩ := mem_zpowers_iff.mp ha
    have hcomm0 : Commute a₀ k := by
      have hk1 := (mem_zpowers_iff_of_sq_eq_one
        (by decide : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1)).mp hk.1
      have hk2 : k.2 = 1 := mem_bot.mp hk.2
      rcases k with ⟨k1, k2⟩
      dsimp only at hk1 hk2; subst hk2
      rcases hk1 with rfl | rfl <;> exact show a₀ * _ = _ * a₀ by decide
    rwa [(hcomm0.zpow_left r).eq, mul_inv_cancel_right]
  have hnot_AK' : ¬ A ≤ normalizer K' := fun hle ↦ by
    have hmem := (le_normalizer_iff.mp hle) a₀ (mem_zpowers a₀) (Equiv.swap 0 2, 1)
      ⟨mem_zpowers _, rfl⟩
    exact ((mem_zpowers_iff_of_sq_eq_one (by decide : (Equiv.swap (0 : Fin 3) 2) ^ 2 = 1)).mp
      hmem.1).elim (fun h1 ↦ absurd h1 (by decide)) (fun h2 ↦ absurd h2 (by decide))
  exact ⟨N, M, A, K, K', inferInstance, inferInstance, inferInstance,
    fun h ↦ by rw [h, card_bot] at hN_card; omega,
    lt_of_le_of_ne hNM fun h ↦ by rw [h] at hN_card; omega,
    lt_of_le_of_ne le_top fun h ↦ by rw [h, card_top, hG_card] at hM_card; omega,
    fun h ↦ by rw [h, card_bot] at hA_card; omega,
    fun h ↦ by rw [h, card_bot] at hK_card; omega,
    hMA, hAp, by rw [hN_card]; decide, by rw [hA_card, hN_card]; decide, hKM, hAK,
    IsLocalComplement.isComplement'_sup hKM hMA hAK, hK'M, hnot_AK'⟩

end OperatorWitness

end PaperLib.Subgroup

/-! ### Quaternion Sylow `2`-subgroup and element orders of `SL(2, ZMod 3)` -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

local notation "SL2𝔽3" => _root_.Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private lemma zmod_three_eq_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1 := by decide

/-- **Cayley–Hamilton identity for `SL(2, R)`.** Every `2 × 2` matrix `g` of determinant `1` over a
commutative ring `R` satisfies `g ^ 2 - g.trace • g + 1 = 0`. -/
theorem cayley_hamilton_fin_two {R : Type*} [CommRing R] (g : SpecialLinearGroup (Fin 2) R) :
    (g : Matrix (Fin 2) (Fin 2) R) ^ 2 -
      (g : Matrix (Fin 2) (Fin 2) R).trace • (g : Matrix (Fin 2) (Fin 2) R) + 1 = 0 := by
  have hdet := fin_two_mul_sub_mul_eq_one g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.sub_apply, sq,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.zero_apply]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sq_eq_neg_one_or_cube_eq_zmod_three (g : SL2𝔽3) :
    g ^ 2 = -1 ∨ g ^ 3 = -1 ∨ g ^ 3 = 1 := by
  have hch := cayley_hamilton_fin_two g
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := g
  change M ^ 2 - M.trace • M + 1 = 0 at hch
  rcases zmod_three_eq_cases M.trace with ht | ht | ht
  · left; rw [ht, zero_smul, sub_zero] at hch
    exact Subtype.ext (by simpa only [M, coe_pow, coe_neg, coe_one] using
      eq_neg_of_add_eq_zero_left hch)
  · right; left; rw [ht, one_smul] at hch
    have hp : M ^ 3 + 1 = 0 := (by noncomm_ring : M ^ 3 + 1 = (M + 1) * (M ^ 2 - M + 1)).trans
      (by rw [hch, mul_zero])
    exact Subtype.ext (by simpa only [M, coe_pow, coe_neg, coe_one] using
      eq_neg_of_add_eq_zero_left hp)
  · right; right; rw [ht, neg_one_smul, sub_neg_eq_add] at hch
    have hp : M ^ 3 - 1 = 0 := (by noncomm_ring : M ^ 3 - 1 = (M - 1) * (M ^ 2 + M + 1)).trans
      (by rw [hch, mul_zero])
    exact Subtype.ext (by simpa only [M, coe_pow, coe_one] using sub_eq_zero.mp hp)

/-- Every element of `SL(2, ZMod 3)` has order dividing `4` or `6`. -/
theorem pow_four_eq_one_or_pow_six_eq_one_zmod_three (g : SL2𝔽3) : g ^ 4 = 1 ∨ g ^ 6 = 1 := by
  rcases sq_eq_neg_one_or_cube_eq_zmod_three g with h2 | h3 | h3
  · left; exact (by group : g ^ 4 = (g ^ 2) ^ 2).trans (by rw [h2]; simp)
  · right; exact (by group : g ^ 6 = (g ^ 3) ^ 2).trans (by rw [h3]; simp)
  · right; exact (by group : g ^ 6 = (g ^ 3) ^ 2).trans (by rw [h3, one_pow])

/-- No element of `SL(2, ZMod 3)` has multiplicative order `12`. -/
theorem orderOf_ne_twelve_zmod_three (g : SL2𝔽3) : orderOf g ≠ 12 := fun h12 ↦ by
  rcases pow_four_eq_one_or_pow_six_eq_one_zmod_three g with h4 | h6
  · have hd := orderOf_dvd_of_pow_eq_one h4; rw [h12] at hd; exact absurd hd (by decide)
  · have hd := orderOf_dvd_of_pow_eq_one h6; rw [h12] at hd; exact absurd hd (by decide)

/-- In `SL(2, ZMod 3)`, `-1` is the unique element of order `2`: `g ^ 2 = 1 ↔ g = 1 ∨ g = -1`. -/
theorem sq_eq_one_iff_zmod_three {g : SL2𝔽3} : g ^ 2 = 1 ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun hsq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases sq_eq_neg_one_or_cube_eq_zmod_three g with h2 | h3 | h3
  · exact absurd (hsq.symm.trans h2) (by decide)
  · right; exact (by group : g = g ^ 3 * (g ^ 2)⁻¹).trans (by rw [h3, hsq]; simp)
  · left; exact (by group : g = g ^ 3 * (g ^ 2)⁻¹).trans (by rw [h3, hsq]; simp)

private lemma card_sl_two_zmod_three : Nat.card SL2𝔽3 = 24 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Matrix.card_SL_field 2, ZMod.card 3, Fin.prod_univ_two]; decide

/-- The standard order-`4` rotation matrix `[0, -1; 1, 0]` in `SL(2, ZMod 3)`. -/
def quaternionGenJ : SL2𝔽3 :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0), by decide⟩

/-- Definitional unfolding of `quaternionGenJ`. -/
theorem quaternionGenJ_def :
    quaternionGenJ = ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0), by decide⟩ := by rfl

/-- Matrix entry formula for `quaternionGenJ`. -/
@[simp, grind =]
theorem quaternionGenJ_apply (i j : Fin 2) :
    quaternionGenJ i j =
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0) := by rfl

/-- The generator `quaternionGenJ` satisfies $J^2 = -I$. -/
@[simp, grind =]
theorem quaternionGenJ_sq : quaternionGenJ ^ 2 = -1 := by decide

/-- The trace-zero order-`4` matrix `[1, 1; 1, -1]` in `SL(2, ZMod 3)`. -/
def quaternionGenK : SL2𝔽3 :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else (if j = 0 then 1 else -1), by decide⟩

/-- Definitional unfolding of `quaternionGenK`. -/
theorem quaternionGenK_def :
    quaternionGenK =
      ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else (if j = 0 then 1 else -1), by decide⟩ :=
  by rfl

/-- Matrix entry formula for `quaternionGenK`. -/
@[simp, grind =]
theorem quaternionGenK_apply (i j : Fin 2) :
    quaternionGenK i j = if i = 0 then 1 else (if j = 0 then 1 else -1) := by rfl

/-- The generator `quaternionGenK` satisfies $K^2 = -I$. -/
@[simp, grind =]
theorem quaternionGenK_sq : quaternionGenK ^ 2 = -1 := by decide

/-- Canonical injective homomorphism `QuaternionGroup 2 →* SL(2, ZMod 3)` sending `a i` to
`quaternionGenJ ^ i.val` and `xa i` to `quaternionGenK * quaternionGenJ ^ i.val`. -/
def quaternionHom : QuaternionGroup 2 →* SL2𝔽3 where
  toFun
    | QuaternionGroup.a i => quaternionGenJ ^ i.val
    | QuaternionGroup.xa i => quaternionGenK * quaternionGenJ ^ i.val
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

/-- Definitional unfolding of `quaternionHom`. -/
theorem quaternionHom_def (q : QuaternionGroup 2) :
    quaternionHom q = match q with
      | QuaternionGroup.a i => quaternionGenJ ^ i.val
      | QuaternionGroup.xa i => quaternionGenK * quaternionGenJ ^ i.val := by rfl

/-- Evaluation of `quaternionHom` on rotation elements `QuaternionGroup.a i`. -/
@[simp, grind =]
theorem quaternionHom_a (i : ZMod 4) :
    quaternionHom (QuaternionGroup.a i) = quaternionGenJ ^ i.val := by rfl

/-- Evaluation of `quaternionHom` on reflection elements `QuaternionGroup.xa i`. -/
@[simp, grind =]
theorem quaternionHom_xa (i : ZMod 4) :
    quaternionHom (QuaternionGroup.xa i) = quaternionGenK * quaternionGenJ ^ i.val := by rfl

/-- The homomorphism `quaternionHom : QuaternionGroup 2 →* SL(2, ZMod 3)` is injective. -/
theorem quaternionHom_injective : Function.Injective quaternionHom := by
  rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h (by decide)

/-- The unique Sylow `2`-subgroup of `SL(2, ZMod 3)`, realized as the range of `quaternionHom`. -/
def quaternionSubgroup : Subgroup SL2𝔽3 := quaternionHom.range

/-- Definitional unfolding of `quaternionSubgroup`. -/
theorem quaternionSubgroup_def : quaternionSubgroup = quaternionHom.range := by rfl

/-- Every value of `quaternionHom` belongs to `quaternionSubgroup`. -/
theorem quaternionHom_mem_quaternionSubgroup (q : QuaternionGroup 2) :
    quaternionHom q ∈ quaternionSubgroup := ⟨q, rfl⟩

private def toQuaternionAux (A : SL2𝔽3) : QuaternionGroup 2 :=
  if A 1 1 = A 0 0 then
    if A 0 0 = 1 then .a 0 else if A 0 0 = 2 then .a 2 else if A 1 0 = 1 then .a 1 else .a 3
  else if A 0 0 = 1 then (if A 0 1 = 1 then .xa 0 else .xa 1)
  else (if A 0 1 = 2 then .xa 2 else .xa 3)

private lemma toQuaternionAux_quaternionHom (q : QuaternionGroup 2) :
    toQuaternionAux (quaternionHom q) = q := by rcases q with i | i <;> fin_cases i <;> decide

private lemma trace_eq_zero_of_sq_eq_neg_one {g : SL2𝔽3} (hg2 : g ^ 2 = -1) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace = 0 := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := g
  have hch : -1 - M.trace • M + 1 = 0 := by
    have h0 := cayley_hamilton_fin_two g
    have hM2 : M ^ 2 = -1 := by
      simpa only [M, coe_pow, coe_neg, coe_one] using congrArg Subtype.val hg2
    rwa [hM2] at h0
  rcases zmod_three_eq_cases M.trace with h0 | h1 | h2
  · exact h0
  · rw [h1, one_smul] at hch
    exact absurd ((by abel : M = -(-1 - M + 1)).trans (by rw [hch, neg_zero])) (coe_ne_zero g)
  · rw [h2, neg_one_smul, sub_neg_eq_add] at hch
    exact absurd ((by abel : M = -1 + M + 1).trans hch) (coe_ne_zero g)

private def qOfTraceZeroEntries (a b : ZMod 3) : QuaternionGroup 2 :=
  if a = 0 then (if b = 1 then QuaternionGroup.a 3 else QuaternionGroup.a 1)
  else if a = 1 then (if b = 1 then QuaternionGroup.xa 0 else QuaternionGroup.xa 1)
  else (if b = 1 then QuaternionGroup.xa 3 else QuaternionGroup.xa 2)

private lemma quaternionHom_qOfTraceZeroEntries :
    ∀ a b c d : ZMod 3, a + d = 0 → a * d - b * c = 1 →
      quaternionHom (qOfTraceZeroEntries a b) 0 0 = a ∧
        quaternionHom (qOfTraceZeroEntries a b) 0 1 = b ∧
        quaternionHom (qOfTraceZeroEntries a b) 1 0 = c ∧
        quaternionHom (qOfTraceZeroEntries a b) 1 1 = d := by decide

/-- An element of `SL(2, ZMod 3)` lies in `quaternionSubgroup` if and only if $g^4 = 1$. -/
@[simp, grind =]
theorem mem_quaternionSubgroup_iff {g : SL2𝔽3} : g ∈ quaternionSubgroup ↔ g ^ 4 = 1 := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ by rcases q with i | i <;> fin_cases i <;> decide, fun hg4 ↦ ?_⟩
  rcases sq_eq_neg_one_or_cube_eq_zmod_three g with hg2 | hg3 | hg3
  · have htr : g 0 0 + g 1 1 = 0 := by
      simpa only [Matrix.trace_fin_two] using trace_eq_zero_of_sq_eq_neg_one hg2
    obtain ⟨h00, h01, h10, h11⟩ := quaternionHom_qOfTraceZeroEntries
      (g 0 0) (g 0 1) (g 1 0) (g 1 1) htr (fin_two_mul_sub_mul_eq_one g)
    refine ⟨qOfTraceZeroEntries (g 0 0) (g 0 1), ?_⟩
    ext i j; fin_cases i <;> fin_cases j; exacts [h00, h01, h10, h11]
  · have hg : g = -1 := (by group : g = g ^ 4 * (g ^ 3)⁻¹).trans (by rw [hg4, hg3]; simp)
    exact hg ▸ ⟨QuaternionGroup.a 2, by decide⟩
  · have hg : g = 1 := (by group : g = g ^ 4 * (g ^ 3)⁻¹).trans (by rw [hg4, hg3]; simp)
    exact hg ▸ one_mem _

/-- The quaternion Sylow `2`-subgroup `quaternionSubgroup` is normal in `SL(2, ZMod 3)`. -/
instance instNormalQuaternionSubgroup : quaternionSubgroup.Normal where
  conj_mem x hx g := by
    rw [mem_quaternionSubgroup_iff] at hx ⊢
    exact ((map_pow (MulAut.conj g) x 4).symm).trans (by rw [hx, map_one])

/-- The subgroup `quaternionSubgroup` is a `2`-group. -/
theorem isPGroup_two_quaternionSubgroup : IsPGroup 2 quaternionSubgroup := fun x ↦
  ⟨2, Subtype.ext (mem_quaternionSubgroup_iff.mp x.2)⟩

/-- Explicit computable multiplicative isomorphism `quaternionSubgroup ≃* QuaternionGroup 2`. -/
def quaternionSubgroupMulEquiv : quaternionSubgroup ≃* QuaternionGroup 2 where
  toFun x := toQuaternionAux x.1
  invFun q := ⟨quaternionHom q, quaternionHom_mem_quaternionSubgroup q⟩
  left_inv x := by
    obtain ⟨q, hq⟩ := x.2
    exact Subtype.ext (by
      change quaternionHom (toQuaternionAux x.1) = x.1; rw [← hq, toQuaternionAux_quaternionHom])
  right_inv := toQuaternionAux_quaternionHom
  map_mul' x y := by
    obtain ⟨qx, hqx⟩ := x.2
    obtain ⟨qy, hqy⟩ := y.2
    have hxy : (↑(x * y) : SL2𝔽3) = quaternionHom (qx * qy) := by
      rw [Subgroup.coe_mul, ← hqx, ← hqy, map_mul]
    exact (congrArg toQuaternionAux hxy).trans <| (toQuaternionAux_quaternionHom (qx * qy)).trans <|
      congrArg₂ (· * ·) (hqx ▸ toQuaternionAux_quaternionHom qx).symm
        (hqy ▸ toQuaternionAux_quaternionHom qy).symm

/-- Defining inverse relation of `quaternionSubgroupMulEquiv` along `quaternionHom`. -/
theorem quaternionSubgroupMulEquiv_def (x : quaternionSubgroup) :
    quaternionHom (quaternionSubgroupMulEquiv x) = x.1 :=
  congrArg Subtype.val (quaternionSubgroupMulEquiv.symm_apply_apply x)

/-- Underlying matrix of `quaternionSubgroupMulEquiv.symm q`. -/
@[simp, grind =]
theorem coe_quaternionSubgroupMulEquiv_symm_apply (q : QuaternionGroup 2) :
    (quaternionSubgroupMulEquiv.symm q : SL2𝔽3) = quaternionHom q := by rfl

/-- Applying `quaternionSubgroupMulEquiv` to `quaternionHom q` recovers `q`. -/
@[simp, grind =]
theorem quaternionSubgroupMulEquiv_apply_quaternionHom (q : QuaternionGroup 2) :
    quaternionSubgroupMulEquiv ⟨quaternionHom q, quaternionHom_mem_quaternionSubgroup q⟩ = q :=
  toQuaternionAux_quaternionHom q

/-- The quaternion Sylow `2`-subgroup of `SL(2, ZMod 3)` has order `8`. -/
theorem card_quaternionSubgroup : Nat.card quaternionSubgroup = 8 := by
  rw [Nat.card_congr quaternionSubgroupMulEquiv.toEquiv, Nat.card_eq_fintype_card,
    QuaternionGroup.card]

/-- The subgroup `quaternionSubgroup` of `SL(2, ZMod 3)` is non-abelian. -/
theorem not_isMulCommutative_quaternionSubgroup : ¬ IsMulCommutative quaternionSubgroup := by
  intro hcomm
  have h1 := congrArg Subtype.val (mul_comm
    (⟨quaternionGenJ, ⟨QuaternionGroup.a 1, by decide⟩⟩ : quaternionSubgroup)
    ⟨quaternionGenK, ⟨QuaternionGroup.xa 0, by decide⟩⟩)
  simp only [Subgroup.coe_mul] at h1; exact absurd h1 (by decide)

end PaperLib.Matrix.SpecialLinearGroup

/-! ### Sambale's non-abelian counterexample and coprimality sharpness -/

namespace PaperLib.Subgroup

open _root_.Subgroup PaperLib.Matrix.SpecialLinearGroup

local notation "SL2𝔽3" => _root_.Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
local notation "C4" => Multiplicative (ZMod 4)

/-- Central order-`2` subgroup `Z₀ = ⟨(-1, ofAdd 2)⟩` in `SL(2, ZMod 3) × Multiplicative (ZMod 4)`.
-/
def sambaleCentralSubgroup : Subgroup (SL2𝔽3 × C4) :=
  zpowers (-1, Multiplicative.ofAdd (2 : ZMod 4))

/-- Definitional unfolding of `sambaleCentralSubgroup`. -/
theorem sambaleCentralSubgroup_def :
    sambaleCentralSubgroup = zpowers (-1, Multiplicative.ofAdd (2 : ZMod 4)) := by rfl

/-- `sambaleCentralSubgroup` lies in the center of `SL(2, ZMod 3) × Multiplicative (ZMod 4)`. -/
theorem sambaleCentralSubgroup_le_center : sambaleCentralSubgroup ≤ center (SL2𝔽3 × C4) := by
  rw [sambaleCentralSubgroup_def, zpowers_le, mem_center_iff]
  rintro ⟨A, y⟩
  exact Prod.ext (by change A * -1 = -1 * A; rw [mul_neg_one, neg_one_mul]) (mul_comm y _)

/-- `sambaleCentralSubgroup` is normal in `SL(2, ZMod 3) × Multiplicative (ZMod 4)`. -/
instance instNormalSambaleCentralSubgroup : sambaleCentralSubgroup.Normal :=
  normal_of_le_center sambaleCentralSubgroup_le_center

private lemma sambaleCentralGen_sq :
    ((-1, Multiplicative.ofAdd (2 : ZMod 4)) : SL2𝔽3 × C4) ^ 2 = 1 := Prod.ext (by simp) (by decide)

/-- `sambaleCentralSubgroup` has order `2`. -/
theorem card_sambaleCentralSubgroup : Nat.card sambaleCentralSubgroup = 2 := by
  rw [sambaleCentralSubgroup_def, Nat.card_zpowers,
    orderOf_eq_two_of_sq sambaleCentralGen_sq (by decide)]

/-- Explicit two-element membership criterion for `sambaleCentralSubgroup`. -/
@[simp, grind =]
theorem mem_sambaleCentralSubgroup_iff {x : SL2𝔽3 × C4} :
    x ∈ sambaleCentralSubgroup ↔ x = 1 ∨ x = (-1, Multiplicative.ofAdd (2 : ZMod 4)) :=
  mem_zpowers_iff_of_sq_eq_one sambaleCentralGen_sq

/-- **Sambale's central quotient group** `(SL(2, ZMod 3) × Multiplicative (ZMod 4)) ⧸ Z₀` of order
`48`. -/
abbrev SambaleGroup : Type := (SL2𝔽3 × C4) ⧸ sambaleCentralSubgroup

private lemma card_multiplicative_zmod_four : Nat.card C4 = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 4]

/-- Sambale's quotient group `SambaleGroup` has order `48`. -/
theorem card_sambaleGroup : Nat.card SambaleGroup = 48 := by
  dsimp only [SambaleGroup]
  have hmul := sambaleCentralSubgroup.card_mul_index
  rw [card_sambaleCentralSubgroup, Nat.card_prod,
    PaperLib.Matrix.SpecialLinearGroup.card_sl_two_zmod_three,
    card_multiplicative_zmod_four, index_eq_card] at hmul; omega

/-- Canonical injective homomorphism `SL(2, ZMod 3) →* SambaleGroup` induced by `A ↦ (A, 1)`. -/
def sambaleInlHom : SL2𝔽3 →* SambaleGroup :=
  (QuotientGroup.mk' sambaleCentralSubgroup).comp (MonoidHom.inl _ _)

/-- Definitional unfolding of `sambaleInlHom`. -/
theorem sambaleInlHom_def :
    sambaleInlHom = (QuotientGroup.mk' sambaleCentralSubgroup).comp (MonoidHom.inl _ _) := by rfl

/-- Evaluation of `sambaleInlHom` on a matrix `A : SL2𝔽3`. -/
@[simp, grind =]
theorem sambaleInlHom_apply (A : SL2𝔽3) :
    sambaleInlHom A = QuotientGroup.mk' sambaleCentralSubgroup (A, 1) := by rfl

private def c4LiftSign (y : C4) : SL2𝔽3 :=
  if y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 2 then -1 else 1

private lemma c4LiftSign_mul_two :
    ∀ y : C4, c4LiftSign (y * Multiplicative.ofAdd 2) = -c4LiftSign y := by decide

private def sambaleLiftSL : SambaleGroup → SL2𝔽3 :=
  Quotient.lift (fun p ↦ p.1 * c4LiftSign p.2) fun a b hab ↦ by
    rcases mem_sambaleCentralSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hab) with h1 | h2
    · obtain rfl : a = b := inv_mul_eq_one.mp h1; rfl
    · have hb : b = a * (-1, Multiplicative.ofAdd 2) := by
        simpa only [mul_inv_cancel_left] using congrArg (a * ·) h2
      rw [hb, Prod.fst_mul, Prod.snd_mul, c4LiftSign_mul_two]; simp

private lemma sambaleLiftSL_sambaleInlHom (A : SL2𝔽3) : sambaleLiftSL (sambaleInlHom A) = A := by
  change A * c4LiftSign 1 = A; rw [(by decide : c4LiftSign 1 = 1), mul_one]

/-- The inclusion homomorphism `sambaleInlHom : SL(2, ZMod 3) →* SambaleGroup` is injective. -/
theorem sambaleInlHom_injective : Function.Injective sambaleInlHom :=
  Function.LeftInverse.injective sambaleLiftSL_sambaleInlHom

private def zmodFourModTwoHom : C4 →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def sambaleParityHom : SambaleGroup →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift sambaleCentralSubgroup (zmodFourModTwoHom.comp (MonoidHom.snd _ _))
    fun x hx ↦ (mem_sambaleCentralSubgroup_iff.mp hx).elim (fun h ↦ h ▸ map_one _)
      (fun h ↦ h ▸ by decide)

private lemma zmodFourModTwoHom_eq_one_iff :
    ∀ y : C4, zmodFourModTwoHom y = 1 ↔ y = 1 ∨ y = Multiplicative.ofAdd 2 := by decide

private lemma zmodFourModTwoHom_ne_one_iff :
    ∀ y : C4, zmodFourModTwoHom y ≠ 1 ↔
      y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 3 := by decide

private lemma ker_sambaleParityHom : sambaleParityHom.ker = sambaleInlHom.range := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ by rfl⟩
  obtain ⟨⟨A, y⟩, rfl⟩ := QuotientGroup.mk'_surjective sambaleCentralSubgroup x
  rcases (zmodFourModTwoHom_eq_one_iff y).mp hx with rfl | rfl
  · exact ⟨A, rfl⟩
  · refine ⟨-A, ?_⟩
    change QuotientGroup.mk' sambaleCentralSubgroup (-A, 1) =
      QuotientGroup.mk' sambaleCentralSubgroup (A, Multiplicative.ofAdd 2)
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      mem_sambaleCentralSubgroup_iff]
    exact Or.inr (Prod.ext (by simp)
      (by change (1 : C4)⁻¹ * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 2; decide))

/-- The normal quaternion `2`-subgroup `N` of `SambaleGroup` of order `8` (image of `Q₈ × ⊥`). -/
def sambaleNormalSubgroup : Subgroup SambaleGroup :=
  (quaternionSubgroup.prod ⊥).map (QuotientGroup.mk' sambaleCentralSubgroup)

/-- Definitional unfolding of `sambaleNormalSubgroup`. -/
theorem sambaleNormalSubgroup_def :
    sambaleNormalSubgroup =
      (quaternionSubgroup.prod ⊥).map (QuotientGroup.mk' sambaleCentralSubgroup) := by rfl

/-- `sambaleNormalSubgroup` is normal in `SambaleGroup`. -/
instance instNormalSambaleNormalSubgroup : sambaleNormalSubgroup.Normal :=
  Normal.map inferInstance _ (QuotientGroup.mk'_surjective sambaleCentralSubgroup)

/-- `sambaleNormalSubgroup` is the image of `quaternionSubgroup` under `sambaleInlHom`. -/
theorem sambaleNormalSubgroup_eq_map_sambaleInlHom :
    sambaleNormalSubgroup = quaternionSubgroup.map sambaleInlHom := by
  ext x
  simp only [sambaleNormalSubgroup, sambaleInlHom, mem_map, mem_prod, mem_bot, MonoidHom.comp_apply,
    MonoidHom.inl_apply]
  exact ⟨fun ⟨⟨A, y⟩, ⟨hA, hy⟩, hx⟩ ↦ ⟨A, hA, hy ▸ hx⟩, fun ⟨A, hA, hx⟩ ↦ ⟨(A, 1), ⟨hA, rfl⟩, hx⟩⟩

/-- Membership in `sambaleNormalSubgroup` as the image of `quaternionSubgroup` under
`sambaleInlHom`. -/
@[grind =]
theorem mem_sambaleNormalSubgroup_iff {x : SambaleGroup} :
    x ∈ sambaleNormalSubgroup ↔ ∃ A ∈ quaternionSubgroup, sambaleInlHom A = x := by
  rw [sambaleNormalSubgroup_eq_map_sambaleInlHom, mem_map]

private def sambaleLiftQuatSub (x : sambaleNormalSubgroup) : quaternionSubgroup :=
  ⟨sambaleLiftSL x.1, by
    obtain ⟨A, hA, hx⟩ := mem_sambaleNormalSubgroup_iff.mp x.2
    rwa [← hx, sambaleLiftSL_sambaleInlHom]⟩

private lemma sambaleLiftQuatSub_eq {x : sambaleNormalSubgroup} {A : SL2𝔽3}
    (hA : A ∈ quaternionSubgroup) (hx : sambaleInlHom A = x.1) : sambaleLiftQuatSub x = ⟨A, hA⟩ :=
  Subtype.ext (by change sambaleLiftSL x.1 = A; rw [← hx, sambaleLiftSL_sambaleInlHom])

/-- Explicit computable multiplicative isomorphism `sambaleNormalSubgroup ≃* QuaternionGroup 2`. -/
def sambaleNormalSubgroupMulEquiv : sambaleNormalSubgroup ≃* QuaternionGroup 2 where
  toFun x := quaternionSubgroupMulEquiv (sambaleLiftQuatSub x)
  invFun q := ⟨sambaleInlHom (quaternionHom q),
    mem_sambaleNormalSubgroup_iff.mpr
      ⟨quaternionHom q, quaternionHom_mem_quaternionSubgroup q, rfl⟩⟩
  left_inv x := by
    obtain ⟨A, hA, hx⟩ := mem_sambaleNormalSubgroup_iff.mp x.2
    apply Subtype.ext; dsimp only
    rw [sambaleLiftQuatSub_eq hA hx, quaternionSubgroupMulEquiv_def]; exact hx
  right_inv q := by
    dsimp only
    rw [sambaleLiftQuatSub_eq (quaternionHom_mem_quaternionSubgroup q) rfl,
      quaternionSubgroupMulEquiv_apply_quaternionHom]
  map_mul' x y := by
    obtain ⟨Ax, hAx, hx⟩ := mem_sambaleNormalSubgroup_iff.mp x.2
    obtain ⟨Ay, hAy, hy⟩ := mem_sambaleNormalSubgroup_iff.mp y.2
    have hxy : sambaleInlHom (Ax * Ay) = (x * y).1 := by
      rw [map_mul, hx, hy, _root_.Subgroup.coe_mul]
    rw [sambaleLiftQuatSub_eq (quaternionSubgroup.mul_mem hAx hAy) hxy,
      sambaleLiftQuatSub_eq hAx hx, sambaleLiftQuatSub_eq hAy hy, ← map_mul]; rfl

/-- Defining inverse relation of `sambaleNormalSubgroupMulEquiv` along `sambaleInlHom`. -/
theorem sambaleNormalSubgroupMulEquiv_def (x : sambaleNormalSubgroup) :
    sambaleInlHom (quaternionHom (sambaleNormalSubgroupMulEquiv x)) = x.1 :=
  congrArg Subtype.val (sambaleNormalSubgroupMulEquiv.symm_apply_apply x)

/-- Underlying element of `sambaleNormalSubgroupMulEquiv.symm q` in `SambaleGroup`. -/
@[simp, grind =]
theorem coe_sambaleNormalSubgroupMulEquiv_symm_apply (q : QuaternionGroup 2) :
    (sambaleNormalSubgroupMulEquiv.symm q : SambaleGroup) = sambaleInlHom (quaternionHom q) := by
  rfl

/-- Applying `sambaleNormalSubgroupMulEquiv` to the coset of `(quaternionHom q, 1)` recovers `q`. -/
@[simp, grind =]
theorem sambaleNormalSubgroupMulEquiv_apply_mk (q : QuaternionGroup 2) :
    sambaleNormalSubgroupMulEquiv ⟨QuotientGroup.mk (quaternionHom q, 1),
      mem_sambaleNormalSubgroup_iff.mpr ⟨quaternionHom q, quaternionHom_mem_quaternionSubgroup q,
        sambaleInlHom_apply (quaternionHom q)⟩⟩ = q :=
  sambaleNormalSubgroupMulEquiv.apply_symm_apply q

/-- `sambaleNormalSubgroup` is a `2`-group. -/
theorem isPGroup_two_sambaleNormalSubgroup : IsPGroup 2 sambaleNormalSubgroup :=
  sambaleNormalSubgroup_eq_map_sambaleInlHom ▸ isPGroup_two_quaternionSubgroup.map sambaleInlHom

/-- `sambaleNormalSubgroup` has order `8`. -/
theorem card_sambaleNormalSubgroup : Nat.card sambaleNormalSubgroup = 8 := by
  rw [Nat.card_congr sambaleNormalSubgroupMulEquiv.toEquiv, Nat.card_eq_fintype_card,
    QuaternionGroup.card]

/-- `sambaleNormalSubgroup` is non-abelian. -/
theorem not_isMulCommutative_sambaleNormalSubgroup :
    ¬ IsMulCommutative sambaleNormalSubgroup := by
  intro hcomm
  refine not_isMulCommutative_quaternionSubgroup ⟨⟨fun a b ↦ ?_⟩⟩
  let e := quaternionSubgroupMulEquiv.trans sambaleNormalSubgroupMulEquiv.symm
  rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ← map_mul, mul_comm (e a) (e b), map_mul]

/-- The subgroup `H` of `SambaleGroup` of order `16` and index `3` (image of `Q₈ × C₄`). -/
def sambaleAmbientSubgroup : Subgroup SambaleGroup :=
  (quaternionSubgroup.prod ⊤).map (QuotientGroup.mk' sambaleCentralSubgroup)

/-- Definitional unfolding of `sambaleAmbientSubgroup`. -/
theorem sambaleAmbientSubgroup_def :
    sambaleAmbientSubgroup =
      (quaternionSubgroup.prod ⊤).map (QuotientGroup.mk' sambaleCentralSubgroup) := by rfl

/-- Membership characterization for `sambaleAmbientSubgroup` via representatives in `Q₈ × C₄`. -/
@[grind =]
theorem mem_sambaleAmbientSubgroup_iff {x : SambaleGroup} :
    x ∈ sambaleAmbientSubgroup ↔
      ∃ p : SL2𝔽3 × C4, p.1 ∈ quaternionSubgroup ∧ QuotientGroup.mk' sambaleCentralSubgroup p = x :=
  by simp only [sambaleAmbientSubgroup, mem_map, mem_prod, mem_top, and_true]

/-- `sambaleNormalSubgroup` is contained in `sambaleAmbientSubgroup`. -/
theorem sambaleNormalSubgroup_le_sambaleAmbientSubgroup :
    sambaleNormalSubgroup ≤ sambaleAmbientSubgroup := map_mono (prod_mono le_rfl bot_le)

/-- The index of `sambaleAmbientSubgroup` in `SambaleGroup` is `3`. -/
@[simp, grind =]
theorem index_sambaleAmbientSubgroup : sambaleAmbientSubgroup.index = 3 := by
  let P : Subgroup (SL2𝔽3 × C4) := quaternionSubgroup.prod ⊤
  have hZP : sambaleCentralSubgroup ≤ P := by
    rw [sambaleCentralSubgroup_def, zpowers_le]
    exact ⟨mem_quaternionSubgroup_iff.mpr (by decide), mem_top _⟩
  rw [← index_comap_of_surjective sambaleAmbientSubgroup (QuotientGroup.mk'_surjective _),
    sambaleAmbientSubgroup_def, QuotientGroup.comap_map_mk', sup_eq_right.mpr hZP]
  have hcardP : Nat.card P = 32 := by
    dsimp only [P]
    rw [Nat.card_congr (prodEquiv quaternionSubgroup (⊤ : Subgroup C4)).toEquiv, Nat.card_prod,
      card_quaternionSubgroup, card_top, card_multiplicative_zmod_four]
  have hmulP := P.card_mul_index
  rw [hcardP, Nat.card_prod, PaperLib.Matrix.SpecialLinearGroup.card_sl_two_zmod_three,
    card_multiplicative_zmod_four] at hmulP; omega

/-- `sambaleAmbientSubgroup` has order `16`. -/
theorem card_sambaleAmbientSubgroup : Nat.card sambaleAmbientSubgroup = 16 := by
  have hmulH : Nat.card sambaleAmbientSubgroup * sambaleAmbientSubgroup.index =
      Nat.card SambaleGroup := sambaleAmbientSubgroup.card_mul_index
  rw [index_sambaleAmbientSubgroup, card_sambaleGroup] at hmulH; omega

/-- The index `3` of `sambaleAmbientSubgroup` is coprime to `Nat.card sambaleNormalSubgroup = 8`. -/
theorem coprime_index_sambaleAmbientSubgroup_card :
    Nat.Coprime sambaleAmbientSubgroup.index (Nat.card sambaleNormalSubgroup) := by
  rw [index_sambaleAmbientSubgroup, card_sambaleNormalSubgroup]; decide

/-- Cyclic subgroup `K = ⟨mk (quaternionGenJ, ofAdd 1)⟩` of order `2` locally complementing
`sambaleNormalSubgroup` in `sambaleAmbientSubgroup`. -/
def sambaleLocalComplement : Subgroup SambaleGroup :=
  zpowers (QuotientGroup.mk' sambaleCentralSubgroup (quaternionGenJ, Multiplicative.ofAdd 1))

/-- Definitional unfolding of `sambaleLocalComplement`. -/
theorem sambaleLocalComplement_def :
    sambaleLocalComplement =
      zpowers (QuotientGroup.mk' sambaleCentralSubgroup (quaternionGenJ, Multiplicative.ofAdd 1)) :=
  by rfl

private lemma sambaleLocalGen_sq :
    (QuotientGroup.mk' sambaleCentralSubgroup
      (quaternionGenJ, Multiplicative.ofAdd 1)) ^ 2 = 1 := by
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_sambaleCentralSubgroup_iff]
  exact Or.inr (Prod.ext (by decide) (by decide))

/-- `sambaleLocalComplement` has order `2`. -/
theorem card_sambaleLocalComplement : Nat.card sambaleLocalComplement = 2 := by
  rw [sambaleLocalComplement_def, Nat.card_zpowers]
  refine orderOf_eq_two_of_sq sambaleLocalGen_sq fun h1 ↦ ?_
  have hg : sambaleParityHom
      (QuotientGroup.mk' sambaleCentralSubgroup (quaternionGenJ, Multiplicative.ofAdd 1)) =
      Multiplicative.ofAdd 1 := by decide
  exact absurd (hg.symm.trans ((congrArg sambaleParityHom h1).trans (map_one _))) (by decide)

/-- Explicit two-element membership criterion for `sambaleLocalComplement`. -/
@[simp, grind =]
theorem mem_sambaleLocalComplement_iff {x : SambaleGroup} :
    x ∈ sambaleLocalComplement ↔
      x = 1 ∨ x = QuotientGroup.mk' sambaleCentralSubgroup
        (quaternionGenJ, Multiplicative.ofAdd 1) :=
  mem_zpowers_iff_of_sq_eq_one sambaleLocalGen_sq

/-- `sambaleLocalComplement` is a local complement of `sambaleNormalSubgroup` inside
`sambaleAmbientSubgroup`. -/
theorem isLocalComplement_sambaleLocalComplement :
    sambaleNormalSubgroup.IsLocalComplement sambaleLocalComplement sambaleAmbientSubgroup := by
  refine isLocalComplement_of_disjoint_and_card_mul sambaleNormalSubgroup_le_sambaleAmbientSubgroup
    (by rw [sambaleLocalComplement_def, zpowers_le]
        exact ⟨(quaternionGenJ, Multiplicative.ofAdd 1),
          ⟨mem_quaternionSubgroup_iff.mpr (by decide), mem_top _⟩, rfl⟩)
    (disjoint_iff.mpr (eq_bot_iff.mpr ?_))
    (by rw [card_sambaleNormalSubgroup, card_sambaleLocalComplement, card_sambaleAmbientSubgroup])
  intro x ⟨hxN, hxK⟩
  obtain ⟨A, -, rfl⟩ := mem_sambaleNormalSubgroup_iff.mp hxN
  rcases mem_sambaleLocalComplement_iff.mp hxK with h1 | h2
  · exact h1
  · have hp : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := congrArg sambaleParityHom h2
    exact absurd hp (by decide)

private lemma zmodTwo_cube_eq_one :
    ∀ u : Multiplicative (ZMod 2), u ^ 3 = 1 → u = 1 := by decide

/-- Despite admitting a local complement inside `sambaleAmbientSubgroup` of coprime index `3`, the
non-abelian normal `2`-subgroup `sambaleNormalSubgroup` admits no global complement in
`SambaleGroup`. -/
theorem not_exists_isComplement'_sambaleNormalSubgroup :
    ¬ ∃ D : Subgroup SambaleGroup, sambaleNormalSubgroup.IsComplement' D := by
  rintro ⟨D, hD⟩
  have hmul : Nat.card sambaleNormalSubgroup * Nat.card D = Nat.card SambaleGroup :=
    (isLocalComplement_top_iff.mpr hD).card_mul_card.trans card_top
  have hcardD : Nat.card D = 6 := by
    rw [card_sambaleNormalSubgroup, card_sambaleGroup] at hmul; omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (by rw [hcardD]; decide)
  obtain ⟨s₀, hs₀⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 (by rw [hcardD]; decide)
  let tbar : SambaleGroup := t₀.1
  let sbar : SambaleGroup := s₀.1
  have htbar_ord : orderOf tbar = 3 := (orderOf_coe t₀).trans ht₀
  have hsbar_ord : orderOf sbar = 2 := (orderOf_coe s₀).trans hs₀
  have htbar_ker : tbar ∈ sambaleParityHom.ker := zmodTwo_cube_eq_one (sambaleParityHom tbar) <| by
    rw [← map_pow, (congrArg (tbar ^ ·) htbar_ord.symm).trans (pow_orderOf_eq_one tbar), map_one]
  obtain ⟨T, hT_eq⟩ := ker_sambaleParityHom ▸ htbar_ker
  have hT_ord : orderOf T = 3 :=
    (orderOf_injective sambaleInlHom sambaleInlHom_injective T).symm.trans (hT_eq.symm ▸ htbar_ord)
  have hsbar_not_ker : sbar ∉ sambaleParityHom.ker := fun hs_ker ↦ by
    obtain ⟨S, hS_eq⟩ := ker_sambaleParityHom ▸ hs_ker
    have hS_ord : orderOf S = 2 :=
      (orderOf_injective sambaleInlHom sambaleInlHom_injective S).symm.trans
        (hS_eq.symm ▸ hsbar_ord)
    have hS_sq : S ^ 2 = 1 := (congrArg (S ^ ·) hS_ord.symm).trans (pow_orderOf_eq_one S)
    have hS_neg : S = -1 :=
      (sq_eq_one_iff_zmod_three.mp hS_sq).resolve_left fun h ↦ by simp [h] at hS_ord
    have hsbarN : sbar ∈ sambaleNormalSubgroup := by
      rw [mem_sambaleNormalSubgroup_iff, ← hS_eq, hS_neg]
      exact ⟨-1, mem_quaternionSubgroup_iff.mpr (by decide), rfl⟩
    have hsbar1 : sbar = 1 := hD.disjoint.le_bot ⟨hsbarN, s₀.2⟩
    simp [hsbar1] at hsbar_ord
  obtain ⟨⟨X, y⟩, hsbar_lift⟩ := QuotientGroup.mk'_surjective sambaleCentralSubgroup sbar
  have hy_odd : y = Multiplicative.ofAdd 1 ∨ y = Multiplicative.ofAdd 3 :=
    (zmodFourModTwoHom_ne_one_iff y).mp fun hy1 ↦ hsbar_not_ker (hsbar_lift ▸ hy1)
  have hy_sq : y ^ 2 = Multiplicative.ofAdd 2 := by rcases hy_odd with rfl | rfl <;> decide
  have hsbar_sq : sbar ^ 2 = 1 :=
    (congrArg (sbar ^ ·) hsbar_ord.symm).trans (pow_orderOf_eq_one sbar)
  have hX_sq : X ^ 2 = -1 := by
    rw [← hsbar_lift, ← map_pow, Prod.pow_def, hy_sq, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_sambaleCentralSubgroup_iff] at hsbar_sq
    refine hsbar_sq.elim (fun h1 ↦ ?_) (congrArg Prod.fst)
    have hsnd : Multiplicative.ofAdd (2 : ZMod 4) = 1 := congrArg Prod.snd h1
    exact absurd hsnd (by decide)
  have hX_pow4 : X ^ 4 = 1 := (by group : X ^ 4 = (X ^ 2) ^ 2).trans (by rw [hX_sq]; simp)
  have hX_ord : orderOf X = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, hX_sq]; decide) hX_pow4
  let C : Subgroup D := zpowers t₀
  have hC_norm : C.Normal := normal_of_index_eq_two <| by
    have hmulC := C.card_mul_index; rw [Nat.card_zpowers, ht₀, hcardD] at hmulC; omega
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hC_norm.conj_mem t₀ (mem_zpowers t₀) s₀)
  have hconj_inl : sbar * tbar * sbar⁻¹ = sambaleInlHom (X * T * X⁻¹) := by
    rw [← hsbar_lift, ← hT_eq, sambaleInlHom_apply, sambaleInlHom_apply, ← map_inv, ← map_mul,
      ← map_mul]
    exact congrArg (QuotientGroup.mk' sambaleCentralSubgroup)
      (Prod.ext rfl (by simp only [Prod.snd_mul, Prod.inv_mk]; group))
  have htbar_pow : sambaleInlHom (T ^ k) = tbar ^ k := by rw [map_zpow, hT_eq]
  have hXT_mem : X * T * X⁻¹ ∈ zpowers T :=
    ⟨k, sambaleInlHom_injective (htbar_pow.trans ((congrArg Subtype.val hk).trans hconj_inl))⟩
  have hX_mem : X ∈ quaternionSubgroup := mem_quaternionSubgroup_iff.mpr hX_pow4
  have hc_Q : X * T * X⁻¹ * T⁻¹ ∈ quaternionSubgroup := by
    simpa only [mul_assoc] using quaternionSubgroup.mul_mem hX_mem
      (instNormalQuaternionSubgroup.conj_mem X⁻¹ (quaternionSubgroup.inv_mem hX_mem) T)
  have hc_T : X * T * X⁻¹ * T⁻¹ ∈ zpowers T :=
    (zpowers T).mul_mem hXT_mem ((zpowers T).inv_mem (mem_zpowers T))
  have hc_pow4 : (X * T * X⁻¹ * T⁻¹) ^ 4 = 1 := mem_quaternionSubgroup_iff.mp hc_Q
  have hc_pow3 : (X * T * X⁻¹ * T⁻¹) ^ 3 = 1 := by
    have hcardT : Nat.card (zpowers T) = 3 := (Nat.card_zpowers T).trans hT_ord
    have hp : (⟨X * T * X⁻¹ * T⁻¹, hc_T⟩ : zpowers T) ^ Nat.card (zpowers T) = 1 :=
      pow_card_eq_one'
    rw [hcardT] at hp; exact congrArg Subtype.val hp
  have hc_eq_one : X * T * X⁻¹ * T⁻¹ = 1 :=
    (by group : X * T * X⁻¹ * T⁻¹ = (X * T * X⁻¹ * T⁻¹) ^ 4 * ((X * T * X⁻¹ * T⁻¹) ^ 3)⁻¹).trans
      (by rw [hc_pow4, hc_pow3]; simp)
  have hcomm : Commute X T :=
    (by group : X * T = (X * T * X⁻¹ * T⁻¹) * (T * X)).trans (by rw [hc_eq_one, one_mul])
  exact orderOf_ne_twelve_zmod_three (X * T) <| by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hX_ord, hT_ord]; decide),
      hX_ord, hT_ord]

/-- **Sambale's non-abelian counterexample to Gaschütz's splitting theorem.** In `SambaleGroup` of
order `48`, `sambaleNormalSubgroup` is a normal non-abelian `2`-subgroup of order `8` isomorphic to
`QuaternionGroup 2`, `sambaleAmbientSubgroup` is a subgroup of order `16` and index `3` (coprime to
`8`) in which `sambaleNormalSubgroup` admits the local complement `sambaleLocalComplement` of order
`2`, yet `sambaleNormalSubgroup` admits no global complement in `SambaleGroup`. -/
theorem sambaleGroup_nonabelian_splitting_obstruction :
    Nat.card SambaleGroup = 48 ∧ sambaleNormalSubgroup.Normal ∧
      IsPGroup 2 sambaleNormalSubgroup ∧ Nat.card sambaleNormalSubgroup = 8 ∧
      ¬ IsMulCommutative sambaleNormalSubgroup ∧
      Nonempty (sambaleNormalSubgroup ≃* QuaternionGroup 2) ∧
      Nat.card sambaleAmbientSubgroup = 16 ∧ sambaleAmbientSubgroup.index = 3 ∧
      Nat.Coprime sambaleAmbientSubgroup.index (Nat.card sambaleNormalSubgroup) ∧
      Nat.card sambaleLocalComplement = 2 ∧
      sambaleNormalSubgroup.IsLocalComplement sambaleLocalComplement sambaleAmbientSubgroup ∧
      ¬ ∃ D : Subgroup SambaleGroup, sambaleNormalSubgroup.IsComplement' D :=
  ⟨card_sambaleGroup, inferInstance, isPGroup_two_sambaleNormalSubgroup, card_sambaleNormalSubgroup,
    not_isMulCommutative_sambaleNormalSubgroup, ⟨sambaleNormalSubgroupMulEquiv⟩,
    card_sambaleAmbientSubgroup, index_sambaleAmbientSubgroup,
    coprime_index_sambaleAmbientSubgroup_card, card_sambaleLocalComplement,
    isLocalComplement_sambaleLocalComplement, not_exists_isComplement'_sambaleNormalSubgroup⟩

private lemma card_zpowers_ofAdd_two_zmod_four :
    Nat.card (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 :=
  (Nat.card_zpowers _).trans (orderOf_eq_two_of_sq (by decide) (by decide))

/-- The index of `zpowers (Multiplicative.ofAdd 2)` in `Multiplicative (ZMod 4)` is `2`. -/
@[simp, grind =]
theorem index_zpowers_ofAdd_two_zmod_four :
    (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).index = 2 := by
  have hmul := (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).card_mul_index
  rw [card_zpowers_ofAdd_two_zmod_four, card_multiplicative_zmod_four] at hmul; omega

/-- The abelian normal subgroup `zpowers (ofAdd 2)` of order `2` in `Multiplicative (ZMod 4)` admits
no global complement. -/
theorem not_exists_isComplement'_zpowers_ofAdd_two_zmod_four :
    ¬ ∃ D : Subgroup (Multiplicative (ZMod 4)),
      (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).IsComplement' D := by
  let N : Subgroup C4 := zpowers (Multiplicative.ofAdd (2 : ZMod 4))
  rintro ⟨D, hD⟩
  have hmul : Nat.card N * Nat.card D = Nat.card C4 :=
    (isLocalComplement_top_iff.mpr hD).card_mul_card.trans card_top
  have hcardD : Nat.card D = 2 := by
    rw [card_zpowers_ofAdd_two_zmod_four, card_multiplicative_zmod_four] at hmul; omega
  have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardD]; decide)
  obtain ⟨d, hd1⟩ := exists_ne (1 : D)
  have hd_sq : (d : C4) ^ 2 = 1 := congrArg Subtype.val
    (by simpa only [hcardD] using (pow_card_eq_one' (x := d)))
  have hd_ne : (d : C4) ≠ 1 := fun h ↦ hd1 (Subtype.ext h)
  have hd_eq : (d : C4) = Multiplicative.ofAdd 2 :=
    (by decide : ∀ z : C4, z ^ 2 = 1 → z ≠ 1 → z = Multiplicative.ofAdd 2) d.1 hd_sq hd_ne
  exact hd_ne (hD.disjoint.le_bot ⟨hd_eq ▸ mem_zpowers _, d.2⟩)

/-- **Failure of Gaschütz's splitting theorem without coprime index.** In `Multiplicative (ZMod 4)`,
`N = zpowers (ofAdd 2)` of order `2` admits local complement `⊥` in `H = N` of index `2`, yet has no
global complement. -/
theorem isLocalComplement_and_not_isComplement'_zpowers_zmod_four :
    (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).Normal ∧
      IsMulCommutative (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) ∧
      Nat.card (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 ∧
      (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).index = 2 ∧
      (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).IsLocalComplement ⊥
        (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) ∧
      ¬ ∃ D : Subgroup C4, (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).IsComplement' D :=
  ⟨inferInstance, inferInstance, card_zpowers_ofAdd_two_zmod_four,
    index_zpowers_ofAdd_two_zmod_four, isLocalComplement_self_left.mpr rfl,
    not_exists_isComplement'_zpowers_ofAdd_two_zmod_four⟩

end PaperLib.Subgroup
