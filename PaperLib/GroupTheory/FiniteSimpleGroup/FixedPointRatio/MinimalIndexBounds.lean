/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree

import Mathlib.GroupTheory.Sylow
import PaperLib.GroupTheory.Finite.OreTheorem
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.BurnessGuralnick
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure
import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Minimal-Index Coset Actions and Burness–Guralnick Fixed-Point-Ratio Bounds

This module develops structural coset-action lemmas (under standard Lean axioms) together with
Burness–Guralnick fixed-point-ratio and index-remainder bounds (`@[megatheorem_corollary]`) for
maximal subgroups and minimal-index subgroups of finite simple and almost simple groups.

## Main results

- `isCoatom_of_index_eq_minimalProperIndex`: any proper subgroup attaining
  `Group.minimalProperIndex S` in a finite group `S` is maximal (`IsCoatom H`).
- `faithfulSMul_quotient_of_isSimpleGroup` and `isPreprimitive_quotient_of_isCoatom`: faithfulness
  and primitivity of left-coset actions for proper subgroups of simple groups and maximal
  subgroups.
- `card_sub_fixedBy_dvd_of_prime_order` and `mod_le_card_fixedBy_of_prime_order`: prime-order
  fixed-point congruences `p ∣ Nat.card Ω - Nat.card (MulAction.fixedBy Ω x)` and
  `Nat.card Ω % p ≤ Nat.card (MulAction.fixedBy Ω x)`.
- `isMultiplyPretransitive_two_of_stabilizer_pretransitive`: `2`-pretransitivity from
  pretransitivity and transitivity of a point stabilizer on the remaining points.
- `not_mulEquiv_alternating_of_four_lt_card_outAut`: exclusion of `alternatingGroup (Fin M)`
  ($M \ge 5$) when `4 < Nat.card (MulAut.OutAut S)`.
- `burnessGuralnick_card_fixedBy_le_of_isCoatom_of_isAlmostSimple`,
  `burnessGuralnick_card_fixedBy_le_of_isCoatom`,
  `burnessGuralnick_card_fixedBy_le_of_isCoatom_of_four_lt_outAut`,
  `burnessGuralnick_mod_le_of_isCoatom`,
  `burnessGuralnick_mod_le_of_isCoatom_of_four_lt_outAut`: Burness–Guralnick fixed-point and
  remainder bounds for maximal subgroups.
- `burnessGuralnick_card_fixedBy_le_of_minimalProperIndex`,
  `burnessGuralnick_card_fixedBy_le_of_minimalProperIndex_of_four_lt_outAut`,
  `burnessGuralnick_mod_le_of_minimalProperIndex`,
  `burnessGuralnick_mod_le_of_minimalProperIndex_of_four_lt_outAut`: minimal-index specializations.

## References

- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Adv. Math. **411** (2022), Paper No. 108778,
  `doi:10.1016/j.aim.2022.108778`.
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups,
  Number 3*, Math. Surveys Monogr. **40**, Number 3, AMS, Providence, RI, 1998,
  `doi:10.1090/surv/040.3`.
- P. J. Cameron, *Permutation Groups*, LMS Student Texts **45**, Cambridge University Press,
  Cambridge, 1999, `doi:10.1017/CBO9780511623677`.

## Tags

finite simple groups, minimal proper index, fixed point ratio, primitive permutation groups
-/

public section

namespace PaperLib.GroupTheory.FiniteSimpleGroup

section StructuralLemmas

/-- Any proper subgroup $H < S$ attaining `Group.minimalProperIndex S` in a finite group $S$ is a
maximal subgroup (`IsCoatom H`). -/
theorem isCoatom_of_index_eq_minimalProperIndex {S : Type*} [Group S] [Finite S] {H : Subgroup S}
    (hHlt : H < ⊤) (hHidx : H.index = Group.minimalProperIndex S) : IsCoatom H := by
  refine ⟨hHlt.ne, fun K hHK ↦ ?_⟩
  by_contra hKtop
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
  have hmin : Group.minimalProperIndex S ≤ K.index := Group.minimalProperIndex_le_index hKlt
  have hmul : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hHK.le
  have hrel_ne_one : H.relIndex K ≠ 1 := by
    intro h1
    rw [Subgroup.relIndex_eq_one] at h1
    exact hHK.not_ge h1
  have hrel_pos : 0 < H.relIndex K := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hK_pos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hlt : K.index < H.index := by
    rw [← hmul]
    exact lt_mul_of_one_lt_left hK_pos (by omega)
  omega

/-- The left-coset action of a simple group $S$ on $S / H$ is faithful for every proper subgroup
$H < S$. -/
theorem faithfulSMul_quotient_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    {H : Subgroup S} (hHlt : H < ⊤) : FaithfulSMul S (S ⧸ H) := by
  rw [Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot]
  rcases H.normalCore_normal.eq_bot_or_eq_top with hbot | htop
  · exact hbot
  · exfalso
    exact hHlt.ne (top_le_iff.mp (htop ▸ H.normalCore_le))

/-- Left multiplication of $G$ on the left coset space $G / H$ is preprimitive whenever $H$ is a
maximal subgroup (`IsCoatom H`). -/
theorem isPreprimitive_quotient_of_isCoatom {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsCoatom H) : MulAction.IsPreprimitive G (G ⧸ H) :=
  (Subgroup.isPreprimitive_quotient_iff_isCoatom hH.ne_top).mpr hH

/-- If $x \in G$ has prime order $p$ acting on a finite set $\Omega$, then
$p \mid |\Omega| - |\mathrm{Fix}_{\Omega}(x)|$. -/
theorem card_sub_fixedBy_dvd_of_prime_order {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p) :
    p ∣ Nat.card Ω - Nat.card (MulAction.fixedBy Ω x) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G := Subgroup.zpowers x
  have hPcard : Nat.card P = p := by
    rw [Nat.card_zpowers, hx]
  have hPgrp : IsPGroup p P := IsPGroup.of_card (by rw [hPcard, pow_one])
  have hmod : Nat.card Ω ≡ Nat.card (MulAction.fixedPoints P Ω) [MOD p] :=
    hPgrp.card_modEq_card_fixedPoints Ω
  have hfix : MulAction.fixedPoints P Ω = MulAction.fixedBy Ω x := by
    ext ω
    simp only [MulAction.mem_fixedPoints, MulAction.mem_fixedBy, P]
    constructor
    · intro h
      exact h ⟨x, Subgroup.mem_zpowers x⟩
    · intro hxω ⟨g, hg⟩
      rw [Subgroup.mem_zpowers_iff] at hg
      rcases hg with ⟨k, rfl⟩
      exact Subgroup.zpow_mem (MulAction.stabilizer G ω) hxω k
  rw [hfix] at hmod
  exact (Nat.modEq_iff_dvd'
    (Nat.card_le_card_of_injective (Subtype.val : MulAction.fixedBy Ω x → Ω)
      Subtype.coe_injective)).mp hmod.symm

/-- If $x \in G$ has prime order $p$ acting on a finite set $\Omega$, then
$|\Omega| \bmod p \le |\mathrm{Fix}_{\Omega}(x)|$. -/
theorem mod_le_card_fixedBy_of_prime_order {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {x : G} {p : ℕ} (hp : p.Prime) (hx : orderOf x = p) :
    Nat.card Ω % p ≤ Nat.card (MulAction.fixedBy Ω x) := by
  have hdvd := card_sub_fixedBy_dvd_of_prime_order (Ω := Ω) hp hx
  have hle : Nat.card (MulAction.fixedBy Ω x) ≤ Nat.card Ω :=
    Nat.card_le_card_of_injective (Subtype.val : MulAction.fixedBy Ω x → Ω) Subtype.coe_injective
  have hmod : Nat.card Ω % p = Nat.card (MulAction.fixedBy Ω x) % p := by
    obtain ⟨k, hk⟩ := hdvd
    have hsum : Nat.card Ω = Nat.card (MulAction.fixedBy Ω x) + p * k := by omega
    rw [hsum, Nat.add_mul_mod_self_left]
  exact hmod ▸ Nat.mod_le _ p

/-- If $S$ acts pretransitively on $\Omega$ and the point stabilizer $S_{\omega_0}$ acts
transitively on $\Omega \setminus \{\omega_0\}$, then $S$ acts $2$-pretransitively on $\Omega$. -/
theorem isMultiplyPretransitive_two_of_stabilizer_pretransitive {S Ω : Type*} [Group S]
    [MulAction S Ω] [MulAction.IsPretransitive S Ω] (ω₀ : Ω)
    (hstab : ∀ a b : {ω : Ω // ω ≠ ω₀}, ∃ h : MulAction.stabilizer S ω₀, h • a.1 = b.1) :
    MulAction.IsMultiplyPretransitive S Ω 2 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro f g
  obtain ⟨s₁, hs₁⟩ := MulAction.exists_smul_eq S (f 0) ω₀
  obtain ⟨s₂, hs₂⟩ := MulAction.exists_smul_eq S (g 0) ω₀
  have hne₁ : s₁ • f 1 ≠ ω₀ := by
    intro heq
    have h01 : f 1 = f 0 :=
      (MulAction.injective s₁) (heq.trans hs₁.symm)
    exact (Fin.zero_ne_one (f.injective h01.symm)).elim
  have hne₂ : s₂ • g 1 ≠ ω₀ := by
    intro heq
    have h01 : g 1 = g 0 :=
      (MulAction.injective s₂) (heq.trans hs₂.symm)
    exact (Fin.zero_ne_one (g.injective h01.symm)).elim
  obtain ⟨h, hh⟩ := hstab ⟨s₁ • f 1, hne₁⟩ ⟨s₂ • g 1, hne₂⟩
  refine ⟨s₂⁻¹ * (h : S) * s₁, ?_⟩
  ext i
  fin_cases i
  · change (s₂⁻¹ * (h : S) * s₁) • f 0 = g 0
    have hhw : (h : S) • ω₀ = ω₀ := h.property
    rw [mul_smul, mul_smul, hs₁, hhw, ← hs₂, inv_smul_smul]
  · change (s₂⁻¹ * (h : S) * s₁) • f 1 = g 1
    have hh' : (h : S) • (s₁ • f 1) = s₂ • g 1 := hh
    rw [mul_smul, mul_smul, hh', inv_smul_smul]

end StructuralLemmas

section BurnessGuralnickBounds

/-- No group $S$ with $|\mathrm{Out}(S)| > 4$ is isomorphic to an alternating group
`alternatingGroup (Fin M)` for $M \ge 5$. -/
@[megatheorem_corollary]
theorem not_mulEquiv_alternating_of_four_lt_card_outAut {S : Type*} [Group S]
    (hout : 4 < Nat.card (MulAut.OutAut S)) (M : ℕ) (hM : 5 ≤ M) :
    IsEmpty (S ≃* alternatingGroup (Fin M)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcongr : MulAut.OutAut S ≃* MulAut.OutAut (alternatingGroup (Fin M)) :=
    MulAut.OutAut.congr e
  have hcard_eq : Nat.card (MulAut.OutAut S) =
      Nat.card (MulAut.OutAut (alternatingGroup (Fin M))) :=
    Nat.card_congr hcongr.toEquiv
  have hcard_alt :
      Nat.card (MulAut.OutAut (TauCeti.CFSGIndex.alternating M hM).Group) =
        expectedOutAutOrder (.alternating M hM) :=
    natCard_outAut_eq_expectedOutAutOrder (.alternating M hM)
  rw [expectedOutAutOrder_alternating M hM] at hcard_alt
  change Nat.card (MulAut.OutAut (alternatingGroup (Fin M))) = if M = 6 then 4 else 2 at hcard_alt
  have hle : Nat.card (MulAut.OutAut (alternatingGroup (Fin M))) ≤ 4 := by
    rw [hcard_alt]
    split_ifs <;> omega
  have hlt : 4 < Nat.card (MulAut.OutAut (alternatingGroup (Fin M))) := hcard_eq ▸ hout
  exact absurd (hlt.trans_le hle) (lt_irrefl 4)

private lemma empty_socle_mulEquiv_alternating_of_isAltSubsetAction {G Ω : Type*} [Group G]
    [MulAction G Ω] [Group.IsAlmostSimple G]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (Subgroup.socle G ≃* alternatingGroup (Fin M)))
    (hsub : _root_.MulAction.IsAltSubsetAction G Ω) : False := by
  rw [_root_.MulAction.isAltSubsetAction_iff] at hsub
  obtain ⟨M, _, _, _, hM, K, hAltK, ⟨φ, _, _⟩⟩ := hsub
  let A_K : Subgroup K := (alternatingGroup (Fin M)).subgroupOf K
  have : A_K.Normal := Subgroup.normal_subgroupOf
  let eA : A_K ≃* alternatingGroup (Fin M) := Subgroup.subgroupOfEquivOfLe hAltK
  let N : Subgroup G := A_K.comap φ.toMonoidHom
  have : N.Normal := inferInstance
  let eNA : N ≃* alternatingGroup (Fin M) :=
    ((MulEquiv.subgroupCongr (Subgroup.comap_equiv_eq_map_symm φ A_K)).trans
      (φ.symm.subgroupMap A_K).symm).trans eA
  have hAltSimp : Group.IsNonabelianSimple (alternatingGroup (Fin M)) :=
    TauCeti.CFSGIndex.instIsNonabelianSimpleAlternating M hM
  have : IsSimpleGroup (alternatingGroup (Fin M)) := hAltSimp.toIsSimpleGroup
  have : Nontrivial (alternatingGroup (Fin M)) := inferInstance
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have : Subsingleton N := by rw [hbot]; infer_instance
    exact not_subsingleton (alternatingGroup (Fin M)) eNA.symm.toEquiv.subsingleton
  have hSoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp inferInstance
  have hSoc_le : Subgroup.socle G ≤ N := hSoc.le_of_normal_of_ne_bot hN_ne
  let S_N : Subgroup N := (Subgroup.socle G).subgroupOf N
  have hSNNorm : S_N.Normal := Subgroup.normal_subgroupOf
  have hNSimp : Group.IsNonabelianSimple N := (MulEquiv.isNonabelianSimple_iff eNA).mpr hAltSimp
  have : IsSimpleGroup (Subgroup.socle G) := hSoc.isNonabelianSimple.toIsSimpleGroup
  have : Nontrivial (Subgroup.socle G) := inferInstance
  have hSoc_ne : Subgroup.socle G ≠ ⊥ := by
    obtain ⟨y, hy⟩ := exists_ne (1 : Subgroup.socle G)
    intro hbot
    apply hy
    exact Subtype.ext (by
      have hybot : (y : G) ∈ (⊥ : Subgroup G) := hbot ▸ y.property
      exact Subgroup.mem_bot.mp hybot)
  have hSN_ne : S_N ≠ ⊥ := by
    intro hbot
    apply hSoc_ne
    rw [eq_bot_iff]
    intro x hx
    have hxN : x ∈ N := hSoc_le hx
    have hxS : (⟨x, hxN⟩ : N) ∈ S_N := hx
    rw [hbot, Subgroup.mem_bot] at hxS
    exact congrArg Subtype.val hxS
  have hSN_top : S_N = ⊤ :=
    @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hNSimp.toIsSimpleGroup S_N hSNNorm |>.resolve_left
      hSN_ne
  have hN_le : N ≤ Subgroup.socle G := fun x hx ↦ by
    have hmem : (⟨x, hx⟩ : N) ∈ S_N := hSN_top ▸ Subgroup.mem_top _
    exact hmem
  have hEq : Subgroup.socle G = N := le_antisymm hSoc_le hN_le
  exact (hnotAlt M hM).false ((MulEquiv.subgroupCongr hEq).trans eNA)

/-- **Burness–Guralnick maximal-subgroup coset bound for finite almost simple groups**: if $G$ is
a finite almost simple group whose socle is not isomorphic to `alternatingGroup (Fin M)` for any
$M \ge 5$, $H \le G$ is a core-free maximal subgroup (`IsCoatom H`, `H.normalCore = ⊥`), $p \ge 5$
is prime with `H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1`, and $x \in G$ has order $p$, then
$p \cdot |\mathrm{Fix}_{G/H}(x)| \le [G : H]$. -/
@[megatheorem_corollary]
theorem burnessGuralnick_card_fixedBy_le_of_isCoatom_of_isAlmostSimple {G : Type*} [Group G]
    [Finite G] [Group.IsAlmostSimple G]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (Subgroup.socle G ≃* alternatingGroup (Fin M)))
    {H : Subgroup G} (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1)
    {x : G} (hx : orderOf x = p) :
    p * Nat.card (MulAction.fixedBy (G ⧸ H) x) ≤ H.index := by
  have : FaithfulSMul G (G ⧸ H) :=
    (Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot H).mpr hcore
  have hprim : MulAction.IsPreprimitive G (G ⧸ H) := isPreprimitive_quotient_of_isCoatom hH
  have hp3 : 3 ≤ p := by omega
  rcases PaperLib.MulAction.burnessGuralnick_almostSimple_oddPrime_fpr
      (G := G) (Ω := G ⧸ H) inferInstance hprim hp hp3 hx with hle | hsub | hexc
  · rw [PaperLib.MulAction.fixedPointRatio_def] at hle
    have hidx_pos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcard_pos : (0 : ℝ) < (Nat.card (G ⧸ H) : ℝ) := by exact_mod_cast hidx_pos
    rw [div_le_div_iff₀ hcard_pos hp_pos, one_mul, mul_comm] at hle
    have hle_nat : p * Nat.card (MulAction.fixedBy (G ⧸ H) x) ≤ Nat.card (G ⧸ H) := by
      exact_mod_cast hle
    rwa [Subgroup.index_eq_card]
  · exact False.elim (empty_socle_mulEquiv_alternating_of_isAltSubsetAction hnotAlt hsub)
  · exfalso
    rw [PaperLib.MulAction.isBGTableOneOddException_iff] at hexc
    rcases hexc with ⟨hp3', _, _, _⟩ | ⟨f, hf, rfl, hcard, _, _⟩
    · omega
    · rw [← Subgroup.index_eq_card] at hcard
      have hpow : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      have hidx : H.index = (2 ^ f - 1) + 2 := by omega
      rcases hne with hne' | hnof
      · exact hne' hidx
      · exact hnof ⟨f, hf, rfl⟩

/-- **Burness–Guralnick maximal-subgroup coset bound for finite nonabelian simple groups**: if $S$
is a finite nonabelian simple group not isomorphic to `alternatingGroup (Fin M)` for any $M \ge 5$,
$H \le S$ is maximal (`IsCoatom H`), $p \ge 5$ is prime with
`H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1`, and $x \in S$ has order $p$, then
$p \cdot |\mathrm{Fix}_{S/H}(x)| \le [S : H]$. -/
@[megatheorem_corollary]
theorem burnessGuralnick_card_fixedBy_le_of_isCoatom {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (S ≃* alternatingGroup (Fin M)))
    {H : Subgroup S} (hH : IsCoatom H)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1)
    {x : S} (hx : orderOf x = p) :
    p * Nat.card (MulAction.fixedBy (S ⧸ H) x) ≤ H.index := by
  have : Group.IsAlmostSimple S := Group.IsAlmostSimple.of_isNonabelianSimple S
  have hSocTop : Subgroup.socle S = ⊤ :=
    (Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple S).socle_eq
  let eSoc : Subgroup.socle S ≃* S := (MulEquiv.subgroupCongr hSocTop).trans Subgroup.topEquiv
  have hnotAltSoc : ∀ M : ℕ, 5 ≤ M → IsEmpty (Subgroup.socle S ≃* alternatingGroup (Fin M)) :=
    fun M hM ↦ ⟨fun e ↦ (hnotAlt M hM).false (eSoc.symm.trans e)⟩
  have hcore : H.normalCore = ⊥ := by
    rcases H.normalCore_normal.eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exfalso
      exact hH.ne_top (top_le_iff.mp (htop ▸ H.normalCore_le))
  exact burnessGuralnick_card_fixedBy_le_of_isCoatom_of_isAlmostSimple
    hnotAltSoc hH hcore hp hp5 hne hx

/-- Outer-automorphism variant of `burnessGuralnick_card_fixedBy_le_of_isCoatom` replacing the
non-alternating hypothesis by `4 < Nat.card (MulAut.OutAut S)`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_card_fixedBy_le_of_isCoatom_of_four_lt_outAut {S : Type*} [Group S]
    [Finite S] [Group.IsNonabelianSimple S]
    (hout : 4 < Nat.card (MulAut.OutAut S))
    {H : Subgroup S} (hH : IsCoatom H)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1)
    {x : S} (hx : orderOf x = p) :
    p * Nat.card (MulAction.fixedBy (S ⧸ H) x) ≤ H.index :=
  burnessGuralnick_card_fixedBy_le_of_isCoatom
    (fun M hM ↦ not_mulEquiv_alternating_of_four_lt_card_outAut hout M hM)
    hH hp hp5 hne hx

/-- **Burness–Guralnick maximal-subgroup remainder bound**: for a finite nonabelian simple group $S$
not isomorphic to any alternating group `alternatingGroup (Fin M)` ($M \ge 5$), a maximal subgroup
$H \le S$, and a prime $p \ge 5$ dividing $|S|$ with
`H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1`, one has $p \cdot ([S : H] \bmod p) \le [S : H]$.
-/
@[megatheorem_corollary]
theorem burnessGuralnick_mod_le_of_isCoatom {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (S ≃* alternatingGroup (Fin M)))
    {H : Subgroup S} (hH : IsCoatom H)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card S)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1) :
    p * (H.index % p) ≤ H.index := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hmod : H.index % p ≤ Nat.card (MulAction.fixedBy (S ⧸ H) x) := by
    rw [Subgroup.index_eq_card]
    exact mod_le_card_fixedBy_of_prime_order hp hx
  exact (Nat.mul_le_mul_left p hmod).trans
    (burnessGuralnick_card_fixedBy_le_of_isCoatom hnotAlt hH hp hp5 hne hx)

/-- Outer-automorphism variant of `burnessGuralnick_mod_le_of_isCoatom` replacing the
non-alternating hypothesis by `4 < Nat.card (MulAut.OutAut S)`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_mod_le_of_isCoatom_of_four_lt_outAut {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S]
    (hout : 4 < Nat.card (MulAut.OutAut S))
    {H : Subgroup S} (hH : IsCoatom H)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card S)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1) :
    p * (H.index % p) ≤ H.index :=
  burnessGuralnick_mod_le_of_isCoatom
    (fun M hM ↦ not_mulEquiv_alternating_of_four_lt_card_outAut hout M hM)
    hH hp hp5 hdvd hne

/-- Minimal-index specialization of `burnessGuralnick_card_fixedBy_le_of_isCoatom` for a proper
subgroup $H < S$ attaining `H.index = Group.minimalProperIndex S`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_card_fixedBy_le_of_minimalProperIndex {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (S ≃* alternatingGroup (Fin M)))
    {H : Subgroup S} (hHlt : H < ⊤) (hHidx : H.index = Group.minimalProperIndex S)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1)
    {x : S} (hx : orderOf x = p) :
    p * Nat.card (MulAction.fixedBy (S ⧸ H) x) ≤ H.index :=
  burnessGuralnick_card_fixedBy_le_of_isCoatom hnotAlt
    (isCoatom_of_index_eq_minimalProperIndex hHlt hHidx) hp hp5 hne hx

/-- Minimal-index specialization of `burnessGuralnick_card_fixedBy_le_of_isCoatom_of_four_lt_outAut`
for a proper subgroup $H < S$ attaining `H.index = Group.minimalProperIndex S`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_card_fixedBy_le_of_minimalProperIndex_of_four_lt_outAut {S : Type*}
    [Group S] [Finite S] [Group.IsNonabelianSimple S]
    (hout : 4 < Nat.card (MulAut.OutAut S))
    {H : Subgroup S} (hHlt : H < ⊤) (hHidx : H.index = Group.minimalProperIndex S)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hne : H.index ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1)
    {x : S} (hx : orderOf x = p) :
    p * Nat.card (MulAction.fixedBy (S ⧸ H) x) ≤ H.index :=
  burnessGuralnick_card_fixedBy_le_of_isCoatom_of_four_lt_outAut hout
    (isCoatom_of_index_eq_minimalProperIndex hHlt hHidx) hp hp5 hne hx

/-- Minimal-index Burness–Guralnick remainder bound: for a finite nonabelian simple group $S$ not
isomorphic to `alternatingGroup (Fin M)` ($M \ge 5$) and a prime $p \ge 5$ dividing $|S|$ with
`Group.minimalProperIndex S ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1`, one has
$p \cdot (m(S) \bmod p) \le m(S)$. -/
@[megatheorem_corollary]
theorem burnessGuralnick_mod_le_of_minimalProperIndex {S : Type*} [Group S] [Finite S]
    [Group.IsNonabelianSimple S]
    (hnotAlt : ∀ M : ℕ, 5 ≤ M → IsEmpty (S ≃* alternatingGroup (Fin M)))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card S)
    (hne : Group.minimalProperIndex S ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1) :
    p * (Group.minimalProperIndex S % p) ≤ Group.minimalProperIndex S := by
  obtain ⟨H, hHlt, hHidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex S
  have hH : IsCoatom H := isCoatom_of_index_eq_minimalProperIndex hHlt hHidx
  rw [← hHidx] at hne ⊢
  exact burnessGuralnick_mod_le_of_isCoatom hnotAlt hH hp hp5 hdvd hne

/-- Outer-automorphism variant of `burnessGuralnick_mod_le_of_minimalProperIndex` replacing the
non-alternating hypothesis by `4 < Nat.card (MulAut.OutAut S)`. -/
@[megatheorem_corollary]
theorem burnessGuralnick_mod_le_of_minimalProperIndex_of_four_lt_outAut {S : Type*} [Group S]
    [Finite S] [Group.IsNonabelianSimple S]
    (hout : 4 < Nat.card (MulAut.OutAut S))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card S)
    (hne : Group.minimalProperIndex S ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1) :
    p * (Group.minimalProperIndex S % p) ≤ Group.minimalProperIndex S :=
  burnessGuralnick_mod_le_of_minimalProperIndex
    (fun M hM ↦ not_mulEquiv_alternating_of_four_lt_card_outAut hout M hM)
    hp hp5 hdvd hne

end BurnessGuralnickBounds

end PaperLib.GroupTheory.FiniteSimpleGroup
