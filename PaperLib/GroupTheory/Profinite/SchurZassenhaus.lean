/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.Prosolvable
public import Mathlib.GroupTheory.Complement
public import TauCeti.Topology.Algebra.Group.Profinite.Index.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Limit
public import TauCeti.Topology.Algebra.Group.Profinite.Order

import PaperLib.GroupTheory.Finite.CoprimeComplement
import PaperLib.GroupTheory.Profinite.ProsolvableHall
import Mathlib.CategoryTheory.CofilteredSystem
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!
# Profinite Schur–Zassenhaus Theorems

This module develops the Schur–Zassenhaus splitting, conjugacy, and normal-uniqueness theorems for
profinite groups under standard Lean axioms.

## Main definitions

* `PaperLib.ProfiniteGrp.CoprimeOrderIndex`: predicate asserting that a subgroup `N ≤ G` has
  coprime quotient order and index `Nat.Coprime (Nat.card (N U / U)) (N U / U).index` in every
  open-normal quotient `G ⧸ U`.
* `PaperLib.ProfiniteGrp.continuousMulEquivQuotientOfIsComplement'`: topological group isomorphism
  `H ≃ₜ* G ⧸ N` induced by any closed complement `H` of a closed normal subgroup `N` in a compact
  topological group `G`.

## Main results

* `PaperLib.ProfiniteGrp.profiniteIndex_eq_profiniteOrder_quotient`: equality
  `N.profiniteIndex = TauCeti.profiniteOrder (G ⧸ N)` for normal subgroups `N`.
* `PaperLib.ProfiniteGrp.coprimeOrderIndex_iff_primeSpectrum_disjoint`,
  `PaperLib.ProfiniteGrp.coprimeOrderIndex_iff_disjoint_support`,
  `PaperLib.ProfiniteGrp.coprimeOrderIndex_iff_inf_eq_one`,
  `PaperLib.ProfiniteGrp.coprimeOrderIndex_iff_profiniteOrder_quotient_primeSpectrum_disjoint`:
  supernatural prime-spectrum characterizations of `CoprimeOrderIndex`.
* `PaperLib.ProfiniteGrp.isClosed_isComplement'_limitSubgroup`,
  `PaperLib.ProfiniteGrp.exists_isClosed_isComplement'`: existence of a closed complement to any
  closed normal subgroup satisfying `CoprimeOrderIndex`.
* `PaperLib.ProfiniteGrp.isProSolvable_exists_conj_isComplement'_of_kernel`,
  `PaperLib.ProfiniteGrp.isProSolvable_exists_conj_isComplement'_of_quotient`,
  `PaperLib.ProfiniteGrp.exists_conj_eq_of_isClosed_isComplement'`,
  `PaperLib.ProfiniteGrp.isProSolvable_splitConjugate_of_kernel`,
  `PaperLib.ProfiniteGrp.isProSolvable_splitConjugate_of_quotient`,
* `PaperLib.ProfiniteGrp.isMulCommutative_splitConjugate`: conjugacy and combined
  splitting-conjugacy theorems when either `N` or `G ⧸ N` is prosolvable (or `N` is abelian).
* `PaperLib.ProfiniteGrp.eq_of_normal_of_isClosed_isComplement'`: uniqueness of a normal closed
  complement without any prosolvability assumption.
* `PaperLib.ProfiniteGrp.schurZassenhaus_nat_zmod_four_noncoprime_counterexample`: non-coprime
  infinite counterexample on `ℕ → Multiplicative (ZMod 4)`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer (2010), Section 2.3.
* J. S. Wilson, *Profinite Groups*, Oxford Univ. Press (1998), Chapter 2.
-/

public section

namespace PaperLib.ProfiniteGrp

open scoped Pointwise
open _root_.ProfiniteGrp (IsProSolvable IsProPi isProSolvable_iff
  isProSolvable_iff_isSolvable_of_discrete isProPi_iff isProSolvable_nat_perm_fin_three)

universe u v

/-! ### Shared private algebraic and topological helpers -/

private theorem exists_mul_eq_of_isComplement' {G : Type*} [Group G] {N H : Subgroup G}
    (hNH : N.IsComplement' H) (g : G) : ∃ n ∈ N, ∃ h ∈ H, n * h = g := by
  obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hnh⟩ := hNH.2 g
  exact ⟨n, hn, h, hh, hnh⟩

private theorem quotient_finite_openNormal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : OpenNormalSubgroup G) :
    Finite (G ⧸ U.toSubgroup) :=
  Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen

private theorem normal_map_mk'_openNormal {G : Type*} [Group G] [TopologicalSpace G]
    (N : Subgroup G) [N.Normal] (U : OpenNormalSubgroup G) :
    (N.map (QuotientGroup.mk' U.toSubgroup)).Normal :=
  Subgroup.Normal.map ‹N.Normal› _ (QuotientGroup.mk'_surjective U.toSubgroup)

private theorem exists_openNormalSubgroup_quotient_card_eq_index {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G]
    (N : Subgroup G) [N.Normal] (U : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup (G ⧸ N),
      Nat.card ((G ⧸ N) ⧸ W.toSubgroup) = (N.map (QuotientGroup.mk' U.toSubgroup)).index := by
  let Wbar : Subgroup (G ⧸ N) := (N ⊔ U.toSubgroup).map (QuotientGroup.mk' N)
  have hWbar_open : IsOpen (Wbar : Set (G ⧸ N)) :=
    QuotientGroup.isOpenMap_coe _ (Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen)
  have _ : Wbar.Normal :=
    Subgroup.Normal.map (Subgroup.sup_normal N U.toSubgroup) _ (QuotientGroup.mk'_surjective N)
  let W : OpenNormalSubgroup (G ⧸ N) := ⟨⟨Wbar, hWbar_open⟩, inferInstance⟩
  let q : G →* (G ⧸ N) ⧸ W.toSubgroup :=
    (QuotientGroup.mk' W.toSubgroup).comp (QuotientGroup.mk' N)
  have hq_ker : q.ker = N ⊔ U.toSubgroup := by
    ext x; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N x ∈ Wbar ↔ x ∈ N ⊔ U.toSubgroup
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hxy : x⁻¹ * y ∈ N := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' N (x⁻¹ * y) = 1
      rw [map_mul, map_inv, hyx, inv_mul_cancel]
    exact (by group : x = y * (x⁻¹ * y)⁻¹) ▸
      (N ⊔ U.toSubgroup).mul_mem hy (Subgroup.mem_sup_left (N.inv_mem hxy))
  refine ⟨W, ?_⟩
  rw [N.index_map_mk'_eq_index_sup U.toSubgroup, ← hq_ker, Subgroup.index_eq_card]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q
    ((QuotientGroup.mk'_surjective W.toSubgroup).comp
      (QuotientGroup.mk'_surjective N))).toEquiv).symm

/-! ### 1. Coprime closed normal subgroups and supernatural prime spectra -/

/-- A subgroup `N` of a topological group `G` has **coprime quotient order and index** if in every
quotient `G ⧸ U` by an open normal subgroup `U`, the order of `N U / U` is coprime to its index
`[G / U : N U / U]`. -/
def CoprimeOrderIndex {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) : Prop :=
  ∀ U : OpenNormalSubgroup G,
    Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)))
      (N.map (QuotientGroup.mk' U.toSubgroup)).index

/-- Unfolding identity for `PaperLib.ProfiniteGrp.CoprimeOrderIndex`. -/
theorem coprimeOrderIndex_def {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    CoprimeOrderIndex N = ∀ U : OpenNormalSubgroup G,
      Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)))
        (N.map (QuotientGroup.mk' U.toSubgroup)).index := by
  rfl

/-- Characterization of `PaperLib.ProfiniteGrp.CoprimeOrderIndex`. -/
theorem coprimeOrderIndex_iff {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) :
    CoprimeOrderIndex N ↔ ∀ U : OpenNormalSubgroup G,
      Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)))
        (N.map (QuotientGroup.mk' U.toSubgroup)).index := by
  rfl

/-- Accessing the coprimality condition at a specific open normal subgroup `U`. -/
theorem CoprimeOrderIndex.coprime_map_mk' {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} (hN : CoprimeOrderIndex N) (U : OpenNormalSubgroup G) :
    Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)))
      (N.map (QuotientGroup.mk' U.toSubgroup)).index := by
  exact hN U

/-- For a normal subgroup `N` of a topological group `G`, the supernatural index
`N.profiniteIndex` equals the supernatural order `TauCeti.profiniteOrder (G ⧸ N)`. -/
theorem profiniteIndex_eq_profiniteOrder_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] :
    N.profiniteIndex = TauCeti.profiniteOrder (G ⧸ N) := by
  ext p; rw [Subgroup.profiniteIndex_apply, TauCeti.profiniteOrder_apply]; apply le_antisymm
  · refine iSup_le fun U ↦ ?_
    obtain ⟨W, hcard⟩ := exists_openNormalSubgroup_quotient_card_eq_index N U
    exact hcard ▸ le_iSup (fun V : OpenNormalSubgroup (G ⧸ N) ↦
      (padicValNat p (Nat.card ((G ⧸ N) ⧸ V.toSubgroup)) : ℕ∞)) W
  · refine iSup_le fun W ↦ ?_
    let U := OpenNormalSubgroup.comap W (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    let q : G →* (G ⧸ N) ⧸ W.toSubgroup :=
      (QuotientGroup.mk' W.toSubgroup).comp (QuotientGroup.mk' N)
    have hq_ker : q.ker = U.toSubgroup := by
      ext x; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact (OpenNormalSubgroup.mem_comap (U := W) (f := QuotientGroup.mk' N)
        (hf := QuotientGroup.continuous_mk)).symm
    have hNU : N ≤ U.toSubgroup := fun x hx ↦ by
      rw [← hq_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
      have hx1 : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      change QuotientGroup.mk' W.toSubgroup (QuotientGroup.mk' N x) = 1; rw [hx1, map_one]
    have hcard : Nat.card ((G ⧸ N) ⧸ W.toSubgroup) =
        (N.map (QuotientGroup.mk' U.toSubgroup)).index := by
      rw [N.index_map_mk'_eq_index_sup U.toSubgroup, sup_of_le_right hNU, ← hq_ker,
        Subgroup.index_eq_card]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q
        ((QuotientGroup.mk'_surjective W.toSubgroup).comp
          (QuotientGroup.mk'_surjective N))).toEquiv).symm
    exact hcard ▸ le_iSup (fun V : OpenNormalSubgroup G ↦
      (padicValNat p (N.map (QuotientGroup.mk' V.toSubgroup)).index : ℕ∞)) U

private theorem prime_dvd_profiniteOrder_subgroup_iff {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) (p : Nat.Primes) :
    (p : TauCeti.Supernatural) ∣ TauCeti.profiniteOrder N ↔
      ∃ U : OpenNormalSubgroup G, (p : ℕ) ∣ Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)) := by
  have _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rw [TauCeti.Supernatural.coe_prime_dvd_iff, N.profiniteOrder_apply_eq_iSup_image p]
  constructor
  · intro h; by_contra hnone; push Not at hnone; apply h
    refine le_antisymm (iSup_le fun U ↦ ?_) bot_le
    rw [show padicValNat p (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup))) = 0 by
      simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (hnone U),
        Nat.cast_zero]
  · rintro ⟨U, hdvd⟩ hzero
    have hle : (padicValNat p (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup))) : ℕ∞) ≤ 0 :=
      hzero ▸ le_iSup (fun V : OpenNormalSubgroup G ↦
        (padicValNat p (Nat.card (N.map (QuotientGroup.mk' V.toSubgroup))) : ℕ∞)) U
    have _ := quotient_finite_openNormal U
    have h0 : padicValNat p (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup))) = 0 :=
      ENat.natCast_inj.mp (le_antisymm hle bot_le)
    simp only [Nat.padicValNat_def] at h0
    exact (multiplicity_pos_of_dvd hdvd
      (Nat.finiteMultiplicity_iff.mpr ⟨p.prop.ne_one, Nat.card_pos⟩)).ne' h0

/-- **Supernatural prime-spectrum equivalence for `CoprimeOrderIndex`**: in a profinite group `G`,
a subgroup `N` has coprime quotient order and index in every finite quotient `G ⧸ U` if and only
if no prime divides both `TauCeti.profiniteOrder N` and `N.profiniteIndex`. -/
theorem coprimeOrderIndex_iff_primeSpectrum_disjoint {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) :
    CoprimeOrderIndex N ↔
      ∀ p : Nat.Primes,
        ¬ ((p : TauCeti.Supernatural) ∣ TauCeti.profiniteOrder N ∧
            (p : TauCeti.Supernatural) ∣ N.profiniteIndex) := by
  rw [coprimeOrderIndex_iff]; constructor
  · intro hcop p ⟨hpN, hpidx⟩
    obtain ⟨U, hU⟩ := (prime_dvd_profiniteOrder_subgroup_iff N p).mp hpN
    have hidx_ex : ∃ V : OpenNormalSubgroup G,
        (p : ℕ) ∣ (N.map (QuotientGroup.mk' V.toSubgroup)).index := by
      by_contra hnone; push Not at hnone
      exact (N.not_dvd_profiniteIndex_iff_forall_not_dvd_index p).mpr hnone hpidx
    obtain ⟨V, hV⟩ := hidx_ex; let W := U ⊓ V
    have hdvd_card : Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)) ∣
        Nat.card (N.map (QuotientGroup.mk' W.toSubgroup)) := by
      let f : ↥(N.map (QuotientGroup.mk' W.toSubgroup)) →*
          ↥(N.map (QuotientGroup.mk' U.toSubgroup)) :=
        { toFun := fun x ↦ ⟨TauCeti.QuotientGroup.mapOfLE inf_le_left x.1, by
            rcases x.2 with ⟨n, hn, hnx⟩
            exact ⟨n, hn, by rw [← hnx, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
              TauCeti.QuotientGroup.mapOfLE_mk]⟩⟩
          map_one' := by ext; exact map_one _
          map_mul' := fun a b ↦ by ext; exact map_mul _ a.1 b.1 }
      exact Subgroup.card_dvd_of_surjective (f := f) fun ⟨_, ⟨n, hn, rfl⟩⟩ ↦
        ⟨⟨QuotientGroup.mk' W.toSubgroup n, ⟨n, hn, rfl⟩⟩, Subtype.ext (by
          change TauCeti.QuotientGroup.mapOfLE inf_le_left (QuotientGroup.mk' W.toSubgroup n) =
            QuotientGroup.mk' U.toSubgroup n
          simp [QuotientGroup.mk'_apply, TauCeti.QuotientGroup.mapOfLE_mk])⟩
    have hdvd_idx : (N.map (QuotientGroup.mk' V.toSubgroup)).index ∣
        (N.map (QuotientGroup.mk' W.toSubgroup)).index := by
      rw [N.index_map_mk'_eq_index_sup V.toSubgroup, N.index_map_mk'_eq_index_sup W.toSubgroup]
      exact Subgroup.index_dvd_of_le (sup_le_sup_left inf_le_right N)
    exact p.prop.not_dvd_one
      ((hcop W).gcd_eq_one ▸ Nat.dvd_gcd (hU.trans hdvd_card) (hV.trans hdvd_idx))
  · intro hspec U; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne; let pr : Nat.Primes := ⟨p, hp⟩
    refine hspec pr ⟨(prime_dvd_profiniteOrder_subgroup_iff N pr).mpr
      ⟨U, hpgcd.trans (Nat.gcd_dvd_left _ _)⟩, ?_⟩
    by_contra hnot
    exact (N.not_dvd_profiniteIndex_iff_forall_not_dvd_index pr).mp hnot U
      (hpgcd.trans (Nat.gcd_dvd_right _ _))

/-- Disjointness of supernatural supports characterizes `CoprimeOrderIndex`. -/
theorem coprimeOrderIndex_iff_disjoint_support {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) :
    CoprimeOrderIndex N ↔
      Disjoint (TauCeti.profiniteOrder N).support N.profiniteIndex.support := by
  rw [coprimeOrderIndex_iff_primeSpectrum_disjoint, Set.disjoint_left]
  exact ⟨fun h p hp1 hp2 ↦ h p
      ⟨(TauCeti.Supernatural.coe_prime_dvd_iff p _).mpr (TauCeti.Supernatural.mem_support.mp hp1),
       (TauCeti.Supernatural.coe_prime_dvd_iff p _).mpr (TauCeti.Supernatural.mem_support.mp hp2)⟩,
    fun h p ⟨hp1, hp2⟩ ↦ h
      ((TauCeti.Supernatural.mem_support).mpr
        ((TauCeti.Supernatural.coe_prime_dvd_iff p _).mp hp1))
      ((TauCeti.Supernatural.mem_support).mpr
        ((TauCeti.Supernatural.coe_prime_dvd_iff p _).mp hp2))⟩

/-- In a profinite group, `CoprimeOrderIndex N` holds if and only if
`TauCeti.profiniteOrder N ⊓ N.profiniteIndex = 1`. -/
theorem coprimeOrderIndex_iff_inf_eq_one {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) :
    CoprimeOrderIndex N ↔ TauCeti.profiniteOrder N ⊓ N.profiniteIndex = 1 := by
  rw [coprimeOrderIndex_iff_primeSpectrum_disjoint, TauCeti.Supernatural.one_eq_bot]; constructor
  · intro h; ext p; rw [TauCeti.Supernatural.inf_apply, TauCeti.Supernatural.bot_apply]
    by_contra hne
    exact h p
      ⟨(TauCeti.Supernatural.coe_prime_dvd_iff p _).mpr (fun hz ↦ hne (by rw [hz, zero_min])),
       (TauCeti.Supernatural.coe_prime_dvd_iff p _).mpr (fun hz ↦ hne (by rw [hz, min_zero]))⟩
  · intro h p ⟨hp1, hp2⟩
    have hp0 := congrArg (fun x : TauCeti.Supernatural ↦ x p) h
    rw [TauCeti.Supernatural.inf_apply, TauCeti.Supernatural.bot_apply] at hp0
    rcases le_total (TauCeti.profiniteOrder N p) (N.profiniteIndex p) with hle | hle
    · exact ((TauCeti.Supernatural.coe_prime_dvd_iff p _).mp hp1) (min_eq_left hle ▸ hp0)
    · exact ((TauCeti.Supernatural.coe_prime_dvd_iff p _).mp hp2) (min_eq_right hle ▸ hp0)

/-- For a normal subgroup `N` of a profinite group `G`, `CoprimeOrderIndex N` holds if and only if
`TauCeti.profiniteOrder N` and `TauCeti.profiniteOrder (G ⧸ N)` have disjoint prime spectra. -/
theorem coprimeOrderIndex_iff_profiniteOrder_quotient_primeSpectrum_disjoint
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] :
    CoprimeOrderIndex N ↔
      ∀ p : Nat.Primes,
        ¬ ((p : TauCeti.Supernatural) ∣ TauCeti.profiniteOrder N ∧
            (p : TauCeti.Supernatural) ∣ TauCeti.profiniteOrder (G ⧸ N)) := by
  rw [coprimeOrderIndex_iff_primeSpectrum_disjoint, profiniteIndex_eq_profiniteOrder_quotient]

/-- An abstract subgroup of finite index and finite coprime order satisfies `CoprimeOrderIndex`. -/
theorem CoprimeOrderIndex.of_coprime {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} (hcop : Nat.Coprime (Nat.card N) N.index) : CoprimeOrderIndex N := by
  intro U
  have hdvd_idx : (N.map (QuotientGroup.mk' U.toSubgroup)).index ∣ N.index := by
    rw [N.index_map_mk'_eq_index_sup U.toSubgroup]; exact Subgroup.index_dvd_of_le le_sup_left
  exact (hcop.coprime_dvd_left (N.card_map_dvd _)).coprime_dvd_right hdvd_idx

/-- On a discrete group, `CoprimeOrderIndex N` reduces to
`Nat.Coprime (Nat.card N) N.index`. -/
theorem coprimeOrderIndex_iff_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (N : Subgroup G) :
    CoprimeOrderIndex N ↔ Nat.Coprime (Nat.card N) N.index := by
  refine ⟨fun hcop ↦ ?_, CoprimeOrderIndex.of_coprime⟩
  let botON : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
  let e : ↥(N.map (QuotientGroup.mk' botON.toSubgroup)) ≃* N :=
    { toFun := fun x ↦ ⟨(QuotientGroup.quotientBot (G := G)) x.1, by
        rcases x.2 with ⟨n, hn, hnx⟩; rw [← hnx]; exact hn⟩
      invFun := fun y ↦ ⟨QuotientGroup.mk' botON.toSubgroup y.1, y.1, y.2, rfl⟩
      left_inv := fun x ↦ by rcases x with ⟨_, ⟨n, hn, rfl⟩⟩; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun a b ↦ by ext; exact map_mul _ a.1 b.1 }
  have hidx : (N.map (QuotientGroup.mk' botON.toSubgroup)).index = N.index := by
    rw [N.index_map_mk'_eq_index_sup botON.toSubgroup]; simp [botON]
  simpa only [Nat.card_congr e.toEquiv, hidx] using hcop botON

/-- If `N` is pro-`π₁`, `G ⧸ N` is pro-`π₂`, and `Disjoint π₁ π₂`, then `CoprimeOrderIndex N`. -/
theorem CoprimeOrderIndex.of_isProPi_of_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {π₁ π₂ : Set ℕ} (hdisj : Disjoint π₁ π₂) (N : Subgroup G) [N.Normal]
    (hN : IsProPi π₁ N) (hQ : IsProPi π₂ (G ⧸ N)) : CoprimeOrderIndex N := by
  intro U
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  have hNpi : IsPiGroup π₁ (N.map (QuotientGroup.mk' U.toSubgroup)) := hN.isPiGroup_map_mk' U
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
  have hpπ₁ : p ∈ π₁ :=
    (isPiGroup_iff_prime_dvd_card.mp hNpi) p hp (hpgcd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨W, hcard⟩ := exists_openNormalSubgroup_quotient_card_eq_index N U
  have _ : Finite ((G ⧸ N) ⧸ W.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen W.toSubgroup W.toOpenSubgroup.isOpen
  have hpπ₂ : p ∈ π₂ := (isPiGroup_iff_prime_dvd_card.mp ((isProPi_iff π₂ (G ⧸ N)).mp hQ W)) p hp
    (hcard ▸ hpgcd.trans (Nat.gcd_dvd_right _ _))
  exact Set.disjoint_left.mp hdisj hpπ₁ hpπ₂

private theorem coprime_of_surjective_continuous {G K : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] {N : Subgroup G} (hN : CoprimeOrderIndex N)
    (f : G →* K) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    CoprimeOrderIndex (N.map f) := by
  intro W; let U := OpenNormalSubgroup.comap W f hf_cont
  let φ := QuotientGroup.map U.toSubgroup W.toSubgroup f
    (fun _ hx ↦ OpenNormalSubgroup.mem_comap.mp hx)
  let eqQ : (G ⧸ U.toSubgroup) ≃* (K ⧸ W.toSubgroup) := MulEquiv.ofBijective φ ⟨fun a b hab ↦ by
      rcases QuotientGroup.mk'_surjective _ a with ⟨x, rfl⟩
      rcases QuotientGroup.mk'_surjective _ b with ⟨y, rfl⟩
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at hab ⊢
      change QuotientGroup.mk' W.toSubgroup (f (x * y⁻¹)) = 1 at hab
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hab
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact OpenNormalSubgroup.mem_comap.mpr hab,
    fun z ↦ by
      rcases QuotientGroup.mk'_surjective W.toSubgroup z with ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨QuotientGroup.mk' _ x, rfl⟩⟩
  have himg : (N.map (QuotientGroup.mk' U.toSubgroup)).map eqQ.toMonoidHom =
      (N.map f).map (QuotientGroup.mk' W.toSubgroup) := by
    ext z; constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨f n, ⟨n, hn, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨QuotientGroup.mk' U.toSubgroup n, ⟨n, hn, rfl⟩, rfl⟩
  have hcard : Nat.card ((N.map f).map (QuotientGroup.mk' W.toSubgroup)) =
      Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)) :=
    himg ▸ Nat.card_congr
      (MulEquiv.subgroupMap eqQ (N.map (QuotientGroup.mk' U.toSubgroup))).symm.toEquiv
  have hidx : ((N.map f).map (QuotientGroup.mk' W.toSubgroup)).index =
      (N.map (QuotientGroup.mk' U.toSubgroup)).index := himg ▸ Subgroup.index_map_equiv _ eqQ
  rw [hcard, hidx]; exact hN U

/-- Transfer of `CoprimeOrderIndex` along a topological group isomorphism. -/
theorem CoprimeOrderIndex.map_continuousMulEquiv {G K : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] {N : Subgroup G} (hN : CoprimeOrderIndex N) (e : G ≃ₜ* K) :
    CoprimeOrderIndex (N.map (e : G →* K)) := by
  exact coprime_of_surjective_continuous hN (e : G →* K) e.continuous e.surjective

/-- Image of a subgroup with `CoprimeOrderIndex` in a quotient by a normal subgroup preserves
`CoprimeOrderIndex`. -/
theorem CoprimeOrderIndex.quotient {G : Type*} [Group G] [TopologicalSpace G] {N K : Subgroup G}
    [K.Normal] (hN : CoprimeOrderIndex N) :
    CoprimeOrderIndex (N.map (QuotientGroup.mk' K)) := by
  exact coprime_of_surjective_continuous hN (QuotientGroup.mk' K) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective K)

/-! ### 2. Profinite Schur–Zassenhaus existence -/

/-- Any closed complement `H` of a closed normal subgroup `N` in a compact topological group `G`
is topologically isomorphic to the quotient `G ⧸ N`. -/
noncomputable def continuousMulEquivQuotientOfIsComplement' {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {N H : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hHclosed : IsClosed (H : Set G)) (hNH : N.IsComplement' H) :
    H ≃ₜ* G ⧸ N :=
  let _ : IsClosed (N : Set G) := hNclosed
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  let e : H ≃* G ⧸ N := hNH.symm.QuotientMulEquiv.symm
  have hcont : Continuous e :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).congr fun x ↦
      (hNH.symm.QuotientMulEquiv_symm_apply x).symm
  { e with
    continuous_toFun := hcont
    continuous_invFun := continuous_iff_isClosed.mpr fun s hs ↦ by
      have himg : (e.symm ⁻¹' s) = (e '' s) := by
        ext y
        exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha⟩
      change IsClosed (e.symm ⁻¹' s)
      rw [himg]
      exact hcont.isClosedMap s hs }

/-- Evaluation of `continuousMulEquivQuotientOfIsComplement'`. -/
@[simp, grind =]
theorem continuousMulEquivQuotientOfIsComplement'_apply {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {N H : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hHclosed : IsClosed (H : Set G)) (hNH : N.IsComplement' H) (x : H) :
    continuousMulEquivQuotientOfIsComplement' hNclosed hHclosed hNH x =
      QuotientGroup.mk' N (x : G) :=
  hNH.symm.QuotientMulEquiv_symm_apply x

/-- Applying `QuotientGroup.mk' N` to the inverse of
`continuousMulEquivQuotientOfIsComplement'` recovers the quotient element. -/
@[grind =]
theorem mk'_continuousMulEquivQuotientOfIsComplement'_symm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {N H : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hHclosed : IsClosed (H : Set G)) (hNH : N.IsComplement' H) (q : G ⧸ N) :
    QuotientGroup.mk' N
        ((continuousMulEquivQuotientOfIsComplement' hNclosed hHclosed hNH).symm q : G) = q := by
  rw [← continuousMulEquivQuotientOfIsComplement'_apply hNclosed hHclosed hNH]
  exact (continuousMulEquivQuotientOfIsComplement' hNclosed hHclosed hNH).apply_symm_apply q

/-- Coercing the inverse of `continuousMulEquivQuotientOfIsComplement'` to `G ⧸ N` recovers
the quotient element. -/
@[simp, grind =]
theorem coe_continuousMulEquivQuotientOfIsComplement'_symm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {N H : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hHclosed : IsClosed (H : Set G)) (hNH : N.IsComplement' H) (q : G ⧸ N) :
    (((continuousMulEquivQuotientOfIsComplement' hNclosed hHclosed hNH).symm q : G) : G ⧸ N) =
      q := by
  simpa only [QuotientGroup.mk'_apply] using
    mk'_continuousMulEquivQuotientOfIsComplement'_symm hNclosed hHclosed hNH q

/-- If `N` and `H` are closed complements in a profinite group `G` and `CoprimeOrderIndex N` holds,
then the quotient images `N U / U` and `H U / U` remain complements in every finite quotient
`G ⧸ U`. -/
theorem CoprimeOrderIndex.isComplement'_map_mk' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {N H : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hHclosed : IsClosed (H : Set G))
    (hNH : N.IsComplement' H) (U : OpenNormalSubgroup G) :
    (N.map (QuotientGroup.mk' U.toSubgroup)).IsComplement'
      (H.map (QuotientGroup.mk' U.toSubgroup)) := by
  have _ := quotient_finite_openNormal U
  have hord : TauCeti.profiniteOrder H = N.profiniteIndex := by
    rw [TauCeti.profiniteOrder_congr
        (continuousMulEquivQuotientOfIsComplement' hNclosed hHclosed hNH),
      profiniteIndex_eq_profiniteOrder_quotient N]
  have hcop_card : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)))
      (Nat.card (H.map (QuotientGroup.mk' U.toSubgroup))) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
    let pr : Nat.Primes := ⟨p, hp⟩
    exact (coprimeOrderIndex_iff_primeSpectrum_disjoint N).mp hcop pr
      ⟨(prime_dvd_profiniteOrder_subgroup_iff N pr).mpr ⟨U, hpgcd.trans (Nat.gcd_dvd_left _ _)⟩,
       hord ▸ (prime_dvd_profiniteOrder_subgroup_iff H pr).mpr
         ⟨U, hpgcd.trans (Nat.gcd_dvd_right _ _)⟩⟩
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard hcop_card) ?_
  ext q; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
  rcases QuotientGroup.mk'_surjective U.toSubgroup q with ⟨g, rfl⟩
  obtain ⟨n, hn, h, hh, hnh⟩ := exists_mul_eq_of_isComplement' hNH g
  exact ⟨QuotientGroup.mk' U.toSubgroup n, ⟨n, hn, rfl⟩,
    QuotientGroup.mk' U.toSubgroup h, ⟨h, hh, rfl⟩, by rw [← map_mul, hnh]⟩

private theorem isComplement'_mapOfLE {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [SeparatelyContinuousMul G]
    {N : Subgroup G} (hcop : CoprimeOrderIndex N) {U V : OpenNormalSubgroup G} (hUV : U ≤ V)
    {K : Subgroup (G ⧸ U.toSubgroup)}
    (hK : (N.map (QuotientGroup.mk' U.toSubgroup)).IsComplement' K) :
    (N.map (QuotientGroup.mk' V.toSubgroup)).IsComplement'
      (K.map (TauCeti.QuotientGroup.mapOfLE hUV)) := by
  let f := TauCeti.QuotientGroup.mapOfLE hUV
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  have _ : Finite (G ⧸ V.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen V.toSubgroup V.toOpenSubgroup.isOpen
  have hNmap : (N.map (QuotientGroup.mk' U.toSubgroup)).map f =
      N.map (QuotientGroup.mk' V.toSubgroup) := by
    rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp_mk']
  have hcopU : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' U.toSubgroup))) (Nat.card K) := by
    rw [← hK.symm.index_eq_card]; exact hcop U
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard
      ((hcopU.coprime_dvd_left (hNmap ▸ Subgroup.card_map_dvd _ f)).coprime_dvd_right
        (Subgroup.card_map_dvd K f)))
    ?_
  ext y; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := TauCeti.QuotientGroup.mapOfLE_surjective hUV y
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_eq_of_isComplement' hK x
  exact ⟨f a, hNmap ▸ ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, by rw [← map_mul, hab]⟩

/-- **Compatible inverse-limit complement**: a compatible family `S` of complements to `N U / U`
in the finite quotients `G ⧸ U` cuts out a closed complement `TauCeti.limitSubgroup S` to a
closed normal subgroup `N` of a profinite group `G`. -/
theorem isClosed_isComplement'_limitSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {N : Subgroup G} (hNclosed : IsClosed (N : Set G))
    (S : ∀ U : OpenNormalSubgroup G,
      {K : Subgroup (G ⧸ U.toSubgroup) // (N.map (QuotientGroup.mk' U.toSubgroup)).IsComplement' K})
    (hS : ∀ ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V),
      (S U).1.map (TauCeti.QuotientGroup.mapOfLE hUV) = (S V).1) :
    IsClosed ((TauCeti.limitSubgroup fun U ↦ (S U).1 : Subgroup G) : Set G) ∧
      N.IsComplement' (TauCeti.limitSubgroup fun U ↦ (S U).1) := by
  let H := TauCeti.limitSubgroup fun U ↦ (S U).1
  refine ⟨TauCeti.isClosed_limitSubgroup _,
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [disjoint_iff_inf_le]; intro x ⟨hxN, hxH⟩; rw [Subgroup.mem_bot]
    refine Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
    rw [← QuotientGroup.eq_one_iff]
    exact (Subgroup.mem_bot).mp ((S U).2.disjoint.le_bot
      ⟨⟨x, hxN, rfl⟩, TauCeti.mem_limitSubgroup_iff.mp hxH U⟩)
  · ext g; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
    let t : OpenNormalSubgroup G → Set G := fun U ↦
      (N : Set G) ∩ (fun n : G ↦ QuotientGroup.mk' U.toSubgroup (n⁻¹ * g)) ⁻¹'
        ((S U).1 : Set (G ⧸ U.toSubgroup))
    have ht_ne (U : OpenNormalSubgroup G) : (t U).Nonempty := by
      obtain ⟨_, ⟨n, hn, hna⟩, b, hb, hab⟩ :=
        exists_mul_eq_of_isComplement' (S U).2 (QuotientGroup.mk' U.toSubgroup g)
      refine ⟨n, hn, ?_⟩
      change QuotientGroup.mk' U.toSubgroup (n⁻¹ * g) ∈ (S U).1
      rw [map_mul, map_inv]
      rwa [show (QuotientGroup.mk' U.toSubgroup n)⁻¹ * QuotientGroup.mk' U.toSubgroup g = b by
        rw [← hna] at hab; rw [← hab]; group]
    have ht_cl (U : OpenNormalSubgroup G) : IsClosed (t U) :=
      hNclosed.inter ((isClosed_discrete _).preimage
        (QuotientGroup.continuous_mk.comp (continuous_inv.mul continuous_const)))
    have ht_mono {W U : OpenNormalSubgroup G} (hWU : W ≤ U) : t W ⊆ t U := by
      intro n ⟨hnN, hnW⟩; refine ⟨hnN, ?_⟩
      change QuotientGroup.mk' U.toSubgroup (n⁻¹ * g) ∈ (S U).1; rw [← hS hWU]
      exact ⟨QuotientGroup.mk' W.toSubgroup (n⁻¹ * g), hnW,
        by simp [QuotientGroup.mk'_apply, TauCeti.QuotientGroup.mapOfLE_mk]⟩
    obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
      (fun U V ↦ ⟨U ⊓ V, ht_mono inf_le_left, ht_mono inf_le_right⟩)
      ht_ne (fun U ↦ (ht_cl U).isCompact) ht_cl
    exact ⟨n, (Set.mem_iInter.mp hn (⊤ : OpenNormalSubgroup G)).1, n⁻¹ * g,
      TauCeti.mem_limitSubgroup_iff.mpr fun U ↦ (Set.mem_iInter.mp hn U).2, by group⟩

open CategoryTheory in
private noncomputable def complementSystem {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {N : Subgroup G} (hcop : CoprimeOrderIndex N) :
    OpenNormalSubgroup G ⥤ Type u where
  obj U :=
    {K : Subgroup (G ⧸ U.toSubgroup) // (N.map (QuotientGroup.mk' U.toSubgroup)).IsComplement' K}
  map {U V} f := ↾fun K ↦
    ⟨K.1.map (TauCeti.QuotientGroup.mapOfLE (leOfHom f)),
      isComplement'_mapOfLE hcop (leOfHom f) K.2⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro K; apply Subtype.ext
    dsimp; rw [TauCeti.QuotientGroup.mapOfLE_refl, Subgroup.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro K; apply Subtype.ext
    dsimp; rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp]

/-- **Profinite Schur–Zassenhaus existence theorem**: if `N` is a closed normal subgroup of a
profinite group `G` satisfying `CoprimeOrderIndex N`, then `N` admits a closed complement `H` in
`G`. -/
theorem exists_isClosed_isComplement' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ N.IsComplement' H := by
  have _ (U : OpenNormalSubgroup G) : Finite ((complementSystem hcop).obj U) :=
    have _ := quotient_finite_openNormal U
    Subtype.finite
  have _ (U : OpenNormalSubgroup G) : Nonempty ((complementSystem hcop).obj U) := by
    have _ := quotient_finite_openNormal U
    have _ := normal_map_mk'_openNormal N U
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime (hcop U)
    exact ⟨⟨K, hK⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (complementSystem hcop)
  refine ⟨TauCeti.limitSubgroup fun U ↦ (s U).1,
    isClosed_isComplement'_limitSubgroup hNclosed s fun U V hUV ↦ ?_⟩
  exact congrArg Subtype.val (hs (CategoryTheory.homOfLE hUV))

/-! ### 3. Profinite Schur–Zassenhaus conjugacy -/

private theorem isClosed_conj_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G)) (g : G) :
    IsClosed ((MulAut.conj g • H : Subgroup G) : Set G) := by
  have heq : ((MulAut.conj g • H : Subgroup G) : Set G) =
      (fun x : G ↦ g⁻¹ * x * g) ⁻¹' (H : Set G) := by
    ext x; rw [SetLike.mem_coe, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [MulAut.conj_apply, mul_assoc] using hy,
      fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  exact heq ▸ hH.preimage (by simpa using IsTopologicalGroup.continuous_conj g⁻¹)

private theorem exists_conj_eq_of_forall_map_mk' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {N H₁ H₂ : Subgroup G} (hNclosed : IsClosed (N : Set G))
    (hH₁closed : IsClosed (H₁ : Set G)) (hH₂closed : IsClosed (H₂ : Set G))
    (hUconj : ∀ U : OpenNormalSubgroup G,
      ∃ q ∈ N.map (QuotientGroup.mk' U.toSubgroup),
        H₂.map (QuotientGroup.mk' U.toSubgroup) =
          (H₁.map (QuotientGroup.mk' U.toSubgroup)).map (MulAut.conj q).toMonoidHom) :
    ∃ n ∈ N, MulAut.conj n • H₁ = H₂ := by
  let t : OpenNormalSubgroup G → Set G := fun U ↦
    (N : Set G) ∩ (QuotientGroup.mk' U.toSubgroup) ⁻¹'
      {q : G ⧸ U.toSubgroup |
        (H₁.map (QuotientGroup.mk' U.toSubgroup)).map (MulAut.conj q).toMonoidHom =
          H₂.map (QuotientGroup.mk' U.toSubgroup)}
  have mem_t {U : OpenNormalSubgroup G} {n : G} : n ∈ t U ↔
      n ∈ N ∧ (MulAut.conj n • H₁).map (QuotientGroup.mk' U.toSubgroup) =
        H₂.map (QuotientGroup.mk' U.toSubgroup) := by
    simp only [t, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    have hc : (MulAut.conj n • H₁).map (QuotientGroup.mk' U.toSubgroup) =
        (H₁.map (QuotientGroup.mk' U.toSubgroup)).map
          (MulAut.conj (QuotientGroup.mk' U.toSubgroup n)).toMonoidHom :=
      Subgroup.map_map_conj H₁ (QuotientGroup.mk' U.toSubgroup) n
    exact and_congr_right fun _ ↦ ⟨fun h' ↦ hc.trans h', fun h' ↦ hc.symm.trans h'⟩
  have ht_ne (U : OpenNormalSubgroup G) : (t U).Nonempty := by
    obtain ⟨q, ⟨n, hn, rfl⟩, hq⟩ := hUconj U; exact ⟨n, hn, hq.symm⟩
  have ht_cl (U : OpenNormalSubgroup G) : IsClosed (t U) :=
    hNclosed.inter ((isClosed_discrete _).preimage QuotientGroup.continuous_mk)
  have ht_mono {V U : OpenNormalSubgroup G} (hVU : V ≤ U) : t V ⊆ t U := by
    intro n hn; rw [mem_t] at hn ⊢; refine ⟨hn.1, ?_⟩
    have hm (R : Subgroup G) :
        (R.map (QuotientGroup.mk' V.toSubgroup)).map (TauCeti.QuotientGroup.mapOfLE hVU) =
          R.map (QuotientGroup.mk' U.toSubgroup) := by
      rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp_mk']
    rw [← hm (MulAut.conj n • H₁), ← hm H₂, hn.2]
  obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun U V ↦ ⟨U ⊓ V, ht_mono inf_le_left, ht_mono inf_le_right⟩)
    ht_ne (fun U ↦ (ht_cl U).isCompact) ht_cl
  refine ⟨n, (mem_t.mp (Set.mem_iInter.mp hn (⊤ : OpenNormalSubgroup G))).1, ?_⟩
  rw [← Subgroup.limitSubgroup_map_mk' (MulAut.conj n • H₁) (isClosed_conj_smul hH₁closed n),
    ← Subgroup.limitSubgroup_map_mk' H₂ hH₂closed]
  exact congrArg TauCeti.limitSubgroup (funext fun U ↦ (mem_t.mp (Set.mem_iInter.mp hn U)).2)

private theorem isSolvable_map_mk'_of_isProSolvable {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {N : Subgroup G} (hNsolv : IsProSolvable N)
    (U : OpenNormalSubgroup G) :
    Group.IsSolvable (N.map (QuotientGroup.mk' U.toSubgroup)) := by
  let NU := N.map (QuotientGroup.mk' U.toSubgroup)
  let φ : N →* NU :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' U.toSubgroup x.1, x.1, x.2, rfl⟩
      map_one' := by ext; exact map_one _
      map_mul' := fun a b ↦ by ext; exact map_mul _ a.1 b.1 }
  exact (isProSolvable_iff_isSolvable_of_discrete NU).mp (hNsolv.of_surjective φ
    (continuous_induced_rng.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val))
    fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext rfl⟩)

open scoped commutatorElement in
private theorem exists_normal_isMulCommutative_le_of_isSolvable {Q : Type*} [Group Q]
    {N : Subgroup Q} [N.Normal] [Group.IsSolvable N] (hNbot : N ≠ ⊥) :
    ∃ A : Subgroup Q, A ≤ N ∧ A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have hsolv : ∃ d : ℕ, Subgroup.derivedSeries N d = ⊥ := ‹Group.IsSolvable N›.solvable
  let d := Nat.find hsolv
  have hd : Subgroup.derivedSeries N d = ⊥ := Nat.find_spec hsolv
  have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
  have hd0 : d ≠ 0 :=
    fun h0 ↦ top_ne_bot (by rw [← Subgroup.derivedSeries_zero N, ← h0]; exact hd)
  obtain ⟨r, hdr⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  let D : Subgroup N := Subgroup.derivedSeries N r
  have hDne : D ≠ ⊥ := Nat.find_min hsolv (show r < d by rw [hdr]; exact Nat.lt_succ_self r)
  have hDr1 : Subgroup.derivedSeries N (r + 1) = ⊥ := by
    rw [← Nat.succ_eq_add_one, ← hdr]; exact hd
  have hDcomm : IsMulCommutative D := ⟨⟨fun a b ↦ Subtype.ext <| by
    have hmem : ⁅(a : N), (b : N)⁆ ∈ Subgroup.derivedSeries N (r + 1) :=
      Subgroup.derivedSeries_succ N r ▸ Subgroup.commutator_mem_commutator a.2 b.2
    rw [hDr1, Subgroup.mem_bot, commutatorElement_def] at hmem
    calc (a : N) * (b : N)
        = (a : N) * (b : N) * (a : N)⁻¹ * (b : N)⁻¹ * ((b : N) * (a : N)) := by group
      _ = (b : N) * (a : N) := by rw [hmem, one_mul]⟩⟩
  let A : Subgroup Q := D.map N.subtype
  have hAN : A ≤ N := fun _ ⟨n, _, hnx⟩ ↦ hnx ▸ n.2
  let conjN (g : Q) : N ≃* N :=
    { toFun := fun n ↦ ⟨g * n.1 * g⁻¹, ‹N.Normal›.conj_mem n.1 n.2 g⟩
      invFun := fun n ↦ ⟨g⁻¹ * n.1 * g, by simpa using ‹N.Normal›.conj_mem n.1 n.2 g⁻¹⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  have hAnorm : A.Normal := ⟨fun x hx g ↦ by
    rcases hx with ⟨n, hn, rfl⟩
    refine ⟨conjN g n, ?_, rfl⟩
    change conjN g n ∈ Subgroup.derivedSeries N r
    rw [← Subgroup.map_derivedSeries_eq (f := (conjN g).toMonoidHom) (conjN g).surjective r]
    exact Subgroup.mem_map_of_mem _ hn⟩
  have hAne : A ≠ ⊥ := fun hAbot ↦ hDne <| by
    rw [eq_bot_iff]; intro d hdD
    have hmem : (d : Q) ∈ A := ⟨d, hdD, rfl⟩
    rw [hAbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
  have hAcomm : IsMulCommutative A := ⟨⟨fun x y ↦ by
    rcases x.2 with ⟨dx, hdx, hx⟩; rcases y.2 with ⟨dy, hdy, hy⟩
    apply Subtype.ext
    have hc := congrArg (fun z : D ↦ (z.1 : Q)) (hDcomm.is_comm.comm ⟨dx, hdx⟩ ⟨dy, hdy⟩)
    simpa [← hx, ← hy] using hc⟩⟩
  exact ⟨A, hAN, hAnorm, hAne, hAcomm⟩

private theorem isComplement'_map_quotient {Q : Type*} [Group Q]
    {N A K : Subgroup Q} [A.Normal]
    (hcop : Nat.Coprime (Nat.card N) N.index) (hK : N.IsComplement' K) :
    (N.map (QuotientGroup.mk' A)).IsComplement' (K.map (QuotientGroup.mk' A)) := by
  let π := QuotientGroup.mk' A
  have hcop_NK : Nat.Coprime (Nat.card (N.map π)) (Nat.card (K.map π)) :=
    (hcop.coprime_dvd_left (N.card_map_dvd π)).coprime_dvd_right
      (hK.symm.index_eq_card ▸ K.card_map_dvd π)
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard hcop_NK) ?_
  ext q; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
  obtain ⟨n, hn, k, hk, hnk⟩ := exists_mul_eq_of_isComplement' hK g
  exact ⟨π n, ⟨n, hn, rfl⟩, π k, ⟨k, hk, rfl⟩, by rw [← map_mul, hnk]⟩

private theorem isComplement'_conj_of_isComplement' {Q : Type*} [Group Q]
    {N K : Subgroup Q} [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hK : N.IsComplement' K) (n₁ : Q) :
    N.IsComplement' (K.map (MulAut.conj n₁).toMonoidHom) := by
  have hc : Nat.card (K.map (MulAut.conj n₁).toMonoidHom) = N.index := by
    rw [hK.symm.index_eq_card]
    exact (Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj n₁) K).toEquiv).symm
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard (hc ▸ hcop)) ?_
  ext g; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨n, hn, k, hk, hnk⟩ := exists_mul_eq_of_isComplement' hK (n₁⁻¹ * g * n₁)
  refine ⟨n₁ * n * n₁⁻¹, ‹N.Normal›.conj_mem n hn n₁,
    n₁ * k * n₁⁻¹, ⟨k, hk, rfl⟩, ?_⟩
  rw [show (n₁ * n * n₁⁻¹) * (n₁ * k * n₁⁻¹) = n₁ * (n * k) * n₁⁻¹ by group, hnk]; group

private theorem isComplement'_subgroupOf_sup {Q : Type*} [Group Q]
    {A N M K : Subgroup Q} [A.Normal] (hAN : A ≤ N) (hKM : K ≤ M) (hAK : A ⊔ K = M)
    (hNK : N.IsComplement' K) :
    (A.subgroupOf M).IsComplement' (K.subgroupOf M) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff_inf_le]; intro x ⟨hxA, hxK⟩; rw [Subgroup.mem_bot]
    exact Subtype.ext (Subgroup.mem_bot.mp (hNK.disjoint.le_bot ⟨hAN hxA, hxK⟩))
  · ext m; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
    have hm : m.1 ∈ ((A ⊔ K : Subgroup Q) : Set Q) := hAK.symm ▸ m.2
    rw [Subgroup.normal_mul] at hm
    rcases hm with ⟨a, ha, k, hk, hak⟩
    exact ⟨⟨a, hAK ▸ Subgroup.mem_sup_left ha⟩, ha, ⟨k, hKM hk⟩, hk, Subtype.ext hak⟩

private theorem schurZassenhaus_solvableKernel_conj :
    ∀ (m : ℕ) {Q : Type u} [Group Q] [Finite Q] {N K₁ K₂ : Subgroup Q}
      [N.Normal] [Group.IsSolvable N],
      Nat.card Q ≤ m →
      Nat.Coprime (Nat.card N) N.index →
      N.IsComplement' K₁ → N.IsComplement' K₂ →
      ∃ n ∈ N, K₂ = K₁.map (MulAut.conj n).toMonoidHom := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q _ _ N K₁ K₂ _ _ hcard hcop h₁ h₂
    by_cases hNbot : N = ⊥
    · have hK_top : ∀ {K : Subgroup Q}, N.IsComplement' K → K = ⊤ := fun {K} hK ↦ by
        rw [eq_top_iff]; intro g _
        obtain ⟨n, hn, k, hk, hnk⟩ := exists_mul_eq_of_isComplement' hK g
        rw [hNbot, Subgroup.mem_bot] at hn; subst hn; simpa [← hnk] using hk
      exact ⟨1, N.one_mem, by simp [hK_top h₁, hK_top h₂]⟩
    · -- Step 1: Extract a nontrivial normal abelian subgroup `A ≤ N` of `Q`.
      obtain ⟨A, hAN, hAnorm, hAne, hAcomm⟩ :=
        exists_normal_isMulCommutative_le_of_isSolvable (Q := Q) hNbot
      have _ : A.Normal := hAnorm
      -- Step 2: Apply the induction hypothesis to the quotient `Q ⧸ A`.
      let π := QuotientGroup.mk' A
      let N' := N.map π
      have _ : N'.Normal := Subgroup.Normal.map ‹N.Normal› π (QuotientGroup.mk'_surjective A)
      let ψ : N →* N' :=
        { toFun := fun n ↦ ⟨π n.1, n.1, n.2, rfl⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
      have _ : Group.IsSolvable N' := Group.isSolvable_of_surjective (f := ψ)
        fun ⟨_, ⟨n, hn, rfl⟩⟩ ↦ ⟨⟨n, hn⟩, Subtype.ext rfl⟩
      have hidx' : N'.index ∣ N.index := by
        rw [N.index_map_mk'_eq_index_sup A]; exact Subgroup.index_dvd_of_le le_sup_left
      have hcop' : Nat.Coprime (Nat.card N') N'.index :=
        (hcop.coprime_dvd_left (N.card_map_dvd π)).coprime_dvd_right hidx'
      have hlt_card : Nat.card (Q ⧸ A) < m := by
        have _ : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hAne
        have h1 : 1 < Nat.card A := Finite.one_lt_card
        have hmul : Nat.card (Q ⧸ A) * Nat.card A = Nat.card Q := by
          rw [← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
        have hlt : Nat.card (Q ⧸ A) < Nat.card Q := by
          calc Nat.card (Q ⧸ A) = Nat.card (Q ⧸ A) * 1 := (mul_one _).symm
            _ < Nat.card (Q ⧸ A) * Nat.card A := Nat.mul_lt_mul_of_pos_left h1 Nat.card_pos
            _ = Nat.card Q := hmul
        exact lt_of_lt_of_le hlt hcard
      obtain ⟨qbar, ⟨n₁, hn₁, rfl⟩, hqbar⟩ :=
        ih (Nat.card (Q ⧸ A)) hlt_card le_rfl hcop'
          (isComplement'_map_quotient hcop h₁) (isComplement'_map_quotient hcop h₂)
      -- Step 3: Conjugate within `M = K₂ ⊔ A` using abelian Schur–Zassenhaus on `A`.
      let K₁'' := K₁.map (MulAut.conj n₁).toMonoidHom
      have hK₁'' : N.IsComplement' K₁'' := isComplement'_conj_of_isComplement' hcop h₁ n₁
      have hmap_eq : K₁''.map π = K₂.map π := by
        rw [Subgroup.map_map_conj K₁ π n₁, ← hqbar]
      let M : Subgroup Q := K₂ ⊔ A
      have hK₁''_le : K₁'' ≤ M := by
        have hcomap := congrArg (Subgroup.comap π) hmap_eq
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap
        exact le_sup_left.trans hcomap.le
      let A_M := A.subgroupOf M
      let B₁ := K₁''.subgroupOf M
      let B₂ := K₂.subgroupOf M
      have _ : A_M.Normal := ⟨fun a ha m ↦ hAnorm.conj_mem a.1 ha m.1⟩
      have _ : IsMulCommutative A_M := ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext <|
        @congrArg A Q _ _ Subtype.val (hAcomm.is_comm.comm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩))⟩⟩
      have hAB₁ : A_M.IsComplement' B₁ := isComplement'_subgroupOf_sup hAN hK₁''_le (by
        have hcomap := congrArg (Subgroup.comap π) hmap_eq
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap
        rw [sup_comm, hcomap]) hK₁''
      have hAB₂ : A_M.IsComplement' B₂ :=
        isComplement'_subgroupOf_sup hAN le_sup_left (sup_comm _ _) h₂
      have hcop_M : Nat.Coprime (Nat.card A_M) A_M.index := by
        have hcA : Nat.card A_M ∣ Nat.card N := by
          have he : Nat.card A_M = Nat.card A :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : A ≤ M)).toEquiv
          exact he ▸ Subgroup.card_dvd_of_le hAN
        have hidxA : A_M.index = N.index := by
          rw [hAB₂.symm.index_eq_card,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : K₂ ≤ M)).toEquiv,
            h₂.symm.index_eq_card]
        exact hidxA ▸ hcop.coprime_dvd_left hcA
      obtain ⟨a, haA, hconjB⟩ :=
        Subgroup.IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcop_M hAB₁ hAB₂
      have hconj_M : K₂ = K₁''.map (MulAut.conj (a : Q)).toMonoidHom := by
        have hmapB := congrArg (Subgroup.map M.subtype) hconjB
        have hB1 : (MulAut.conj a • B₁).map M.subtype =
            K₁''.map (MulAut.conj (a : Q)).toMonoidHom := by
          ext x; constructor
          · rintro ⟨y, ⟨b, hb, hy⟩, rfl⟩
            refine ⟨(b : Q), hb, ?_⟩
            change (a : Q) * (b : Q) * (a : Q)⁻¹ = (y : Q)
            have hy' : a * b * a⁻¹ = y := hy
            exact congrArg Subtype.val hy'
          · rintro ⟨z, hz, rfl⟩
            exact ⟨a * ⟨z, hK₁''_le hz⟩ * a⁻¹, ⟨⟨z, hK₁''_le hz⟩, hz, rfl⟩, rfl⟩
        rw [hB1, Subgroup.map_subgroupOf_eq_of_le (le_sup_left : K₂ ≤ M)] at hmapB
        exact hmapB.symm
      refine ⟨(a : Q) * n₁, N.mul_mem (hAN haA) hn₁, ?_⟩
      rw [hconj_M, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]

/-- **Profinite Schur–Zassenhaus conjugacy (prosolvable kernel)**: if `N` is a closed normal
prosolvable subgroup of a profinite group `G` satisfying `CoprimeOrderIndex N`, then any two
closed complements `H₁, H₂` of `N` are conjugate by an element of `N`. -/
theorem isProSolvable_exists_conj_isComplement'_of_kernel {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hNsolv : IsProSolvable N)
    {H₁ H₂ : Subgroup G} (hH₁closed : IsClosed (H₁ : Set G))
    (hH₂closed : IsClosed (H₂ : Set G)) (h₁ : N.IsComplement' H₁)
    (h₂ : N.IsComplement' H₂) :
    ∃ n ∈ N, MulAut.conj n • H₁ = H₂ := by
  refine exists_conj_eq_of_forall_map_mk' hNclosed hH₁closed hH₂closed fun U ↦ ?_
  have _ := quotient_finite_openNormal U
  have _ := normal_map_mk'_openNormal N U
  have _ : Group.IsSolvable (N.map (QuotientGroup.mk' U.toSubgroup)) :=
    isSolvable_map_mk'_of_isProSolvable hNsolv U
  exact schurZassenhaus_solvableKernel_conj (Nat.card (G ⧸ U.toSubgroup)) le_rfl (hcop U)
    (hcop.isComplement'_map_mk' hNclosed hH₁closed h₁ U)
    (hcop.isComplement'_map_mk' hNclosed hH₂closed h₂ U)

/-- **Profinite Schur–Zassenhaus conjugacy (prosolvable quotient)**: if `N` is a closed normal
subgroup of a profinite group `G` satisfying `CoprimeOrderIndex N` and `G ⧸ N` is prosolvable,
then any two closed complements `H₁, H₂` of `N` are conjugate by an element of `N`. -/
theorem isProSolvable_exists_conj_isComplement'_of_quotient {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hQsolv : IsProSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (hH₁closed : IsClosed (H₁ : Set G))
    (hH₂closed : IsClosed (H₂ : Set G)) (h₁ : N.IsComplement' H₁)
    (h₂ : N.IsComplement' H₂) :
    ∃ n ∈ N, MulAut.conj n • H₁ = H₂ := by
  refine exists_conj_eq_of_forall_map_mk' hNclosed hH₁closed hH₂closed fun U ↦ ?_
  have _ := quotient_finite_openNormal U
  let NU := N.map (QuotientGroup.mk' U.toSubgroup)
  have _ : NU.Normal := normal_map_mk'_openNormal N U
  have _ : Group.IsSolvable ((G ⧸ U.toSubgroup) ⧸ NU) := by
    let q : G ⧸ N →* (G ⧸ U.toSubgroup) ⧸ NU :=
      QuotientGroup.lift N ((QuotientGroup.mk' NU).comp (QuotientGroup.mk' U.toSubgroup))
        fun x hx ↦ by
          change QuotientGroup.mk' NU (QuotientGroup.mk' U.toSubgroup x) = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ⟨x, hx, rfl⟩
    exact (isProSolvable_iff_isSolvable_of_discrete _).mp (hQsolv.of_surjective q
      (continuous_coinduced_dom.mpr (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk))
      fun z ↦ by
        rcases QuotientGroup.mk'_surjective NU z with ⟨y, rfl⟩
        rcases QuotientGroup.mk'_surjective U.toSubgroup y with ⟨x, rfl⟩
        exact ⟨QuotientGroup.mk' N x, rfl⟩)
  obtain ⟨q, hq, hconj⟩ := Subgroup.IsComplement'.exists_mem_map_conj_eq_of_isSolvable_quotient
    (hcop U) (hcop.isComplement'_map_mk' hNclosed hH₁closed h₁ U)
    (hcop.isComplement'_map_mk' hNclosed hH₂closed h₂ U)
  exact ⟨q, hq, hconj.symm⟩

/-- **Profinite Schur–Zassenhaus conjugacy**: if `N` is a closed normal subgroup of a profinite
group `G` satisfying `CoprimeOrderIndex N`, and either `N` or `G ⧸ N` is prosolvable, then any
two closed complements of `N` are conjugate by an element of `N`. -/
theorem exists_conj_eq_of_isClosed_isComplement' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hsolv : IsProSolvable N ∨ IsProSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (hH₁closed : IsClosed (H₁ : Set G))
    (hH₂closed : IsClosed (H₂ : Set G)) (h₁ : N.IsComplement' H₁)
    (h₂ : N.IsComplement' H₂) :
    ∃ n ∈ N, MulAut.conj n • H₁ = H₂ := by
  rcases hsolv with hN | hQ
  · exact isProSolvable_exists_conj_isComplement'_of_kernel N hNclosed hcop hN hH₁closed hH₂closed
      h₁ h₂
  · exact isProSolvable_exists_conj_isComplement'_of_quotient N hNclosed hcop hQ hH₁closed
      hH₂closed h₁ h₂

/-- **Profinite Schur–Zassenhaus splitting and conjugacy (prosolvable kernel)**. -/
theorem isProSolvable_splitConjugate_of_kernel {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hNsolv : IsProSolvable N) :
    (∃ H : Subgroup G, IsClosed (H : Set G) ∧ N.IsComplement' H) ∧
      (∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
        N.IsComplement' H₁ → N.IsComplement' H₂ → ∃ n ∈ N, MulAut.conj n • H₁ = H₂) := by
  exact ⟨exists_isClosed_isComplement' N hNclosed hcop, fun H₁ H₂ h₁c h₂c h₁ h₂ ↦
    isProSolvable_exists_conj_isComplement'_of_kernel N hNclosed hcop hNsolv h₁c h₂c h₁ h₂⟩

/-- **Profinite Schur–Zassenhaus splitting and conjugacy (prosolvable quotient)**. -/
theorem isProSolvable_splitConjugate_of_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hQsolv : IsProSolvable (G ⧸ N)) :
    (∃ H : Subgroup G, IsClosed (H : Set G) ∧ N.IsComplement' H) ∧
      (∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
        N.IsComplement' H₁ → N.IsComplement' H₂ → ∃ n ∈ N, MulAut.conj n • H₁ = H₂) := by
  exact ⟨exists_isClosed_isComplement' N hNclosed hcop, fun H₁ H₂ h₁c h₂c h₁ h₂ ↦
    isProSolvable_exists_conj_isComplement'_of_quotient N hNclosed hcop hQsolv h₁c h₂c h₁ h₂⟩

/-- **Abelian-kernel profinite Schur–Zassenhaus splitting and conjugacy**: if `N` is a closed
normal abelian subgroup of a profinite group `G` satisfying `CoprimeOrderIndex N`, then `N` admits
a closed complement and any two closed complements are `N`-conjugate. -/
theorem isMulCommutative_splitConjugate {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] [hNcomm : IsMulCommutative N]
    (hNclosed : IsClosed (N : Set G)) (hcop : CoprimeOrderIndex N) :
    (∃ H : Subgroup G, IsClosed (H : Set G) ∧ N.IsComplement' H) ∧
      (∀ H₁ H₂ : Subgroup G, IsClosed (H₁ : Set G) → IsClosed (H₂ : Set G) →
        N.IsComplement' H₁ → N.IsComplement' H₂ → ∃ n ∈ N, MulAut.conj n • H₁ = H₂) := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hNcomm.is_comm.comm }
  exact isProSolvable_splitConjugate_of_kernel N hNclosed hcop (IsProSolvable.of_isSolvable N)

/-- **Uniqueness of a normal closed complement**: if `N` has `CoprimeOrderIndex N` and admits a
closed normal complement `H₁`, then every closed complement `H₂` of `N` equals `H₁` (without
assuming prosolvability). -/
theorem eq_of_normal_of_isClosed_isComplement' {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {N H₁ H₂ : Subgroup G} [N.Normal] (hNclosed : IsClosed (N : Set G))
    (hcop : CoprimeOrderIndex N) (hH₁closed : IsClosed (H₁ : Set G))
    (hH₂closed : IsClosed (H₂ : Set G)) (hH₁norm : H₁.Normal)
    (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) : H₁ = H₂ := by
  have hmap_eq (U : OpenNormalSubgroup G) :
      H₂.map (QuotientGroup.mk' U.toSubgroup) = H₁.map (QuotientGroup.mk' U.toSubgroup) := by
    have _ := quotient_finite_openNormal U
    have hU1 := hcop.isComplement'_map_mk' hNclosed hH₁closed h₁ U
    have hU2 := hcop.isComplement'_map_mk' hNclosed hH₂closed h₂ U
    let H₁U := H₁.map (QuotientGroup.mk' U.toSubgroup)
    let H₂U := H₂.map (QuotientGroup.mk' U.toSubgroup)
    let NU := N.map (QuotientGroup.mk' U.toSubgroup)
    have _ : H₁U.Normal := Subgroup.Normal.map hH₁norm _ (QuotientGroup.mk'_surjective U.toSubgroup)
    have hcopU : Nat.Coprime (Nat.card NU) (Nat.card H₂U) := by
      rw [← hU2.symm.index_eq_card]; exact hcop U
    have hq_card : Nat.card ((G ⧸ U.toSubgroup) ⧸ H₁U) = Nat.card NU := by
      rw [← Subgroup.index_eq_card, hU1.index_eq_card]
    have hle : H₂U ≤ H₁U := fun x hx ↦ by
      let f : H₂U →* (G ⧸ U.toSubgroup) ⧸ H₁U := (QuotientGroup.mk' H₁U).comp H₂U.subtype
      exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes hcopU.symm
          ((orderOf_map_dvd f ⟨x, hx⟩).trans (orderOf_dvd_natCard _))
          (hq_card ▸ orderOf_dvd_natCard _)))
    exact Subgroup.eq_of_le_of_card_ge hle
      (by rw [← hU2.symm.index_eq_card, ← hU1.symm.index_eq_card])
  refine le_antisymm ?_ ?_
  · rw [Subgroup.eq_iInf_sup_openNormalSubgroup H₂ hH₂closed]; refine le_iInf fun U ↦ ?_
    exact (Subgroup.le_comap_map _ _).trans (by
      rw [← hmap_eq U, Subgroup.comap_map_eq, QuotientGroup.ker_mk'])
  · rw [Subgroup.eq_iInf_sup_openNormalSubgroup H₁ hH₁closed]; refine le_iInf fun U ↦ ?_
    exact (Subgroup.le_comap_map _ _).trans (by
      rw [hmap_eq U, Subgroup.comap_map_eq, QuotientGroup.ker_mk'])

/-! ### 4. Infinite nontrivial verification and non-coprime counterexample -/

private theorem isComplement'_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {A B : ∀ i, Subgroup (G i)} (hAB : ∀ i, (A i).IsComplement' (B i)) :
    (Subgroup.pi Set.univ A).IsComplement' (Subgroup.pi Set.univ B) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff_inf_le]; intro x ⟨hxA, hxB⟩; rw [Subgroup.mem_bot]; funext i
    exact (Subgroup.mem_bot).mp ((hAB i).disjoint.le_bot ⟨hxA i trivial, hxB i trivial⟩)
  · ext g; simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_univ, iff_true]
    choose a ha b hb hab using fun i ↦ exists_mul_eq_of_isComplement' (hAB i) (g i)
    exact ⟨a, fun i _ ↦ ha i, b, fun i _ ↦ hb i, funext hab⟩

private theorem schurZassenhaus_nat_perm_fin_three_witness :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let N : Subgroup (ℕ → Equiv.Perm (Fin 3)) :=
      Subgroup.pi Set.univ fun _ ↦ alternatingGroup (Fin 3)
    let H₁ : Subgroup (ℕ → Equiv.Perm (Fin 3)) :=
      Subgroup.pi Set.univ fun _ ↦ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let H₂ : Subgroup (ℕ → Equiv.Perm (Fin 3)) :=
      Subgroup.pi Set.univ fun _ ↦ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
    Infinite (ℕ → Equiv.Perm (Fin 3)) ∧
      ¬ (∀ a b : ℕ → Equiv.Perm (Fin 3), a * b = b * a) ∧
      N.Normal ∧
      IsClosed (N : Set (ℕ → Equiv.Perm (Fin 3))) ∧
      TauCeti.IsProP 3 N ∧
      IsProSolvable N ∧
      CoprimeOrderIndex N ∧
      H₁ ≠ H₂ ∧
      IsClosed (H₁ : Set (ℕ → Equiv.Perm (Fin 3))) ∧
      IsClosed (H₂ : Set (ℕ → Equiv.Perm (Fin 3))) ∧
      N.IsComplement' H₁ ∧
      N.IsComplement' H₂ ∧
      (∀ K₁ K₂ : Subgroup (ℕ → Equiv.Perm (Fin 3)),
        IsClosed (K₁ : Set (ℕ → Equiv.Perm (Fin 3))) →
        IsClosed (K₂ : Set (ℕ → Equiv.Perm (Fin 3))) →
        N.IsComplement' K₁ → N.IsComplement' K₂ → ∃ n ∈ N, MulAut.conj n • K₁ = K₂) := by
  intro _ N H₁ H₂; have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hhall := isProSolvable_nat_perm_fin_three
  have hNnorm : N.Normal := ⟨fun x hx g i _ ↦
    (inferInstance : (alternatingGroup (Fin 3)).Normal).conj_mem (x i) (hx i trivial) (g i)⟩
  have hcl (S : Subgroup (Equiv.Perm (Fin 3))) :
      IsClosed ((Subgroup.pi Set.univ (fun _ : ℕ ↦ S) :
        Subgroup (ℕ → Equiv.Perm (Fin 3))) : Set (ℕ → Equiv.Perm (Fin 3))) :=
    isClosed_set_pi fun _ _ ↦ isClosed_discrete _
  have hcardG0 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have hm := Subgroup.card_mul_index (alternatingGroup (Fin 3))
    rw [hcardG0, show (alternatingGroup (Fin 3)).index = 2 by
      simp [alternatingGroup.index_eq_two (α := Fin 3)]] at hm; omega
  have hcardH10 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  have hcardH20 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  have hcomp₁ : N.IsComplement' H₁ := isComplement'_pi fun _ ↦ Subgroup.isComplement'_of_coprime
    (by rw [hcardA3, hcardH10, hcardG0]) (by rw [hcardA3, hcardH10]; decide)
  have hcomp₂ : N.IsComplement' H₂ := isComplement'_pi fun _ ↦ Subgroup.isComplement'_of_coprime
    (by rw [hcardA3, hcardH20, hcardG0]) (by rw [hcardA3, hcardH20]; decide)
  have hN_3p : IsPGroup 3 N := fun x ↦ ⟨1, Subtype.ext (funext fun i ↦ by
    have hp : (⟨x.1 i, x.2 i trivial⟩ : alternatingGroup (Fin 3)) ^
        Fintype.card (alternatingGroup (Fin 3)) = 1 := pow_card_eq_one
    rw [Nat.card_eq_fintype_card.symm.trans hcardA3] at hp
    simpa [pow_one] using congrArg Subtype.val hp)⟩
  have hN_3pi : IsProPi {3} N :=
    _root_.ProfiniteGrp.IsProPi.of_isPiGroup (isPiGroup_singleton_iff_isPGroup.mpr hN_3p)
  have hNpro3 : TauCeti.IsProP 3 N := hN_3p.isProP
  have hNsolv : IsProSolvable N := hhall.2.2.1.subgroup N
  have hH₁_2p : IsPGroup 2 H₁ := fun x ↦ ⟨1, Subtype.ext (funext fun i ↦ by
    have hp : (⟨x.1 i, x.2 i trivial⟩ : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ^
        Fintype.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 1 := pow_card_eq_one
    rw [Nat.card_eq_fintype_card.symm.trans hcardH10] at hp
    simpa [pow_one] using congrArg Subtype.val hp)⟩
  have hQ_pro2 : IsProPi {2} ((ℕ → Equiv.Perm (Fin 3)) ⧸ N) :=
    (_root_.ProfiniteGrp.IsProPi.of_isPiGroup
        (isPiGroup_singleton_iff_isPGroup.mpr hH₁_2p)).of_surjective
      (continuousMulEquivQuotientOfIsComplement' (hcl _) (hcl _) hcomp₁).toMonoidHom
      (continuousMulEquivQuotientOfIsComplement' (hcl _) (hcl _) hcomp₁).continuous
      (continuousMulEquivQuotientOfIsComplement' (hcl _) (hcl _) hcomp₁).surjective
  have hcop : CoprimeOrderIndex N :=
    CoprimeOrderIndex.of_isProPi_of_quotient (by simp : Disjoint ({3} : Set ℕ) {2}) N
      hN_3pi hQ_pro2
  have hne : H₁ ≠ H₂ := fun heq ↦ by
    rcases (heq ▸ fun _ _ ↦ Subgroup.mem_zpowers (Equiv.swap (0 : Fin 3) 1) :
        (fun _ : ℕ ↦ Equiv.swap (0 : Fin 3) 1) ∈ H₂) 0 trivial with ⟨k, hk⟩
    have hfix : ∀ n : ℕ, ((Equiv.swap (0 : Fin 3) 2) ^ n) 1 = 1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide, ih]
    have hk' : (Equiv.swap (0 : Fin 3) 2) ^ k = Equiv.swap (0 : Fin 3) 1 := hk
    have h1 : (Equiv.swap (0 : Fin 3) 1) 1 = 1 := by
      rw [← hk']; cases k with
      | ofNat n => exact hfix n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow,
          show (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap (0 : Fin 3) 2 by decide]
        exact hfix (n + 1)
    exact absurd h1 (by decide)
  exact ⟨hhall.1, hhall.2.1, hNnorm, hcl _, hNpro3, hNsolv, hcop, hne, hcl _, hcl _,
    hcomp₁, hcomp₂, fun K₁ K₂ hK₁c hK₂c hK₁ hK₂ ↦
      isProSolvable_exists_conj_isComplement'_of_kernel N (hcl _) hcop hNsolv hK₁c hK₂c hK₁ hK₂⟩

/-- **Negative non-coprime infinite counterexample**: with the discrete topology on
$\mathbb{Z}/4\mathbb{Z}$ and the product topology on $\mathbb{N} \to \mathbb{Z}/4\mathbb{Z}$,
the closed normal prosolvable subgroup $N = \mathbb{N} \to \langle 2 \rangle$ fails
`CoprimeOrderIndex N` and admits no complement (in particular, no closed complement). -/
theorem schurZassenhaus_nat_zmod_four_noncoprime_counterexample :
    let _ : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
    let N : Subgroup (ℕ → Multiplicative (ZMod 4)) :=
      Subgroup.pi Set.univ fun _ ↦ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    Infinite (ℕ → Multiplicative (ZMod 4)) ∧
      N.Normal ∧
      IsClosed (N : Set (ℕ → Multiplicative (ZMod 4))) ∧
      IsProSolvable N ∧
      ¬ CoprimeOrderIndex N ∧
      ∀ H : Subgroup (ℕ → Multiplicative (ZMod 4)), ¬ N.IsComplement' H := by
  intro _ N; have _ : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  have hinf : Infinite (ℕ → Multiplicative (ZMod 4)) :=
    Infinite.of_injective (fun n k : ℕ ↦ if k = n then Multiplicative.ofAdd (1 : ZMod 4) else 1)
      fun m n hmn ↦ by_contra fun hne ↦ by
        have h := congrFun hmn m; simp only [↓reduceIte, hne] at h
        exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hNnorm : N.Normal := ⟨fun x hx g i _ ↦ by
    rw [show (g * x * g⁻¹) i = x i by
      change g i * x i * (g i)⁻¹ = x i; rw [mul_comm (g i), mul_inv_cancel_right]]
    exact hx i trivial⟩
  have hNclosed : IsClosed (N : Set (ℕ → Multiplicative (ZMod 4))) :=
    isClosed_set_pi fun _ _ ↦ isClosed_discrete _
  have hNsolv : IsProSolvable N := _root_.ProfiniteGrp.IsProSolvable.of_isSolvable N
  have hnotcop : ¬ CoprimeOrderIndex N := fun hcop ↦ by
    let ev := Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 4)) 0
    let U := OpenNormalSubgroup.comap ⊥ ev (continuous_apply 0)
    have hU := hcop U
    let fMon : (ℕ → Multiplicative (ZMod 4)) ⧸ U.toSubgroup →* Multiplicative (ZMod 4) :=
      QuotientGroup.lift U.toSubgroup ev fun x hx ↦ MonoidHom.mem_ker.mpr
        ((Subgroup.mem_bot).mp ((OpenNormalSubgroup.mem_comap (U := ⊥) (f := ev)
          (hf := continuous_apply 0)).mp hx))
    let f := MulEquiv.ofBijective fMon ⟨fun a b hab ↦ by
        rcases QuotientGroup.mk'_surjective U.toSubgroup a with ⟨x, rfl⟩
        rcases QuotientGroup.mk'_surjective U.toSubgroup b with ⟨y, rfl⟩
        rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at hab ⊢
        change ev (x * y⁻¹) = 1 at hab; change QuotientGroup.mk' U.toSubgroup (x * y⁻¹) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact (OpenNormalSubgroup.mem_comap (U := ⊥) (f := ev)).mpr hab,
      fun a ↦ ⟨QuotientGroup.mk' U.toSubgroup (fun _ ↦ a), rfl⟩⟩
    let N0 : Subgroup (Multiplicative (ZMod 4)) :=
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    have hmap : (N.map (QuotientGroup.mk' U.toSubgroup)).map f.toMonoidHom = N0 := by
      ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx 0 trivial
      · intro hz; exact ⟨QuotientGroup.mk' U.toSubgroup (fun _ ↦ z),
          ⟨fun _ ↦ z, fun _ _ ↦ hz, rfl⟩, rfl⟩
    have hc := Nat.card_congr
      (MulEquiv.subgroupMap f (N.map (QuotientGroup.mk' U.toSubgroup))).toEquiv
    change Nat.card (N.map (QuotientGroup.mk' U.toSubgroup)) =
      Nat.card ((N.map (QuotientGroup.mk' U.toSubgroup)).map f.toMonoidHom) at hc
    have hidx : (N.map (QuotientGroup.mk' U.toSubgroup)).index = N0.index := by
      rw [← hmap]; exact (Subgroup.index_map_equiv _ f).symm
    have hN0_card : Nat.card N0 = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    have hN0_idx : N0.index = 2 := by
      have hm := N0.card_mul_index
      rw [hN0_card, show Nat.card (Multiplicative (ZMod 4)) = 4 by
        rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]] at hm; omega
    rw [hc, hmap, hidx, hN0_card, hN0_idx] at hU; exact absurd hU (by decide)
  refine ⟨hinf, hNnorm, hNclosed, hNsolv, hnotcop, fun H hNH ↦ ?_⟩
  let x : ℕ → Multiplicative (ZMod 4) :=
    fun n ↦ if n = 0 then Multiplicative.ofAdd (1 : ZMod 4) else 1
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_eq_of_isComplement' hNH x
  have ha_sq : ∀ n : ℕ, (a n) ^ 2 = 1 := fun n ↦ by
    rcases ha n trivial with ⟨k, hk⟩
    rw [← (hk : Multiplicative.ofAdd (2 : ZMod 4) ^ k = a n), ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast,
      show (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℕ) = 1 by decide, one_zpow]
  have h0 : a 0 * b 0 = Multiplicative.ofAdd (1 : ZMod 4) := by simpa [x] using congrFun hab 0
  have hsq : (b 0) ^ 2 = Multiplicative.ofAdd (2 : ZMod 4) := by
    have hcomm := (Commute.all (a 0) (b 0)).mul_pow (n := 2)
    rw [h0, ha_sq 0, one_mul] at hcomm; exact hcomm.symm.trans (by decide)
  have hb2_mem : b ^ 2 ∈ N := fun n _ ↦ by
    change (b n) ^ 2 ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    by_cases hn : n = 0
    · subst hn; rw [hsq]; exact Subgroup.mem_zpowers _
    · have hn0 : a n * b n = 1 := by simpa [x, hn] using congrFun hab n
      rw [eq_inv_of_mul_eq_one_right hn0, inv_pow, ha_sq n, inv_one]; exact Subgroup.one_mem _
  have hb20 : (b 0) ^ 2 = 1 := congrFun
    ((Subgroup.mem_bot).mp (hNH.disjoint.le_bot ⟨hb2_mem, Subgroup.pow_mem _ hb 2⟩)) 0
  rw [hsq] at hb20; exact absurd (congrArg Multiplicative.toAdd hb20) (by decide)

end PaperLib.ProfiniteGrp
