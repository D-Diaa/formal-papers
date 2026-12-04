/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.Prosolvable
public import TauCeti.Topology.Algebra.Group.Profinite.Order
public import TauCeti.Topology.Algebra.Group.Profinite.ProC
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Basic

import PaperLib.GroupTheory.Profinite.ProsolvableHall

/-!
# Finite-Class, Supernatural, and Pro-$p$ Sylow Characterizations of Profinite Hall Theory

This module provides compatibility bridges between the profinite Hall predicates in
`PaperLib.GroupTheory.Profinite.Prosolvable` and `TauCeti`'s pro-$\mathcal{C}$, pro-$p$,
Sylow pro-$p$, and supernatural order/index APIs, all proved under standard Lean axioms.

## Main results

* `PaperLib.ProfiniteGrp.isProSolvable_iff_tauCeti`,
  `PaperLib.ProfiniteGrp.IsProSolvable.of_isProP`: equivalence with finite-solvable
  pro-$\mathcal{C}$ groups and deduction from compact pro-$p$ groups.
* `PaperLib.ProfiniteGrp.isProPi_iff_tauCeti`,
  `PaperLib.ProfiniteGrp.isProPi_singleton_iff_isProP`,
  `PaperLib.ProfiniteGrp.isProPi_iff_profiniteOrder_apply_eq_zero`,
  `PaperLib.ProfiniteGrp.isProPi_iff_support_subset`: characterizations of pro-$\pi$ groups via
  finite $\pi$-group classes, pro-$p$ groups, and supernatural order supports.
* `PaperLib.ProfiniteGrp.isProfiniteHallPiSubgroup_singleton_iff_isProPSylow`,
  `PaperLib.ProfiniteGrp.isProfiniteHallPiSubgroup_iff_profiniteIndex`: identifications of
  profinite Hall $\{p\}$-subgroups with Sylow pro-$p$ subgroups and of profinite Hall
  $\pi$-subgroups via supernatural index divisibility.

## References

* E. D. Bolker, *Inverse limits of solvable groups*, Proc. Amer. Math. Soc. 14 (1963),
  147–152, doi:10.1090/s0002-9939-1963-0144963-8.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Ergebnisse der Mathematik und ihrer
  Grenzgebiete. 3. Folge 40, Springer-Verlag, Berlin (2010), Section 2.3,
  doi:10.1007/978-3-642-01642-4, ISBN 978-3-642-01641-7.
* J. S. Wilson, *Profinite Groups*, London Mathematical Society Monographs, New Series 19,
  Clarendon Press, Oxford (1998), Chapter 2, doi:10.1093/oso/9780198500827.001.0001,
  ISBN 0-19-850082-3.

## Tags

profinite group, prosolvable group, Hall pi-subgroup, Sylow pro-p subgroup, supernatural number
-/

public section

namespace PaperLib.ProfiniteGrp

open _root_.ProfiniteGrp (IsProSolvable IsProPi IsProfiniteHallPiSubgroup
  isProSolvable_iff isProPi_iff isProfiniteHallPiSubgroup_iff
  isProSolvable_nat_perm_fin_three)

universe u v

private theorem quotient_finite_openNormal {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] (U : OpenNormalSubgroup G) :
    Finite (G ⧸ U.toSubgroup) :=
  Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen

/-- On a compact group with separately continuous multiplication, prosolvability coincides with
`TauCeti.IsProC TauCeti.finiteGroupClassSolvable`. -/
theorem isProSolvable_iff_tauCeti (G : Type u) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] :
    IsProSolvable G ↔ TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{v} G := by
  rw [isProSolvable_iff, TauCeti.isProC_iff]
  refine forall_congr' fun U ↦ ?_
  have hfin : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
  rw [TauCeti.finiteGroupClassSolvable_memFinite_iff]
  exact ⟨fun h ↦ ⟨hfin, h⟩, fun h ↦ h.2⟩

/-- Every compact pro-`p` group with separately continuous multiplication is prosolvable. -/
theorem IsProSolvable.of_isProP {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] (hG : TauCeti.IsProP p G) :
    IsProSolvable G :=
  _root_.ProfiniteGrp.IsProSolvable.of_forall_isNilpotent fun U ↦ by
    have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
    exact (TauCeti.isProP_iff.mp hG U).isNilpotent

/-- On a compact group with separately continuous multiplication, being pro-$\pi$ coincides with
`TauCeti.IsProC (TauCeti.finiteGroupClassPi π)`. -/
theorem isProPi_iff_tauCeti (π : Set ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] :
    IsProPi π G ↔ TauCeti.IsProC (TauCeti.finiteGroupClassPi.{v} π) G := by
  rw [isProPi_iff, TauCeti.isProC_iff]
  refine forall_congr' fun U ↦ ?_
  have hfin : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
  rw [TauCeti.finiteGroupClassPi_memFinite_iff]
  exact ⟨fun h ↦ ⟨hfin, h⟩, fun h ↦ h.2⟩

/-- For a prime `p`, being pro-`{p}` is equivalent to being pro-`p` (`TauCeti.IsProP`). -/
theorem isProPi_singleton_iff_isProP {p : ℕ} [Fact p.Prime] (G : Type*) [Group G]
    [TopologicalSpace G] : IsProPi {p} G ↔ TauCeti.IsProP p G := by
  rw [isProPi_iff, TauCeti.isProP_iff]
  exact forall_congr' fun _ ↦ isPiGroup_singleton_iff_isPGroup

/-- A compact topological group is pro-$\pi$ if and only if every prime with nonzero exponent in
its supernatural order lies in $\pi$. -/
theorem isProPi_iff_profiniteOrder_apply_eq_zero {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] :
    IsProPi π G ↔ ∀ p : Nat.Primes, TauCeti.profiniteOrder G p ≠ 0 → (p : ℕ) ∈ π := by
  have hne (p : Nat.Primes) : TauCeti.profiniteOrder G p ≠ 0 ↔
      ∃ U : OpenNormalSubgroup G, (p : ℕ) ∣ Nat.card (G ⧸ U.toSubgroup) := by
    rw [TauCeti.profiniteOrder_apply]
    constructor
    · intro h
      by_contra hnone; push Not at hnone; apply h
      refine le_antisymm (iSup_le fun U ↦ ?_) bot_le
      have hval : padicValNat p (Nat.card (G ⧸ U.toSubgroup)) = 0 := by
        simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (hnone U)
      simp [hval]
    · rintro ⟨U, hdvd⟩ hzero
      have hle : (padicValNat p (Nat.card (G ⧸ U.toSubgroup)) : ℕ∞) ≤ 0 :=
        hzero ▸ le_iSup (fun V : OpenNormalSubgroup G ↦
          (padicValNat p (Nat.card (G ⧸ V.toSubgroup)) : ℕ∞)) U
      have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
      have _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
      have h0 : padicValNat p (Nat.card (G ⧸ U.toSubgroup)) = 0 :=
        ENat.natCast_inj.mp (le_antisymm hle bot_le)
      simp only [Nat.padicValNat_def] at h0
      exact (multiplicity_pos_of_dvd hdvd
        (Nat.finiteMultiplicity_iff.mpr ⟨p.prop.ne_one, Nat.card_pos⟩)).ne' h0
  rw [isProPi_iff]
  constructor
  · intro hG p hp
    obtain ⟨U, hdvd⟩ := (hne p).mp hp
    have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
    exact (isPiGroup_iff_prime_dvd_card.mp (hG U)) p.val p.prop hdvd
  · intro hG U
    have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
    rw [isPiGroup_iff_prime_dvd_card]
    exact fun p hp hdvd ↦ hG ⟨p, hp⟩ ((hne ⟨p, hp⟩).mpr ⟨U, hdvd⟩)

/-- A compact topological group is pro-$\pi$ if and only if the support of its supernatural
order is contained in $\pi$. -/
theorem isProPi_iff_support_subset {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] :
    IsProPi π G ↔
      (TauCeti.profiniteOrder G).support ⊆ {p : Nat.Primes | (p : ℕ) ∈ π} := by
  rw [isProPi_iff_profiniteOrder_apply_eq_zero]
  simp only [Set.subset_def, TauCeti.Supernatural.mem_support, Set.mem_ofPred_eq]

/-- For a prime `p`, a profinite Hall `{p}`-subgroup of a compact group is exactly a Sylow
pro-`p` subgroup (`TauCeti.IsProPSylow`). -/
theorem isProfiniteHallPiSubgroup_singleton_iff_isProPSylow {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] {H : Subgroup G} :
    IsProfiniteHallPiSubgroup {p} H ↔ TauCeti.IsProPSylow p H := by
  rw [isProfiniteHallPiSubgroup_iff, TauCeti.isProPSylow_iff, isProPi_singleton_iff_isProP]
  refine and_congr_right fun _ ↦ and_congr_right fun hP ↦ forall_congr' fun U ↦ ?_
  have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  exact ⟨fun h ↦ h.2 p Fact.out (Set.mem_singleton p), fun hndvd ↦
    ⟨isPiGroup_singleton_iff_isPGroup.mpr (hP.isPGroup_map_mk' U), fun q _ hq ↦ by
      rw [Set.mem_singleton_iff] at hq; rwa [hq]⟩⟩

/-- Supernatural-index characterization of profinite Hall $\pi$-subgroups: a subgroup `H` of a
compact topological group is a profinite Hall $\pi$-subgroup if and only if `H` is closed,
pro-$\pi$, and no prime in $\pi$ divides `H.profiniteIndex`. -/
theorem isProfiniteHallPiSubgroup_iff_profiniteIndex {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} :
    IsProfiniteHallPiSubgroup π H ↔
      IsClosed (H : Set G) ∧ IsProPi π H ∧
        ∀ p : Nat.Primes, (p : ℕ) ∈ π → ¬ (p : TauCeti.Supernatural) ∣ H.profiniteIndex := by
  rw [isProfiniteHallPiSubgroup_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hHpi ↦ ?_
  constructor
  · intro hall p hpπ
    rw [Subgroup.not_dvd_profiniteIndex_iff_forall_not_dvd_index]
    exact fun U ↦ (hall U).not_dvd_index p.prop hpπ
  · intro hidx U
    have _ : Finite (G ⧸ U.toSubgroup) := quotient_finite_openNormal U
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨hHpi.isPiGroup_map_mk' U, fun p hp hpπ ↦ ?_⟩
    exact (Subgroup.not_dvd_profiniteIndex_iff_forall_not_dvd_index H ⟨p, hp⟩).mp
      (hidx ⟨p, hp⟩ hpπ) U

/- Infinite non-abelian witness: on `ℕ → Equiv.Perm (Fin 3)` (with discrete `Equiv.Perm (Fin 3)`
and the product topology), the prosolvable, pro-`{2, 3}`, Sylow pro-`2`, and supernatural
order/index characterizations all hold simultaneously. -/
example :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Infinite (ℕ → Equiv.Perm (Fin 3)) ∧
      ¬ (∀ a b : ℕ → Equiv.Perm (Fin 3), a * b = b * a) ∧
      TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{0} (ℕ → Equiv.Perm (Fin 3)) ∧
      (TauCeti.profiniteOrder (ℕ → Equiv.Perm (Fin 3))).support ⊆
        {p : Nat.Primes | (p : ℕ) ∈ ({2, 3} : Set ℕ)} ∧
      ∃ H : Subgroup (ℕ → Equiv.Perm (Fin 3)),
        TauCeti.IsProPSylow 2 H ∧
          ∀ p : Nat.Primes, (p : ℕ) ∈ ({2} : Set ℕ) →
            ¬ (p : TauCeti.Supernatural) ∣ H.profiniteIndex := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hw := isProSolvable_nat_perm_fin_three
  have hS3_pi : IsPiGroup ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) := by
    rw [isPiGroup_iff_prime_dvd_card]
    intro p hp hdvd
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
      rw [Nat.card_perm]; simp [Nat.factorial]
    rw [h6] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp2 | hp3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3)
  have hpro_pi : IsProPi ({2, 3} : Set ℕ) (ℕ → Equiv.Perm (Fin 3)) :=
    _root_.ProfiniteGrp.IsProPi.pi fun _ ↦ _root_.ProfiniteGrp.IsProPi.of_isPiGroup hS3_pi
  obtain ⟨H, hH⟩ := hw.2.2.2.1
  exact ⟨hw.1, hw.2.1, (isProSolvable_iff_tauCeti _).mp hw.2.2.1,
    isProPi_iff_support_subset.mp hpro_pi,
    H, isProfiniteHallPiSubgroup_singleton_iff_isProPSylow.mp hH,
    (isProfiniteHallPiSubgroup_iff_profiniteIndex.mp hH).2.2⟩

end PaperLib.ProfiniteGrp
