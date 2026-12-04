/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Finite.PiNilpotent

/-!
# Thompson's Critical Subgroup and Coprime Automorphisms of Finite $p$-Groups

Following Gorenstein (*Finite Groups*, Ch. 5, §§2–3) and Huppert (*Endliche Gruppen I*,
Ch. III, §13), John G. Thompson's *critical subgroup theorem* produces for any finite $p$-group $P$
($p$ prime) a characteristic subgroup $C \le P$ concentrating nontrivial $p'$-automorphism actions
while retaining nilpotency class at most $2$ and exponent-$p$ center-quotient structure:
1. $C$ is characteristic in $P$ (`C.Characteristic`),
2. $[P, C] \le C \cap C_P(C) = Z(C)$ (`⁅(⊤ : Subgroup P), C⁆ ≤ C ⊓ centralizer C`),
3. $\Phi(C) \le C \cap C_P(C) = Z(C)$ (`(frattini C).map C.subtype ≤ C ⊓ centralizer C`), and
4. $C$ is self-centralizing (`Subgroup.centralizer (C : Set P) ≤ C`).

Every Thompson critical subgroup satisfies $C_P(C) = Z(C)$ and has nilpotency class at most $2$.
Existence follows by choosing a characteristic subgroup $C \le P$ satisfying (2) and (3) of
maximal order and lifting a central $p$-socle from $C_P(C) / Z(C)$ in $P / Z(C)$ if
$C_P(C) \not\le C$. Any $p'$-automorphism fixing $C$ pointwise stabilizes the normal chain
$P \ge C \ge 1$ and is therefore the identity
(`IsPGroup.eq_one_of_coprime_eq_on_isThompsonCritical`), proved via a multiplicative wrapper
around `eq_one_of_isPiGroup_compl_stabilizes_chain` alongside Hall's abelian $\Omega_1$-lemma.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Subgroup.IsThompsonCritical`: predicate asserting that a subgroup $C \le P$ is Thompson
  critical.
* `Subgroup.thompsonCritical`: a chosen Thompson critical subgroup of a finite $p$-group $P$.

## Main results

* `Subgroup.isThompsonCritical_def`, `Subgroup.isThompsonCritical_iff`,
  `Subgroup.IsThompsonCritical.characteristic`, `Subgroup.IsThompsonCritical.normal`,
  `Subgroup.IsThompsonCritical.commutator_top_le`, `Subgroup.IsThompsonCritical.frattini_le`,
  `Subgroup.IsThompsonCritical.centralizer_le`, `Subgroup.inf_centralizer_eq_map_center`,
  `Subgroup.IsThompsonCritical.centralizer_eq_map_center`,
  `Subgroup.IsThompsonCritical.commutator_top_le_centralizer`,
  `Subgroup.IsThompsonCritical.commutator_top_le_map_center`,
  `Subgroup.IsThompsonCritical.commutator_le_center`, `Subgroup.IsThompsonCritical.isNilpotent`,
  `Subgroup.IsThompsonCritical.nilpotencyClass_le_two`,
  `Subgroup.IsThompsonCritical.map_mulEquiv`, `Subgroup.isThompsonCritical_map_mulEquiv_iff`:
  characterizations, centralizer identity, nilpotency class $\le 2$, and isomorphism invariance.
* `IsPGroup.exists_isThompsonCritical`, `Subgroup.thompsonCritical_def`,
  `Subgroup.thompsonCritical_isThompsonCritical`, `Subgroup.instCharacteristicThompsonCritical`,
  `Subgroup.instNormalThompsonCritical`: Thompson's critical subgroup existence theorem and
  non-canonical choice API.
* `IsPGroup.eq_one_of_coprime_stabilizes_chain`,
  `IsPGroup.eq_one_of_coprime_eq_on_isThompsonCritical`,
  `IsPGroup.eq_one_of_coprime_eq_on_ohm_one_of_isMulCommutative`: multiplicative coprime
  chain-stabilization criterion, Thompson's critical subgroup automorphism theorem, and Philip
  Hall's abelian $\Omega_1$-lemma.
* `IsPGroup.isThompsonCritical_top_dihedralGroup_four`,
  `IsPGroup.isThompsonCritical_zpowers_r_one_dihedralGroup_four`,
  `IsPGroup.not_isThompsonCritical_top_dihedralGroup_eight`,
  `IsPGroup.isThompsonCritical_zpowers_r_one_dihedralGroup_eight`,
  `IsPGroup.isThompsonCritical_top_quaternionGroup_two`,
  `IsPGroup.exists_orderOf_eq_three_fixes_center_quaternionGroup_two`: concrete $2$-group witnesses
  on $D_8$, $D_{16}$, and $Q_8$ illustrating non-uniqueness, properness, and $p = 2$ sharpness.

## References

* D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing **301**, American Mathematical
  Society, Providence, RI, 2007 (reprint of the 1968 original), Ch. 5, §§2–3,
  ISBN 978-0-8218-4342-0.
* B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, Berlin, 1967, Ch. III, §13, doi:10.1007/978-3-642-64981-3.

## Tags

p-group, Thompson critical subgroup, coprime automorphism, chain stabilization, Hall omega lemma
-/

public section

open scoped commutatorElement

namespace Subgroup

/-! ### 1. Thompson Critical Subgroups: Definition and Structural Properties -/

section DefinitionAndBasic

variable {P : Type*} [Group P]

/-- A subgroup $C \le P$ is *Thompson critical* (`Subgroup.IsThompsonCritical C`) if $C$ is
characteristic in $P$, satisfies $[P, C] \le C \cap C_P(C)$ and $\Phi(C) \le C \cap C_P(C)$,
and is self-centralizing ($C_P(C) \le C$). -/
def IsThompsonCritical (C : Subgroup P) : Prop :=
  C.Characteristic ∧
    ⁅(⊤ : Subgroup P), C⁆ ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
    (frattini C).map C.subtype ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
    Subgroup.centralizer (C : Set P) ≤ C

/-- Definitional expansion of `Subgroup.IsThompsonCritical`. -/
theorem isThompsonCritical_def (C : Subgroup P) :
    C.IsThompsonCritical =
      (C.Characteristic ∧
        ⁅(⊤ : Subgroup P), C⁆ ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
        (frattini C).map C.subtype ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
        Subgroup.centralizer (C : Set P) ≤ C) := by
  rfl

/-- Logical characterization of `Subgroup.IsThompsonCritical`. -/
theorem isThompsonCritical_iff (C : Subgroup P) :
    C.IsThompsonCritical ↔
      C.Characteristic ∧
        ⁅(⊤ : Subgroup P), C⁆ ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
        (frattini C).map C.subtype ≤ C ⊓ Subgroup.centralizer (C : Set P) ∧
        Subgroup.centralizer (C : Set P) ≤ C :=
  Iff.rfl

/-- Every Thompson critical subgroup is characteristic in the ambient group. -/
theorem IsThompsonCritical.characteristic {C : Subgroup P} (hC : C.IsThompsonCritical) :
    C.Characteristic :=
  hC.1

/-- Every Thompson critical subgroup is normal in the ambient group. -/
theorem IsThompsonCritical.normal {C : Subgroup P} (hC : C.IsThompsonCritical) :
    C.Normal :=
  let _ := hC.characteristic
  Subgroup.normal_of_characteristic C

/-- In a Thompson critical subgroup $C \le P$, $[P, C] \le C \cap C_P(C)$. -/
theorem IsThompsonCritical.commutator_top_le {C : Subgroup P} (hC : C.IsThompsonCritical) :
    ⁅(⊤ : Subgroup P), C⁆ ≤ C ⊓ Subgroup.centralizer (C : Set P) :=
  hC.2.1

/-- In a Thompson critical subgroup $C \le P$, $\Phi(C) \le C \cap C_P(C)$. -/
theorem IsThompsonCritical.frattini_le {C : Subgroup P} (hC : C.IsThompsonCritical) :
    (frattini C).map C.subtype ≤ C ⊓ Subgroup.centralizer (C : Set P) :=
  hC.2.2.1

/-- Every Thompson critical subgroup $C \le P$ contains its centralizer: $C_P(C) \le C$. -/
theorem IsThompsonCritical.centralizer_le {C : Subgroup P} (hC : C.IsThompsonCritical) :
    Subgroup.centralizer (C : Set P) ≤ C :=
  hC.2.2.2

/-- For any subgroup $C \le P$, the intersection $C \cap C_P(C)$ equals the image of $Z(C)$ in
$P$. -/
theorem inf_centralizer_eq_map_center (C : Subgroup P) :
    C ⊓ Subgroup.centralizer (C : Set P) = (Subgroup.center C).map C.subtype := by
  ext x
  simp only [mem_inf, mem_centralizer_iff, SetLike.mem_coe, mem_map, coe_subtype]
  refine ⟨fun ⟨hxC, hx⟩ ↦ ⟨⟨x, hxC⟩, mem_center_iff.mpr fun y ↦ Subtype.ext (hx y.1 y.2), rfl⟩,
    ?_⟩
  rintro ⟨⟨y, hyC⟩, hyZ, rfl⟩
  exact ⟨hyC, fun h hhC ↦ congrArg Subtype.val (mem_center_iff.mp hyZ ⟨h, hhC⟩)⟩

/-- For any Thompson critical subgroup $C \le P$, $C_P(C) = Z(C)$ (embedded into $P$). -/
theorem IsThompsonCritical.centralizer_eq_map_center {C : Subgroup P}
    (hC : C.IsThompsonCritical) :
    Subgroup.centralizer (C : Set P) = (Subgroup.center C).map C.subtype := by
  rw [← inf_eq_right.mpr hC.centralizer_le, inf_centralizer_eq_map_center]

/-- In a Thompson critical subgroup $C \le P$, $[P, C] \le C_P(C)$. -/
theorem IsThompsonCritical.commutator_top_le_centralizer {C : Subgroup P}
    (hC : C.IsThompsonCritical) :
    ⁅(⊤ : Subgroup P), C⁆ ≤ Subgroup.centralizer (C : Set P) :=
  hC.commutator_top_le.trans inf_le_right

/-- In a Thompson critical subgroup $C \le P$, $[P, C]$ lies in the image of $Z(C)$ in $P$. -/
theorem IsThompsonCritical.commutator_top_le_map_center {C : Subgroup P}
    (hC : C.IsThompsonCritical) :
    ⁅(⊤ : Subgroup P), C⁆ ≤ (Subgroup.center C).map C.subtype :=
  hC.commutator_top_le.trans (inf_centralizer_eq_map_center C).le

/-- Intrinsically, the derived subgroup $[C, C]$ of a Thompson critical subgroup $C \le P$ lies in
its center $Z(C)$. -/
theorem IsThompsonCritical.commutator_le_center {C : Subgroup P} (hC : C.IsThompsonCritical) :
    _root_.commutator C ≤ Subgroup.center C := by
  have hmap : (_root_.commutator C).map C.subtype ≤ (Subgroup.center C).map C.subtype := by
    rw [_root_.commutator_def, map_commutator, map_top, C.range_subtype]
    exact (commutator_mono_left le_top).trans hC.commutator_top_le_map_center
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hmap (mem_map_of_mem C.subtype hx)
  exact C.subtype_injective hyx ▸ hy

private lemma isThompsonCritical_top_lowerCentralSeries_two_eq_bot {C : Subgroup P}
    (hC : C.IsThompsonCritical) :
    (⊤ : Subgroup C).lowerCentralSeries 2 = ⊥ := by
  refine lowerCentralSeries_succ_eq_bot _ ?_
  rw [top_lowerCentralSeries_one]
  exact hC.commutator_le_center

/-- Every Thompson critical subgroup is nilpotent. -/
theorem IsThompsonCritical.isNilpotent {C : Subgroup P} (hC : C.IsThompsonCritical) :
    Group.IsNilpotent C := by
  have hbot : C.lowerCentralSeries 2 = ⊥ := by
    rw [← top_subtype_lowerCentralSeries, isThompsonCritical_top_lowerCentralSeries_two_eq_bot hC,
      map_bot]
  exact isNilpotent_of_lowerCentralSeries_eq_bot hbot

/-- Every Thompson critical subgroup has nilpotency class at most $2$. -/
theorem IsThompsonCritical.nilpotencyClass_le_two {C : Subgroup P} (hC : C.IsThompsonCritical) :
    Group.nilpotencyClass C ≤ 2 :=
  have := hC.isNilpotent
  lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (isThompsonCritical_top_lowerCentralSeries_two_eq_bot hC)

end DefinitionAndBasic

section Isomorphism

private lemma characteristic_map_mulEquiv {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) {C : Subgroup P} (hC : C.Characteristic) :
    (C.map e.toMonoidHom).Characteristic := by
  rw [characteristic_iff_map_eq]
  intro ψ
  let φ : MulAut P := e.trans (ψ.trans e.symm)
  have hcomp : ψ.toMonoidHom.comp e.toMonoidHom = e.toMonoidHom.comp φ.toMonoidHom := by
    ext x; simp [φ]
  rw [map_map, hcomp, ← map_map, characteristic_iff_map_eq.mp hC φ]

private lemma centralizer_map_mulEquiv {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) (C : Subgroup P) :
    Subgroup.centralizer ((C.map e.toMonoidHom : Subgroup Q) : Set Q) =
      (Subgroup.centralizer (C : Set P)).map e.toMonoidHom := by
  ext y
  simp only [mem_centralizer_iff, SetLike.mem_coe, mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨fun hy ↦ ⟨e.symm y, fun h hhC ↦ e.injective ?_, e.apply_symm_apply y⟩, ?_⟩
  · rw [map_mul, map_mul, e.apply_symm_apply]; exact hy (e h) ⟨h, hhC, rfl⟩
  · rintro ⟨x, hx, rfl⟩ z ⟨h, hhC, rfl⟩; rw [← map_mul, ← map_mul, hx h hhC]

private lemma map_frattini_mulEquiv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) :
    (frattini P).map e.toMonoidHom = frattini Q := by
  refine le_antisymm (map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective
    e.surjective)) fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  exact frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hy

/-- Group isomorphisms preserve the property of being Thompson critical (forward direction). -/
theorem IsThompsonCritical.map_mulEquiv {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) {C : Subgroup P} (hC : C.IsThompsonCritical) :
    (C.map e.toMonoidHom).IsThompsonCritical := by
  have heC := characteristic_map_mulEquiv e hC.characteristic
  have hcent := centralizer_map_mulEquiv e C
  have hinf : (C.map e.toMonoidHom) ⊓
      Subgroup.centralizer ((C.map e.toMonoidHom : Subgroup Q) : Set Q) =
      (C ⊓ Subgroup.centralizer (C : Set P)).map e.toMonoidHom := by
    rw [hcent, map_inf _ _ e.toMonoidHom e.injective]
  refine ⟨heC, ?_, ?_, hcent.symm ▸ map_mono hC.centralizer_le⟩
  · rw [hinf, ← map_top_of_surjective e.toMonoidHom e.surjective, ← map_commutator]
    exact map_mono hC.commutator_top_le
  · rw [hinf]
    let eC : ↥C ≃* ↥(C.map e.toMonoidHom) := e.subgroupMap C
    have hcomp : (C.map e.toMonoidHom).subtype.comp eC.toMonoidHom =
        e.toMonoidHom.comp C.subtype := by ext x; rfl
    rw [show (frattini ↥(C.map e.toMonoidHom)).map (C.map e.toMonoidHom).subtype =
      ((frattini C).map C.subtype).map e.toMonoidHom by
      rw [← map_frattini_mulEquiv eC, map_map, hcomp, ← map_map]]
    exact map_mono hC.frattini_le

/-- Group isomorphisms preserve `Subgroup.IsThompsonCritical`. -/
theorem isThompsonCritical_map_mulEquiv_iff {P Q : Type*} [Group P] [Group Q]
    (e : P ≃* Q) (C : Subgroup P) :
    (C.map e.toMonoidHom).IsThompsonCritical ↔ C.IsThompsonCritical := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have heq : (C.map e.toMonoidHom).map e.symm.toMonoidHom = C := by
    rw [map_map]; ext x; simp
  exact heq ▸ h.map_mulEquiv e.symm

end Isomorphism

end Subgroup

/-! ### 2. Existence and Non-Canonical Choice of Thompson's Critical Subgroup -/

namespace IsPGroup

section Existence

private lemma characteristic_centralizer {G : Type*} [Group G] (H : Subgroup G)
    [hH : H.Characteristic] :
    (Subgroup.centralizer (H : Set G)).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [← Subgroup.centralizer_map_mulEquiv φ H, Subgroup.characteristic_iff_map_eq.mp hH φ]

private lemma characteristic_inf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.Characteristic) (hK : K.Characteristic) : (H ⊓ K).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Subgroup.map_inf H K φ.toMonoidHom φ.injective,
    Subgroup.characteristic_iff_map_eq.mp hH φ, Subgroup.characteristic_iff_map_eq.mp hK φ]

private lemma characteristic_sup {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.Characteristic) (hK : K.Characteristic) : (H ⊔ K).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Subgroup.map_sup,
    Subgroup.characteristic_iff_map_eq.mp hH φ, Subgroup.characteristic_iff_map_eq.mp hK φ]

private lemma natCard_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H < K) : Nat.card H < Nat.card K :=
  Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hHK)

private lemma commutator_top_le_iff_le_comap_center {P : Type*} [Group P] {H Z : Subgroup P}
    [Z.Normal] :
    ⁅(⊤ : Subgroup P), H⁆ ≤ Z ↔
      H ≤ (Subgroup.center (P ⧸ Z)).comap (QuotientGroup.mk' Z) := by
  let q := QuotientGroup.mk' Z
  rw [Subgroup.commutator_le]
  refine ⟨fun h x hx ↦ Subgroup.mem_comap.mpr (Subgroup.mem_center_iff.mpr fun y ↦ ?_),
    fun h g _ x hx ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
    have hcomm : q ⁅g, x⁆ = 1 :=
      (QuotientGroup.eq_one_iff ⁅g, x⁆).mpr (h g (Subgroup.mem_top g) x hx)
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hcomm
  · have hcomm : q g * q x = q x * q g := Subgroup.mem_center_iff.mp (h hx) (q g)
    have hq : q ⁅g, x⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm
    exact (QuotientGroup.eq_one_iff ⁅g, x⁆).mp hq

private lemma isThompsonCand_center {P : Type*} [Group P] :
    (Subgroup.center P).Characteristic ∧
      ⁅(⊤ : Subgroup P), Subgroup.center P⁆ ≤
        Subgroup.center P ⊓ Subgroup.centralizer (Subgroup.center P : Set P) ∧
      (frattini (Subgroup.center P)).map (Subgroup.center P).subtype ≤
        Subgroup.center P ⊓ Subgroup.centralizer (Subgroup.center P : Set P) := by
  refine ⟨inferInstance, ?_, le_inf (Subgroup.map_subtype_le _) fun x hx ↦ ?_⟩
  · have hbot : ⁅(⊤ : Subgroup P), Subgroup.center P⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro g _; rw [Subgroup.mem_centralizer_iff]; intro z hz
      exact (Subgroup.mem_center_iff.mp hz g).symm
    rw [hbot]; exact bot_le
  · obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.center_le_centralizer (Subgroup.center P : Set P) y.2

private lemma ohm_one_ne_bot_of_ne_bot {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) {N : Subgroup Q} (hN : N ≠ ⊥) :
    N.ohm p 1 ≠ ⊥ := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  have hcen_ne := IsPGroup.center_ohm_one_ne_bot (hQ.to_subgroup N)
  have hle : ((Subgroup.center ↥N).ohm p 1).map N.subtype ≤ N.ohm p 1 := by
    rw [Subgroup.map_ohm_of_injective N.subtype_injective]
    exact Subgroup.ohm_mono (Subgroup.map_subtype_le _)
  intro hbot
  rw [hbot, le_bot_iff, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] at hle
  exact hcen_ne hle

private lemma characteristic_comap_mk'_of_mapQuotient_eq {P : Type*} [Group P]
    {Z : Subgroup P} [Z.Characteristic] {Mbar : Subgroup (P ⧸ Z)}
    (hMbar : ∀ φ : MulAut P, Mbar.map (MulAut.mapQuotient Z φ).toMonoidHom = Mbar) :
    (Mbar.comap (QuotientGroup.mk' Z)).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_eq]
  intro φ
  let φbar : MulAut (P ⧸ Z) := MulAut.mapQuotient Z φ
  have hq_conj : (QuotientGroup.mk' Z).comp φ.toMonoidHom =
      φbar.toMonoidHom.comp (QuotientGroup.mk' Z) := by
    ext x; exact (MulAut.mapQuotient_mk Z φ x).symm
  have hMbar_comap : Mbar.comap φbar.toMonoidHom = Mbar := by
    have h := Subgroup.comap_map_eq_self_of_injective (f := φbar.toMonoidHom) φbar.injective Mbar
    rwa [hMbar φ] at h
  rw [Subgroup.comap_comap, hq_conj, ← Subgroup.comap_comap, hMbar_comap]

private def centralPTorsionSubgroup (p : ℕ) (Q : Type*) [Group Q] : Subgroup Q where
  carrier := {y : Q | y ∈ Subgroup.center Q ∧ y ^ p = 1}
  mul_mem' {a b} := fun ⟨haZ, hap⟩ ⟨hbZ, hbp⟩ ↦
    ⟨(Subgroup.center Q).mul_mem haZ hbZ,
      by rw [Commute.mul_pow (Subgroup.mem_center_iff.mp haZ b).symm p, hap, hbp, mul_one]⟩
  one_mem' := ⟨one_mem _, one_pow p⟩
  inv_mem' {a} := fun ⟨haZ, hap⟩ ↦
    ⟨(Subgroup.center Q).inv_mem haZ, by rw [inv_pow, hap, inv_one]⟩

/-- **Existence of Thompson's critical subgroup**: every finite $p$-group $P$ ($p$ prime)
possesses a Thompson critical subgroup. -/
theorem exists_isThompsonCritical {p : ℕ} (hp : p.Prime) {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    ∃ C : Subgroup P, C.IsThompsonCritical := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Pick a maximal-order candidate `C` among characteristic subgroups satisfying
  -- `[P, H] ≤ H ⊓ C_P(H)` and `Φ(H) ≤ H ⊓ C_P(H)` (inhabited by `Z(P)`).
  let S : Set (Subgroup P) :=
    {H : Subgroup P | H.Characteristic ∧
      ⁅(⊤ : Subgroup P), H⁆ ≤ H ⊓ Subgroup.centralizer (H : Set P) ∧
      (frattini H).map H.subtype ≤ H ⊓ Subgroup.centralizer (H : Set P)}
  let Sfin : Finset (Subgroup P) := (Set.toFinite S).toFinset
  have hS_ne : Sfin.Nonempty :=
    ⟨Subgroup.center P, (Set.Finite.mem_toFinset _).mpr isThompsonCand_center⟩
  obtain ⟨C, hCSfin, hCmax⟩ := Finset.exists_max_image Sfin (fun H ↦ Nat.card H) hS_ne
  obtain ⟨hC_char, hC_comm, hC_frat⟩ := (Set.Finite.mem_toFinset _).mp hCSfin
  refine ⟨C, hC_char, hC_comm, hC_frat, ?_⟩
  -- Step 2: Assuming `K := C_P(C) ≰ C`, pass to `Q := P ⧸ Z` with `Z := C ⊓ K` and lift the
  -- nontrivial central `p`-socle `Mbar := Ω₁(p, Kbar ⊓ Z(Q))` to `M ≤ P`.
  by_contra hnot
  let K : Subgroup P := Subgroup.centralizer (C : Set P)
  have hK_char : K.Characteristic := characteristic_centralizer C
  have hK_norm : K.Normal := Subgroup.normal_of_characteristic K
  let Z : Subgroup P := C ⊓ K
  have hZ_char : Z.Characteristic := characteristic_inf hC_char hK_char
  have hZ_norm : Z.Normal := Subgroup.normal_of_characteristic Z
  let Q := P ⧸ Z
  let q : P →* Q := QuotientGroup.mk' Z
  have hQ_pgroup : IsPGroup p Q := hP.to_quotient Z
  have : Group.IsNilpotent Q := hQ_pgroup.isNilpotent
  let Kbar : Subgroup Q := K.map q
  have hKbar_norm : Kbar.Normal := Subgroup.Normal.map hK_norm q (QuotientGroup.mk'_surjective Z)
  have hKbar_ne : Kbar ≠ ⊥ := fun hbot ↦ by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    exact hnot (hbot.trans inf_le_left)
  let Nbar : Subgroup Q := Kbar ⊓ Subgroup.center Q
  have hNbar_ne : Nbar ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hKbar_ne
  let Mbar : Subgroup Q := Nbar.ohm p 1
  have hMbar_ne : Mbar ≠ ⊥ := ohm_one_ne_bot_of_ne_bot hQ_pgroup hNbar_ne
  let M : Subgroup P := Mbar.comap q
  -- Step 3: Verify `M` is characteristic in `P`, strictly contains `Z`, and satisfies
  -- `M ≤ K` and `[P, M] ≤ Z`.
  have hMbar_map : ∀ φ : MulAut P, Mbar.map (MulAut.mapQuotient Z φ).toMonoidHom = Mbar := by
    intro φ
    let φbar : MulAut Q := MulAut.mapQuotient Z φ
    have hq_conj : φbar.toMonoidHom.comp q = q.comp φ.toMonoidHom := by
      ext x; exact MulAut.mapQuotient_mk Z φ x
    have hKbar_map : Kbar.map φbar.toMonoidHom = Kbar := by
      rw [show Kbar = K.map q from rfl, Subgroup.map_map, hq_conj, ← Subgroup.map_map,
        Subgroup.characteristic_iff_map_eq.mp hK_char φ]
    have hZbar_map : (Subgroup.center Q).map φbar.toMonoidHom = Subgroup.center Q :=
      Subgroup.characteristic_iff_map_eq.mp inferInstance φbar
    have hNbar_map : Nbar.map φbar.toMonoidHom = Nbar := by
      rw [show Nbar = Kbar ⊓ Subgroup.center Q from rfl,
        Subgroup.map_inf _ _ φbar.toMonoidHom φbar.injective, hKbar_map, hZbar_map]
    change (Nbar.ohm p 1).map (φbar : Q →* Q) = Nbar.ohm p 1
    rw [Subgroup.map_coe_equiv_ohm, ← MulEquiv.toMonoidHom_eq_coe, hNbar_map]
  have hM_char : M.Characteristic := characteristic_comap_mk'_of_mapQuotient_eq hMbar_map
  have hZ_lt_M : Z < M := by
    have hZM : Z ≤ M := by
      rw [← QuotientGroup.ker_mk' Z, ← MonoidHom.comap_bot]; exact Subgroup.comap_mono bot_le
    refine lt_of_le_of_ne hZM fun hEq ↦ hMbar_ne ?_
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z) Mbar,
      Subgroup.eq_bot_iff_forall]
    rintro y ⟨x, hxM, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr (hEq ▸ hxM)
  have hM_le_K : M ≤ K := by
    have h2 : M ≤ Kbar.comap q := Subgroup.comap_mono (Subgroup.ohm_le_self.trans inf_le_left)
    rw [show Kbar = K.map q from rfl, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h2
    exact h2.trans (sup_le le_rfl inf_le_right)
  have hM_comap_center : M ≤ (Subgroup.center Q).comap q :=
    Subgroup.comap_mono (Subgroup.ohm_le_self.trans inf_le_right)
  -- Step 4: Set `C₁ := C ⊔ M` and show `C₁ ∈ Sfin` via the central `p`-torsion subgroup of `Q`.
  let T : Subgroup Q := centralPTorsionSubgroup p Q
  let C₁ : Subgroup P := C ⊔ M
  have hC₁_char : C₁.Characteristic := characteristic_sup hC_char hM_char
  have hZ_le_C₁_inf : Z ≤ C₁ ⊓ Subgroup.centralizer (C₁ : Set P) := by
    refine le_inf (inf_le_left.trans le_sup_left) fun z hzZ ↦ ?_
    rw [Subgroup.mem_centralizer_iff]
    intro x hxC₁
    have hle : C₁ ≤ Subgroup.centralizer ({z} : Set P) := sup_le
      (fun c hcC ↦ Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_iff.mp hzZ.2 c hcC))
      (fun m hmM ↦ Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_iff.mp (hM_le_K hmM) z hzZ.1).symm)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle hxC₁)
  have hC_comap_center : C ≤ (Subgroup.center Q).comap q :=
    commutator_top_le_iff_le_comap_center.mp hC_comm
  have hC₁_comm_Z : ⁅(⊤ : Subgroup P), C₁⁆ ≤ Z :=
    commutator_top_le_iff_le_comap_center.mpr (sup_le hC_comap_center hM_comap_center)
  have hC_map_le_T : C.map q ≤ T := by
    refine Subgroup.map_le_iff_le_comap.mpr fun c hcC ↦ ⟨hC_comap_center hcC, ?_⟩
    have hpow_mem : c ^ p ∈ (frattini C).map C.subtype := by
      rw [(hP.to_subgroup C).frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup,
        Subgroup.map_agemo, Subgroup.map_top, C.range_subtype]
      exact Subgroup.mem_sup_left
        (by simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hcC)
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (c ^ p)).mpr (hC_frat hpow_mem)
  have hM_map_le_T : M.map q ≤ T := by
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z)]
    exact Subgroup.ohm_le_iff.mpr fun x hxN hxp ↦ ⟨hxN.2, by simpa only [pow_one] using hxp⟩
  have hC₁_map_le_T : C₁.map q ≤ T := by
    rw [show C₁ = C ⊔ M from rfl, Subgroup.map_sup]; exact sup_le hC_map_le_T hM_map_le_T
  have hC₁_frat_Z : (frattini C₁).map C₁.subtype ≤ Z := by
    rw [(hP.to_subgroup C₁).frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup,
      Subgroup.map_agemo, Subgroup.map_top, C₁.range_subtype, _root_.commutator_def,
      Subgroup.map_commutator, Subgroup.map_top, C₁.range_subtype]
    refine sup_le (Subgroup.agemo_le_iff.mpr fun x hxC₁ ↦ ?_)
      ((Subgroup.commutator_mono_left le_top).trans hC₁_comm_Z)
    rw [pow_one, ← QuotientGroup.eq_one_iff (x ^ p)]
    change q (x ^ p) = 1
    rw [map_pow]
    exact (hC₁_map_le_T (Subgroup.mem_map_of_mem q hxC₁)).2
  have hC₁_in_Sfin : C₁ ∈ Sfin := (Set.Finite.mem_toFinset (Set.toFinite S)).mpr
    ⟨hC₁_char, hC₁_comm_Z.trans hZ_le_C₁_inf, hC₁_frat_Z.trans hZ_le_C₁_inf⟩
  -- Step 5: `C < C₁` contradicts the maximality of `Nat.card C` in `Sfin`.
  have hnot_le : ¬ C₁ ≤ C := fun hle ↦
    hZ_lt_M.not_ge (le_inf (le_sup_right.trans hle) hM_le_K)
  exact (natCard_lt_of_lt (lt_of_le_of_ne le_sup_left (fun hEq ↦ hnot_le hEq.ge))).not_ge
    (hCmax C₁ hC₁_in_Sfin)

end Existence

end IsPGroup

namespace Subgroup

section ChosenSubgroup

/-- A chosen Thompson critical subgroup of a finite $p$-group $P$ ($p$ prime), obtained via
`Classical.choose` from `IsPGroup.exists_isThompsonCritical`. -/
noncomputable def thompsonCritical {p : ℕ} (hp : p.Prime) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) : Subgroup P :=
  Classical.choose (hP.exists_isThompsonCritical hp)

/-- Definitional unfolding of `Subgroup.thompsonCritical`. -/
theorem thompsonCritical_def {p : ℕ} (hp : p.Prime) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) :
    thompsonCritical hp P hP = Classical.choose (hP.exists_isThompsonCritical hp) := by
  rfl

/-- The subgroup `Subgroup.thompsonCritical hp P hP` is Thompson critical. -/
theorem thompsonCritical_isThompsonCritical {p : ℕ} (hp : p.Prime) (P : Type*) [Group P]
    [Finite P] (hP : IsPGroup p P) :
    (thompsonCritical hp P hP).IsThompsonCritical :=
  Classical.choose_spec (hP.exists_isThompsonCritical hp)

/-- `Subgroup.thompsonCritical hp P hP` is characteristic in $P$. -/
instance instCharacteristicThompsonCritical {p : ℕ} (hp : p.Prime) (P : Type*) [Group P]
    [Finite P] (hP : IsPGroup p P) :
    (thompsonCritical hp P hP).Characteristic :=
  (thompsonCritical_isThompsonCritical hp P hP).characteristic

/-- `Subgroup.thompsonCritical hp P hP` is normal in $P$. -/
instance instNormalThompsonCritical {p : ℕ} (hp : p.Prime) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) :
    (thompsonCritical hp P hP).Normal :=
  (thompsonCritical_isThompsonCritical hp P hP).normal

end ChosenSubgroup

end Subgroup

/-! ### 3. Coprime Automorphisms: Chain Stabilization, Critical Rigidity, and $\Omega_1$-Lemma -/

namespace IsPGroup

section CoprimeAutomorphisms

private lemma mulAut_pow_apply_of_mul_fixed {P : Type*} [Group P] (α : MulAut P)
    {x d : P} (hx : α x = x * d) (hd : α d = d) (k : ℕ) : (α ^ k) x = x * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, hx, map_pow, hd, mul_assoc, ← pow_succ']

private lemma mulAut_zpow_apply_of_mul_fixed {P : Type*} [Group P] (α : MulAut P)
    {x d : P} (hx : α x = x * d) (hd : α d = d) (k : ℤ) : (α ^ k) x = x * d ^ k := by
  have hinv_d : α⁻¹ d = d := α.injective (by rw [MulAut.apply_inv_self, hd])
  have hinv_x : α⁻¹ x = x * d⁻¹ := α.injective (by
    rw [MulAut.apply_inv_self, map_mul, hx, map_inv, hd, mul_assoc, mul_inv_cancel, mul_one])
  cases k with
  | ofNat n => simpa using mulAut_pow_apply_of_mul_fixed α hx hd n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact mulAut_pow_apply_of_mul_fixed α⁻¹ hinv_x (by rw [map_inv, hinv_d]) (n + 1)

/-- **Multiplicative coprime chain-stabilization criterion** (wrapping
`eq_one_of_isPiGroup_compl_stabilizes_chain`): if a finite $p$-group $P$ ($p$ prime) has a normal
subgroup $C \trianglelefteq P$ stabilized pointwise by $\alpha \in \mathrm{Aut}(P)$ of order
coprime to $p$, and $x^{-1}\alpha(x) \in C$ for all $x \in P$, then $\alpha = 1$. -/
theorem eq_one_of_coprime_stabilizes_chain {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) {C : Subgroup P} [hCNorm : C.Normal] {α : MulAut P}
    (hcop : (orderOf α).Coprime p) (hfix : ∀ x ∈ C, α x = x)
    (hstab : ∀ x : P, x⁻¹ * α x ∈ C) :
    α = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Show `Q := ⟨α⟩ ≤ Aut(P)` is a finite `{p}ᶜ`-group.
  let Q := Subgroup.zpowers α
  have : Finite (MulAut P) := Finite.of_injective (fun β : MulAut P ↦ (β : P → P))
    fun _ _ h ↦ MulEquiv.ext (congrFun h)
  have hQ_pi : IsPiGroup ({p}ᶜ : Set ℕ) Q := by
    intro q
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.2
    have hq_pow : q ^ orderOf α = 1 := Subtype.ext (by
      push_cast
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow])
    refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf α, orderOf_pos α, hq_pow⟩,
      fun r _ hdvd hreq ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hreq] at hdvd
    exact hp.not_dvd_one
      ((Nat.dvd_gcd (hdvd.trans (orderOf_dvd_of_pow_eq_one hq_pow)) dvd_rfl).trans
        (by rw [hcop]))
  -- Step 2: Transfer the action of `Q` and the normal chain `P ≥ C ≥ 1` to `Additive P`.
  let eP : P ≃* Multiplicative (Additive P) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Additive.ofMul x)
      invFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hP_pi : IsPiGroup ({p} : Set ℕ) (Multiplicative (Additive P)) :=
    isPiGroup_singleton_iff_isPGroup.mpr (hP.of_equiv eP)
  let Φ : Q →* Multiplicative (AddAut (Additive P)) :=
    { toFun := fun q ↦ Multiplicative.ofAdd (MulEquiv.toAdditive (q : MulAut P))
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let chain : ℕ → AddSubgroup (Additive P)
    | 0 => ⊤
    | 1 => C.toAddSubgroup
    | _ + 2 => ⊥
  have hnorm : ∀ i, (chain i).Normal := fun i ↦ by
    rcases i with _ | _ | i
    · change (⊤ : AddSubgroup (Additive P)).Normal; infer_instance
    · exact ⟨fun a ha b ↦ hCNorm.conj_mem _ ha _⟩
    · change (⊥ : AddSubgroup (Additive P)).Normal; infer_instance
  have hanti : ∀ i < 2, chain (i + 1) ≤ chain i := fun i hi ↦ by
    rcases i with _ | _ | i <;> [exact le_top; exact bot_le; omega]
  -- Step 3: Verify `Q` stabilizes the chain and apply `eq_one_of_isPiGroup_compl_stabilizes_chain`.
  have hchain_stab : ∀ q : Q, ∀ i < 2, ∀ x ∈ chain i, -x + (Φ q).toAdd x ∈ chain (i + 1) := by
    intro q i hi x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.2
    rcases i with _ | _ | i
    · change (Additive.toMul x)⁻¹ * (q : MulAut P) (Additive.toMul x) ∈ C
      let c := (Additive.toMul x)⁻¹ * α (Additive.toMul x)
      have hcC : c ∈ C := hstab (Additive.toMul x)
      have hαx : α (Additive.toMul x) = Additive.toMul x * c := (mul_inv_cancel_left _ _).symm
      rw [← hk, mulAut_zpow_apply_of_mul_fixed α hαx (hfix c hcC) k, inv_mul_cancel_left]
      exact C.zpow_mem hcC k
    · change (Additive.toMul x)⁻¹ * (q : MulAut P) (Additive.toMul x) = 1
      have hαx : α (Additive.toMul x) = Additive.toMul x * 1 := by
        rw [hfix (Additive.toMul x) hx, mul_one]
      rw [← hk, mulAut_zpow_apply_of_mul_fixed α hαx (map_one α) k, one_zpow, mul_one,
        inv_mul_cancel]
    · omega
  have htriv := eq_one_of_isPiGroup_compl_stabilizes_chain hQ_pi hP_pi Φ chain 2 rfl rfl hnorm
    hanti hchain_stab
  ext x
  exact htriv ⟨α, Subgroup.mem_zpowers α⟩ (Additive.ofMul x)

/-- **Thompson's critical subgroup automorphism theorem**: if $p$ is prime, $P$ is a finite
$p$-group, $C \le P$ is a Thompson critical subgroup, and $\alpha \in \mathrm{Aut}(P)$ has order
coprime to $p$ and fixes every element of $C$, then $\alpha = 1$. -/
theorem eq_one_of_coprime_eq_on_isThompsonCritical {p : ℕ} (hp : p.Prime) {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) {C : Subgroup P} (hC : C.IsThompsonCritical) {α : MulAut P}
    (hcop : (orderOf α).Coprime p) (hfix : ∀ x ∈ C, α x = x) :
    α = 1 := by
  have : C.Normal := hC.normal
  refine hP.eq_one_of_coprime_stabilizes_chain hp hcop hfix fun x ↦ hC.centralizer_le ?_
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  have hcomm_mem : ⁅x, c⁆ ∈ C :=
    (hC.commutator_top_le (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hc)).1
  have hα_comm : α ⁅x, c⁆ = ⁅x, c⁆ := hfix ⁅x, c⁆ hcomm_mem
  rw [map_commutatorElement, hfix c hc] at hα_comm
  have hconj : α x * c * (α x)⁻¹ = x * c * x⁻¹ := by
    simpa [commutatorElement_def, mul_assoc] using congrArg (· * c) hα_comm
  calc c * (x⁻¹ * α x)
      = x⁻¹ * (x * c * x⁻¹) * α x := by group
    _ = x⁻¹ * (α x * c * (α x)⁻¹) * α x := by rw [← hconj]
    _ = (x⁻¹ * α x) * c := by group

/-- **Hall's abelian $\Omega_1$-lemma**: if $p$ is prime, $A$ is a finite commutative $p$-group,
and $\alpha \in \mathrm{Aut}(A)$ has order coprime to $p$ and fixes `(⊤ : Subgroup A).ohm p 1`
pointwise, then $\alpha = 1$. -/
theorem eq_one_of_coprime_eq_on_ohm_one_of_isMulCommutative {p : ℕ} (hp : p.Prime)
    {A : Type*} [Group A] [Finite A] [IsMulCommutative A] (hA : IsPGroup p A)
    {α : MulAut A} (hcop : (orderOf α).Coprime p)
    (hfix : ∀ x ∈ (⊤ : Subgroup A).ohm p 1, α x = x) :
    α = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ (n : ℕ) (x : A), orderOf x = n → α x = x from
    MulEquiv.ext fun x ↦ h (orderOf x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hord
    by_cases hxp : x ^ p = 1
    · exact hfix x (Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (by rwa [pow_one]))
    · have hxne1 : x ≠ 1 := fun hx1 ↦ hxp (by rw [hx1, one_pow])
      obtain ⟨k, hk⟩ := hA x
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
        (mt orderOf_eq_one_iff.mp hxne1) (by rw [hr, hr0, pow_zero])
      have hord_lt : orderOf (x ^ p) < n := by
        rw [orderOf_pow' x hp.ne_zero, Nat.gcd_eq_right (hr ▸ dvd_pow_self p hr_pos.ne'), ← hord]
        exact Nat.div_lt_self (orderOf_pos x) hp.one_lt
      have hαxp : α (x ^ p) = x ^ p := ih (orderOf (x ^ p)) hord_lt (x ^ p) rfl
      let d : A := x⁻¹ * α x
      have hdp : d ^ p = 1 := by
        open scoped IsMulCommutative in
        rw [mul_pow, inv_pow, ← map_pow, hαxp, inv_mul_cancel]
      have hαd : α d = d :=
        hfix d (Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (by rwa [pow_one]))
      have hαx : α x = x * d := (mul_inv_cancel_left x (α x)).symm
      have hpow_α : (α ^ orderOf α) x = x * d ^ orderOf α :=
        mulAut_pow_apply_of_mul_fixed α hαx hαd (orderOf α)
      rw [pow_orderOf_eq_one, MulAut.one_apply] at hpow_α
      have hd_ordα : d ^ orderOf α = 1 := mul_left_cancel (by rw [mul_one]; exact hpow_α.symm)
      have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
        (orderOf_dvd_of_pow_eq_one hd_ordα) (orderOf_dvd_of_pow_eq_one hdp))
      rw [hd1, mul_one] at hαx
      exact hαx

end CoprimeAutomorphisms

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `DihedralGroup 4`, `DihedralGroup 8`, and `Q₈` -/

section Witnesses

private lemma dihedral_r_zpow {n : ℕ} (i : ZMod n) (k : ℤ) :
    (DihedralGroup.r i : DihedralGroup n) ^ k = DihedralGroup.r ((k : ZMod n) * i) := by
  have hpow : ∀ m : ℕ,
      (DihedralGroup.r i : DihedralGroup n) ^ m = DihedralGroup.r ((m : ZMod n) * i) := by
    intro m; induction m with
    | zero => rw [pow_zero, DihedralGroup.one_def, Nat.cast_zero, zero_mul]
    | succ m ih =>
      rw [pow_succ, ih, DihedralGroup.r_mul_r, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  cases k with
  | ofNat m => simpa using hpow m
  | negSucc m =>
    rw [zpow_negSucc, hpow (m + 1), DihedralGroup.inv_r]; congr 1; push_cast; ring

private lemma mem_zpowers_r_one_iff {n : ℕ} [NeZero n] {g : DihedralGroup n} :
    g ∈ Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) ↔
      ∃ i : ZMod n, g = DihedralGroup.r i := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ZMod n), by rw [← hk, dihedral_r_zpow, mul_one]⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), by
      rw [hi, dihedral_r_zpow, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩⟩

private lemma zpowers_r_one_ne_top_dihedral {n : ℕ} [NeZero n] :
    Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) ≠ ⊤ := fun htop ↦ by
  obtain ⟨_, hi⟩ := mem_zpowers_r_one_iff.mp (htop.symm ▸ Subgroup.mem_top (DihedralGroup.sr 0))
  cases hi

private lemma zpowers_r_one_characteristic_of_sr_order_two {n : ℕ} (hne : n ≠ 2) [NeZero n] :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).Characteristic := by
  rw [Subgroup.characteristic_iff_le_map]
  intro φ
  refine Subgroup.zpowers_le.mpr ?_
  have hinv_ord : orderOf (φ.symm (DihedralGroup.r (1 : ZMod n))) = n := by
    rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
  cases h : φ.symm (DihedralGroup.r (1 : ZMod n)) with
  | r i =>
    refine ⟨DihedralGroup.r i, mem_zpowers_r_one_iff.mpr ⟨i, rfl⟩, ?_⟩
    change φ (DihedralGroup.r i) = DihedralGroup.r 1
    rw [← h, φ.apply_symm_apply]
  | sr j =>
    have h2 : orderOf (DihedralGroup.sr j) = 2 := by
      refine orderOf_eq_prime ?_ (fun h1 ↦ by cases h1)
      rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
    exact (hne (hinv_ord.symm.trans (h ▸ h2))).elim

private lemma zpowers_r_one_isThompsonCritical_aux {n : ℕ} (hne : n ≠ 2) [NeZero n]
    (hcent : Subgroup.centralizer
      ((Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) : Subgroup (DihedralGroup n)) :
        Set (DihedralGroup n)) ≤ Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))).IsThompsonCritical := by
  let R := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
  have hchar : R.Characteristic := zpowers_r_one_characteristic_of_sr_order_two hne
  have hR_le_cent : R ≤ Subgroup.centralizer (R : Set (DihedralGroup n)) := by
    intro x hx; rw [Subgroup.mem_centralizer_iff]; intro y hy
    obtain ⟨i, rfl⟩ := mem_zpowers_r_one_iff.mp hx
    obtain ⟨j, rfl⟩ := mem_zpowers_r_one_iff.mp hy
    rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  have hcomm_le_R : ⁅(⊤ : Subgroup (DihedralGroup n)), R⁆ ≤ R := by
    rw [Subgroup.commutator_le]; rintro x - y hy
    obtain ⟨j, rfl⟩ := mem_zpowers_r_one_iff.mp hy
    rcases x with i | i
    · rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_r,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
      exact mem_zpowers_r_one_iff.mpr ⟨_, rfl⟩
    · rw [commutatorElement_def, DihedralGroup.inv_sr, DihedralGroup.inv_r,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
      exact mem_zpowers_r_one_iff.mpr ⟨_, rfl⟩
  exact ⟨hchar, le_inf hcomm_le_R (hcomm_le_R.trans hR_le_cent),
    le_inf (Subgroup.map_subtype_le _) ((Subgroup.map_subtype_le _).trans hR_le_cent), hcent⟩

/-- Positive witness on `DihedralGroup 4` ($D_8$, order $8$): the whole group `⊤` is Thompson
critical. -/
theorem isThompsonCritical_top_dihedralGroup_four :
    Nontrivial (DihedralGroup 4) ∧ (⊤ : Subgroup (DihedralGroup 4)).IsThompsonCritical := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, inferInstance, ?_, ?_, fun _ _ ↦ Subgroup.mem_top _⟩
  · rw [Subgroup.commutator_le]; rintro x - y -
    refine ⟨Subgroup.mem_top _, Subgroup.mem_centralizer_iff.mpr fun z _ ↦ ?_⟩
    exact (by decide : ∀ a b c : DihedralGroup 4, c * ⁅a, b⁆ = ⁅a, b⁆ * c) x y z
  · have hfrat : (frattini (⊤ : Subgroup (DihedralGroup 4))).map
        (⊤ : Subgroup (DihedralGroup 4)).subtype = Subgroup.zpowers (DihedralGroup.r 2) := by
      change (frattini ↥(⊤ : Subgroup (DihedralGroup 4))).map Subgroup.topEquiv.toMonoidHom =
        Subgroup.zpowers (DihedralGroup.r 2)
      rw [Subgroup.map_frattini_mulEquiv, frattini_dihedralGroup_four]
    rw [hfrat, Subgroup.zpowers_le]
    refine ⟨Subgroup.mem_top _, Subgroup.mem_centralizer_iff.mpr fun z _ ↦ ?_⟩
    exact (by decide : ∀ a : DihedralGroup 4, a * DihedralGroup.r 2 = DihedralGroup.r 2 * a) z

/-- Non-uniqueness witness on `DihedralGroup 4`: the proper cyclic rotation subgroup
`Subgroup.zpowers (DihedralGroup.r 1)` of order $4$ is also Thompson critical. -/
theorem isThompsonCritical_zpowers_r_one_dihedralGroup_four :
    Nontrivial (DihedralGroup 4) ∧
      Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) ≠ ⊤ ∧
      (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))).IsThompsonCritical := by
  refine ⟨inferInstance, zpowers_r_one_ne_top_dihedral,
    zpowers_r_one_isThompsonCritical_aux (by decide) fun g hg ↦ ?_⟩
  have hcomm := Subgroup.mem_centralizer_iff.mp hg (DihedralGroup.r 1) (Subgroup.mem_zpowers _)
  rcases g with i | i
  · exact mem_zpowers_r_one_iff.mpr ⟨i, rfl⟩
  · revert hcomm; fin_cases i <;> decide

/-- Properness witness on `DihedralGroup 8` ($D_{16}$, order $16$): the whole group `⊤` is not
Thompson critical (its nilpotency class is $3 > 2$). -/
theorem not_isThompsonCritical_top_dihedralGroup_eight :
    ¬ (⊤ : Subgroup (DihedralGroup 8)).IsThompsonCritical := fun htop ↦ by
  have hcomm_mem : ⁅DihedralGroup.sr (0 : ZMod 8), DihedralGroup.r (1 : ZMod 8)⁆ ∈
      ⁅(⊤ : Subgroup (DihedralGroup 8)), (⊤ : Subgroup (DihedralGroup 8))⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hfail := Subgroup.mem_centralizer_iff.mp (htop.commutator_top_le hcomm_mem).2
    (DihedralGroup.sr 0) (Subgroup.mem_top _)
  revert hfail; decide

/-- Positive proper-subgroup witness on `DihedralGroup 8`: `Subgroup.zpowers (DihedralGroup.r 1)`
is a proper Thompson critical subgroup. -/
theorem isThompsonCritical_zpowers_r_one_dihedralGroup_eight :
    Nontrivial (DihedralGroup 8) ∧
      Subgroup.zpowers (DihedralGroup.r (1 : ZMod 8)) ≠ ⊤ ∧
      (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 8))).IsThompsonCritical := by
  refine ⟨inferInstance, zpowers_r_one_ne_top_dihedral,
    zpowers_r_one_isThompsonCritical_aux (by decide) fun g hg ↦ ?_⟩
  have hcomm := Subgroup.mem_centralizer_iff.mp hg (DihedralGroup.r 1) (Subgroup.mem_zpowers _)
  rcases g with i | i
  · exact mem_zpowers_r_one_iff.mpr ⟨i, rfl⟩
  · revert hcomm; fin_cases i <;> decide

private lemma isPGroup_two_quaternionGroup_two : IsPGroup 2 (QuaternionGroup 2) :=
  IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)

/-- Witness on the quaternion group $Q_8$ (`QuaternionGroup 2`, order $8$): the whole group `⊤` is
Thompson critical. -/
theorem isThompsonCritical_top_quaternionGroup_two :
    Nontrivial (QuaternionGroup 2) ∧ (⊤ : Subgroup (QuaternionGroup 2)).IsThompsonCritical := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcent_comm : ∀ a b : QuaternionGroup 2,
      ⁅a, b⁆ ∈ Subgroup.centralizer ((⊤ : Subgroup (QuaternionGroup 2)) : Set _) := fun a b ↦
    Subgroup.mem_centralizer_iff.mpr fun c _ ↦
      (by decide : ∀ x y z : QuaternionGroup 2, z * ⁅x, y⁆ = ⁅x, y⁆ * z) a b c
  refine ⟨⟨⟨.a 0, .a 1, by decide⟩⟩, inferInstance, ?_, ?_, fun _ _ ↦ Subgroup.mem_top _⟩
  · rw [Subgroup.commutator_le]; rintro a - b -; exact ⟨Subgroup.mem_top _, hcent_comm a b⟩
  · have htop_frat : (frattini (⊤ : Subgroup (QuaternionGroup 2))).map
        (⊤ : Subgroup (QuaternionGroup 2)).subtype = frattini (QuaternionGroup 2) := by
      change (frattini ↥(⊤ : Subgroup (QuaternionGroup 2))).map Subgroup.topEquiv.toMonoidHom =
        frattini (QuaternionGroup 2)
      exact Subgroup.map_frattini_mulEquiv _
    rw [htop_frat, isPGroup_two_quaternionGroup_two.frattini_eq_top_agemo_sup_commutator]
    refine sup_le (Subgroup.agemo_le_iff.mpr fun a _ ↦ ?_)
      (by rw [_root_.commutator_def, Subgroup.commutator_le]; rintro a - b -;
          exact ⟨Subgroup.mem_top _, hcent_comm a b⟩)
    rw [pow_one]
    exact ⟨Subgroup.mem_top _, Subgroup.mem_centralizer_iff.mpr fun c _ ↦
      (by decide : ∀ x z : QuaternionGroup 2, z * x ^ 2 = x ^ 2 * z) a c⟩

private def q8OrderThreeAut : MulAut (QuaternionGroup 2) where
  toFun
    | .a 0 => .a 0 | .a 1 => .xa 0 | .a 2 => .a 2 | .a 3 => .xa 2
    | .xa 0 => .xa 3 | .xa 1 => .a 3 | .xa 2 => .xa 1 | .xa 3 => .a 1
  invFun
    | .a 0 => .a 0 | .a 1 => .xa 3 | .a 2 => .a 2 | .a 3 => .xa 1
    | .xa 0 => .a 1 | .xa 1 => .xa 2 | .xa 2 => .a 3 | .xa 3 => .xa 0
  left_inv x := by rcases x with i | i <;> fin_cases i <;> decide
  right_inv x := by rcases x with i | i <;> fin_cases i <;> decide
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

/-- Sharpness witness for `p = 2`: in `QuaternionGroup 2` ($Q_8$, where `⊤` is Thompson critical),
there exists a $2'$-automorphism of order $3$ fixing `(Subgroup.center (QuaternionGroup 2)).ohm 2 1`
pointwise, showing that fixing $\Omega_1(Z(C))$ does not force triviality at $p = 2$. -/
theorem exists_orderOf_eq_three_fixes_center_quaternionGroup_two :
    ∃ α : MulAut (QuaternionGroup 2),
      orderOf α = 3 ∧
      (∀ z ∈ (Subgroup.center (QuaternionGroup 2)).ohm 2 1, α z = z) ∧
      α ≠ 1 := by
  have hpow3 : q8OrderThreeAut ^ 3 = 1 := by
    ext x; rcases x with i | i <;> fin_cases i <;> decide
  have hne1 : q8OrderThreeAut ≠ 1 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (.a 1); revert h1; decide
  refine ⟨q8OrderThreeAut, orderOf_eq_prime hpow3 hne1, fun z hz ↦ ?_, hne1⟩
  have hcases : z = .a 0 ∨ z = .a 2 := by
    have hcomm := Subgroup.mem_center_iff.mp (Subgroup.ohm_le_self hz)
    have h1 := hcomm (.a 1)
    have h2 := hcomm (.xa 0)
    revert h1 h2; rcases z with i | i <;> fin_cases i <;> decide
  rcases hcases with rfl | rfl <;> decide

end Witnesses

end IsPGroup

end
