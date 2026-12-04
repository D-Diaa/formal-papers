/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.DiamondCosets

import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv

/-!
# Group Transport and Normalizer Homomorphisms for Hecke Rings

This module develops functorial transport of Hecke triples, double cosets, coset degrees,
mixed-level convolution, and diagonal Hecke rings along group isomorphisms and inner conjugations,
together with monoid and group homomorphisms from normalizing submonoids and normalizer quotients
`K / (K ∩ H)` into `𝕋 Δ H R` and its unit group `(𝕋 Δ H R)ˣ` (recovering classical
`Γ₀(N) / Γ₁(N)` diamond operators). All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.HeckeCoset.mapEquivOfEq`, `PaperLib.HeckeCoset.mapEquiv`: canonical bijections of
  double-coset spaces induced by group isomorphisms.
* `PaperLib.HeckeCosetModule.congrAddEquivOfEq`, `PaperLib.HeckeCosetModule.congrRingEquivOfEq`,
  `PaperLib.HeckeCosetModule.congrRingEquiv`, `PaperLib.HeckeCosetModule.conjRingEquiv`: additive
  and ring isomorphisms of Hecke coset modules and diagonal Hecke rings induced by group
  isomorphisms and inner conjugations.
* `PaperLib.HeckeCosetModule.normalizerMonoidHom`, `PaperLib.HeckeCosetModule.normalizerUnitsHom`,
  `PaperLib.HeckeCosetModule.normalizerQuotientUnitsHom`: monoid and group homomorphisms from
  normalizing submonoids and normalizer quotients into `𝕋 Δ H R` and `(𝕋 Δ H R)ˣ`.
* `PaperLib.HeckeRing.GL2.diamondUnitsHom`, `PaperLib.HeckeRing.GL2.diamondQuotientUnitsHom`:
  specialization to `Γ₀(N) / Γ₁(N)` diamond operators in `(𝕋 Δ₀(N) Γ₁(N) R)ˣ`.

## Main results

* `PaperLib.IsHeckeTriple.map_equiv_iff`, `PaperLib.IsHeckeTriple.pointwise_smul_iff`:
  invariance of `IsHeckeTriple` under group isomorphisms and inner conjugations.
* `PaperLib.HeckeCoset.degree_mapEquiv`, `PaperLib.LeftCosetModule.deg_congrRingEquiv`,
  `PaperLib.LeftCosetModule.deg_conjRingEquiv`: invariance of coset degrees and intertwining of
  `LeftCosetModule.deg` under group transport and conjugation.
* `PaperLib.HeckeCoset.degree_mk_of_mem_normalizer`,
  `PaperLib.HeckeCoset.mk_eq_mk_iff_of_mem_normalizer`,
  `PaperLib.LeftCosetModule.deg_normalizerMonoidHom`,
  `PaperLib.HeckeCosetModule.normalizerMonoidHom_eq_iff`,
  `PaperLib.HeckeCosetModule.normalizerQuotientUnitsHom_injective`: degree `1`, exact equality,
  and injectivity criteria over nontrivial semirings.
* `PaperLib.HeckeRing.GL2.diamondQuotientUnitsHom_injective`,
  `PaperLib.HeckeRing.GL2.exists_diamondQuotientUnitsHom_ne_one`: injectivity of the
  `Γ₀(N) / Γ₁(N)` diamond homomorphism over nontrivial semirings and arithmetic witness at `N = 3`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Iwanami Shoten Publishers /
  Princeton University Press, Chapter 3 (§§3.1–3.3, Propositions 3.1–3.3), MR314766.
* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005] (2005),
  Graduate Texts in Mathematics 228, Springer-Verlag, Berlin, Chapter 5 (§5.2),
  ISBN 0-387-23229-X, Zbl 1062.11022.

## Tags

hecke ring, normalizer, diamond operator, double coset, group isomorphism
-/

public section

open DoubleCoset Subgroup Subgroup.Commensurable
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped HeckeCosetModule Pointwise MatrixGroups

namespace PaperLib

private lemma map_conjAct_smul_subgroup {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (g : G) (H : Subgroup G) :
    (ConjAct.toConjAct g • H).map (e : G →* G') =
      ConjAct.toConjAct (e g) • H.map (e : G →* G') := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨e z, ⟨z, hz, rfl⟩, by simp [map_mul, map_inv]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    exact ⟨g * z * g⁻¹, ⟨z, hz, rfl⟩, by simpa [map_mul, map_inv] using hy⟩

private lemma map_mulAutConj_submonoid {G : Type*} [Group G] (γ : G) (Δ : Submonoid G) :
    Δ.map (MulAut.conj γ) = ConjAct.toConjAct γ • Δ := by
  ext x
  simp [Submonoid.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul, MulAut.conj_apply]

private lemma map_mulAutConj_subgroup {G : Type*} [Group G] (γ : G) (H : Subgroup G) :
    H.map (MulAut.conj γ : G →* G) = ConjAct.toConjAct γ • H := by
  ext x
  simp [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul, MulAut.conj_apply]

/-! ### Transport of Hecke triples, double cosets, and Hecke rings along group isomorphisms -/

namespace IsHeckeTriple

section GroupCongr

variable {G G' : Type*} [Group G] [Group G']

/-- Transporting a Hecke triple `(Δ, H₁, H₂)` along a group isomorphism `e : G ≃* G'` yields a
Hecke triple in `G'`. -/
theorem map_equiv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [h : _root_.IsHeckeTriple Δ H₁ H₂]
    (e : G ≃* G') :
    _root_.IsHeckeTriple (Δ.map e) (H₁.map (e : G →* G')) (H₂.map (e : G →* G')) where
  left_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem (e : G →* G') (h.left_le hx)
  right_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem (e : G →* G') (h.right_le hx)
  commensurable := h.commensurable.map (e : G →* G')
  le_commensurator_right := by
    rintro _ ⟨g, hgΔ, rfl⟩
    have hg : Commensurable (ConjAct.toConjAct g • H₂) H₂ :=
      (commensurator_mem_iff H₂ g).mp (h.le_commensurator_right hgΔ)
    exact (commensurator_mem_iff _ (e g)).mpr
      ((map_conjAct_smul_subgroup e g H₂).symm ▸ hg.map (e : G →* G'))

/-- Typeclass instance witnessing that transporting a Hecke triple `(Δ, H₁, H₂)` along a group
isomorphism `e : G ≃* G'` yields a Hecke triple. -/
scoped instance instMapEquiv {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [_root_.IsHeckeTriple Δ H₁ H₂] (e : G ≃* G') :
    _root_.IsHeckeTriple (Δ.map e) (H₁.map (e : G →* G')) (H₂.map (e : G →* G')) :=
  map_equiv e

/-- A triple of mapped subgroups and submonoid along a group isomorphism `e : G ≃* G'` is a Hecke
triple if and only if the source triple `(Δ, H₁, H₂)` is a Hecke triple. -/
theorem map_equiv_iff {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G') :
    _root_.IsHeckeTriple (Δ.map e) (H₁.map (e : G →* G')) (H₂.map (e : G →* G')) ↔
      _root_.IsHeckeTriple Δ H₁ H₂ := by
  refine ⟨fun h' ↦ ?_, fun h ↦ @map_equiv _ _ _ _ _ _ _ h e⟩
  have hback := @map_equiv _ _ _ _ _ _ _ h' e.symm
  have hΔ : (Δ.map e).map e.symm = Δ := by ext x; simp
  have h₁ : (H₁.map (e : G →* G')).map (e.symm : G' →* G) = H₁ := by ext x; simp
  have h₂ : (H₂.map (e : G →* G')).map (e.symm : G' →* G) = H₂ := by ext x; simp
  rwa [hΔ, h₁, h₂] at hback

/-- Transport equivalence of `IsHeckeTriple` along `e : G ≃* G'` for target data `(Δ', H₁', H₂')`
identified with the images of `(Δ, H₁, H₂)`. -/
theorem map_equiv_iff_of_eq {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') :
    _root_.IsHeckeTriple Δ H₁ H₂ ↔ _root_.IsHeckeTriple Δ' H₁' H₂' := by
  subst hΔ h₁ h₂
  exact (map_equiv_iff e).symm

/-- Inner conjugation by `γ ∈ G` preserves Hecke triples. -/
theorem pointwise_smul {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [_root_.IsHeckeTriple Δ H₁ H₂]
    (γ : G) :
    _root_.IsHeckeTriple (ConjAct.toConjAct γ • Δ) (ConjAct.toConjAct γ • H₁)
      (ConjAct.toConjAct γ • H₂) :=
  (map_equiv_iff_of_eq (MulAut.conj γ) (map_mulAutConj_submonoid γ Δ)
    (map_mulAutConj_subgroup γ H₁) (map_mulAutConj_subgroup γ H₂)).mp inferInstance

/-- Typeclass instance witnessing that inner conjugation by `γ : ConjAct G` preserves Hecke
triples. -/
scoped instance instPointwiseSMul {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [_root_.IsHeckeTriple Δ H₁ H₂] (γ : ConjAct G) :
    _root_.IsHeckeTriple (γ • Δ) (γ • H₁) (γ • H₂) := by
  induction γ using ConjAct.rec with
  | h g => exact pointwise_smul g

/-- Inner conjugation by `γ ∈ G` preserves and reflects the Hecke-triple condition. -/
@[scoped simp]
theorem pointwise_smul_iff {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (γ : ConjAct G) :
    _root_.IsHeckeTriple (γ • Δ) (γ • H₁) (γ • H₂) ↔ _root_.IsHeckeTriple Δ H₁ H₂ :=
  ⟨fun h ↦ by
    have hinv := @instPointwiseSMul _ _ _ _ _ h γ⁻¹
    simpa only [inv_smul_smul] using hinv,
   fun h ↦ @instPointwiseSMul _ _ _ _ _ h γ⟩

end GroupCongr

end IsHeckeTriple

namespace HeckeCoset

section GroupCongr

variable {G G' : Type*} [Group G] [Group G']

/-- Bijection of double-coset spaces `H₁ \ Δ / H₂ ≃ H₁' \ Δ' / H₂'` induced by a group isomorphism
`e : G ≃* G'` carrying `(Δ, H₁, H₂)` onto `(Δ', H₁', H₂')`. -/
def mapEquivOfEq {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') :
    _root_.HeckeCoset Δ H₁ H₂ ≃ _root_.HeckeCoset Δ' H₁' H₂' where
  toFun := Quotient.map
    (fun g : Δ ↦ (⟨e (g : G), hΔ ▸ Submonoid.mem_map_of_mem (e : G →* G') g.2⟩ : Δ'))
    fun a b hab ↦ by
      obtain ⟨u₁, hu₁, u₂, hu₂, hba⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨e u₁, h₁ ▸ Subgroup.mem_map_of_mem (e : G →* G') hu₁,
         e u₂, h₂ ▸ Subgroup.mem_map_of_mem (e : G →* G') hu₂, by simp [hba, map_mul]⟩
  invFun := Quotient.map
    (fun g' : Δ' ↦ (⟨e.symm (g' : G'), Submonoid.mem_map_equiv.mp (hΔ ▸ g'.2)⟩ : Δ))
    fun a' b' hab' ↦ by
      obtain ⟨u₁', hu₁', u₂', hu₂', hb'a'⟩ := DoubleCoset.rel_iff.mp hab'
      rw [← h₁] at hu₁'
      rw [← h₂] at hu₂'
      obtain ⟨u₁, hu₁, rfl⟩ := Subgroup.mem_map.mp hu₁'
      obtain ⟨u₂, hu₂, rfl⟩ := Subgroup.mem_map.mp hu₂'
      exact DoubleCoset.rel_iff.mpr ⟨u₁, hu₁, u₂, hu₂, by
        simpa [map_mul] using congrArg e.symm hb'a'⟩
  left_inv D := by
    induction D using _root_.HeckeCoset.induction with
    | h g => exact congrArg (_root_.HeckeCoset.mk H₁ H₂) (Subtype.ext (e.symm_apply_apply _))
  right_inv D' := by
    induction D' using _root_.HeckeCoset.induction with
    | h g' => exact congrArg (_root_.HeckeCoset.mk H₁' H₂') (Subtype.ext (e.apply_symm_apply _))

/-- Evaluating `PaperLib.HeckeCoset.mapEquivOfEq` on the double coset of `g ∈ Δ` yields the double
coset of `e g ∈ Δ'`. -/
@[simp]
theorem mapEquivOfEq_mk {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (g : Δ) :
    mapEquivOfEq e hΔ h₁ h₂ (_root_.HeckeCoset.mk H₁ H₂ g) =
      _root_.HeckeCoset.mk H₁' H₂'
        ⟨e (g : G), hΔ ▸ Submonoid.mem_map_of_mem (e : G →* G') g.2⟩ :=
  (rfl)

/-- Evaluating the inverse of `PaperLib.HeckeCoset.mapEquivOfEq` on the double coset of `g' ∈ Δ'`
yields the double coset of `e.symm g' ∈ Δ`. -/
@[simp]
theorem mapEquivOfEq_symm_mk {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (g' : Δ') :
    (mapEquivOfEq e hΔ h₁ h₂).symm (_root_.HeckeCoset.mk H₁' H₂' g') =
      _root_.HeckeCoset.mk H₁ H₂
        ⟨e.symm (g' : G'), Submonoid.mem_map_equiv.mp (hΔ ▸ g'.2)⟩ :=
  (rfl)

/-- `PaperLib.HeckeCoset.mapEquivOfEq` preserves the identity double coset `1` on a diagonal
pair. -/
@[simp]
theorem mapEquivOfEq_one {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H') :
    mapEquivOfEq e hΔ hH hH (1 : _root_.HeckeCoset Δ H H) = 1 := by
  rw [_root_.HeckeCoset.one_def, mapEquivOfEq_mk, _root_.HeckeCoset.one_def]
  exact congrArg (_root_.HeckeCoset.mk H' H') (Subtype.ext e.map_one)

/-- Double-coset degree is invariant under `PaperLib.HeckeCoset.mapEquivOfEq`. -/
@[simp]
theorem degree_mapEquivOfEq {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (D : _root_.HeckeCoset Δ H₁ H₂) :
    (mapEquivOfEq e hΔ h₁ h₂ D).degree = D.degree := by
  subst hΔ h₁ h₂
  induction D using _root_.HeckeCoset.induction with
  | h g =>
    rw [mapEquivOfEq_mk, _root_.HeckeCoset.degree_mk, _root_.HeckeCoset.degree_mk,
      ← map_conjAct_smul_subgroup e (g : G) H₂,
      Subgroup.relIndex_map_map_of_injective _ _ e.injective]

/-- Canonical bijection of double-coset spaces induced by a group isomorphism `e : G ≃* G'`. -/
def mapEquiv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G') :
    _root_.HeckeCoset Δ H₁ H₂ ≃
      _root_.HeckeCoset (Δ.map e) (H₁.map (e : G →* G')) (H₂.map (e : G →* G')) :=
  mapEquivOfEq e rfl rfl rfl

/-- Defining equation for `PaperLib.HeckeCoset.mapEquiv` as
`PaperLib.HeckeCoset.mapEquivOfEq`. -/
theorem mapEquiv_def {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G') :
    mapEquiv (Δ := Δ) (H₁ := H₁) (H₂ := H₂) e = mapEquivOfEq e rfl rfl rfl :=
  (rfl)

/-- Evaluating `PaperLib.HeckeCoset.mapEquiv e` on the double coset of `g ∈ Δ` yields the double
coset of `e g ∈ Δ.map e`. -/
@[simp]
theorem mapEquiv_mk {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G') (g : Δ) :
    mapEquiv e (_root_.HeckeCoset.mk H₁ H₂ g) =
      _root_.HeckeCoset.mk (H₁.map (e : G →* G')) (H₂.map (e : G →* G'))
        ⟨e (g : G), Submonoid.mem_map_of_mem (e : G →* G') g.2⟩ :=
  (rfl)

/-- Evaluating the inverse of `PaperLib.HeckeCoset.mapEquiv e` on the double coset of `g' ∈ Δ.map e`
yields the double coset of `e.symm g' ∈ Δ`. -/
theorem mapEquiv_symm_mk {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G')
    (g' : Δ.map e) :
    (mapEquiv (H₁ := H₁) (H₂ := H₂) e).symm
        (_root_.HeckeCoset.mk (H₁.map (e : G →* G')) (H₂.map (e : G →* G')) g') =
      _root_.HeckeCoset.mk H₁ H₂ ⟨e.symm (g' : G'), Submonoid.mem_map_equiv.mp g'.2⟩ :=
  (rfl)

/-- `PaperLib.HeckeCoset.mapEquiv e` preserves the identity double coset `1` on a diagonal pair. -/
@[simp]
theorem mapEquiv_one {Δ : Submonoid G} {H : Subgroup G} (e : G ≃* G') :
    mapEquiv e (1 : _root_.HeckeCoset Δ H H) = 1 :=
  mapEquivOfEq_one e rfl rfl

/-- Double-coset degree is preserved under `PaperLib.HeckeCoset.mapEquiv`. -/
@[simp]
theorem degree_mapEquiv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (e : G ≃* G')
    (D : _root_.HeckeCoset Δ H₁ H₂) :
    (mapEquiv e D).degree = D.degree :=
  degree_mapEquivOfEq e rfl rfl rfl D

end GroupCongr

end HeckeCoset

namespace HeckeCosetModule

open _root_.HeckeCosetModule
open scoped _root_.PaperLib.IsHeckeTriple

section GroupCongr

variable {G G' : Type*} [Group G] [Group G']

/-- Additive isomorphism of Hecke coset modules induced by a group isomorphism `e : G ≃* G'`
carrying `(Δ, H₁, H₂)` onto `(Δ', H₁', H₂')`. -/
noncomputable def congrAddEquivOfEq {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} {R : Type*} [AddCommMonoid R]
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') :
    _root_.HeckeCosetModule Δ H₁ H₂ R ≃+ _root_.HeckeCosetModule Δ' H₁' H₂' R where
  toFun f := of (Finsupp.equivMapDomain (HeckeCoset.mapEquivOfEq e hΔ h₁ h₂) (of.symm f))
  invFun f' := of (Finsupp.equivMapDomain (HeckeCoset.mapEquivOfEq e hΔ h₁ h₂).symm (of.symm f'))
  left_inv f := by
    ext D
    simp only [of_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
    rfl
  right_inv f' := by
    ext D'
    simp only [of_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    rfl
  map_add' f g := by
    ext D'
    exact add_apply f g _

/-- Evaluating `PaperLib.HeckeCosetModule.congrAddEquivOfEq e hΔ h₁ h₂ f` at a double coset `D'`
pulls `D'` back along `PaperLib.HeckeCoset.mapEquivOfEq`. -/
@[simp, grind =]
theorem congrAddEquivOfEq_apply {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} {R : Type*} [AddCommMonoid R]
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (f : _root_.HeckeCosetModule Δ H₁ H₂ R)
    (D' : _root_.HeckeCoset Δ' H₁' H₂') :
    congrAddEquivOfEq e hΔ h₁ h₂ f D' = f ((HeckeCoset.mapEquivOfEq e hΔ h₁ h₂).symm D') :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.congrAddEquivOfEq` sends the single-coset basis element
`single R D b` to `single R (PaperLib.HeckeCoset.mapEquivOfEq e hΔ h₁ h₂ D) b`. -/
@[simp]
theorem congrAddEquivOfEq_single {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} {R : Type*} [AddCommMonoid R]
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (D : _root_.HeckeCoset Δ H₁ H₂) (b : R) :
    congrAddEquivOfEq e hΔ h₁ h₂ (single R D b) =
      single R (HeckeCoset.mapEquivOfEq e hΔ h₁ h₂ D) b := by
  classical
  ext D'
  rw [congrAddEquivOfEq_apply, single_apply, single_apply, Equiv.eq_symm_apply]

/-- Over a semiring `R`, `PaperLib.HeckeCosetModule.congrAddEquivOfEq` is `R`-linear with respect
to scalar multiplication. -/
theorem congrAddEquivOfEq_smul {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} {R : Type*} [Semiring R]
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (r : R) (f : _root_.HeckeCosetModule Δ H₁ H₂ R) :
    congrAddEquivOfEq e hΔ h₁ h₂ (r • f) = r • congrAddEquivOfEq e hΔ h₁ h₂ f := by
  ext D'
  rw [congrAddEquivOfEq_apply, _root_.HeckeCosetModule.smul_apply,
    _root_.HeckeCosetModule.smul_apply, congrAddEquivOfEq_apply]

private lemma rep_mapEquivOfEq_mem_doubleCoset {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'} (e : G ≃* G')
    (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (D : _root_.HeckeCoset Δ H₁ H₂) :
    ((HeckeCoset.mapEquivOfEq e hΔ h₁ h₂ D).rep : G') ∈
      doubleCoset (e (D.rep : G)) H₁' H₂' := by
  let w : Δ' := ⟨e (D.rep : G), hΔ ▸ Submonoid.mem_map_of_mem (e : G →* G') D.rep.2⟩
  have hmk : HeckeCoset.mapEquivOfEq e hΔ h₁ h₂ D = _root_.HeckeCoset.mk H₁' H₂' w := by
    conv_lhs => rw [← D.mk_rep]
    exact HeckeCoset.mapEquivOfEq_mk e hΔ h₁ h₂ D.rep
  rw [hmk]
  exact _root_.HeckeCoset.rep_mk_mem_doubleCoset (H₁ := H₁') (H₂ := H₂') w

/-- Reindexing along `PaperLib.HeckeCoset.mapEquivOfEq` intertwines the mixed-level convolution
product. -/
theorem congrAddEquivOfEq_mul {Δ : Submonoid G} {H₁ H₂ H₃ : Subgroup G}
    {Δ' : Submonoid G'} {H₁' H₂' H₃' : Subgroup G'} {R : Type*} [Semiring R]
    [_root_.IsHeckeTriple Δ H₁ H₂] [_root_.IsHeckeTriple Δ H₂ H₃]
    [_root_.IsHeckeTriple Δ' H₁' H₂'] [_root_.IsHeckeTriple Δ' H₂' H₃']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (h₁ : H₁.map (e : G →* G') = H₁')
    (h₂ : H₂.map (e : G →* G') = H₂') (h₃ : H₃.map (e : G →* G') = H₃')
    (f : _root_.HeckeCosetModule Δ H₁ H₂ R) (g : _root_.HeckeCosetModule Δ H₂ H₃ R) :
    congrAddEquivOfEq e hΔ h₁ h₃ (mul R f g) =
      mul R (congrAddEquivOfEq e hΔ h₁ h₂ f) (congrAddEquivOfEq e hΔ h₂ h₃ g) := by
  induction f using _root_.HeckeCosetModule.induction_linear with
  | h0 =>
    rw [_root_.HeckeCosetModule.zero_mul, map_zero, map_zero]
    exact (_root_.HeckeCosetModule.zero_mul R _).symm
  | hadd f₁ f₂ hf₁ hf₂ =>
    rw [_root_.HeckeCosetModule.add_mul, map_add, hf₁, hf₂, map_add,
      _root_.HeckeCosetModule.add_mul]
  | hsingle D₁ a =>
    induction g using _root_.HeckeCosetModule.induction_linear with
    | h0 =>
      rw [_root_.HeckeCosetModule.mul_zero, map_zero, map_zero]
      exact (_root_.HeckeCosetModule.mul_zero R _).symm
    | hadd g₁ g₂ hg₁ hg₂ =>
      rw [_root_.HeckeCosetModule.mul_add, map_add, hg₁, hg₂, map_add,
        _root_.HeckeCosetModule.mul_add]
    | hsingle D₂ b =>
      rw [mul_single_single, congrAddEquivOfEq_smul, congrAddEquivOfEq_smul,
        congrAddEquivOfEq_single, congrAddEquivOfEq_single, mul_single_single]
      congr 2
      ext D'
      rw [congrAddEquivOfEq_apply, structureConstants_apply, structureConstants_apply]
      set D : _root_.HeckeCoset Δ H₁ H₃ := (HeckeCoset.mapEquivOfEq e hΔ h₁ h₃).symm D'
      have hDD' : HeckeCoset.mapEquivOfEq e hΔ h₁ h₃ D = D' :=
        (HeckeCoset.mapEquivOfEq e hΔ h₁ h₃).apply_symm_apply D'
      have hrep₁ := rep_mapEquivOfEq_mem_doubleCoset e hΔ h₁ h₂ D₁
      have hrep₂ := rep_mapEquivOfEq_mem_doubleCoset e hΔ h₂ h₃ D₂
      have hrepD : (D'.rep : G') ∈ doubleCoset (e (D.rep : G)) H₁' H₃' := by
        simpa only [hDD'] using rep_mapEquivOfEq_mem_doubleCoset e hΔ h₁ h₃ D
      rw [DoubleCoset.multiplicity_doubleCoset_congr_first H₁' H₂' H₃' _ _ hrep₁,
        DoubleCoset.multiplicity_doubleCoset_congr_second H₁' H₂' H₃' _ _ hrep₂,
        DoubleCoset.multiplicity_doubleCoset_congr _ _ hrepD]
      subst h₁ h₂ h₃
      rw [DoubleCoset.multiplicity_map_equiv]

/-- Ring isomorphism `𝕋 Δ H R ≃+* 𝕋 Δ' H' R` induced by a group isomorphism `e : G ≃* G'`
carrying `(Δ, H)` onto `(Δ', H')`. -/
noncomputable def congrRingEquivOfEq {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] [_root_.IsHeckeTriple Δ' H' H']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H') :
    𝕋 Δ H R ≃+* 𝕋 Δ' H' R :=
  { congrAddEquivOfEq (R := R) e hΔ hH hH with
    map_mul' := fun f g ↦ by
      change congrAddEquivOfEq e hΔ hH hH (f * g) =
        congrAddEquivOfEq e hΔ hH hH f * congrAddEquivOfEq e hΔ hH hH g
      rw [mul_def, mul_def, congrAddEquivOfEq_mul (H₂ := H) (H₂' := H') e hΔ hH hH hH] }

/-- Evaluating `PaperLib.HeckeCosetModule.congrRingEquivOfEq R e hΔ hH t` at a double coset `D'`
pulls `D'` back along `PaperLib.HeckeCoset.mapEquivOfEq`. -/
@[simp, grind =]
theorem congrRingEquivOfEq_apply {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] [_root_.IsHeckeTriple Δ' H' H']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H')
    (t : 𝕋 Δ H R) (D' : _root_.HeckeCoset Δ' H' H') :
    congrRingEquivOfEq R e hΔ hH t D' = t ((HeckeCoset.mapEquivOfEq e hΔ hH hH).symm D') :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.congrRingEquivOfEq` sends the single-coset basis element
`single R D b` to `single R (PaperLib.HeckeCoset.mapEquivOfEq e hΔ hH hH D) b`. -/
@[simp]
theorem congrRingEquivOfEq_single {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] [_root_.IsHeckeTriple Δ' H' H']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H')
    (D : _root_.HeckeCoset Δ H H) (b : R) :
    congrRingEquivOfEq R e hΔ hH (single R D b) =
      single R (HeckeCoset.mapEquivOfEq e hΔ hH hH D) b :=
  congrAddEquivOfEq_single e hΔ hH hH D b

/-- The inverse of `PaperLib.HeckeCosetModule.congrRingEquivOfEq R e hΔ hH` is induced by
`e.symm`. -/
theorem congrRingEquivOfEq_symm {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] [_root_.IsHeckeTriple Δ' H' H']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H') :
    (congrRingEquivOfEq R e hΔ hH).symm =
      congrRingEquivOfEq R e.symm
        (by subst hΔ; ext x; simp)
        (by subst hH; ext x; simp) := by
  apply RingEquiv.ext
  intro t
  rw [RingEquiv.symm_apply_eq]
  ext D'
  rw [congrRingEquivOfEq_apply, congrRingEquivOfEq_apply]
  congr 1
  induction D' using _root_.HeckeCoset.induction with
  | h g' =>
    rw [HeckeCoset.mapEquivOfEq_symm_mk, Equiv.eq_symm_apply, HeckeCoset.mapEquivOfEq_mk]

/-- Canonical ring isomorphism `𝕋 Δ H R ≃+* 𝕋 (Δ.map ↑e) (H.map ↑e) R` induced by a group
isomorphism `e : G ≃* G'`. -/
noncomputable def congrRingEquiv {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G') :
    𝕋 Δ H R ≃+* 𝕋 (Δ.map e) (H.map (e : G →* G')) R :=
  congrRingEquivOfEq R e rfl rfl

/-- Defining equation for `PaperLib.HeckeCosetModule.congrRingEquiv` as
`PaperLib.HeckeCosetModule.congrRingEquivOfEq`. -/
theorem congrRingEquiv_def {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G') :
    congrRingEquiv (Δ := Δ) (H := H) R e = congrRingEquivOfEq R e rfl rfl :=
  (rfl)

/-- Evaluating `PaperLib.HeckeCosetModule.congrRingEquiv R e t` at a double coset `D'` pulls `D'`
back along `PaperLib.HeckeCoset.mapEquiv e`. -/
@[simp, grind =]
theorem congrRingEquiv_apply {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G') (t : 𝕋 Δ H R)
    (D' : _root_.HeckeCoset (Δ.map e) (H.map (e : G →* G')) (H.map (e : G →* G'))) :
    congrRingEquiv R e t D' = t ((HeckeCoset.mapEquiv e).symm D') :=
  (rfl)

/-- `PaperLib.HeckeCosetModule.congrRingEquiv R e` sends the single-coset basis element
`single R D b` to `single R (PaperLib.HeckeCoset.mapEquiv e D) b`. -/
@[simp]
theorem congrRingEquiv_single {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G') (D : _root_.HeckeCoset Δ H H) (b : R) :
    congrRingEquiv R e (single R D b) = single R (HeckeCoset.mapEquiv e D) b :=
  congrRingEquivOfEq_single R e rfl rfl D b

/-- The inverse of `PaperLib.HeckeCosetModule.congrRingEquiv R e` sends `single R D' b` to
`single R ((PaperLib.HeckeCoset.mapEquiv e).symm D') b`. -/
theorem congrRingEquiv_symm_single {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G')
    (D' : _root_.HeckeCoset (Δ.map e) (H.map (e : G →* G')) (H.map (e : G →* G'))) (b : R) :
    (congrRingEquiv R e).symm (single R D' b) = single R ((HeckeCoset.mapEquiv e).symm D') b := by
  apply (congrRingEquiv R e).injective
  rw [RingEquiv.apply_symm_apply, congrRingEquiv_single, Equiv.apply_symm_apply]

/-- Ring isomorphism `𝕋 Δ H R ≃+* 𝕋 (γ • Δ) (γ • H) R` induced by inner conjugation by `γ ∈ G`. -/
noncomputable def conjRingEquiv {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (γ : G) :
    𝕋 Δ H R ≃+* 𝕋 (ConjAct.toConjAct γ • Δ) (ConjAct.toConjAct γ • H) R :=
  congrRingEquivOfEq R (MulAut.conj γ)
    (map_mulAutConj_submonoid γ Δ) (map_mulAutConj_subgroup γ H)

/-- Evaluating `PaperLib.HeckeCosetModule.conjRingEquiv R γ t` at a conjugated basis double coset
`[(γ • H) g (γ • H)]` evaluates `t` at `[H (γ⁻¹ • g) H]`. -/
@[simp]
theorem conjRingEquiv_apply {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (γ : G) (t : 𝕋 Δ H R)
    (g : ↥(ConjAct.toConjAct γ • Δ)) :
    conjRingEquiv R γ t
        (_root_.HeckeCoset.mk (ConjAct.toConjAct γ • H) (ConjAct.toConjAct γ • H) g) =
      t (_root_.HeckeCoset.mk H H ⟨(ConjAct.toConjAct γ)⁻¹ • (g : G),
        Submonoid.mem_pointwise_smul_iff_inv_smul_mem.mp g.2⟩) := by
  rw [conjRingEquiv, congrRingEquivOfEq_apply, HeckeCoset.mapEquivOfEq_symm_mk]
  congr 2
  exact Subtype.ext (by simp [MulAut.conj_symm_apply, ConjAct.smul_def])

/-- Action of `PaperLib.HeckeCosetModule.conjRingEquiv R γ` on a single-coset basis element
`single R (HeckeCoset.mk H H g) b`. -/
@[simp]
theorem conjRingEquiv_single_mk {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (γ : G) (g : Δ) (b : R) :
    conjRingEquiv R γ (single R (_root_.HeckeCoset.mk H H g) b) =
      single R (_root_.HeckeCoset.mk (ConjAct.toConjAct γ • H) (ConjAct.toConjAct γ • H)
        ⟨ConjAct.toConjAct γ • (g : G), Submonoid.smul_mem_pointwise_smul (g : G)
          (ConjAct.toConjAct γ) Δ g.2⟩) b := by
  rw [conjRingEquiv, congrRingEquivOfEq_single, HeckeCoset.mapEquivOfEq_mk]
  rfl

end GroupCongr

end HeckeCosetModule

namespace LeftCosetModule

open _root_.LeftCosetModule
open scoped _root_.PaperLib.IsHeckeTriple

section DegCongr

variable {G G' : Type*} [Group G] [Group G']

/-- Transport of Hecke rings along `e : G ≃* G'` preserves the degree homomorphism. -/
@[simp]
theorem deg_congrRingEquivOfEq {Δ : Submonoid G} {H : Subgroup G}
    {Δ' : Submonoid G'} {H' : Subgroup G'} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] [_root_.IsHeckeTriple Δ' H' H']
    (e : G ≃* G') (hΔ : Δ.map e = Δ') (hH : H.map (e : G →* G') = H')
    (t : 𝕋 Δ H R) :
    deg Δ' H' R (HeckeCosetModule.congrRingEquivOfEq R e hΔ hH t) = deg Δ H R t := by
  induction t using _root_.HeckeCosetModule.induction_linear with
  | h0 =>
    change deg Δ' H' R (HeckeCosetModule.congrRingEquivOfEq R e hΔ hH (0 : 𝕋 Δ H R)) =
      deg Δ H R (0 : 𝕋 Δ H R)
    simp only [map_zero]
  | hadd f g hf hg =>
    change deg Δ' H' R (HeckeCosetModule.congrRingEquivOfEq R e hΔ hH ((f : 𝕋 Δ H R) + g)) =
      deg Δ H R ((f : 𝕋 Δ H R) + g)
    rw [map_add, map_add, map_add, hf, hg]
  | hsingle D a =>
    rw [HeckeCosetModule.congrRingEquivOfEq_single, deg_single, deg_single,
      HeckeCoset.degree_mapEquivOfEq]

/-- Canonical transport of Hecke rings along `e : G ≃* G'` preserves the degree homomorphism. -/
@[simp]
theorem deg_congrRingEquiv {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (e : G ≃* G') (t : 𝕋 Δ H R) :
    deg (Δ.map e) (H.map (e : G →* G')) R (HeckeCosetModule.congrRingEquiv R e t) =
      deg Δ H R t :=
  deg_congrRingEquivOfEq R e rfl rfl t

/-- Inner conjugation of a Hecke ring preserves the degree homomorphism. -/
@[simp]
theorem deg_conjRingEquiv {Δ : Submonoid G} {H : Subgroup G} (R : Type*) [Semiring R]
    [_root_.IsHeckeTriple Δ H H] (γ : G) (t : 𝕋 Δ H R) :
    deg (ConjAct.toConjAct γ • Δ) (ConjAct.toConjAct γ • H) R
        (HeckeCosetModule.conjRingEquiv R γ t) =
      deg Δ H R t :=
  deg_congrRingEquivOfEq R (MulAut.conj γ) _ _ t

end DegCongr

end LeftCosetModule

/-! ### Normalizer monoid homomorphism and quotient embedding into Hecke units -/

namespace HeckeCoset

section Normalizer

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

/-- The double coset `H x H` of an element `x ∈ Δ` normalizing `H` has degree `1`. -/
theorem degree_mk_of_mem_normalizer {x : Δ}
    (hx : (x : G) ∈ Subgroup.normalizer (H : Set G)) :
    (_root_.HeckeCoset.mk H H x).degree = 1 := by
  rw [_root_.HeckeCoset.degree_mk, Subgroup.conjAct_pointwise_smul_eq_self hx,
    Subgroup.relIndex_self]

/-- When `x ∈ Δ` normalizes `H`, the double cosets `H x H` and `H y H` coincide if and only if
`x⁻¹ y ∈ H`. -/
theorem mk_eq_mk_iff_of_mem_normalizer {x y : Δ}
    (hx : (x : G) ∈ Subgroup.normalizer (H : Set G)) :
    _root_.HeckeCoset.mk H H x = _root_.HeckeCoset.mk H H y ↔ (x : G)⁻¹ * (y : G) ∈ H := by
  constructor
  · intro hxy
    have hy : (y : G) ∈ (_root_.HeckeCoset.mk H H x).toSet := by
      rw [hxy, _root_.HeckeCoset.toSet_mk]
      exact mem_doubleCoset_self H H (y : G)
    rw [_root_.HeckeCoset.toSet_mk_eq_rightCoset_of_mem_normalizer hx, mem_rightCoset_iff] at hy
    have hconj := (Subgroup.mem_normalizer_iff''.mp hx ((y : G) * (x : G)⁻¹)).mp hy
    have hrew : (x : G)⁻¹ * ((y : G) * (x : G)⁻¹) * (x : G) = (x : G)⁻¹ * (y : G) := by group
    rwa [hrew] at hconj
  · intro hmem
    refine (_root_.HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨1, H.one_mem, (x : G)⁻¹ * (y : G), hmem, ?_⟩)).symm
    rw [one_mul, mul_inv_cancel_left]

end Normalizer

end HeckeCoset

namespace HeckeCosetModule

open _root_.HeckeCosetModule

section Normalizer

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
  [_root_.IsHeckeTriple Δ H H]

/-- Monoid homomorphism `M →* 𝕋 Δ H R` from any submonoid `M ≤ Δ` contained in the normalizer of
`H`, sending `m` to the single-coset basis element `1 • [H m H]`. -/
noncomputable def normalizerMonoidHom (R : Type*) [Semiring R] {M : Submonoid G}
    (hMΔ : M ≤ Δ) (hMN : M ≤ (Subgroup.normalizer (H : Set G)).toSubmonoid) :
    M →* 𝕋 Δ H R where
  toFun m := single R (_root_.HeckeCoset.mk H H ⟨(m : G), hMΔ m.2⟩) 1
  map_one' := by
    rw [one_def, _root_.HeckeCoset.one_def (Δ := Δ) H]
    exact congrArg (fun x : Δ ↦ single R (_root_.HeckeCoset.mk H H x) 1) (Subtype.ext M.coe_one)
  map_mul' m₁ m₂ := by
    have hprod : (⟨((m₁ * m₂ : M) : G), hMΔ (m₁ * m₂).2⟩ : Δ) =
        ⟨(m₁ : G), hMΔ m₁.2⟩ * ⟨(m₂ : G), hMΔ m₂.2⟩ :=
      Subtype.ext (M.coe_mul m₁ m₂)
    rw [hprod]
    exact (single_mul_single_of_mem_normalizer (Δ := Δ) (x := ⟨(m₁ : G), hMΔ m₁.2⟩)
      (y := ⟨(m₂ : G), hMΔ m₂.2⟩) R (hMN m₁.2)).symm

/-- Evaluation of `PaperLib.HeckeCosetModule.normalizerMonoidHom` at a normalizing element
`m ∈ M`. -/
theorem normalizerMonoidHom_apply (R : Type*) [Semiring R] {M : Submonoid G}
    (hMΔ : M ≤ Δ) (hMN : M ≤ (Subgroup.normalizer (H : Set G)).toSubmonoid) (m : M) :
    normalizerMonoidHom R hMΔ hMN m = single R (_root_.HeckeCoset.mk H H ⟨(m : G), hMΔ m.2⟩) 1 :=
  (rfl)

omit [_root_.IsHeckeTriple Δ H H] in
private lemma single_one_eq_single_one_iff (R : Type*) [Semiring R] [Nontrivial R]
    {D₁ D₂ : _root_.HeckeCoset Δ H H} :
    single R D₁ 1 = single R D₂ 1 ↔ D₁ = D₂ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  classical
  have hval := DFunLike.congr_fun h D₁
  simp [Ne.symm hne] at hval

/-- Over a nontrivial semiring `R`, two normalizing elements `m₁, m₂ ∈ M` have equal images under
`PaperLib.HeckeCosetModule.normalizerMonoidHom` if and only if `m₁⁻¹ m₂ ∈ H`. -/
theorem normalizerMonoidHom_eq_iff (R : Type*) [Semiring R] [Nontrivial R] {M : Submonoid G}
    (hMΔ : M ≤ Δ) (hMN : M ≤ (Subgroup.normalizer (H : Set G)).toSubmonoid) (m₁ m₂ : M) :
    normalizerMonoidHom R hMΔ hMN m₁ = normalizerMonoidHom R hMΔ hMN m₂ ↔
      (m₁ : G)⁻¹ * (m₂ : G) ∈ H := by
  rw [normalizerMonoidHom_apply, normalizerMonoidHom_apply, single_one_eq_single_one_iff R,
    HeckeCoset.mk_eq_mk_iff_of_mem_normalizer (Δ := Δ) (x := ⟨(m₁ : G), hMΔ m₁.2⟩)
      (y := ⟨(m₂ : G), hMΔ m₂.2⟩) (hMN m₁.2)]

/-- Group homomorphism `K →* (𝕋 Δ H R)ˣ` from a subgroup `K ≤ Δ` normalizing `H` into the unit
group of the Hecke ring. -/
noncomputable def normalizerUnitsHom (R : Type*) [Semiring R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G)) :
    K →* (𝕋 Δ H R)ˣ :=
  ((normalizerMonoidHom R hKΔ (fun _ hx ↦ hKN hx)).comp
    { toFun := fun k : K ↦ (⟨(k : G), k.2⟩ : K.toSubmonoid)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }).toHomUnits

/-- Underlying Hecke-ring value of `PaperLib.HeckeCosetModule.normalizerUnitsHom`. -/
@[simp]
theorem val_normalizerUnitsHom_apply (R : Type*) [Semiring R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G)) (k : K) :
    ((normalizerUnitsHom R hKΔ hKN k : (𝕋 Δ H R)ˣ) : 𝕋 Δ H R) =
      single R (_root_.HeckeCoset.mk H H ⟨(k : G), hKΔ k.2⟩) 1 :=
  (rfl)

/-- Over a nontrivial semiring `R`, two elements `k₁, k₂ ∈ K` define the same Hecke unit if and
only if `k₁⁻¹ k₂ ∈ H`. -/
theorem normalizerUnitsHom_eq_iff (R : Type*) [Semiring R] [Nontrivial R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G)) (k₁ k₂ : K) :
    normalizerUnitsHom R hKΔ hKN k₁ = normalizerUnitsHom R hKΔ hKN k₂ ↔
      (k₁ : G)⁻¹ * (k₂ : G) ∈ H := by
  rw [Units.ext_iff, val_normalizerUnitsHom_apply, val_normalizerUnitsHom_apply,
    single_one_eq_single_one_iff R,
    HeckeCoset.mk_eq_mk_iff_of_mem_normalizer (Δ := Δ) (x := ⟨(k₁ : G), hKΔ k₁.2⟩)
      (y := ⟨(k₂ : G), hKΔ k₂.2⟩) (hKN k₁.2)]

/-- Over a nontrivial semiring `R`, `normalizerUnitsHom` kills `k ∈ K` if and only if `k ∈ H`. -/
theorem normalizerUnitsHom_eq_one_iff (R : Type*) [Semiring R] [Nontrivial R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G)) (k : K) :
    normalizerUnitsHom R hKΔ hKN k = 1 ↔ (k : G) ∈ H := by
  rw [← map_one (normalizerUnitsHom R hKΔ hKN), normalizerUnitsHom_eq_iff]
  simp

/-- Group homomorphism `(K ⧸ H.subgroupOf K) →* (𝕋 Δ H R)ˣ` descended from
`PaperLib.HeckeCosetModule.normalizerUnitsHom` via `QuotientGroup.lift` (with normality of
`H.subgroupOf K` supplied by `Subgroup.normal_subgroupOf_of_le_normalizer hKN`). -/
noncomputable def normalizerQuotientUnitsHom (R : Type*) [Semiring R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G))
    [(H.subgroupOf K).Normal] :
    (K ⧸ H.subgroupOf K) →* (𝕋 Δ H R)ˣ :=
  QuotientGroup.lift (H.subgroupOf K) (normalizerUnitsHom R hKΔ hKN) fun k hk ↦ by
    refine Units.ext ?_
    rw [val_normalizerUnitsHom_apply, Units.val_one, one_def]
    refine congrArg (fun D ↦ single R D 1) ?_
    rw [_root_.HeckeCoset.one_def]
    exact _root_.HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨(k : G), Subgroup.mem_subgroupOf.mp hk, 1, H.one_mem, by group⟩)

/-- Evaluation of `PaperLib.HeckeCosetModule.normalizerQuotientUnitsHom` on a quotient class. -/
@[simp]
theorem normalizerQuotientUnitsHom_mk (R : Type*) [Semiring R] {K : Subgroup G}
    (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G))
    [(H.subgroupOf K).Normal] (k : K) :
    normalizerQuotientUnitsHom R hKΔ hKN (QuotientGroup.mk k) =
      normalizerUnitsHom R hKΔ hKN k :=
  (rfl)

/-- Over any nontrivial semiring `R`, the descended homomorphism
`(K ⧸ H.subgroupOf K) →* (𝕋 Δ H R)ˣ` is injective. -/
theorem normalizerQuotientUnitsHom_injective (R : Type*) [Semiring R] [Nontrivial R]
    {K : Subgroup G} (hKΔ : K.toSubmonoid ≤ Δ) (hKN : K ≤ Subgroup.normalizer (H : Set G))
    [(H.subgroupOf K).Normal] :
    Function.Injective (normalizerQuotientUnitsHom R hKΔ hKN) := by
  intro q₁ q₂ hq
  induction q₁ using QuotientGroup.induction_on with
  | H k₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H k₂ =>
      rw [normalizerQuotientUnitsHom_mk, normalizerQuotientUnitsHom_mk,
        normalizerUnitsHom_eq_iff] at hq
      exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hq)

end Normalizer

end HeckeCosetModule

namespace LeftCosetModule

open _root_.LeftCosetModule

/-- Every element in the image of `PaperLib.HeckeCosetModule.normalizerMonoidHom` has degree
`1`. -/
theorem deg_normalizerMonoidHom {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
    [_root_.IsHeckeTriple Δ H H] (R : Type*) [Semiring R] {M : Submonoid G}
    (hMΔ : M ≤ Δ) (hMN : M ≤ (Subgroup.normalizer (H : Set G)).toSubmonoid) (m : M) :
    deg Δ H R (HeckeCosetModule.normalizerMonoidHom R hMΔ hMN m) = 1 := by
  rw [HeckeCosetModule.normalizerMonoidHom_apply, deg_single,
    HeckeCoset.degree_mk_of_mem_normalizer (Δ := Δ) (x := ⟨(m : G), hMΔ m.2⟩) (hMN m.2), one_smul]

end LeftCosetModule

/-! ### Recovery of classical `Γ₀(N) / Γ₁(N)` diamond operators and non-vacuity witnesses -/

namespace HeckeRing.GL2

open Matrix.SpecialLinearGroup CongruenceSubgroup

section DiamondRecovery

private lemma gamma0_map_toSubmonoid_le_Delta0 (N : ℕ) :
    ((Gamma0 N).map (mapGL ℚ)).toSubmonoid ≤ Delta0 N :=
  Gamma0Image_def N ▸ Gamma0Image_le_Delta0 N

private lemma gamma0_map_le_normalizer_Gamma1_map (N : ℕ) :
    (Gamma0 N).map (mapGL ℚ) ≤
      Subgroup.normalizer (((Gamma1 N).map (mapGL ℚ) : Subgroup (GL (Fin 2) ℚ)) :
        Set (GL (Fin 2) ℚ)) := by
  rintro _ ⟨g, hg, rfl⟩
  exact mapGL_mem_normalizer_Gamma1_map ℚ ⟨g, hg⟩

/-- Normality of `Γ₁(N)` inside `Γ₀(N)` after embedding into `GL₂(ℚ)`. -/
scoped instance instNormalGamma1MapSubgroupOfGamma0Map (N : ℕ) :
    (((Gamma1 N).map (mapGL ℚ)).subgroupOf ((Gamma0 N).map (mapGL ℚ))).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (gamma0_map_le_normalizer_Gamma1_map N)

/-- Group homomorphism from `Γ₀(N)` (embedded in `GL₂(ℚ)`) into the unit group of the `Γ₁(N)` Hecke
ring `𝕋 Δ₀(N) Γ₁(N) R` over any semiring `R`. -/
noncomputable def diamondUnitsHom (N : ℕ) [NeZero N] (R : Type*) [Semiring R] :
    (Gamma0 N).map (mapGL ℚ) →* (𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R)ˣ :=
  HeckeCosetModule.normalizerUnitsHom R
    (gamma0_map_toSubmonoid_le_Delta0 N) (gamma0_map_le_normalizer_Gamma1_map N)

/-- Underlying Hecke-ring value of `PaperLib.HeckeRing.GL2.diamondUnitsHom` on an arbitrary element
`k ∈ Γ₀(N)` embedded in `GL₂(ℚ)`. -/
theorem diamondUnitsHom_apply (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (k : (Gamma0 N).map (mapGL ℚ)) :
    ((diamondUnitsHom N R k :
        (𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R)ˣ) :
      𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R) =
      _root_.HeckeCosetModule.single R (_root_.HeckeCoset.mk _ _ ⟨(k : GL (Fin 2) ℚ),
        (Gamma0Image_def N ▸ Gamma0Image_le_Delta0 N) k.2⟩) 1 :=
  (rfl)

/-- Specializing `PaperLib.HeckeCosetModule.normalizerUnitsHom` to `Δ = Δ₀(N)`, `H = Γ₁(N)`, and
`K = Γ₀(N)` inside `GL₂(ℚ)` recovers the classical diamond basis elements
`HeckeCosetModule.single R (diamondCosetGamma1 N g) 1`. -/
@[simp]
theorem val_diamondUnitsHom_apply (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (g : ↥(Gamma0 N)) :
    ((diamondUnitsHom N R ⟨mapGL ℚ (g : SL(2, ℤ)), Subgroup.mem_map_of_mem (mapGL ℚ) g.2⟩ :
        (𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R)ˣ) :
      𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R) =
      _root_.HeckeCosetModule.single R (diamondCosetGamma1 N g) 1 := by
  rw [diamondUnitsHom, HeckeCosetModule.val_normalizerUnitsHom_apply, diamondCosetGamma1_def]

/-- Descended diamond-operator group homomorphism from the congruence quotient
`Γ₀(N) / Γ₁(N)` (realized inside `GL₂(ℚ)`) into `(𝕋 Δ₀(N) Γ₁(N) R)ˣ`. -/
noncomputable def diamondQuotientUnitsHom (N : ℕ) [NeZero N] (R : Type*) [Semiring R] :
    (((Gamma0 N).map (mapGL ℚ)) ⧸
        ((Gamma1 N).map (mapGL ℚ)).subgroupOf ((Gamma0 N).map (mapGL ℚ))) →*
      (𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) R)ˣ :=
  HeckeCosetModule.normalizerQuotientUnitsHom R
    (gamma0_map_toSubmonoid_le_Delta0 N) (gamma0_map_le_normalizer_Gamma1_map N)

/-- Evaluating `PaperLib.HeckeRing.GL2.diamondQuotientUnitsHom N R` on a quotient class
`QuotientGroup.mk k` returns `diamondUnitsHom N R k`. -/
@[simp]
theorem diamondQuotientUnitsHom_mk (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (k : (Gamma0 N).map (mapGL ℚ)) :
    diamondQuotientUnitsHom N R (QuotientGroup.mk k) = diamondUnitsHom N R k :=
  (rfl)

/-- Over any nontrivial semiring `R`, the descended `Γ₀(N) / Γ₁(N)` diamond-unit homomorphism is
injective. -/
theorem diamondQuotientUnitsHom_injective (N : ℕ) [NeZero N] (R : Type*)
    [Semiring R] [Nontrivial R] :
    Function.Injective (diamondQuotientUnitsHom N R) :=
  HeckeCosetModule.normalizerQuotientUnitsHom_injective R
    (gamma0_map_toSubmonoid_le_Delta0 N) (gamma0_map_le_normalizer_Gamma1_map N)

/-- Concrete arithmetic non-vacuity and non-degeneracy witness at level `N = 3` over `ℤ`:
`-I ∈ Γ₀(3) \ Γ₁(3)` produces a non-identity Hecke unit under `diamondQuotientUnitsHom 3 ℤ`, while
the identity coset maps to `1`. -/
theorem exists_diamondQuotientUnitsHom_ne_one :
    (∃ q, diamondQuotientUnitsHom 3 ℤ q ≠ 1) ∧
      ∃ q, diamondQuotientUnitsHom 3 ℤ q = 1 := by
  refine ⟨⟨QuotientGroup.mk ⟨mapGL ℚ (-1 : SL(2, ℤ)),
      Subgroup.mem_map_of_mem (mapGL ℚ) neg_one_mem_Gamma0⟩, ?_⟩,
    ⟨1, map_one _⟩⟩
  rw [diamondQuotientUnitsHom, HeckeCosetModule.normalizerQuotientUnitsHom_mk,
    ne_eq, HeckeCosetModule.normalizerUnitsHom_eq_one_iff]
  rintro ⟨σ, hσ, hσeq⟩
  have hσneg : σ = -1 := (mapGL_inj (S := ℚ) σ (-1)).mp hσeq
  subst hσneg
  change (-1 : SL(2, ℤ)) ∈ Gamma1 3 at hσ
  rw [neg_one_mem_Gamma1_iff] at hσ
  exact absurd (Nat.le_of_dvd (by decide) hσ) (by decide)

end DiamondRecovery

end HeckeRing.GL2

end PaperLib

end
