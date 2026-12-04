/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.FreeByCyclic
public import Mathlib.GroupTheory.HNNExtension

import PaperLib.GroupTheory.Abelianization.Coprod
import Mathlib.Tactic.Group

/-!
# Higman--Neumann--Neumann Extensions and Relative HNN Presentations

This module develops generic universal-property, nontriviality, symmetry, and congruence results
for Higman--Neumann--Neumann (HNN) extensions `_root_.HNNExtension` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), and specializes them to relative HNN presentations
`RelativeHNN` $= \langle Z, t \mid t^{-1} x t = \psi(x) \rangle$ associated to an ambient group
automorphism $\psi : F \simeq^* F$ and subgroups $X \sqcup \psi(X) \le Z \le F$.

## Main definitions

* `PaperLib.HNNExtension.toSymm`, `PaperLib.HNNExtension.symmEquiv`: canonical
  $\varphi \leftrightarrow \varphi^{-1}$ symmetry homomorphism and isomorphism on
  `_root_.HNNExtension`.
* `PaperLib.HNNExtension.congrOfEq`: subgroup-equality congruence isomorphism on
  `_root_.HNNExtension`.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNEquiv`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN`: the partial isomorphism
  $(\psi(X))_Z \simeq^* X_Z$ and the relative HNN presentation specialized from
  `_root_.HNNExtension`.
* `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.inl`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.t`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.lift`: canonical base inclusion, stable
  letter, and universal-property lift out of `RelativeHNN`.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToSubgroupGeneratedBy`: canonical comparison
  homomorphisms into `FreeByCyclic` and `FreeByCyclic.subgroupGeneratedBy`.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNMulEquivSymm`: $\psi \leftrightarrow \psi^{-1}$
  symmetry isomorphism on `RelativeHNN` built from `PaperLib.HNNExtension.symmEquiv` and
  `PaperLib.HNNExtension.congrOfEq`.
* `PaperLib.GroupTheory.SemidirectProduct.ShiftRelativeHNN`: relative HNN presentation for
  `freeGroupShiftTwo` on `shiftTopSubgroup` and `shiftLeftSubgroup`.

## Main results

* `PaperLib.HNNExtension.lift_cond_symm_iff`, `PaperLib.HNNExtension.lift_unique`,
  `PaperLib.HNNExtension.existsUnique_lift`: right-conjugation criterion and uniqueness in the
  universal property of `_root_.HNNExtension`.
* `PaperLib.HNNExtension.t_ne_one`, `PaperLib.HNNExtension.t_zpow_ne_one`,
  `PaperLib.HNNExtension.nontrivial`, `PaperLib.HNNExtension.infinite`: nontriviality and infinitude
  of `_root_.HNNExtension` via `PaperLib.HNNExtension.exponentHom`.
* `PaperLib.HNNExtension.toSymm_of`, `PaperLib.HNNExtension.toSymm_t`,
  `PaperLib.HNNExtension.symmEquiv_of`, `PaperLib.HNNExtension.symmEquiv_t`,
  `PaperLib.HNNExtension.symmEquiv_symm_of`, `PaperLib.HNNExtension.symmEquiv_symm_t`,
  `PaperLib.HNNExtension.congrOfEq_of`, `PaperLib.HNNExtension.congrOfEq_t`,
  `PaperLib.HNNExtension.congrOfEq_symm_of`, `PaperLib.HNNExtension.congrOfEq_symm_t`: generator
  evaluation lemmas for HNN symmetry and congruence.
* `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.inl_injective`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.t_inv_mul_inl_mul_t`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.lift_inl`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.lift_t`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.hom_ext`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.lift_unique`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.existsUnique_lift`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.t_ne_one`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.nontrivial`,
  `PaperLib.GroupTheory.SemidirectProduct.RelativeHNN.infinite`: base injectivity (Britton's
  lemma), conjugation relations, universal property, and infinitude of `RelativeHNN`.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic_inl`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic_t`,
  `PaperLib.GroupTheory.SemidirectProduct.range_relativeHNNToFreeByCyclic_le`,
  `PaperLib.GroupTheory.SemidirectProduct.subgroupGeneratedBy_le_range_relativeHNNToFreeByCyclic`,
  `PaperLib.GroupTheory.SemidirectProduct.coe_relativeHNNToSubgroupGeneratedBy_inl`,
  `PaperLib.GroupTheory.SemidirectProduct.coe_relativeHNNToSubgroupGeneratedBy_t`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToSubgroupGeneratedBy_surjective`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNN_invariantPair_tfae`: image bounds,
  surjectivity, and four-way equivalence for $\psi$-invariant subgroup pairs.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNMulEquivSymm_inl`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNMulEquivSymm_t`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNMulEquivSymm_symm_inl`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNMulEquivSymm_symm_t`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic_comp_relativeHNNMulEquivSymm`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic_symm_injective_iff`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNN_biInvariantTriple_tfae`: intertwining with
  `FreeByCyclic.mulEquivSymm` and six-way equivalence for $\psi$-bi-invariant subgroup triples.
* `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToFreeByCyclic_shift_injective`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToSubgroupGeneratedBy_shift_bijective`,
  `PaperLib.GroupTheory.SemidirectProduct.relativeHNNToSubgroupGeneratedBy_shift_symm_bijective`,
  `PaperLib.GroupTheory.SemidirectProduct.not_injective_relativeHNNToFreeByCyclic_shiftGap`:
  injective and non-injective shift examples on `FreeGroup ℤ`.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Ergebnisse der Mathematik
  und ihrer Grenzgebiete 89, Springer-Verlag, Berlin, ISBN 3-540-07642-5, Zbl 0368.20023.
* J. L. Britton, *The Word Problem* (1963), Annals of Mathematics 77 (1), 16--32,
  doi:10.2307/1970200.
* M. Feighn and M. Handel, *Mapping Tori of Free Group Automorphisms are Coherent* (1999),
  Annals of Mathematics 149 (3), 1061--1077, doi:10.2307/121081.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Grundlehren
  der mathematischen Wissenschaften 319, Springer-Verlag, Berlin, ISBN 978-3-540-64324-1,
  doi:10.1007/978-3-662-12494-9.

## Tags

HNN extension, relative HNN presentation, free-by-cyclic group, mapping torus,
invariant subgroup pair, symmetry isomorphism
-/

public section

namespace PaperLib.HNNExtension

open _root_.HNNExtension (of t lift hom_ext lift_of lift_t t_mul_of equiv_symm_eq_conj)

section UniversalAndSymmetry

variable {B : Type*} [Group B] {A A' : Subgroup B}

/-- Left-conjugation lifting condition for `_root_.HNNExtension` is equivalent to
right-conjugation along the inverse isomorphism `φ.symm`. -/
theorem lift_cond_symm_iff {φ : A ≃* A'} {G : Type*} [Group G] (f : B →* G) (u : G) :
    (∀ a : A, u * f a = f (φ a) * u) ↔ ∀ b : A', u⁻¹ * f b * u = f (φ.symm b) := by
  constructor
  · intro h b
    have hb := h (φ.symm b)
    rw [MulEquiv.apply_symm_apply] at hb
    calc
      u⁻¹ * f b * u = u⁻¹ * (f b * u) := by group
      _ = u⁻¹ * (u * f (φ.symm b)) := by rw [← hb]
      _ = f (φ.symm b) := by group
  · intro h a
    have ha := h (φ a)
    rw [MulEquiv.symm_apply_apply] at ha
    calc
      u * f a = u * (u⁻¹ * f (φ a) * u) := by rw [← ha]
      _ = f (φ a) * u := by group

/-- Uniqueness in the universal property of `_root_.HNNExtension`: any homomorphism agreeing with
`f` on `of` and sending `t` to `u` equals `_root_.HNNExtension.lift f u h`. -/
theorem lift_unique {φ : A ≃* A'} {G : Type*} [Group G] {f : B →* G} {u : G}
    (h : ∀ a : A, u * f a = f (φ a) * u) {g : _root_.HNNExtension B A A' φ →* G}
    (hof : ∀ b : B, g (of b) = f b) (ht : g t = u) : g = lift f u h :=
  hom_ext (MonoidHom.ext fun b ↦ (hof b).trans (lift_of f u h b).symm)
    (ht.trans (lift_t f u h).symm)

/-- Existence and uniqueness of the universal-property lift out of `_root_.HNNExtension`. -/
theorem existsUnique_lift (φ : A ≃* A') {G : Type*} [Group G] (f : B →* G) (u : G)
    (h : ∀ a : A, u * f a = f (φ a) * u) :
    ∃! g : _root_.HNNExtension B A A' φ →* G, (∀ b : B, g (of b) = f b) ∧ g t = u :=
  ⟨lift f u h, ⟨lift_of f u h, lift_t f u h⟩, fun _ ⟨hof, ht⟩ ↦ lift_unique h hof ht⟩

/-- Every nonzero integer power `t ^ n` of the stable letter is non-identity in
`_root_.HNNExtension B A A' φ`. -/
theorem t_zpow_ne_one (φ : A ≃* A') {n : ℤ} (hn : n ≠ 0) :
    (t : _root_.HNNExtension B A A' φ) ^ n ≠ 1 := by
  intro h
  have h1 := congrArg (Multiplicative.toAdd ∘ exponentHom B A A' φ) h
  rw [Function.comp_apply, Function.comp_apply, exponentHom_t_zpow, MonoidHom.map_one,
    toAdd_ofAdd, toAdd_one] at h1
  exact hn h1

/-- The stable letter `t` is non-identity in `_root_.HNNExtension B A A' φ`. -/
theorem t_ne_one (φ : A ≃* A') : (t : _root_.HNNExtension B A A' φ) ≠ 1 := by
  intro h
  have h1 := congrArg (Multiplicative.toAdd ∘ exponentHom B A A' φ) h
  rw [Function.comp_apply, Function.comp_apply, exponentHom_t, MonoidHom.map_one,
    toAdd_ofAdd, toAdd_one] at h1
  exact one_ne_zero h1

/-- Every `_root_.HNNExtension B A A' φ` is nontrivial. -/
private theorem nontrivial (φ : A ≃* A') : Nontrivial (_root_.HNNExtension B A A' φ) :=
  ⟨⟨t, 1, t_ne_one φ⟩⟩

/-- Every `_root_.HNNExtension B A A' φ` is infinite, via surjectivity of
`PaperLib.HNNExtension.exponentHom`. -/
theorem infinite (φ : A ≃* A') : Infinite (_root_.HNNExtension B A A' φ) :=
  Infinite.of_surjective (Multiplicative.toAdd ∘ exponentHom B A A' φ)
    (Multiplicative.toAdd.surjective.comp (exponentHom_surjective B A A' φ))

/-- Canonical symmetry homomorphism
`_root_.HNNExtension B A A' φ →* _root_.HNNExtension B A' A φ.symm` fixing base elements `of b`
and sending `t ↦ t⁻¹`. -/
def toSymm (φ : A ≃* A') :
    _root_.HNNExtension B A A' φ →* _root_.HNNExtension B A' A φ.symm :=
  lift of t⁻¹ fun a ↦ by
    have hrel := equiv_symm_eq_conj (φ := φ.symm) a
    rw [MulEquiv.symm_symm] at hrel
    rw [hrel]
    group

/-- `PaperLib.HNNExtension.toSymm` fixes base elements `of b`. -/
@[simp, grind =]
theorem toSymm_of (φ : A ≃* A') (b : B) : toSymm φ (of b) = of b :=
  lift_of _ _ _ b

/-- `PaperLib.HNNExtension.toSymm` sends the stable letter `t` to `t⁻¹`. -/
@[simp, grind =]
theorem toSymm_t (φ : A ≃* A') : toSymm φ t = t⁻¹ :=
  lift_t _ _ _

private theorem toSymm_symm_toSymm (φ : A ≃* A') (x : _root_.HNNExtension B A A' φ) :
    toSymm φ.symm (toSymm φ x) = x := by
  let incl : _root_.HNNExtension B A A' φ →* _root_.HNNExtension B A A' φ.symm.symm :=
    { toFun := fun y ↦ y
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have h : (toSymm φ.symm).comp (toSymm φ) = incl := by
    refine hom_ext (MonoidHom.ext fun b ↦ ?_) ?_
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toSymm_of, toSymm_of]
      rfl
    · rw [MonoidHom.comp_apply, toSymm_t, map_inv, toSymm_t, inv_inv]
      rfl
  exact DFunLike.congr_fun h x

/-- Canonical symmetry isomorphism
`_root_.HNNExtension B A A' φ ≃* _root_.HNNExtension B A' A φ.symm` fixing base elements `of b`
and sending `t ↦ t⁻¹`. -/
def symmEquiv (φ : A ≃* A') :
    _root_.HNNExtension B A A' φ ≃* _root_.HNNExtension B A' A φ.symm where
  toFun := toSymm φ
  invFun := toSymm φ.symm
  left_inv := toSymm_symm_toSymm φ
  right_inv := toSymm_symm_toSymm φ.symm
  map_mul' := map_mul (toSymm φ)

/-- `PaperLib.HNNExtension.symmEquiv` fixes base elements `of b`. -/
@[simp, grind =]
theorem symmEquiv_of (φ : A ≃* A') (b : B) : symmEquiv φ (of b) = of b :=
  toSymm_of φ b

/-- `PaperLib.HNNExtension.symmEquiv` sends the stable letter `t` to `t⁻¹`. -/
@[simp, grind =]
theorem symmEquiv_t (φ : A ≃* A') : symmEquiv φ t = t⁻¹ :=
  toSymm_t φ

/-- The inverse of `PaperLib.HNNExtension.symmEquiv` fixes base elements `of b`. -/
@[simp, grind =]
theorem symmEquiv_symm_of (φ : A ≃* A') (b : B) : (symmEquiv φ).symm (of b) = of b :=
  toSymm_of φ.symm b

/-- The inverse of `PaperLib.HNNExtension.symmEquiv` sends the stable letter `t` to `t⁻¹`. -/
@[simp, grind =]
theorem symmEquiv_symm_t (φ : A ≃* A') : (symmEquiv φ).symm t = t⁻¹ :=
  toSymm_t φ.symm

end UniversalAndSymmetry

section Congruence

variable {B : Type*} [Group B] {A₁ A₁' A₂ A₂' : Subgroup B}

private def toCongrOfEq (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    _root_.HNNExtension B A₁ A₁' φ₁ →* _root_.HNNExtension B A₂ A₂' φ₂ :=
  lift of t fun a ↦ by
    have h := t_mul_of (φ := φ₂) ⟨a.val, hA ▸ a.property⟩
    simpa [← hφ a] using h

private theorem toCongrOfEq_of (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) (b : B) :
    toCongrOfEq φ₁ φ₂ hA hφ (of b) = of b :=
  lift_of _ _ _ b

private theorem toCongrOfEq_t (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    toCongrOfEq φ₁ φ₂ hA hφ t = t :=
  lift_t _ _ _

private theorem congrOfEq_symm_cond (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    ∀ a₂ : A₂, (φ₂ a₂ : B) = (φ₁ ⟨a₂.val, hA.symm ▸ a₂.property⟩ : B) := by
  intro a₂
  have ha₁ := hφ ⟨a₂.val, hA.symm ▸ a₂.property⟩
  simpa using ha₁.symm

/-- Subgroup-equality congruence isomorphism between HNN extensions over the same base group `B`
when `A₁ = A₂` and `φ₁` agrees with `φ₂` inside `B`. -/
def congrOfEq (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    _root_.HNNExtension B A₁ A₁' φ₁ ≃* _root_.HNNExtension B A₂ A₂' φ₂ :=
  MonoidHom.toMulEquiv (toCongrOfEq φ₁ φ₂ hA hφ)
    (toCongrOfEq φ₂ φ₁ hA.symm (congrOfEq_symm_cond φ₁ φ₂ hA hφ))
    (hom_ext (MonoidHom.ext fun b ↦ by simp [toCongrOfEq_of]) (by simp [toCongrOfEq_t]))
    (hom_ext (MonoidHom.ext fun b ↦ by simp [toCongrOfEq_of]) (by simp [toCongrOfEq_t]))

/-- `PaperLib.HNNExtension.congrOfEq` fixes base elements `of b`. -/
@[simp, grind =]
theorem congrOfEq_of (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) (b : B) :
    congrOfEq φ₁ φ₂ hA hφ (of b) = of b :=
  toCongrOfEq_of φ₁ φ₂ hA hφ b

/-- `PaperLib.HNNExtension.congrOfEq` fixes the stable letter `t`. -/
@[simp, grind =]
theorem congrOfEq_t (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    congrOfEq φ₁ φ₂ hA hφ t = t :=
  toCongrOfEq_t φ₁ φ₂ hA hφ

/-- The inverse of `PaperLib.HNNExtension.congrOfEq` fixes base elements `of b`. -/
@[simp, grind =]
theorem congrOfEq_symm_of (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) (b : B) :
    (congrOfEq φ₁ φ₂ hA hφ).symm (of b) = of b :=
  toCongrOfEq_of φ₂ φ₁ hA.symm (congrOfEq_symm_cond φ₁ φ₂ hA hφ) b

/-- The inverse of `PaperLib.HNNExtension.congrOfEq` fixes the stable letter `t`. -/
@[simp, grind =]
theorem congrOfEq_symm_t (φ₁ : A₁ ≃* A₁') (φ₂ : A₂ ≃* A₂') (hA : A₁ = A₂)
    (hφ : ∀ a : A₁, (φ₁ a : B) = (φ₂ ⟨a.val, hA ▸ a.property⟩ : B)) :
    (congrOfEq φ₁ φ₂ hA hφ).symm t = t :=
  toCongrOfEq_t φ₂ φ₁ hA.symm (congrOfEq_symm_cond φ₁ φ₂ hA hφ)

end Congruence

end PaperLib.HNNExtension

namespace PaperLib.GroupTheory.SemidirectProduct

section RelativeHNNPresentations

variable {F : Type*} [Group F]

/-- The partial isomorphism $(\psi(X))_Z \simeq^* X_Z$ inside $Z$ given by $\psi^{-1}$ on
$(\psi(X))_Z$ (with inverse $\psi$ on $X_Z$), whenever $X \sqcup \psi(X) \le Z$. -/
@[expose]
def relativeHNNEquiv (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    ↥((X.map ψ.toMonoidHom).subgroupOf Z) ≃* ↥(X.subgroupOf Z) where
  toFun y := ⟨⟨ψ.symm y.val.val, by
    rcases y.property with ⟨x, hx, hxy⟩
    have hxy' : ψ x = y.val.val := hxy
    have hx' : ψ.symm y.val.val = x := by rw [← hxy', ψ.symm_apply_apply]
    exact hx' ▸ (le_sup_left.trans hX) hx⟩, by
    rcases y.property with ⟨x, hx, hxy⟩
    have hxy' : ψ x = y.val.val := hxy
    have hx' : ψ.symm y.val.val = x := by rw [← hxy', ψ.symm_apply_apply]
    exact hx' ▸ hx⟩
  invFun x := ⟨⟨ψ x.val.val, (le_sup_right.trans hX) ⟨x.val.val, x.property, rfl⟩⟩,
    ⟨x.val.val, x.property, rfl⟩⟩
  left_inv y := Subtype.ext (Subtype.ext (ψ.apply_symm_apply y.val.val))
  right_inv x := Subtype.ext (Subtype.ext (ψ.symm_apply_apply x.val.val))
  map_mul' y₁ y₂ := Subtype.ext (Subtype.ext (map_mul ψ.symm y₁.val.val y₂.val.val))

/-- The relative HNN extension $\langle Z, t \mid t^{-1} x t = \psi(x) \rangle$ realized as a
direct specialization of `_root_.HNNExtension`. -/
abbrev RelativeHNN (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) : Type _ :=
  _root_.HNNExtension Z ((X.map ψ.toMonoidHom).subgroupOf Z) (X.subgroupOf Z)
    (relativeHNNEquiv ψ Z X hX)

namespace RelativeHNN

/-- The canonical group homomorphism embedding $Z$ into `RelativeHNN`. -/
def inl (ψ : F ≃* F) (Z X : Subgroup F) (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    Z →* RelativeHNN ψ Z X hX :=
  _root_.HNNExtension.of

/-- The canonical base embedding `RelativeHNN.inl` is injective (Britton's lemma). -/
theorem inl_injective (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    Function.Injective (inl ψ Z X hX) :=
  _root_.HNNExtension.of_injective (relativeHNNEquiv ψ Z X hX)

/-- The stable letter `RelativeHNN.t` in `RelativeHNN`. -/
def t (ψ : F ≃* F) (Z X : Subgroup F) (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    RelativeHNN ψ Z X hX :=
  _root_.HNNExtension.t

/-- Conjugating `RelativeHNN.inl` of $x \in X$ by `RelativeHNN.t` applies $\psi$. -/
@[simp, grind =]
theorem t_inv_mul_inl_mul_t (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (x : X) :
    (t ψ Z X hX)⁻¹ * inl ψ Z X hX ⟨x.val, (le_sup_left.trans hX) x.property⟩ *
      t ψ Z X hX =
      inl ψ Z X hX ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩ :=
  (_root_.HNNExtension.equiv_symm_eq_conj (φ := relativeHNNEquiv ψ Z X hX)
    ⟨⟨x.val, (le_sup_left.trans hX) x.property⟩, x.property⟩).symm

/-- Universal-property lift of $(i, u)$ to `RelativeHNN`. -/
def lift {G : Type*} [Group G] (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (i : Z →* G) (u : G)
    (h : ∀ x : X, u⁻¹ * i ⟨x.val, (le_sup_left.trans hX) x.property⟩ * u =
      i ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩) :
    RelativeHNN ψ Z X hX →* G :=
  _root_.HNNExtension.lift i u
    ((PaperLib.HNNExtension.lift_cond_symm_iff i u).mpr fun x ↦ h ⟨x.val.val, x.property⟩)

/-- Evaluating `RelativeHNN.lift` on `RelativeHNN.inl z` yields $i(z)$. -/
@[simp, grind =]
theorem lift_inl {G : Type*} [Group G] (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (i : Z →* G) (u : G)
    (h : ∀ x : X, u⁻¹ * i ⟨x.val, (le_sup_left.trans hX) x.property⟩ * u =
      i ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩) (z : Z) :
    lift ψ Z X hX i u h (inl ψ Z X hX z) = i z :=
  _root_.HNNExtension.lift_of _ _ _ z

/-- Evaluating `RelativeHNN.lift` on `RelativeHNN.t` yields $u$. -/
@[simp, grind =]
theorem lift_t {G : Type*} [Group G] (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (i : Z →* G) (u : G)
    (h : ∀ x : X, u⁻¹ * i ⟨x.val, (le_sup_left.trans hX) x.property⟩ * u =
      i ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩) :
    lift ψ Z X hX i u h (t ψ Z X hX) = u :=
  _root_.HNNExtension.lift_t _ _ _

/-- Homomorphism extensionality on `RelativeHNN` via `RelativeHNN.inl` and `RelativeHNN.t`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {ψ : F ≃* F} {Z X : Subgroup F}
    {hX : X ⊔ X.map ψ.toMonoidHom ≤ Z} {g₁ g₂ : RelativeHNN ψ Z X hX →* G}
    (hinl : ∀ z : Z, g₁ (inl ψ Z X hX z) = g₂ (inl ψ Z X hX z))
    (ht : g₁ (t ψ Z X hX) = g₂ (t ψ Z X hX)) : g₁ = g₂ :=
  _root_.HNNExtension.hom_ext (MonoidHom.ext hinl) ht

/-- Uniqueness in the universal property of `RelativeHNN`: any homomorphism agreeing with $i$ on
`RelativeHNN.inl` and sending `RelativeHNN.t` to $u$ equals `RelativeHNN.lift`. -/
theorem lift_unique {G : Type*} [Group G] {ψ : F ≃* F} {Z X : Subgroup F}
    {hX : X ⊔ X.map ψ.toMonoidHom ≤ Z} {i : Z →* G} {u : G}
    (h : ∀ x : X, u⁻¹ * i ⟨x.val, (le_sup_left.trans hX) x.property⟩ * u =
      i ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩)
    {g : RelativeHNN ψ Z X hX →* G}
    (hinl : ∀ z : Z, g (inl ψ Z X hX z) = i z) (ht : g (t ψ Z X hX) = u) :
    g = lift ψ Z X hX i u h :=
  PaperLib.HNNExtension.lift_unique _ hinl ht

/-- Existence and uniqueness of the universal-property lift out of `RelativeHNN`. -/
theorem existsUnique_lift {G : Type*} [Group G] (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (i : Z →* G) (u : G)
    (h : ∀ x : X, u⁻¹ * i ⟨x.val, (le_sup_left.trans hX) x.property⟩ * u =
      i ⟨ψ x.val, (le_sup_right.trans hX) ⟨x.val, x.property, rfl⟩⟩) :
    ∃! g : RelativeHNN ψ Z X hX →* G,
      (∀ z : Z, g (inl ψ Z X hX z) = i z) ∧ g (t ψ Z X hX) = u :=
  ⟨lift ψ Z X hX i u h,
    ⟨lift_inl ψ Z X hX i u h, lift_t ψ Z X hX i u h⟩,
    fun _ ⟨hinl, ht⟩ ↦ lift_unique h hinl ht⟩

/-- The stable letter `RelativeHNN.t` is non-identity in `RelativeHNN`. -/
theorem t_ne_one (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    t ψ Z X hX ≠ 1 :=
  PaperLib.HNNExtension.t_ne_one (relativeHNNEquiv ψ Z X hX)

/-- Every `RelativeHNN` group is nontrivial. -/
theorem nontrivial (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    Nontrivial (RelativeHNN ψ Z X hX) :=
  PaperLib.HNNExtension.nontrivial (relativeHNNEquiv ψ Z X hX)

/-- Every `RelativeHNN` group is infinite. -/
theorem infinite (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    Infinite (RelativeHNN ψ Z X hX) :=
  PaperLib.HNNExtension.infinite (relativeHNNEquiv ψ Z X hX)

end RelativeHNN

/-- The canonical comparison homomorphism from `RelativeHNN` to `FreeByCyclic F ψ`. -/
def relativeHNNToFreeByCyclic (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    RelativeHNN ψ Z X hX →* FreeByCyclic F ψ :=
  RelativeHNN.lift ψ Z X hX
    ((SemidirectProduct.inl : F →* FreeByCyclic F ψ).comp Z.subtype) (FreeByCyclic.t ψ)
    (fun x ↦ FreeByCyclic.t_inv_mul_inl_mul_t ψ x.val)

/-- `relativeHNNToFreeByCyclic` maps `RelativeHNN.inl z` to `SemidirectProduct.inl z.val`. -/
@[simp, grind =]
theorem relativeHNNToFreeByCyclic_inl (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) (z : Z) :
    relativeHNNToFreeByCyclic ψ Z X hX (RelativeHNN.inl ψ Z X hX z) =
      (SemidirectProduct.inl z.val : FreeByCyclic F ψ) :=
  RelativeHNN.lift_inl ψ Z X hX
    ((SemidirectProduct.inl : F →* FreeByCyclic F ψ).comp Z.subtype) (FreeByCyclic.t ψ)
    (fun x ↦ FreeByCyclic.t_inv_mul_inl_mul_t ψ x.val) z

/-- `relativeHNNToFreeByCyclic` maps `RelativeHNN.t` to `FreeByCyclic.t ψ`. -/
@[simp, grind =]
theorem relativeHNNToFreeByCyclic_t (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    relativeHNNToFreeByCyclic ψ Z X hX (RelativeHNN.t ψ Z X hX) = FreeByCyclic.t ψ :=
  RelativeHNN.lift_t ψ Z X hX
    ((SemidirectProduct.inl : F →* FreeByCyclic F ψ).comp Z.subtype) (FreeByCyclic.t ψ)
    (fun x ↦ FreeByCyclic.t_inv_mul_inl_mul_t ψ x.val)

/-- The range of `relativeHNNToFreeByCyclic` lies in `FreeByCyclic.subgroupGeneratedBy ψ Z`. -/
theorem range_relativeHNNToFreeByCyclic_le (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    (relativeHNNToFreeByCyclic ψ Z X hX).range ≤ FreeByCyclic.subgroupGeneratedBy ψ Z := by
  let H := FreeByCyclic.subgroupGeneratedBy ψ Z
  let iH : Z →* H :=
    { toFun := fun z ↦ ⟨SemidirectProduct.inl z.val,
        FreeByCyclic.inl_mem_subgroupGeneratedBy ψ z.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul _ z₁.val z₂.val) }
  let tH : H := ⟨FreeByCyclic.t ψ, FreeByCyclic.t_mem_subgroupGeneratedBy ψ Z⟩
  let g : RelativeHNN ψ Z X hX →* H :=
    RelativeHNN.lift ψ Z X hX iH tH
      (fun x ↦ Subtype.ext (FreeByCyclic.t_inv_mul_inl_mul_t ψ x.val))
  have hcomp : H.subtype.comp g = relativeHNNToFreeByCyclic ψ Z X hX :=
    RelativeHNN.hom_ext
      (fun z ↦ by
        rw [MonoidHom.comp_apply, RelativeHNN.lift_inl, Subgroup.coe_subtype]
        simp [iH])
      (by
        rw [MonoidHom.comp_apply, RelativeHNN.lift_t, Subgroup.coe_subtype]
        simp [tH])
  rintro _ ⟨w, rfl⟩
  rw [← hcomp, MonoidHom.comp_apply, Subgroup.coe_subtype]
  exact (g w).property

/-- `FreeByCyclic.subgroupGeneratedBy ψ X` lies in the range of `relativeHNNToFreeByCyclic`. -/
theorem subgroupGeneratedBy_le_range_relativeHNNToFreeByCyclic (ψ : F ≃* F) (Z X : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z) :
    FreeByCyclic.subgroupGeneratedBy ψ X ≤ (relativeHNNToFreeByCyclic ψ Z X hX).range := by
  rw [FreeByCyclic.subgroupGeneratedBy_le_iff]
  refine ⟨fun f hf ↦ ⟨RelativeHNN.inl ψ Z X hX ⟨f, (le_sup_left.trans hX) hf⟩,
    relativeHNNToFreeByCyclic_inl ψ Z X hX ⟨f, (le_sup_left.trans hX) hf⟩⟩,
    ⟨RelativeHNN.t ψ Z X hX, relativeHNNToFreeByCyclic_t ψ Z X hX⟩⟩

/-- Codomain restriction of `relativeHNNToFreeByCyclic` for a $\psi$-invariant subgroup pair. -/
def relativeHNNToSubgroupGeneratedBy {ψ : F ≃* F} {Z X : Subgroup F}
    (h : IsPsiInvariantSubgroupPair ψ Z X) :
    RelativeHNN ψ Z X h.symm.le →* FreeByCyclic.subgroupGeneratedBy ψ X :=
  (relativeHNNToFreeByCyclic ψ Z X h.symm.le).codRestrict
    (FreeByCyclic.subgroupGeneratedBy ψ X) (fun w ↦ by
      have hZ : FreeByCyclic.subgroupGeneratedBy ψ Z =
          FreeByCyclic.subgroupGeneratedBy ψ X := by
        rw [(isPsiInvariantSubgroupPair_iff ψ Z X).mp h,
          FreeByCyclic.subgroupGeneratedBy_sup_map_psi]
      rw [← hZ]
      exact range_relativeHNNToFreeByCyclic_le ψ Z X h.symm.le ⟨w, rfl⟩)

/-- Coercing `relativeHNNToSubgroupGeneratedBy` on `RelativeHNN.inl z` gives `inl z.val`. -/
@[simp, grind =]
theorem coe_relativeHNNToSubgroupGeneratedBy_inl {ψ : F ≃* F} {Z X : Subgroup F}
    (h : IsPsiInvariantSubgroupPair ψ Z X) (z : Z) :
    (relativeHNNToSubgroupGeneratedBy h (RelativeHNN.inl ψ Z X h.symm.le z) :
      FreeByCyclic F ψ) = SemidirectProduct.inl z.val :=
  relativeHNNToFreeByCyclic_inl ψ Z X h.symm.le z

/-- Coercing `relativeHNNToSubgroupGeneratedBy` on `RelativeHNN.t` gives `FreeByCyclic.t ψ`. -/
@[simp, grind =]
theorem coe_relativeHNNToSubgroupGeneratedBy_t {ψ : F ≃* F} {Z X : Subgroup F}
    (h : IsPsiInvariantSubgroupPair ψ Z X) :
    (relativeHNNToSubgroupGeneratedBy h (RelativeHNN.t ψ Z X h.symm.le) :
      FreeByCyclic F ψ) = FreeByCyclic.t ψ :=
  relativeHNNToFreeByCyclic_t ψ Z X h.symm.le

/-- `relativeHNNToSubgroupGeneratedBy` is surjective for every $\psi$-invariant subgroup pair. -/
theorem relativeHNNToSubgroupGeneratedBy_surjective {ψ : F ≃* F} {Z X : Subgroup F}
    (h : IsPsiInvariantSubgroupPair ψ Z X) :
    Function.Surjective (relativeHNNToSubgroupGeneratedBy h) := by
  rintro ⟨y, hy⟩
  rcases subgroupGeneratedBy_le_range_relativeHNNToFreeByCyclic ψ Z X h.symm.le hy with ⟨w, hw⟩
  exact ⟨w, Subtype.ext hw⟩

/-- Four-way equivalence characterizing injectivity of the comparison map for a $\psi$-invariant
subgroup pair $(Z, X)$. -/
theorem relativeHNN_invariantPair_tfae {ψ : F ≃* F} {Z X : Subgroup F}
    (hPair : IsPsiInvariantSubgroupPair ψ Z X) :
    List.TFAE
      [Function.Bijective (relativeHNNToSubgroupGeneratedBy hPair),
       Function.Injective (relativeHNNToSubgroupGeneratedBy hPair),
       Function.Injective (relativeHNNToFreeByCyclic ψ Z X hPair.symm.le),
       (relativeHNNToFreeByCyclic ψ Z X hPair.symm.le).ker = ⊥] := by
  tfae_have 1 → 2 := fun h ↦ h.left
  tfae_have 2 → 1 := fun h ↦ ⟨h, relativeHNNToSubgroupGeneratedBy_surjective hPair⟩
  tfae_have 2 ↔ 3 :=
    ⟨fun h x y hxy ↦ h (Subtype.ext hxy), fun h x y hxy ↦ h (congrArg Subtype.val hxy)⟩
  tfae_have 3 ↔ 4 := (MonoidHom.ker_eq_bot_iff _).symm
  tfae_finish

end RelativeHNNPresentations

section RelativeHNNSymmetry

variable {F : Type*} [Group F]

private theorem map_symm_eq_of_map_eq {ψ : F ≃* F} {X Y : Subgroup F}
    (hXY : X.map ψ.toMonoidHom = Y) :
    Y.map ψ.symm.toMonoidHom = X := by
  rw [← hXY, Subgroup.map_map]
  have hcomp : ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id F :=
    MonoidHom.ext ψ.symm_apply_apply
  rw [hcomp, Subgroup.map_id]

/-- The canonical group isomorphism between `RelativeHNN` for $(\psi, Z, X)$ and
`RelativeHNN` for $(\psi^{-1}, Z, Y)$ fixing `inl` and sending $t \mapsto t^{-1}$. -/
def relativeHNNMulEquivSymm (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) :
    RelativeHNN ψ Z X hX ≃* RelativeHNN ψ.symm Z Y hY :=
  (PaperLib.HNNExtension.symmEquiv (relativeHNNEquiv ψ Z X hX)).trans
    (PaperLib.HNNExtension.congrOfEq
      (relativeHNNEquiv ψ Z X hX).symm
      (relativeHNNEquiv ψ.symm Z Y hY)
      (congrArg (fun S : Subgroup F ↦ S.subgroupOf Z) (map_symm_eq_of_map_eq hXY).symm)
      (fun _ ↦ Subtype.ext rfl))

/-- `relativeHNNMulEquivSymm` acts as the identity on base generators `RelativeHNN.inl`. -/
@[simp, grind =]
theorem relativeHNNMulEquivSymm_inl (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) (z : Z) :
    relativeHNNMulEquivSymm ψ Z X Y hX hY hXY (RelativeHNN.inl ψ Z X hX z) =
      RelativeHNN.inl ψ.symm Z Y hY z := by
  rw [relativeHNNMulEquivSymm, RelativeHNN.inl, RelativeHNN.inl, MulEquiv.trans_apply,
    PaperLib.HNNExtension.symmEquiv_of, PaperLib.HNNExtension.congrOfEq_of]

/-- `relativeHNNMulEquivSymm` sends `RelativeHNN.t` to $t^{-1}$. -/
@[simp, grind =]
theorem relativeHNNMulEquivSymm_t (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) :
    relativeHNNMulEquivSymm ψ Z X Y hX hY hXY (RelativeHNN.t ψ Z X hX) =
      (RelativeHNN.t ψ.symm Z Y hY)⁻¹ := by
  rw [relativeHNNMulEquivSymm, RelativeHNN.t, RelativeHNN.t, MulEquiv.trans_apply,
    PaperLib.HNNExtension.symmEquiv_t, map_inv, PaperLib.HNNExtension.congrOfEq_t]

/-- The inverse of `relativeHNNMulEquivSymm` acts as the identity on `RelativeHNN.inl`. -/
@[simp, grind =]
theorem relativeHNNMulEquivSymm_symm_inl (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) (z : Z) :
    (relativeHNNMulEquivSymm ψ Z X Y hX hY hXY).symm
      (RelativeHNN.inl ψ.symm Z Y hY z) = RelativeHNN.inl ψ Z X hX z := by
  rw [relativeHNNMulEquivSymm, RelativeHNN.inl, RelativeHNN.inl, MulEquiv.symm_trans_apply,
    PaperLib.HNNExtension.congrOfEq_symm_of, PaperLib.HNNExtension.symmEquiv_symm_of]

/-- The inverse of `relativeHNNMulEquivSymm` sends `RelativeHNN.t` to $t^{-1}$. -/
@[simp, grind =]
theorem relativeHNNMulEquivSymm_symm_t (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) :
    (relativeHNNMulEquivSymm ψ Z X Y hX hY hXY).symm
      (RelativeHNN.t ψ.symm Z Y hY) = (RelativeHNN.t ψ Z X hX)⁻¹ := by
  rw [relativeHNNMulEquivSymm, RelativeHNN.t, RelativeHNN.t, MulEquiv.symm_trans_apply,
    PaperLib.HNNExtension.congrOfEq_symm_t, PaperLib.HNNExtension.symmEquiv_symm_t]

/-- Intertwining of `relativeHNNMulEquivSymm` and `FreeByCyclic.mulEquivSymm`. -/
theorem relativeHNNToFreeByCyclic_comp_relativeHNNMulEquivSymm (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) :
    (relativeHNNToFreeByCyclic ψ.symm Z Y hY).comp
      (relativeHNNMulEquivSymm ψ Z X Y hX hY hXY).toMonoidHom =
      (FreeByCyclic.mulEquivSymm ψ).toMonoidHom.comp
        (relativeHNNToFreeByCyclic ψ Z X hX) :=
  RelativeHNN.hom_ext
    (fun z ↦ by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, relativeHNNMulEquivSymm_inl,
        relativeHNNToFreeByCyclic_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        relativeHNNToFreeByCyclic_inl, FreeByCyclic.mulEquivSymm_inl])
    (by simp)

/-- When $\psi(X) = Y$, the $\psi$-relative HNN map into `FreeByCyclic F ψ` is injective iff
the $\psi^{-1}$-relative HNN map into `FreeByCyclic F ψ.symm` is injective. -/
theorem relativeHNNToFreeByCyclic_symm_injective_iff (ψ : F ≃* F) (Z X Y : Subgroup F)
    (hX : X ⊔ X.map ψ.toMonoidHom ≤ Z)
    (hY : Y ⊔ Y.map ψ.symm.toMonoidHom ≤ Z)
    (hXY : X.map ψ.toMonoidHom = Y) :
    Function.Injective (relativeHNNToFreeByCyclic ψ Z X hX) ↔
      Function.Injective (relativeHNNToFreeByCyclic ψ.symm Z Y hY) := by
  have hcomp := congrArg DFunLike.coe
    (relativeHNNToFreeByCyclic_comp_relativeHNNMulEquivSymm ψ Z X Y hX hY hXY)
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom] at hcomp
  have h1 : Function.Injective
      ((FreeByCyclic.mulEquivSymm ψ) ∘ (relativeHNNToFreeByCyclic ψ Z X hX)) ↔
      Function.Injective (relativeHNNToFreeByCyclic ψ Z X hX) :=
    (FreeByCyclic.mulEquivSymm ψ).injective.of_comp_iff _
  have h2 : Function.Injective
      ((relativeHNNToFreeByCyclic ψ.symm Z Y hY) ∘
        (relativeHNNMulEquivSymm ψ Z X Y hX hY hXY)) ↔
      Function.Injective (relativeHNNToFreeByCyclic ψ.symm Z Y hY) :=
    (relativeHNNMulEquivSymm ψ Z X Y hX hY hXY).toEquiv.injective_comp _
  rw [← h1, ← hcomp, h2]

/-- Six-way equivalence for a $\psi$-bi-invariant subgroup triple $(Z, Y, X, E)$. -/
theorem relativeHNN_biInvariantTriple_tfae {ψ : F ≃* F} {Z Y X E : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTriple ψ Z Y X E) :
    List.TFAE
      [Function.Bijective (relativeHNNToSubgroupGeneratedBy h.isPsiInvariantSubgroupPair_right),
       Function.Injective (relativeHNNToSubgroupGeneratedBy h.isPsiInvariantSubgroupPair_right),
       Function.Injective
         (relativeHNNToFreeByCyclic ψ Z X h.isPsiInvariantSubgroupPair_right.symm.le),
       (relativeHNNToFreeByCyclic ψ Z X
         h.isPsiInvariantSubgroupPair_right.symm.le).ker = ⊥,
       Function.Bijective (relativeHNNToSubgroupGeneratedBy h.isPsiInvariantSubgroupPair_left),
       Function.Injective
         (relativeHNNToFreeByCyclic ψ.symm Z Y
           h.isPsiInvariantSubgroupPair_left.symm.le)] := by
  tfae_have 1 → 2 := fun h1 ↦ h1.left
  tfae_have 2 → 1 := fun h2 ↦
    ⟨h2, relativeHNNToSubgroupGeneratedBy_surjective h.isPsiInvariantSubgroupPair_right⟩
  tfae_have 2 ↔ 3 :=
    ⟨fun h2 x y hxy ↦ h2 (Subtype.ext hxy), fun h3 x y hxy ↦ h3 (congrArg Subtype.val hxy)⟩
  tfae_have 3 ↔ 4 := (MonoidHom.ker_eq_bot_iff _).symm
  tfae_have 3 ↔ 6 :=
    relativeHNNToFreeByCyclic_symm_injective_iff ψ Z X Y
      h.isPsiInvariantSubgroupPair_right.symm.le
      h.isPsiInvariantSubgroupPair_left.symm.le h.map_psi_eq
  tfae_have 5 → 6 := fun h5 x y hxy ↦ h5.left (Subtype.ext hxy)
  tfae_have 6 → 5 := fun h6 ↦
    ⟨fun x y hxy ↦ h6 (congrArg Subtype.val hxy),
     relativeHNNToSubgroupGeneratedBy_surjective h.isPsiInvariantSubgroupPair_left⟩
  tfae_finish

end RelativeHNNSymmetry

section Examples

/-- The concrete relative HNN group for `freeGroupShiftTwo` on `shiftTopSubgroup` and
`shiftLeftSubgroup`. -/
abbrev ShiftRelativeHNN : Type :=
  RelativeHNN freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
    isPsiInvariantSubgroupPair_shift.symm.le

private theorem mem_shiftTopSubgroup_zero : FreeGroup.of (0 : ℤ) ∈ shiftTopSubgroup := by
  rw [shiftTopSubgroup_def, shiftLeftSubgroup_def]
  exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))

private def shiftBaseToRelativeHNN : FreeGroup ℤ →* ShiftRelativeHNN :=
  FreeGroup.lift fun k ↦
    if k % 2 = 0 then
      (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le) ^ (-(k / 2)) *
      RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le ⟨FreeGroup.of 0, mem_shiftTopSubgroup_zero⟩ *
      (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le) ^ (k / 2)
    else 1

private theorem shiftBaseToRelativeHNN_of (k : ℤ) :
    shiftBaseToRelativeHNN (FreeGroup.of k) =
      if k % 2 = 0 then
        (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
          isPsiInvariantSubgroupPair_shift.symm.le) ^ (-(k / 2)) *
        RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
          isPsiInvariantSubgroupPair_shift.symm.le ⟨FreeGroup.of 0, mem_shiftTopSubgroup_zero⟩ *
        (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
          isPsiInvariantSubgroupPair_shift.symm.le) ^ (k / 2)
      else 1 := by
  rw [shiftBaseToRelativeHNN, FreeGroup.lift_apply_of]

private theorem shiftBaseToRelativeHNN_conj (f : FreeGroup ℤ) :
    (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
      isPsiInvariantSubgroupPair_shift.symm.le)⁻¹ *
      shiftBaseToRelativeHNN f *
      RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le =
      shiftBaseToRelativeHNN (freeGroupShiftTwo f) := by
  let u := RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
    isPsiInvariantSubgroupPair_shift.symm.le
  induction f using FreeGroup.induction_on with
  | one => simp
  | of k =>
    rw [freeGroupShiftTwo_of, shiftBaseToRelativeHNN_of, shiftBaseToRelativeHNN_of]
    by_cases hk : k % 2 = 0
    · have hk2 : (k + 2) % 2 = 0 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hk, hk2, ↓reduceIte, hdiv, neg_add, zpow_add, zpow_one, zpow_neg_one]
      group
    · have hk2 : (k + 2) % 2 ≠ 0 := by omega
      simp only [hk, hk2, ↓reduceIte]
      group
  | inv_of k ih =>
    simp only [map_inv] at ih ⊢
    rw [← ih]
    group
  | mul x y ihx ihy =>
    simp only [map_mul]
    calc
      u⁻¹ * (shiftBaseToRelativeHNN x * shiftBaseToRelativeHNN y) * u =
          (u⁻¹ * shiftBaseToRelativeHNN x * u) *
            (u⁻¹ * shiftBaseToRelativeHNN y * u) := by group
      _ = shiftBaseToRelativeHNN (freeGroupShiftTwo x) *
          shiftBaseToRelativeHNN (freeGroupShiftTwo y) := by rw [ihx, ihy]

private def shiftFreeByCyclicToRelativeHNN :
    FreeByCyclic (FreeGroup ℤ) freeGroupShiftTwo →* ShiftRelativeHNN :=
  (GroupMappingTorus.lift (freeGroupShiftTwo : FreeGroup ℤ →* FreeGroup ℤ)
    shiftBaseToRelativeHNN
    (RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
      isPsiInvariantSubgroupPair_shift.symm.le)
    shiftBaseToRelativeHNN_conj).comp (GroupMappingTorus.ofFreeByCyclic freeGroupShiftTwo)

private theorem shiftFreeByCyclicToRelativeHNN_inl (f : FreeGroup ℤ) :
    shiftFreeByCyclicToRelativeHNN (SemidirectProduct.inl f) = shiftBaseToRelativeHNN f := by
  rw [shiftFreeByCyclicToRelativeHNN, MonoidHom.comp_apply, GroupMappingTorus.ofFreeByCyclic_inl]
  exact GroupMappingTorus.lift_inl (freeGroupShiftTwo : FreeGroup ℤ →* FreeGroup ℤ)
    shiftBaseToRelativeHNN _ shiftBaseToRelativeHNN_conj f

private theorem shiftFreeByCyclicToRelativeHNN_t :
    shiftFreeByCyclicToRelativeHNN (FreeByCyclic.t freeGroupShiftTwo) =
      RelativeHNN.t freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le := by
  rw [shiftFreeByCyclicToRelativeHNN, MonoidHom.comp_apply, GroupMappingTorus.ofFreeByCyclic_t]
  exact GroupMappingTorus.lift_t (freeGroupShiftTwo : FreeGroup ℤ →* FreeGroup ℤ)
    shiftBaseToRelativeHNN _ shiftBaseToRelativeHNN_conj

private lemma shiftBaseToRelativeHNN_of_mem_eqLocus {k : ℤ}
    (hk : FreeGroup.of k ∈ shiftTopSubgroup)
    (heq : shiftBaseToRelativeHNN (FreeGroup.of k) =
      RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le ⟨FreeGroup.of k, hk⟩) :
    FreeGroup.of k ∈
      ((shiftBaseToRelativeHNN.comp shiftTopSubgroup.subtype).eqLocus
        (RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
          isPsiInvariantSubgroupPair_shift.symm.le)).map shiftTopSubgroup.subtype :=
  ⟨⟨FreeGroup.of k, hk⟩, heq, rfl⟩

private theorem shiftBaseToRelativeHNN_eq_inl (z : shiftTopSubgroup) :
    shiftBaseToRelativeHNN z.val =
      RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le z := by
  have h0 := shiftBaseToRelativeHNN_of_mem_eqLocus mem_shiftTopSubgroup_zero
    (by rw [shiftBaseToRelativeHNN_of]; simp)
  have hm2L : FreeGroup.of (-2 : ℤ) ∈ shiftLeftSubgroup :=
    shiftLeftSubgroup_def.symm ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hm2T : FreeGroup.of (-2 : ℤ) ∈ shiftTopSubgroup :=
    shiftTopSubgroup_def.symm ▸ Subgroup.mem_sup_left hm2L
  have hm2 := shiftBaseToRelativeHNN_of_mem_eqLocus hm2T (by
    have hrel := RelativeHNN.t_inv_mul_inl_mul_t freeGroupShiftTwo shiftTopSubgroup
      shiftLeftSubgroup isPsiInvariantSubgroupPair_shift.symm.le ⟨FreeGroup.of (-2), hm2L⟩
    have hval : (⟨freeGroupShiftTwo (FreeGroup.of (-2)),
        (le_sup_right.trans isPsiInvariantSubgroupPair_shift.symm.le)
          ⟨FreeGroup.of (-2), hm2L, rfl⟩⟩ : shiftTopSubgroup) =
        ⟨FreeGroup.of 0, mem_shiftTopSubgroup_zero⟩ := by ext; simp
    rw [hval] at hrel
    have hev : (-2 : ℤ) % 2 = 0 := by omega
    have hdiv : (-2 : ℤ) / 2 = -1 := by omega
    simp only [shiftBaseToRelativeHNN_of, hev, ↓reduceIte, hdiv, neg_neg, zpow_one, zpow_neg_one,
      ← hrel]
    group)
  have h0L : FreeGroup.of (0 : ℤ) ∈ shiftLeftSubgroup :=
    shiftLeftSubgroup_def.symm ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hp2T : FreeGroup.of (2 : ℤ) ∈ shiftTopSubgroup := by
    rw [shiftTopSubgroup_def, shiftRightSubgroup_def]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have hp2 := shiftBaseToRelativeHNN_of_mem_eqLocus hp2T (by
    have hrel := RelativeHNN.t_inv_mul_inl_mul_t freeGroupShiftTwo shiftTopSubgroup
      shiftLeftSubgroup isPsiInvariantSubgroupPair_shift.symm.le ⟨FreeGroup.of 0, h0L⟩
    have hval : (⟨freeGroupShiftTwo (FreeGroup.of 0),
        (le_sup_right.trans isPsiInvariantSubgroupPair_shift.symm.le)
          ⟨FreeGroup.of 0, h0L, rfl⟩⟩ : shiftTopSubgroup) = ⟨FreeGroup.of 2, hp2T⟩ := by
      ext; simp
    rw [hval] at hrel
    have hev : (2 : ℤ) % 2 = 0 := by omega
    have hdiv : (2 : ℤ) / 2 = 1 := by omega
    simp only [shiftBaseToRelativeHNN_of, hev, ↓reduceIte, hdiv, zpow_neg_one, zpow_one, hrel])
  have hle : shiftTopSubgroup ≤
      ((shiftBaseToRelativeHNN.comp shiftTopSubgroup.subtype).eqLocus
        (RelativeHNN.inl freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
          isPsiInvariantSubgroupPair_shift.symm.le)).map shiftTopSubgroup.subtype :=
    le_of_eq_of_le
      (shiftTopSubgroup_def.trans (congrArg₂ (· ⊔ ·) shiftLeftSubgroup_def shiftRightSubgroup_def))
      (sup_le (sup_le (Subgroup.zpowers_le.mpr h0) (Subgroup.zpowers_le.mpr hm2))
        (sup_le (Subgroup.zpowers_le.mpr h0) (Subgroup.zpowers_le.mpr hp2)))
  rcases hle z.property with ⟨z', hz', hzeq⟩
  exact Subtype.ext hzeq ▸ hz'

private theorem shiftFreeByCyclicToRelativeHNN_comp_eq_id :
    shiftFreeByCyclicToRelativeHNN.comp
      (relativeHNNToFreeByCyclic freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le) = MonoidHom.id ShiftRelativeHNN :=
  RelativeHNN.hom_ext
    (fun z ↦ by
      simp [shiftFreeByCyclicToRelativeHNN_inl, shiftBaseToRelativeHNN_eq_inl z])
    (by simp [shiftFreeByCyclicToRelativeHNN_t])

/-- `relativeHNNToFreeByCyclic` is injective on `ShiftRelativeHNN`. -/
theorem relativeHNNToFreeByCyclic_shift_injective :
    Function.Injective
      (relativeHNNToFreeByCyclic freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup
        isPsiInvariantSubgroupPair_shift.symm.le) :=
  Function.LeftInverse.injective fun w ↦ by
    simpa using DFunLike.congr_fun shiftFreeByCyclicToRelativeHNN_comp_eq_id w

/-- `relativeHNNToSubgroupGeneratedBy` is bijective on (`shiftTopSubgroup`, `shiftLeftSubgroup`).
-/
theorem relativeHNNToSubgroupGeneratedBy_shift_bijective :
    Function.Bijective (relativeHNNToSubgroupGeneratedBy isPsiInvariantSubgroupPair_shift) :=
  ((relativeHNN_invariantPair_tfae isPsiInvariantSubgroupPair_shift).out 3 1).mp
    relativeHNNToFreeByCyclic_shift_injective

/-- The $\psi^{-1}$-map `relativeHNNToSubgroupGeneratedBy` is bijective on the shift triple. -/
theorem relativeHNNToSubgroupGeneratedBy_shift_symm_bijective :
    Function.Bijective
      (relativeHNNToSubgroupGeneratedBy
        isPsiBiInvariantSubgroupTriple_shift.isPsiInvariantSubgroupPair_left) :=
  ((relativeHNN_biInvariantTriple_tfae isPsiBiInvariantSubgroupTriple_shift).out 3 5).mp
    relativeHNNToFreeByCyclic_shift_injective

private def shiftGapIndicatorHom : FreeGroup ℤ →* Multiplicative ℤ :=
  FreeGroup.lift fun k ↦ if k = 4 ∨ k = 6 then Multiplicative.ofAdd 1 else 1

private theorem shiftGapIndicatorHom_of (k : ℤ) :
    shiftGapIndicatorHom (FreeGroup.of k) =
      if k = 4 ∨ k = 6 then Multiplicative.ofAdd 1 else 1 := by
  rw [shiftGapIndicatorHom, FreeGroup.lift_apply_of]

private theorem shiftGapIndicatorHom_map_eq
    (x : ↥(Subgroup.zpowers (FreeGroup.of (0 : ℤ)) ⊔ Subgroup.zpowers (FreeGroup.of 4))) :
    shiftGapIndicatorHom (freeGroupShiftTwo x.val) = shiftGapIndicatorHom x.val := by
  let S := (shiftGapIndicatorHom.comp freeGroupShiftTwo.toMonoidHom).eqLocus shiftGapIndicatorHom
  have h0 : FreeGroup.of (0 : ℤ) ∈ S := by
    change shiftGapIndicatorHom (freeGroupShiftTwo (FreeGroup.of 0)) =
      shiftGapIndicatorHom (FreeGroup.of 0)
    simp [shiftGapIndicatorHom_of]
  have h4 : FreeGroup.of (4 : ℤ) ∈ S := by
    change shiftGapIndicatorHom (freeGroupShiftTwo (FreeGroup.of 4)) =
      shiftGapIndicatorHom (FreeGroup.of 4)
    simp [shiftGapIndicatorHom_of]
  exact (sup_le (Subgroup.zpowers_le.mpr h0) (Subgroup.zpowers_le.mpr h4)) x.property

/-- On the gapped pair $X = \langle e_0, e_4 \rangle$, $Z = \langle e_0, e_2, e_4, e_6 \rangle$,
all strictness and invariance properties hold, while `relativeHNNToFreeByCyclic` is not
injective. -/
theorem not_injective_relativeHNNToFreeByCyclic_shiftGap :
    let X := Subgroup.zpowers (FreeGroup.of (0 : ℤ)) ⊔ Subgroup.zpowers (FreeGroup.of 4)
    let Z := X ⊔ (Subgroup.zpowers (FreeGroup.of 2) ⊔ Subgroup.zpowers (FreeGroup.of 6))
    ⊥ < X ∧ X < Z ∧ Z < ⊤ ∧ IsPsiInvariantSubgroupPair freeGroupShiftTwo Z X ∧
      ¬ Function.Injective (relativeHNNToFreeByCyclic freeGroupShiftTwo Z X (by
        refine sup_le le_sup_left (le_trans (le_of_eq ?_) le_sup_right)
        rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
          MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_of, freeGroupShiftTwo_of]
        norm_num)) := by
  intro X Z
  have hbot : ⊥ < X :=
    bot_lt_shiftCoreSubgroup.trans_le (by rw [shiftCoreSubgroup_eq]; exact le_sup_left)
  have hXZ : X < Z := by
    refine lt_of_le_not_ge le_sup_left fun hle ↦ ?_
    have hker : X ≤ (freeGroupCoordHom 2).ker :=
      sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
        (zpowers_of_le_ker_freeGroupCoordHom (by decide))
    have hm2 : FreeGroup.of (2 : ℤ) ∈ Z :=
      Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    exact notMem_of_le_ker_freeGroupCoordHom hker (hle hm2)
  have hZtop : Z < ⊤ := by
    refine lt_of_le_not_ge le_top fun hle ↦ ?_
    have hL : X ≤ (freeGroupCoordHom 1).ker :=
      sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
        (zpowers_of_le_ker_freeGroupCoordHom (by decide))
    have hR : Subgroup.zpowers (FreeGroup.of 2) ⊔ Subgroup.zpowers (FreeGroup.of 6) ≤
        (freeGroupCoordHom 1).ker :=
      sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
        (zpowers_of_le_ker_freeGroupCoordHom (by decide))
    exact notMem_of_le_ker_freeGroupCoordHom (sup_le hL hR)
      (hle (Subgroup.mem_top (FreeGroup.of 1)))
  have hPair : IsPsiInvariantSubgroupPair freeGroupShiftTwo Z X := by
    rw [isPsiInvariantSubgroupPair_iff]
    dsimp only [Z, X]
    congr 1
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_of, freeGroupShiftTwo_of]
    norm_num
  refine ⟨hbot, hXZ, hZtop, hPair, ?_⟩
  intro hinj
  have hm2 : FreeGroup.of (2 : ℤ) ∈ Z :=
    Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  have hm4 : FreeGroup.of (4 : ℤ) ∈ Z :=
    Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  let t := RelativeHNN.t freeGroupShiftTwo Z X hPair.symm.le
  let inl := RelativeHNN.inl freeGroupShiftTwo Z X hPair.symm.le
  have heq : t⁻¹ * inl ⟨FreeGroup.of 2, hm2⟩ * t = inl ⟨FreeGroup.of 4, hm4⟩ :=
    hinj (by simp [t, inl, FreeByCyclic.t_inv_mul_inl_mul_t])
  let sep : RelativeHNN freeGroupShiftTwo Z X hPair.symm.le →* Multiplicative ℤ :=
    RelativeHNN.lift freeGroupShiftTwo Z X hPair.symm.le
      (shiftGapIndicatorHom.comp Z.subtype) 1
      (fun x ↦ by simp [shiftGapIndicatorHom_map_eq x])
  have h0 := congrArg Multiplicative.toAdd (congrArg sep heq)
  simp [sep, t, inl, shiftGapIndicatorHom_of] at h0

end Examples

end PaperLib.GroupTheory.SemidirectProduct
