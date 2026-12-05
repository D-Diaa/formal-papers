/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Cohomology.SchurExtension.CrossedHomExtensions
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Interoperability Bridge between Factor Sets, Schreier Extensions, and Surjective Quotients

This module bridges `TauCeti.FactorSet` and `TauCeti.GroupExtension.Of.Surjective` with the
inhomogeneous low-degree group cohomology and `AbelianExtension` framework of
`PaperLib.GroupTheory.Cohomology.SchurExtension.CrossedHomExtensions`, all under standard Lean
axioms.

## Main definitions and results

* **Section 1 (Factor-set extensions, `Extension.equivProd`, and Schreier classification)**:
  transport API for `TauCeti.FactorSet.Extension.equivProd`,
  `factorSetExtEquivAbelianExtension`, universe-polymorphic `FactorSetCohomologous`,
  `factorSetCohomologous_iff_nonempty_equiv`, `factorSetQuotEquivAbelianExtensionQuot`, and in
  `Type` the bridge `factorSetQuotEquivAbelianExtensionClasses` compatible with
  `TauCeti.FactorSet.cohomologyClassEquiv` and `secondCohomologyEquivAbelianExtensions`.
* **Section 2 (Trivial factor sets, semidirect splittings, and `CrossedHom` rescalings)**:
  `trivialFactorSetGroupExtensionEquiv`, `trivialFactorSet_iff_semidirectSplit`,
  `trivialFactorSet_tfae`, `sectionChange_factorSet_div`, `sectionChange_coboundary_crossedHom`,
  `twistSectionByCrossedHom`, and `groupExtensionAutEquivCrossedHom` (with inner `A`-conjugation
  corresponding to `principalCrossedHom a⁻¹`).
* **Section 3 (Coefficient functoriality & `CrossedHom` pushforward)**:
  `factorSet_map_id`, `factorSet_map_comp`, `factorSet_map_trivial`, `factorSet_map_cohomologous`,
  `mapExtensionPushforwardSplitting`, `crossedHomMap`, and `mapFirstCohomology`.
* **Section 4 (Pullback extensions & restriction compatibility)**:
  `pullbackGroupExtension`, `pullbackAbelianExtension`, `resFactorSetPullbackExtensionEquiv`,
  `pullbackSection`, `factorSet_pullbackSection_eq_resFactorSet`, `resFactorSet_map_compat`,
  `pullbackAbelianExtensionClass`, `secondCohomologyEquiv_resSecondCohomology`, and
  `pullbackAut_corresponds_crossedHomRes`.
* **Section 5 (`GroupExtension.ofSurjective` & `GroupExtension.ofMulEquivKer` reconstruction)**:
  `ofSurjectiveFactorSetReconstruction`, `ofSurjectiveAbelianExtension`,
  `ofSurjectiveKerFactorSetReconstruction`, and `ofMulEquivKer_splits_iff_factorSet_coboundary`.
* **Section 6 (Concrete non-vacuity and sharpness witnesses)**:
  direct product reconstruction for `ℤ/2ℤ × ℤ/3ℤ →* ℤ/3ℤ`, nontrivial crossed-homomorphism section
  twisting for the dihedral inversion action `zmod2InversionAction` on `ℤ/3ℤ`, and the non-split
  central extension `1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1` whose restriction to `⊥ ≤ ℤ/2ℤ` splits.
-/

public section

namespace GroupTheory.FactorSetSchreierInterop

open GroupTheory.InverseWreathCohom
open groupCohomology

universe u v w

/-! ## Section 1: Factor-Set Extensions, `Extension.equivProd`, and Schreier Classification -/

section EquivProdAndSchreier

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The equivalence `TauCeti.FactorSet.Extension.equivProd` sends the identity to `(1, 1)`. -/
theorem equivProd_one (α : TauCeti.FactorSet G A) :
    TauCeti.FactorSet.Extension.equivProd α 1 = (1, 1) := by
  simp

/-- Transport of multiplication in `α.Extension` across `TauCeti.FactorSet.Extension.equivProd`. -/
theorem equivProd_mul (α : TauCeti.FactorSet G A) (x y : α.Extension) :
    TauCeti.FactorSet.Extension.equivProd α (x * y) =
      (x.left * x.right • y.left * α (x.right, y.right), x.right * y.right) := by
  simp

/-- Transport of the kernel inclusion `TauCeti.FactorSet.inl` across `Extension.equivProd`. -/
theorem equivProd_inl (α : TauCeti.FactorSet G A) (a : A) :
    TauCeti.FactorSet.Extension.equivProd α (TauCeti.FactorSet.inl α a) = (a, 1) := by
  simp

/-- Transport of `TauCeti.FactorSet.canonicalSection` across `Extension.equivProd`. -/
theorem equivProd_canonicalSection (α : TauCeti.FactorSet G A) (g : G) :
    TauCeti.FactorSet.Extension.equivProd α (α.canonicalSection g) = (1, g) := by
  simp

/-- Multiplication of elements of `α.Extension` written via `(Extension.equivProd α).symm`. -/
theorem equivProd_symm_mul (α : TauCeti.FactorSet G A) (p q : A × G) :
    (TauCeti.FactorSet.Extension.equivProd α).symm p *
        (TauCeti.FactorSet.Extension.equivProd α).symm q =
      (TauCeti.FactorSet.Extension.equivProd α).symm
        (p.1 * p.2 • q.1 * α (p.2, q.2), p.2 * q.2) := by
  ext <;> simp

/-- Given an `AbelianExtension G A` and a normalized section `σ`, the factor-set extension built
from `σ` is canonically equivalent to `X`. -/
noncomputable def factorSetExtEquivAbelianExtension (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    (AbelianExtension.ofFactorSet
      (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction)).ext.Equiv X.ext :=
  TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ X.inducesAction

@[simp] theorem factorSetExtEquivAbelianExtension_apply (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1)
    (x : (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction).Extension) :
    factorSetExtEquivAbelianExtension X σ hσ x = X.ext.inl x.left * σ x.right :=
  TauCeti.GroupExtension.factorSetToGroupExtensionEquiv_apply σ hσ X.inducesAction x

/-- Expressing `factorSetExtEquivAbelianExtension` in product coordinates via
`TauCeti.FactorSet.Extension.equivProd`. -/
theorem factorSetExtEquivAbelianExtension_equivProd (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) (p : A × G) :
    factorSetExtEquivAbelianExtension X σ hσ
        ((TauCeti.FactorSet.Extension.equivProd
          (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction)).symm p) =
      X.ext.inl p.1 * σ p.2 := by
  rw [TauCeti.FactorSet.Extension.equivProd_symm_apply,
    factorSetExtEquivAbelianExtension_apply]

/-- Existence form of factor-set reconstruction for `AbelianExtension G A`. -/
theorem factorSetExt_to_abelianExtensionEquiv (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    Nonempty ((AbelianExtension.ofFactorSet
      (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction)).ext.Equiv X.ext) :=
  ⟨factorSetExtEquivAbelianExtension X σ hσ⟩

/-- Universe-polymorphic equivalence relation on `AbelianExtension G A` via existence of a
`GroupExtension.Equiv`. -/
def AbelianExtensionEquiv (X Y : AbelianExtension G A) : Prop :=
  Nonempty (X.ext.Equiv Y.ext)

theorem abelianExtensionEquiv_def (X Y : AbelianExtension G A) :
    AbelianExtensionEquiv X Y = Nonempty (X.ext.Equiv Y.ext) :=
  (rfl)

theorem abelianExtensionEquiv_iff (X Y : AbelianExtension G A) :
    AbelianExtensionEquiv X Y ↔ Nonempty (X.ext.Equiv Y.ext) :=
  (Iff.rfl)

/-- Every `AbelianExtension G A` is equivalent to the factor-set extension of any normalized
section. -/
theorem abelianExtension_isEquiv_ofFactorSet (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    AbelianExtensionEquiv
      (AbelianExtension.ofFactorSet (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction)) X :=
  ⟨factorSetExtEquivAbelianExtension X σ hσ⟩

/-- `AbelianExtensionEquiv` is an equivalence relation on `AbelianExtension G A`. -/
theorem abelianExtensionEquiv_equivalence :
    Equivalence (AbelianExtensionEquiv (G := G) (A := A)) where
  refl X := ⟨GroupExtension.Equiv.refl X.ext⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

variable (G A) in
/-- Universe-polymorphic setoid of abelian extension equivalence on `AbelianExtension G A`. -/
def abelianExtensionEquivSetoid : Setoid (AbelianExtension G A) where
  r := AbelianExtensionEquiv
  iseqv := abelianExtensionEquiv_equivalence

@[simp] theorem abelianExtensionEquivSetoid_apply (X Y : AbelianExtension G A) :
    abelianExtensionEquivSetoid G A X Y ↔ AbelianExtensionEquiv X Y :=
  (Iff.rfl)

/-- Universe-polymorphic cohomology relation on normalized factor sets: `α` and `β` are
cohomologous if their pointwise ratio `p ↦ α p / β p` is a multiplicative `2`-coboundary. -/
def FactorSetCohomologous (α β : TauCeti.FactorSet G A) : Prop :=
  IsMulCoboundary₂ fun p : G × G ↦ α p / β p

theorem factorSetCohomologous_def (α β : TauCeti.FactorSet G A) :
    FactorSetCohomologous α β = IsMulCoboundary₂ fun p : G × G ↦ α p / β p :=
  (rfl)

theorem factorSetCohomologous_iff (α β : TauCeti.FactorSet G A) :
    FactorSetCohomologous α β ↔
      ∃ x : G → A, ∀ g h : G, g • x h / x (g * h) * x g = α (g, h) / β (g, h) :=
  (Iff.rfl)

/-- `FactorSetCohomologous` is an equivalence relation on `TauCeti.FactorSet G A`. -/
theorem factorSetCohomologous_equivalence :
    Equivalence (FactorSetCohomologous (G := G) (A := A)) where
  refl α := ⟨fun _ ↦ 1, fun g h ↦ by simp⟩
  symm := by
    rintro α β ⟨x, hx⟩
    refine ⟨fun g ↦ (x g)⁻¹, fun g h ↦ ?_⟩
    have hgh := congrArg Inv.inv (hx g h)
    simpa only [smul_inv', inv_div, mul_inv, inv_inv, div_eq_mul_inv, mul_assoc, mul_comm,
      mul_left_comm] using hgh
  trans := by
    rintro α β γ ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨fun g ↦ x g * y g, fun g h ↦ ?_⟩
    have hmul := congrArg₂ (· * ·) (hx g h) (hy g h)
    calc
      g • (x h * y h) / (x (g * h) * y (g * h)) * (x g * y g)
          = (g • x h / x (g * h) * x g) * (g • y h / y (g * h) * y g) := by
            simp only [smul_mul', div_eq_mul_inv, mul_inv]
            ac_rfl
      _ = α (g, h) / β (g, h) * (β (g, h) / γ (g, h)) := hmul
      _ = α (g, h) / γ (g, h) := by rw [div_mul_div_cancel]

variable (G A) in
/-- Universe-polymorphic setoid of cohomologous factor sets on `TauCeti.FactorSet G A`. -/
def factorSetCohomologousSetoid : Setoid (TauCeti.FactorSet G A) where
  r := FactorSetCohomologous
  iseqv := factorSetCohomologous_equivalence

@[simp] theorem factorSetCohomologousSetoid_apply (α β : TauCeti.FactorSet G A) :
    factorSetCohomologousSetoid G A α β ↔ FactorSetCohomologous α β :=
  (Iff.rfl)

private theorem factorSet_equivComp_canonicalSection {α β : TauCeti.FactorSet G A}
    (e : α.groupExtension.Equiv β.groupExtension) :
    let σ : β.groupExtension.Section :=
      α.canonicalSection.monoidHomComp e.toMulEquiv.toMonoidHom
        (by ext x; exact e.rightHom_map x)
    have hσ : σ 1 = 1 := by
      rw [GroupExtension.Section.monoidHomComp_apply]
      change e (α.canonicalSection 1) = 1
      rw [α.canonicalSection_one, map_one]
    TauCeti.GroupExtension.factorSet σ hσ
      (TauCeti.GroupExtension.inducesAction_groupExtension β) = α := by
  intro σ hσ
  ext ⟨g, h⟩
  apply β.groupExtension.inl_injective
  rw [TauCeti.GroupExtension.inl_factorSet,
    GroupExtension.Section.monoidHomComp_apply,
    GroupExtension.Section.monoidHomComp_apply,
    GroupExtension.Section.monoidHomComp_apply]
  change e (α.canonicalSection g) * e (α.canonicalSection h) *
      (e (α.canonicalSection (g * h)))⁻¹ = β.groupExtension.inl (α (g, h))
  rw [← map_mul, ← map_inv, ← map_mul, α.canonicalSection_mul]
  simpa only [TauCeti.FactorSet.groupExtension_inl, mul_inv_cancel_right] using
    e.map_inl (α (g, h))

/-- **Universe-polymorphic Schreier equivalence criterion**: two factor sets are cohomologous if
and only if their associated group extensions are equivalent. -/
theorem factorSetCohomologous_iff_nonempty_equiv (α β : TauCeti.FactorSet G A) :
    FactorSetCohomologous α β ↔ Nonempty (α.groupExtension.Equiv β.groupExtension) := by
  constructor
  · exact TauCeti.FactorSet.nonempty_groupExtensionEquiv α β
  · rintro ⟨e⟩
    let σ : β.groupExtension.Section :=
      α.canonicalSection.monoidHomComp e.toMulEquiv.toMonoidHom
        (by ext x; exact e.rightHom_map x)
    have hσ : σ 1 = 1 := by
      rw [GroupExtension.Section.monoidHomComp_apply]
      change e (α.canonicalSection 1) = 1
      rw [α.canonicalSection_one, map_one]
    have hact := TauCeti.GroupExtension.inducesAction_groupExtension β
    have hα : TauCeti.GroupExtension.factorSet σ hσ hact = α :=
      factorSet_equivComp_canonicalSection e
    have hβ : TauCeti.GroupExtension.factorSet β.canonicalSection β.canonicalSection_one hact = β :=
      TauCeti.GroupExtension.factorSet_canonicalSection β
    have hdiv := TauCeti.GroupExtension.isMulCoboundary₂_div σ β.canonicalSection hσ
      β.canonicalSection_one hact
    simpa only [FactorSetCohomologous, hα, hβ] using hdiv

variable (G A) in
/-- **Universe-polymorphic Schreier bijection**: factor sets modulo coboundaries biject canonically
with equivalence classes of abelian extensions modulo `AbelianExtensionEquiv`. -/
noncomputable def factorSetQuotEquivAbelianExtensionQuot :
    Quotient (factorSetCohomologousSetoid G A) ≃ Quotient (abelianExtensionEquivSetoid G A) where
  toFun := Quotient.lift (fun α ↦ Quotient.mk _ (AbelianExtension.ofFactorSet α)) fun α β h ↦ by
    apply Quotient.sound
    exact (factorSetCohomologous_iff_nonempty_equiv α β).1 h
  invFun := Quotient.lift
    (fun X ↦
      let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
      Quotient.mk (factorSetCohomologousSetoid G A)
        (TauCeti.GroupExtension.factorSet σ (TauCeti.GroupExtension.normalizeSection_one _)
          X.inducesAction))
    fun X Y h ↦ by
      apply Quotient.sound
      rcases h with ⟨e⟩
      let σX := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
      let hσX := TauCeti.GroupExtension.normalizeSection_one X.ext.surjInvRightHom
      let σY := TauCeti.GroupExtension.normalizeSection Y.ext.surjInvRightHom
      let hσY := TauCeti.GroupExtension.normalizeSection_one Y.ext.surjInvRightHom
      let eX := TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σX hσX X.inducesAction
      let eY := TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σY hσY Y.inducesAction
      exact (factorSetCohomologous_iff_nonempty_equiv _ _).2 ⟨(eX.trans e).trans eY.symm⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h α =>
      apply Quotient.sound
      let X := AbelianExtension.ofFactorSet α
      let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
      let hσ := TauCeti.GroupExtension.normalizeSection_one X.ext.surjInvRightHom
      have hdiv := TauCeti.GroupExtension.isMulCoboundary₂_div σ α.canonicalSection hσ
        α.canonicalSection_one (TauCeti.GroupExtension.inducesAction_groupExtension α)
      have hcanon : TauCeti.GroupExtension.factorSet α.canonicalSection α.canonicalSection_one
          (TauCeti.GroupExtension.inducesAction_groupExtension α) = α :=
        TauCeti.GroupExtension.factorSet_canonicalSection α
      change FactorSetCohomologous _ α
      rw [factorSetCohomologous_def]
      have hfun : (fun p : G × G ↦ (TauCeti.GroupExtension.factorSet σ hσ
            (TauCeti.GroupExtension.inducesAction_groupExtension α)) p / α p) =
          (fun p : G × G ↦ (TauCeti.GroupExtension.factorSet σ hσ
            (TauCeti.GroupExtension.inducesAction_groupExtension α)) p /
            (TauCeti.GroupExtension.factorSet α.canonicalSection α.canonicalSection_one
              (TauCeti.GroupExtension.inducesAction_groupExtension α)) p) := by
        rw [hcanon]
      rw [hfun]
      exact hdiv
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h X =>
      apply Quotient.sound
      let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
      let hσ := TauCeti.GroupExtension.normalizeSection_one X.ext.surjInvRightHom
      exact abelianExtension_isEquiv_ofFactorSet X σ hσ

@[simp] theorem factorSetQuotEquivAbelianExtensionQuot_mk (α : TauCeti.FactorSet G A) :
    factorSetQuotEquivAbelianExtensionQuot G A
        (Quotient.mk (factorSetCohomologousSetoid G A) α) =
      Quotient.mk (abelianExtensionEquivSetoid G A) (AbelianExtension.ofFactorSet α) :=
  (rfl)

/-- The inverse of `factorSetQuotEquivAbelianExtensionQuot` sends an extension class to the
cohomology class of the factor set of any normalized section. -/
theorem factorSetQuotEquivAbelianExtensionQuot_symm_mk (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    (factorSetQuotEquivAbelianExtensionQuot G A).symm
        (Quotient.mk (abelianExtensionEquivSetoid G A) X) =
      Quotient.mk (factorSetCohomologousSetoid G A)
        (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction) := by
  apply (factorSetQuotEquivAbelianExtensionQuot G A).injective
  rw [Equiv.apply_symm_apply, factorSetQuotEquivAbelianExtensionQuot_mk]
  apply Quotient.sound
  exact ⟨(factorSetExtEquivAbelianExtension X σ hσ).symm⟩

section TypeZeroCompat

variable {G₀ A₀ : Type} [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]

/-- In `Type`, `FactorSetCohomologous` coincides with `TauCeti.FactorSet.IsCohomologous`. -/
theorem factorSetCohomologous_iff_isCohomologous (α β : TauCeti.FactorSet G₀ A₀) :
    FactorSetCohomologous α β ↔ TauCeti.FactorSet.IsCohomologous α β := by
  rw [FactorSetCohomologous, ← TauCeti.FactorSet.cohomologyClass_eq_iff,
    TauCeti.FactorSet.isCohomologous_iff_cohomologyClass_eq]

variable (G₀ A₀) in
/-- In `Type`, the quotient by `factorSetCohomologousSetoid` identifies canonically with
`TauCeti.FactorSet.isCohomologousSetoid`. -/
noncomputable def factorSetQuotEquivTauCetiQuot :
    Quotient (factorSetCohomologousSetoid G₀ A₀) ≃
      Quotient (TauCeti.FactorSet.isCohomologousSetoid G₀ A₀) where
  toFun := Quotient.lift (Quotient.mk _) fun α β h ↦
    Quotient.sound (TauCeti.FactorSet.isCohomologousSetoid_apply.2
      ((factorSetCohomologous_iff_isCohomologous α β).1 h))
  invFun := Quotient.lift (Quotient.mk _) fun α β h ↦
    Quotient.sound ((factorSetCohomologous_iff_isCohomologous α β).2
      (TauCeti.FactorSet.isCohomologousSetoid_apply.1 h))
  left_inv q := by induction q using Quotient.inductionOn with | h _ => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h _ => rfl

@[simp] theorem factorSetQuotEquivTauCetiQuot_mk (α : TauCeti.FactorSet G₀ A₀) :
    factorSetQuotEquivTauCetiQuot G₀ A₀ (Quotient.mk (factorSetCohomologousSetoid G₀ A₀) α) =
      Quotient.mk (TauCeti.FactorSet.isCohomologousSetoid G₀ A₀) α :=
  (rfl)

variable (G₀ A₀) in
/-- In `Type`, canonical bijection between factor sets modulo coboundaries and
`AbelianExtensionClasses G₀ A₀`. -/
noncomputable def factorSetQuotEquivAbelianExtensionClasses :
    Quotient (factorSetCohomologousSetoid G₀ A₀) ≃ AbelianExtensionClasses G₀ A₀ :=
  (factorSetQuotEquivTauCetiQuot G₀ A₀).trans
    ((TauCeti.FactorSet.cohomologyClassEquiv G₀ A₀).trans
      (secondCohomologyEquivAbelianExtensions G₀ A₀))

@[simp] theorem factorSetQuotEquivAbelianExtensionClasses_mk (α : TauCeti.FactorSet G₀ A₀) :
    factorSetQuotEquivAbelianExtensionClasses G₀ A₀
        (Quotient.mk (factorSetCohomologousSetoid G₀ A₀) α) =
      Quotient.mk _ (AbelianExtension.ofFactorSet α) := by
  simp only [factorSetQuotEquivAbelianExtensionClasses, Equiv.trans_apply,
    factorSetQuotEquivTauCetiQuot_mk, TauCeti.FactorSet.cohomologyClassEquiv_apply_mk,
    secondCohomologyEquivAbelianExtensions_apply_cohomologyClass]

/-- The inverse of `factorSetQuotEquivAbelianExtensionClasses` sends an extension class to the
cohomology class of the factor set of any normalized section. -/
theorem factorSetQuotEquivAbelianExtensionClasses_symm_mk (X : AbelianExtension G₀ A₀)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    (factorSetQuotEquivAbelianExtensionClasses G₀ A₀).symm (Quotient.mk _ X) =
      Quotient.mk (factorSetCohomologousSetoid G₀ A₀)
        (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction) := by
  apply (factorSetQuotEquivAbelianExtensionClasses G₀ A₀).injective
  rw [Equiv.apply_symm_apply, factorSetQuotEquivAbelianExtensionClasses_mk]
  apply (secondCohomologyEquivAbelianExtensions G₀ A₀).symm.injective
  let α := TauCeti.GroupExtension.factorSet σ hσ X.inducesAction
  rw [secondCohomologyEquivAbelianExtensions_symm_mk G₀ A₀ X σ hσ,
    secondCohomologyEquivAbelianExtensions_symm_mk G₀ A₀ (AbelianExtension.ofFactorSet α)
      α.canonicalSection α.canonicalSection_one]
  exact (congrArg TauCeti.FactorSet.cohomologyClass
    (TauCeti.GroupExtension.factorSet_canonicalSection α)).symm

/-- Compatibility between `factorSetQuotEquivAbelianExtensionClasses`,
`TauCeti.FactorSet.cohomologyClassEquiv`, and `secondCohomologyEquivAbelianExtensions`. -/
theorem secondCohomologyEquivAbelianExtensions_compat
    (q : Quotient (factorSetCohomologousSetoid G₀ A₀)) :
    secondCohomologyEquivAbelianExtensions G₀ A₀
        (TauCeti.FactorSet.cohomologyClassEquiv G₀ A₀
          (factorSetQuotEquivTauCetiQuot G₀ A₀ q)) =
      factorSetQuotEquivAbelianExtensionClasses G₀ A₀ q :=
  (rfl)

end TypeZeroCompat

end EquivProdAndSchreier

/-! ## Section 2: Trivial Factor Sets, Semidirect Splittings, and `CrossedHom` Rescalings -/

section TrivialAndCrossedHom

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]

variable (G A) in
/-- Equivalence of group extensions between the trivial factor-set extension and the semidirect
product extension `A ⋊ G`. -/
def trivialFactorSetGroupExtensionEquiv :
    (TauCeti.FactorSet.trivial G A).groupExtension.Equiv
      (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)) where
  toMulEquiv := TauCeti.FactorSet.trivialMulEquiv G A
  inl_comm := by
    funext a
    ext <;> simp [SemidirectProduct.toGroupExtension_inl]
  rightHom_comm := by
    funext x
    simp [SemidirectProduct.toGroupExtension_rightHom, SemidirectProduct.rightHom_eq_right]

@[simp] theorem trivialFactorSetGroupExtensionEquiv_apply
    (x : (TauCeti.FactorSet.trivial G A).Extension) :
    trivialFactorSetGroupExtensionEquiv G A x = ⟨x.left, x.right⟩ :=
  TauCeti.FactorSet.trivialMulEquiv_apply G A x

@[simp] theorem trivialFactorSetGroupExtensionEquiv_symm_apply
    (x : A ⋊[MulDistribMulAction.toMulAut G A] G) :
    (trivialFactorSetGroupExtensionEquiv G A).symm x = ⟨x.left, x.right⟩ :=
  TauCeti.FactorSet.trivialMulEquiv_symm_apply G A x

private def transportSplitting {N : Type u} {E₁ : Type v} {E₂ : Type w} {Q : Type*}
    [Group N] [Group E₁] [Group E₂] [Group Q]
    {S₁ : GroupExtension N E₁ Q} {S₂ : GroupExtension N E₂ Q}
    (e : S₁.Equiv S₂) (s : S₁.Splitting) : S₂.Splitting where
  toMonoidHom := e.toMulEquiv.toMonoidHom.comp s.toMonoidHom
  rightInverse_rightHom g := by
    change S₂.rightHom (e (s g)) = g
    rw [e.rightHom_map, s.rightHom_splitting]

/-- A factor set `α` is a multiplicative `2`-coboundary if and only if its extension is equivalent
to the semidirect product extension `1 → A → A ⋊ G → G → 1`. -/
theorem trivialFactorSet_iff_semidirectSplit (α : TauCeti.FactorSet G A) :
    IsMulCoboundary₂ (⇑α) ↔
      Nonempty (α.groupExtension.Equiv
        (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A))) := by
  have htriv : IsMulCoboundary₂ (⇑α) ↔ FactorSetCohomologous α (TauCeti.FactorSet.trivial G A) := by
    simp only [FactorSetCohomologous, TauCeti.FactorSet.trivial_apply, div_one]
  rw [htriv, factorSetCohomologous_iff_nonempty_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.trans (trivialFactorSetGroupExtensionEquiv G A)⟩
  · rintro ⟨e⟩
    exact ⟨e.trans (trivialFactorSetGroupExtensionEquiv G A).symm⟩

/-- **Universe-polymorphic splitting characterization for factor sets**: a factor set is a
`2`-coboundary iff its extension splits iff its extension is equivalent to `A ⋊ G`. -/
theorem trivialFactorSet_tfae (α : TauCeti.FactorSet G A) :
    List.TFAE
      [ IsMulCoboundary₂ (⇑α),
        Nonempty α.groupExtension.Splitting,
        Nonempty (α.groupExtension.Equiv
          (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A))) ] := by
  tfae_have 1 → 3 := (trivialFactorSet_iff_semidirectSplit α).1
  tfae_have 3 → 2 := by
    rintro ⟨e⟩
    exact ⟨transportSplitting e.symm
      (SemidirectProduct.inr_splitting (MulDistribMulAction.toMulAut G A))⟩
  tfae_have 2 → 1 := by
    rintro ⟨s⟩
    have hact := TauCeti.GroupExtension.inducesAction_groupExtension α
    have hs1 : s.toSection 1 = 1 := map_one s
    have hfac : TauCeti.GroupExtension.factorSet s.toSection hs1 hact =
        TauCeti.FactorSet.trivial G A := by
      ext ⟨g, h⟩
      apply α.groupExtension.inl_injective
      rw [TauCeti.GroupExtension.inl_factorSet, TauCeti.FactorSet.trivial_apply, map_one]
      change s g * s h * (s (g * h))⁻¹ = 1
      rw [map_mul, mul_inv_cancel]
    have hdiv := TauCeti.GroupExtension.isMulCoboundary₂_div α.canonicalSection s.toSection
      α.canonicalSection_one hs1 hact
    simpa only [TauCeti.GroupExtension.factorSet_canonicalSection α, hfac,
      TauCeti.FactorSet.trivial_apply, div_one] using hdiv
  tfae_finish

/-- In `Type`, the four splitting conditions for a factor set (including vanishing in `H²(G, A)`)
are equivalent. -/
theorem trivialFactorSet_cohomologyClass_eq_zero_tfae
    {G₀ A₀ : Type} [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]
    (α : TauCeti.FactorSet G₀ A₀) :
    List.TFAE
      [ α.cohomologyClass = 0,
        IsMulCoboundary₂ (⇑α),
        Nonempty α.groupExtension.Splitting,
        Nonempty (α.groupExtension.Equiv
          (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G₀ A₀))) ] := by
  have h3 := trivialFactorSet_tfae α
  tfae_have 1 ↔ 2 := TauCeti.FactorSet.cohomologyClass_eq_zero_iff α
  tfae_have 2 ↔ 3 := h3.out 1 2
  tfae_have 3 ↔ 4 := h3.out 2 3
  tfae_finish

/-- Explicit coboundary formula for changing normalized sections of an `AbelianExtension G A`. -/
theorem sectionChange_factorSet_div (X : AbelianExtension G A)
    (σ σ' : X.ext.Section) (hσ : σ 1 = 1) (hσ' : σ' 1 = 1) (g h : G) :
    TauCeti.GroupExtension.factorSet σ hσ X.inducesAction (g, h) /
        TauCeti.GroupExtension.factorSet σ' hσ' X.inducesAction (g, h) =
      g • TauCeti.GroupExtension.sectionDiff σ σ' h /
          TauCeti.GroupExtension.sectionDiff σ σ' (g * h) *
        TauCeti.GroupExtension.sectionDiff σ σ' g := by
  simpa only [TauCeti.GroupExtension.coe_factorSet] using
    GroupExtension.Section.factorSetFun_div_factorSetFun σ σ' X.inducesAction g h

/-- **Section change invariance via `CrossedHom`**: two normalized sections of an abelian extension
produce the exact same factor set if and only if their section difference is a crossed
homomorphism. -/
theorem sectionChange_coboundary_crossedHom (X : AbelianExtension G A)
    (σ σ' : X.ext.Section) (hσ : σ 1 = 1) (hσ' : σ' 1 = 1) :
    TauCeti.GroupExtension.factorSet σ hσ X.inducesAction =
        TauCeti.GroupExtension.factorSet σ' hσ' X.inducesAction ↔
      ∃ f : CrossedHom G A, ∀ g : G, TauCeti.GroupExtension.sectionDiff σ σ' g = f g := by
  constructor
  · intro heq
    refine ⟨{ toFun := TauCeti.GroupExtension.sectionDiff σ σ'
              map_mul' g h := ?_ }, fun _ ↦ rfl⟩
    have hdiv := sectionChange_factorSet_div X σ σ' hσ hσ' g h
    rw [heq, div_self'] at hdiv
    have hmul := hdiv.symm
    rw [div_mul_eq_mul_div, div_eq_one] at hmul
    rw [← hmul, mul_comm]
  · rintro ⟨f, hf⟩
    ext ⟨g, h⟩
    rw [← div_eq_one, sectionChange_factorSet_div X σ σ' hσ hσ' g h]
    simp only [hf, f.map_mul, div_mul_eq_mul_div, mul_comm (g • f h), div_self']

/-- Twisting a section `σ` of `X : AbelianExtension G A` by a crossed homomorphism `f` via
`g ↦ X.ext.inl (f g) * σ g`. -/
def twistSectionByCrossedHom (X : AbelianExtension G A) (σ : X.ext.Section)
    (f : CrossedHom G A) : X.ext.Section where
  toFun g := X.ext.inl (f g) * σ g
  rightInverse_rightHom g := by
    simp only [map_mul, GroupExtension.rightHom_inl, one_mul, σ.rightHom_section]

@[simp] theorem twistSectionByCrossedHom_apply (X : AbelianExtension G A) (σ : X.ext.Section)
    (f : CrossedHom G A) (g : G) :
    twistSectionByCrossedHom X σ f g = X.ext.inl (f g) * σ g :=
  (rfl)

/-- Twisting a normalized section by a crossed homomorphism preserves normalization. -/
theorem twistSectionByCrossedHom_one (X : AbelianExtension G A) (σ : X.ext.Section)
    (hσ : σ 1 = 1) (f : CrossedHom G A) :
    twistSectionByCrossedHom X σ f 1 = 1 := by
  simp [hσ]

/-- The section difference between `twistSectionByCrossedHom X σ f` and `σ` is `f`. -/
@[simp] theorem sectionDiff_twistSectionByCrossedHom (X : AbelianExtension G A)
    (σ : X.ext.Section) (f : CrossedHom G A) (g : G) :
    TauCeti.GroupExtension.sectionDiff (twistSectionByCrossedHom X σ f) σ g = f g := by
  apply X.ext.inl_injective
  rw [TauCeti.GroupExtension.inl_sectionDiff, twistSectionByCrossedHom_apply, mul_inv_cancel_right]

/-- Twisting a normalized section by a crossed homomorphism leaves its factor set unchanged. -/
theorem factorSet_twistSectionByCrossedHom (X : AbelianExtension G A) (σ : X.ext.Section)
    (hσ : σ 1 = 1) (f : CrossedHom G A) :
    TauCeti.GroupExtension.factorSet (twistSectionByCrossedHom X σ f)
        (twistSectionByCrossedHom_one X σ hσ f) X.inducesAction =
      TauCeti.GroupExtension.factorSet σ hσ X.inducesAction :=
  (sectionChange_coboundary_crossedHom X _ σ _ hσ).2
    ⟨f, sectionDiff_twistSectionByCrossedHom X σ f⟩

private def crossedHomToExtensionAut (α : TauCeti.FactorSet G A) (f : CrossedHom G A) :
    α.groupExtension.Equiv α.groupExtension :=
  TauCeti.FactorSet.rescaleEquiv α α f fun g h ↦ by
    rw [f.map_mul, mul_comm (f g)]

/-- **Automorphisms of a factor-set extension**: equivalences
`α.groupExtension.Equiv α.groupExtension` fixing `A` and `G` biject canonically with
`CrossedHom G A`. -/
def groupExtensionAutEquivCrossedHom (α : TauCeti.FactorSet G A) :
    (α.groupExtension.Equiv α.groupExtension) ≃ CrossedHom G A where
  toFun e :=
    { toFun g := (e (α.canonicalSection g)).left
      map_mul' g h := by
        have hright : ∀ k : G, (e (α.canonicalSection k)).right = k := fun k ↦ by
          have hr := e.rightHom_map (α.canonicalSection k)
          simpa only [TauCeti.FactorSet.groupExtension_rightHom,
            TauCeti.FactorSet.rightHom_apply, TauCeti.FactorSet.canonicalSection_apply] using hr
        have hmul := congrArg TauCeti.FactorSet.Extension.left
          (map_mul e (α.canonicalSection g) (α.canonicalSection h))
        rw [α.canonicalSection_mul, map_mul] at hmul
        have hinl := e.map_inl (α (g, h))
        simp only [TauCeti.FactorSet.groupExtension_inl] at hinl
        rw [hinl] at hmul
        simp only [TauCeti.FactorSet.Extension.mul_left, TauCeti.FactorSet.inl_left,
          TauCeti.FactorSet.inl_right, one_smul, TauCeti.FactorSet.map_one_fst, mul_one,
          hright] at hmul
        exact mul_left_cancel (a := α (g, h)) (by rw [hmul]; ac_rfl) }
  invFun := crossedHomToExtensionAut α
  left_inv e := by
    apply DFunLike.ext
    intro x
    have hx := α.inl_mul_canonicalSection x
    have hmap : e x = TauCeti.FactorSet.inl α x.left * e (α.canonicalSection x.right) := by
      conv_lhs => rw [← hx]
      rw [map_mul]
      simpa only [TauCeti.FactorSet.groupExtension_inl] using
        congrArg (· * e (α.canonicalSection x.right)) (e.map_inl x.left)
    have hright : (e (α.canonicalSection x.right)).right = x.right := by
      have hr := e.rightHom_map (α.canonicalSection x.right)
      simpa only [TauCeti.FactorSet.groupExtension_rightHom,
        TauCeti.FactorSet.rightHom_apply, TauCeti.FactorSet.canonicalSection_apply] using hr
    ext
    · rw [hmap]
      simp [crossedHomToExtensionAut]
    · rw [hmap]
      simp only [crossedHomToExtensionAut, TauCeti.FactorSet.rescaleEquiv_apply,
        TauCeti.FactorSet.Extension.mul_right, TauCeti.FactorSet.inl_right, one_mul, hright]
  right_inv f := CrossedHom.ext fun g ↦ by
    change (TauCeti.FactorSet.rescaleEquiv α α f _ (α.canonicalSection g)).left = f g
    simp

@[simp] theorem groupExtensionAutEquivCrossedHom_apply (α : TauCeti.FactorSet G A)
    (e : α.groupExtension.Equiv α.groupExtension) (g : G) :
    groupExtensionAutEquivCrossedHom α e g = (e (α.canonicalSection g)).left :=
  (rfl)

@[simp] theorem groupExtensionAutEquivCrossedHom_symm_apply (α : TauCeti.FactorSet G A)
    (f : CrossedHom G A) (x : α.Extension) :
    (groupExtensionAutEquivCrossedHom α).symm f x = ⟨x.left * f x.right, x.right⟩ :=
  TauCeti.FactorSet.rescaleEquiv_apply α α f _ x

/-- Inner conjugation by `TauCeti.FactorSet.inl α a` as an automorphism of `α.groupExtension`. -/
def innerConjExtensionEquiv (α : TauCeti.FactorSet G A) (a : A) :
    α.groupExtension.Equiv α.groupExtension where
  toMulEquiv := MulAut.conj (TauCeti.FactorSet.inl α a)
  inl_comm := by
    funext b
    simp only [Function.comp_apply, MulAut.conj_apply, TauCeti.FactorSet.groupExtension_inl]
    rw [← map_mul, ← map_inv, ← map_mul, mul_comm a b, mul_inv_cancel_right]
  rightHom_comm := by
    funext x
    simp only [Function.comp_apply, MulAut.conj_apply, TauCeti.FactorSet.groupExtension_rightHom,
      map_mul, map_inv, TauCeti.FactorSet.rightHom_apply, TauCeti.FactorSet.inl_right,
      one_mul, inv_one, mul_one]

@[simp] theorem innerConjExtensionEquiv_apply (α : TauCeti.FactorSet G A) (a : A)
    (x : α.Extension) :
    innerConjExtensionEquiv α a x =
      TauCeti.FactorSet.inl α a * x * (TauCeti.FactorSet.inl α a)⁻¹ :=
  (rfl)

/-- Under `groupExtensionAutEquivCrossedHom`, inner conjugation by `a ∈ A` corresponds to
`principalCrossedHom a⁻¹`. -/
theorem groupExtensionAutEquivCrossedHom_innerConj (α : TauCeti.FactorSet G A) (a : A) :
    groupExtensionAutEquivCrossedHom α (innerConjExtensionEquiv α a) =
      principalCrossedHom a⁻¹ := by
  ext g
  rw [groupExtensionAutEquivCrossedHom_apply, innerConjExtensionEquiv_apply,
    principalCrossedHom_apply]
  have hinv : (TauCeti.FactorSet.inl α a)⁻¹ = TauCeti.FactorSet.inl α a⁻¹ :=
    (map_inv (TauCeti.FactorSet.inl α) a).symm
  rw [hinv]
  simp only [TauCeti.FactorSet.Extension.mul_left, TauCeti.FactorSet.Extension.mul_right,
    TauCeti.FactorSet.inl_left, TauCeti.FactorSet.inl_right,
    TauCeti.FactorSet.canonicalSection_apply, one_smul, mul_one, one_mul,
    TauCeti.FactorSet.map_one_fst, TauCeti.FactorSet.map_one_snd, div_inv_eq_mul, mul_comm]

end TrivialAndCrossedHom

/-! ## Section 3: Coefficient Functoriality (`TauCeti.FactorSet.map`) & `CrossedHom` Pushforward -/

section CoefficientFunctoriality

variable {G : Type u} {A : Type v} {B : Type w} {C : Type*}
  [Group G] [CommGroup A] [CommGroup B] [CommGroup C]
  [MulDistribMulAction G A] [MulDistribMulAction G B] [MulDistribMulAction G C]

/-- Mapping a factor set along the identity equivariant homomorphism is the identity. -/
theorem factorSet_map_id (α : TauCeti.FactorSet G A) :
    α.map (MulDistribMulActionHom.id G) = α := by
  ext p
  simp

/-- Functoriality of `TauCeti.FactorSet.map` under composition of equivariant homomorphisms. -/
theorem factorSet_map_comp (α : TauCeti.FactorSet G A) (f : A →*[G] B) (g : B →*[G] C) :
    (α.map f).map g = α.map (g.comp f) := by
  ext p
  simp

/-- Pushing forward the trivial factor set produces the trivial factor set. -/
theorem factorSet_map_trivial (f : A →*[G] B) :
    (TauCeti.FactorSet.trivial G A).map f = TauCeti.FactorSet.trivial G B := by
  ext p
  simp

/-- Pushing forward along an equivariant homomorphism preserves the cohomology relation on factor
sets. -/
theorem factorSet_map_cohomologous {α β : TauCeti.FactorSet G A} (f : A →*[G] B)
    (h : FactorSetCohomologous α β) :
    FactorSetCohomologous (α.map f) (β.map f) := by
  rcases h with ⟨x, hx⟩
  refine ⟨fun g ↦ f (x g), fun g h ↦ ?_⟩
  have hgh := congrArg f (hx g h)
  simpa only [map_mul, map_div, map_smul, TauCeti.FactorSet.map_apply] using hgh

/-- Pushforward of a splitting of `α.groupExtension` along `α.mapExtension f`. -/
def mapExtensionPushforwardSplitting (α : TauCeti.FactorSet G A) (f : A →*[G] B)
    (s : α.groupExtension.Splitting) : (α.map f).groupExtension.Splitting where
  toMonoidHom := (α.mapExtension f).comp s.toMonoidHom
  rightInverse_rightHom g := by
    have hcomp := DFunLike.congr_fun (TauCeti.FactorSet.rightHom_comp_mapExtension α f) (s g)
    have hr : α.rightHom (s g) = g := by
      simpa only [TauCeti.FactorSet.groupExtension_rightHom] using s.rightHom_splitting g
    change (α.map f).groupExtension.rightHom (α.mapExtension f (s g)) = g
    rw [TauCeti.FactorSet.groupExtension_rightHom]
    exact hcomp.trans hr

@[simp] theorem mapExtensionPushforwardSplitting_apply (α : TauCeti.FactorSet G A) (f : A →*[G] B)
    (s : α.groupExtension.Splitting) (g : G) :
    mapExtensionPushforwardSplitting α f s g = α.mapExtension f (s g) :=
  (rfl)

/-- Pushforward of crossed homomorphisms along an equivariant homomorphism `f : A →*[G] B`. -/
def crossedHomMap (f : A →*[G] B) : CrossedHom G A →* CrossedHom G B where
  toFun c :=
    { toFun g := f (c g)
      map_mul' g h := by rw [c.map_mul, map_mul, map_smul] }
  map_one' := CrossedHom.ext fun _ ↦ map_one f
  map_mul' c₁ c₂ := CrossedHom.ext fun g ↦ map_mul f (c₁ g) (c₂ g)

@[simp] theorem crossedHomMap_apply (f : A →*[G] B) (c : CrossedHom G A) (g : G) :
    crossedHomMap f c g = f (c g) :=
  (rfl)

/-- `crossedHomMap` preserves the identity homomorphism. -/
theorem crossedHomMap_id :
    crossedHomMap (G := G) (A := A) (MulDistribMulActionHom.id G) = MonoidHom.id _ := by
  ext c g
  rfl

/-- `crossedHomMap` respects composition of equivariant homomorphisms. -/
theorem crossedHomMap_comp (f : A →*[G] B) (g : B →*[G] C) :
    crossedHomMap (g.comp f) = (crossedHomMap g).comp (crossedHomMap f) := by
  ext c x
  rfl

/-- `crossedHomMap` sends principal crossed homomorphisms to principal crossed homomorphisms. -/
@[simp] theorem crossedHomMap_principal (f : A →*[G] B) (a : A) :
    crossedHomMap f (principalCrossedHom a) = principalCrossedHom (f a) := by
  ext g
  simp [map_div, map_smul]

/-- Pushforward homomorphism `H¹(G, A) →* H¹(G, B)` induced by an equivariant homomorphism
`f : A →*[G] B`. -/
def mapFirstCohomology (f : A →*[G] B) : FirstCohomology G A →* FirstCohomology G B :=
  QuotientGroup.lift (principalCrossedHomSubgroup G A)
    (firstCohomologyMk.comp (crossedHomMap f)) <| by
      intro c hc
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, firstCohomologyMk_eq_one_iff,
        mem_principalCrossedHomSubgroup_iff]
      rcases mem_principalCrossedHomSubgroup_iff.1 hc with ⟨a, ha⟩
      exact ⟨f a, fun g ↦ by rw [← map_smul, ← map_div, ha g]; rfl⟩

@[simp] theorem mapFirstCohomology_mk (f : A →*[G] B) (c : CrossedHom G A) :
    mapFirstCohomology f (firstCohomologyMk c) = firstCohomologyMk (crossedHomMap f c) := by
  rw [firstCohomologyMk_eq_mk]
  rfl

/-- `mapFirstCohomology` preserves the identity homomorphism. -/
theorem mapFirstCohomology_id :
    mapFirstCohomology (G := G) (A := A) (MulDistribMulActionHom.id G) = MonoidHom.id _ := by
  ext c
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.coe_mk',
    ← firstCohomologyMk_eq_mk, mapFirstCohomology_mk, crossedHomMap_id]

/-- `mapFirstCohomology` respects composition of equivariant homomorphisms. -/
theorem mapFirstCohomology_comp (f : A →*[G] B) (g : B →*[G] C) :
    mapFirstCohomology (g.comp f) = (mapFirstCohomology g).comp (mapFirstCohomology f) := by
  ext c
  simp only [MonoidHom.comp_apply, QuotientGroup.coe_mk', ← firstCohomologyMk_eq_mk,
    mapFirstCohomology_mk, crossedHomMap_comp]

end CoefficientFunctoriality

/-! ## Section 4: Pullback Extensions & Compatibility with `resFactorSet` and `CrossedHom.res` -/

section PullbackExtensions

variable {G : Type u} {N : Type v} {E : Type w} [Group G] [Group N] [Group E]

/-- Pullback of a group extension `1 → N → E → G → 1` along a subgroup `H ≤ G`, yielding
`1 → N → H.comap S.rightHom → H → 1`. -/
def pullbackGroupExtension (S : GroupExtension N E G) (H : Subgroup G) :
    GroupExtension N (H.comap S.rightHom) H where
  inl := S.inl.codRestrict (H.comap S.rightHom) fun a ↦ by
    simp only [Subgroup.mem_comap, GroupExtension.rightHom_inl, one_mem]
  rightHom :=
    { toFun x := ⟨S.rightHom x.1, x.2⟩
      map_one' := Subtype.ext (map_one S.rightHom)
      map_mul' x y := Subtype.ext (map_mul S.rightHom x.1 y.1) }
  inl_injective a b h := S.inl_injective (congrArg Subtype.val h)
  range_inl_eq_ker_rightHom := by
    ext ⟨e, he⟩
    constructor
    · rintro ⟨a, ha⟩
      have hval : S.inl a = e := congrArg Subtype.val ha
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      change S.rightHom e = 1
      rw [← hval, GroupExtension.rightHom_inl]
    · intro hk
      have hker : e ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker]
        exact congrArg Subtype.val (MonoidHom.mem_ker.1 hk)
      rw [← S.range_inl_eq_ker_rightHom] at hker
      rcases hker with ⟨a, rfl⟩
      exact ⟨a, Subtype.ext rfl⟩
  rightHom_surjective := by
    rintro ⟨h, hh⟩
    rcases S.rightHom_surjective h with ⟨e, rfl⟩
    exact ⟨⟨e, hh⟩, Subtype.ext rfl⟩

@[simp] theorem pullbackGroupExtension_inl_coe (S : GroupExtension N E G) (H : Subgroup G)
    (a : N) :
    ((pullbackGroupExtension S H).inl a : E) = S.inl a :=
  (rfl)

@[simp] theorem pullbackGroupExtension_rightHom_coe (S : GroupExtension N E G) (H : Subgroup G)
    (x : H.comap S.rightHom) :
    ((pullbackGroupExtension S H).rightHom x : G) = S.rightHom x.1 :=
  (rfl)

/-- Pullback of an equivalence of extensions along a subgroup `H ≤ G`. -/
def pullbackExtensionEquiv {E₁ : Type*} {E₂ : Type*} [Group E₁] [Group E₂]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    {H : Subgroup G} (e : S₁.Equiv S₂) :
    (pullbackGroupExtension S₁ H).Equiv (pullbackGroupExtension S₂ H) where
  toFun x := ⟨e x.1, by simpa only [Subgroup.mem_comap, e.rightHom_map] using x.2⟩
  invFun y := ⟨e.symm y.1, by
    simpa only [Subgroup.mem_comap, e.symm.rightHom_map] using y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  inl_comm := by
    funext a
    exact Subtype.ext (e.map_inl a)
  rightHom_comm := by
    funext x
    exact Subtype.ext (e.rightHom_map x.1)

@[simp] theorem pullbackExtensionEquiv_apply_coe {E₁ : Type*} {E₂ : Type*} [Group E₁] [Group E₂]
    {S₁ : GroupExtension N E₁ G} {S₂ : GroupExtension N E₂ G}
    {H : Subgroup G} (e : S₁.Equiv S₂) (x : H.comap S₁.rightHom) :
    (pullbackExtensionEquiv e x : E₂) = e x.1 :=
  (rfl)

/-- Restriction of a section of `S` to a section of `pullbackGroupExtension S H`. -/
def pullbackSection {S : GroupExtension N E G} {H : Subgroup G} (σ : S.Section) :
    (pullbackGroupExtension S H).Section where
  toFun h := ⟨σ h.1, by simpa only [Subgroup.mem_comap, σ.rightHom_section] using h.2⟩
  rightInverse_rightHom h := Subtype.ext (σ.rightHom_section h.1)

@[simp] theorem pullbackSection_apply_coe {S : GroupExtension N E G} {H : Subgroup G}
    (σ : S.Section) (h : H) :
    (pullbackSection σ h : E) = σ h.1 :=
  (rfl)

/-- Restricting a normalized section yields a normalized section of the pullback extension. -/
theorem pullbackSection_one {S : GroupExtension N E G} {H : Subgroup G}
    (σ : S.Section) (hσ : σ 1 = 1) :
    (pullbackSection (H := H) σ) 1 = 1 :=
  Subtype.ext hσ

section PullbackCompatibility

variable {A : Type v} [CommGroup A] [MulDistribMulAction G A]

/-- Pullback of an extension along `H ≤ G` preserves `TauCeti.GroupExtension.InducesAction` for the
restricted `H`-action on `A`. -/
theorem inducesAction_pullbackGroupExtension {S : GroupExtension A E G}
    (hact : TauCeti.GroupExtension.InducesAction S) (H : Subgroup G) :
    TauCeti.GroupExtension.InducesAction (pullbackGroupExtension S H) := by
  rw [TauCeti.GroupExtension.inducesAction_iff] at hact ⊢
  intro x a
  apply S.inl_injective
  have h1 := congrArg Subtype.val
    ((pullbackGroupExtension S H).inl_conjAct_comm (e := x) (n := a))
  have h2 := S.inl_conjAct_comm (e := x.1) (n := a)
  rw [hact x.1 a] at h2
  have hsmul : (pullbackGroupExtension S H).rightHom x • a = S.rightHom x.1 • a := rfl
  rw [hsmul]
  simpa only [pullbackGroupExtension_inl_coe, Subgroup.coe_mul, Subgroup.coe_inv] using
    h1.trans h2.symm

/-- Pullback of an `AbelianExtension G A` along a subgroup `H ≤ G`. -/
def pullbackAbelianExtension (X : AbelianExtension G A) (H : Subgroup G) :
    AbelianExtension H A where
  carrier := H.comap X.ext.rightHom
  group := inferInstance
  ext := pullbackGroupExtension X.ext H
  inducesAction := inducesAction_pullbackGroupExtension X.inducesAction H

/-- **Pullback compatibility with `resFactorSet`**: the extension built from `resFactorSet H α` is
canonically equivalent to the pullback of `α.groupExtension` along `H ≤ G`. -/
def resFactorSetPullbackExtensionEquiv {H : Subgroup G} {α : TauCeti.FactorSet G A} :
    (resFactorSet H α).groupExtension.Equiv (pullbackGroupExtension α.groupExtension H) where
  toFun x :=
    ⟨⟨x.left, x.right.1⟩, by
      simpa only [Subgroup.mem_comap, TauCeti.FactorSet.groupExtension_rightHom,
        TauCeti.FactorSet.rightHom_apply] using x.right.2⟩
  invFun y :=
    ⟨y.1.left, ⟨y.1.right, by
      simpa only [Subgroup.mem_comap, TauCeti.FactorSet.groupExtension_rightHom,
        TauCeti.FactorSet.rightHom_apply] using y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    ext
    · simp only [TauCeti.FactorSet.Extension.mul_left, Subgroup.coe_mul, resFactorSet_apply]
      rfl
    · simp only [TauCeti.FactorSet.Extension.mul_right, Subgroup.coe_mul]
  inl_comm := by
    funext a
    apply Subtype.ext
    ext <;> simp
  rightHom_comm := by
    funext x
    apply Subtype.ext
    simp

@[simp] theorem resFactorSetPullbackExtensionEquiv_apply_coe {H : Subgroup G}
    {α : TauCeti.FactorSet G A} (x : (resFactorSet H α).Extension) :
    ((resFactorSetPullbackExtensionEquiv x : α.Extension)) = ⟨x.left, x.right.1⟩ :=
  (rfl)

@[simp] theorem resFactorSetPullbackExtensionEquiv_symm_apply_left {H : Subgroup G}
    {α : TauCeti.FactorSet G A} (y : H.comap α.groupExtension.rightHom) :
    ((resFactorSetPullbackExtensionEquiv.symm y).left) = y.1.left :=
  (rfl)

@[simp] theorem resFactorSetPullbackExtensionEquiv_symm_apply_right {H : Subgroup G}
    {α : TauCeti.FactorSet G A} (y : H.comap α.groupExtension.rightHom) :
    (((resFactorSetPullbackExtensionEquiv.symm y).right : G)) = y.1.right :=
  (rfl)

/-- Existence form of pullback compatibility: `(resFactorSet H α).groupExtension` is equivalent to
`pullbackGroupExtension α.groupExtension H`. -/
theorem resFactorSet_pullbackExtension_compat (H : Subgroup G) (α : TauCeti.FactorSet G A) :
    Nonempty ((resFactorSet H α).groupExtension.Equiv
      (pullbackGroupExtension α.groupExtension H)) :=
  ⟨resFactorSetPullbackExtensionEquiv⟩

/-- The factor set of a pulled-back normalized section equals `resFactorSet H` of the original
factor set. -/
theorem factorSet_pullbackSection_eq_resFactorSet (X : AbelianExtension G A) (H : Subgroup G)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    TauCeti.GroupExtension.factorSet (pullbackSection (H := H) σ) (pullbackSection_one σ hσ)
        (inducesAction_pullbackGroupExtension X.inducesAction H) =
      resFactorSet H (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction) := by
  ext ⟨h₁, h₂⟩
  apply X.ext.inl_injective
  have hL := congrArg Subtype.val
    (TauCeti.GroupExtension.inl_factorSet (pullbackSection (H := H) σ) (pullbackSection_one σ hσ)
      (inducesAction_pullbackGroupExtension X.inducesAction H) h₁ h₂)
  have hR := TauCeti.GroupExtension.inl_factorSet σ hσ X.inducesAction h₁.1 h₂.1
  simpa only [pullbackGroupExtension_inl_coe, Subgroup.coe_mul, Subgroup.coe_inv,
    pullbackSection_apply_coe, resFactorSet_apply] using hL.trans hR.symm

/-- Restricting scalars of a `G`-equivariant homomorphism `A →*[G] B` to a subgroup `H ≤ G`. -/
def restrictMulDistribMulActionHom {B : Type w} [CommGroup B] [MulDistribMulAction G B]
    {H : Subgroup G} (f : A →*[G] B) : A →*[H] B where
  toFun := f
  map_one' := map_one f
  map_mul' := map_mul f
  map_smul' h a := map_smul f h.1 a

@[simp] theorem restrictMulDistribMulActionHom_apply {B : Type w} [CommGroup B]
    [MulDistribMulAction G B] {H : Subgroup G} (f : A →*[G] B) (a : A) :
    restrictMulDistribMulActionHom (H := H) f a = f a :=
  (rfl)

/-- Compatibility of `resFactorSet` with coefficient pushforward `TauCeti.FactorSet.map`. -/
theorem resFactorSet_map_compat {B : Type w} [CommGroup B] [MulDistribMulAction G B]
    (H : Subgroup G) (α : TauCeti.FactorSet G A) (f : A →*[G] B) :
    resFactorSet H (α.map f) =
      (resFactorSet H α).map (restrictMulDistribMulActionHom (H := H) f) := by
  ext p
  simp

/-- Pullback of abelian extension equivalence classes along a subgroup `H ≤ G` (in `Type`). -/
noncomputable def pullbackAbelianExtensionClass {G₀ A₀ : Type} [Group G₀] [CommGroup A₀]
    [MulDistribMulAction G₀ A₀] (H : Subgroup G₀) :
    AbelianExtensionClasses G₀ A₀ → AbelianExtensionClasses H A₀ :=
  fun c ↦ secondCohomologyEquivAbelianExtensions H A₀
    (resSecondCohomology H ((secondCohomologyEquivAbelianExtensions G₀ A₀).symm c))

@[simp] theorem pullbackAbelianExtensionClass_mk {G₀ A₀ : Type} [Group G₀] [CommGroup A₀]
    [MulDistribMulAction G₀ A₀] (H : Subgroup G₀) (X : AbelianExtension G₀ A₀) :
    pullbackAbelianExtensionClass H (Quotient.mk _ X) =
      Quotient.mk _ (pullbackAbelianExtension X H) := by
  let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one X.ext.surjInvRightHom
  apply (secondCohomologyEquivAbelianExtensions H A₀).symm.injective
  simp only [pullbackAbelianExtensionClass, Equiv.symm_apply_apply]
  rw [secondCohomologyEquivAbelianExtensions_symm_mk G₀ A₀ X σ hσ,
    resSecondCohomology_cohomologyClass,
    secondCohomologyEquivAbelianExtensions_symm_mk H A₀ (pullbackAbelianExtension X H)
      (pullbackSection (H := H) σ) (pullbackSection_one σ hσ)]
  exact congrArg TauCeti.FactorSet.cohomologyClass
    (factorSet_pullbackSection_eq_resFactorSet X H σ hσ).symm

/-- Compatibility between `resSecondCohomology H`, `secondCohomologyEquivAbelianExtensions`, and
`pullbackAbelianExtensionClass H`. -/
theorem secondCohomologyEquiv_resSecondCohomology
    {G₀ A₀ : Type} [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]
    (H : Subgroup G₀) (x : SecondCohomology G₀ A₀) :
    secondCohomologyEquivAbelianExtensions H A₀ (resSecondCohomology H x) =
      pullbackAbelianExtensionClass H (secondCohomologyEquivAbelianExtensions G₀ A₀ x) := by
  simp only [pullbackAbelianExtensionClass, Equiv.symm_apply_apply]

/-- Compatibility of pullback automorphisms with `CrossedHom.res H` under
`groupExtensionAutEquivCrossedHom`. -/
theorem pullbackAut_corresponds_crossedHomRes (H : Subgroup G) (α : TauCeti.FactorSet G A)
    (e : α.groupExtension.Equiv α.groupExtension) :
    groupExtensionAutEquivCrossedHom (resFactorSet H α)
        (((resFactorSetPullbackExtensionEquiv (H := H) (α := α)).trans
            (pullbackExtensionEquiv e)).trans
          (resFactorSetPullbackExtensionEquiv (H := H) (α := α)).symm) =
      (groupExtensionAutEquivCrossedHom α e).res H := by
  ext h
  simp only [groupExtensionAutEquivCrossedHom_apply, CrossedHom.res_apply]
  change ((resFactorSetPullbackExtensionEquiv (H := H) (α := α)).symm
    (pullbackExtensionEquiv e
      (resFactorSetPullbackExtensionEquiv (H := H) (α := α)
        ((resFactorSet H α).canonicalSection h)))).left =
    (e (α.canonicalSection h.1)).left
  rw [resFactorSetPullbackExtensionEquiv_symm_apply_left, pullbackExtensionEquiv_apply_coe,
    resFactorSetPullbackExtensionEquiv_apply_coe]
  simp only [TauCeti.FactorSet.canonicalSection_apply]

end PullbackCompatibility

end PullbackExtensions

/-! ## Section 5: `GroupExtension.ofSurjective` & `GroupExtension.ofMulEquivKer` Reconstruction -/

section OfSurjectiveReconstruction

variable {G : Type u} {A : Type v} {E : Type w}
  [Group G] [CommGroup A] [Group E] [MulDistribMulAction G A]

/-- **Factor-set reconstruction for `GroupExtension.ofMulEquivKer`**: given a surjective
homomorphism `π : E →* G`, a kernel identification `e : A ≃* π.ker`, compatibility of conjugation
with the `G`-action, and a normalized section `σ`, the factor-set extension of `σ` is canonically
equivalent to `GroupExtension.ofMulEquivKer hπ e`. -/
noncomputable def ofSurjectiveFactorSetReconstruction {π : E →* G} (hπ : Function.Surjective π)
    (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ hact).groupExtension.Equiv
      (GroupExtension.ofMulEquivKer hπ e) :=
  TauCeti.GroupExtension.factorSetToGroupExtensionEquiv
    (S := GroupExtension.ofMulEquivKer hπ e) σ hσ hact

@[simp] theorem ofSurjectiveFactorSetReconstruction_apply {π : E →* G}
    (hπ : Function.Surjective π) (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1)
    (x : (TauCeti.GroupExtension.factorSet σ hσ hact).Extension) :
    ofSurjectiveFactorSetReconstruction hπ e hact σ hσ x = (e x.left : E) * σ x.right := by
  simp only [ofSurjectiveFactorSetReconstruction,
    TauCeti.GroupExtension.factorSetToGroupExtensionEquiv_apply,
    GroupExtension.ofMulEquivKer_inl, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom]

/-- Existence form of factor-set reconstruction for `GroupExtension.ofMulEquivKer hπ e`. -/
theorem ofSurjective_factorSet_reconstruction {π : E →* G} (hπ : Function.Surjective π)
    (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1) :
    Nonempty ((TauCeti.GroupExtension.factorSet σ hσ hact).groupExtension.Equiv
      (GroupExtension.ofMulEquivKer hπ e)) :=
  ⟨ofSurjectiveFactorSetReconstruction hπ e hact σ hσ⟩

/-- Package `GroupExtension.ofMulEquivKer hπ e` (with `E' : Type (max u v)`) as an
`AbelianExtension G A`. -/
def ofSurjectiveAbelianExtension {E' : Type (max u v)} [Group E']
    {π : E' →* G} (hπ : Function.Surjective π) (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e)) :
    AbelianExtension G A where
  carrier := E'
  group := inferInstance
  ext := GroupExtension.ofMulEquivKer hπ e
  inducesAction := hact

/-- Promote a commutative subgroup (`[IsMulCommutative H]`) to a `CommGroup` whose underlying
`Group` instance is definitionally `H.toGroup`. -/
@[expose, instance_reducible] def subgroupCommGroup {E' : Type w} [Group E'] (H : Subgroup E')
    [IsMulCommutative H] : CommGroup H :=
  { (inferInstance : Group H) with mul_comm := mul_comm' }

/-- Direct factor-set reconstruction on `GroupExtension.ofSurjective hπ` when `π.ker` is abelian
(`[IsMulCommutative π.ker]`) with a `G`-action induced by conjugation. -/
noncomputable def ofSurjectiveKerFactorSetReconstruction {π : E →* G}
    (hπ : Function.Surjective π) [IsMulCommutative π.ker] [MulDistribMulAction G π.ker]
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofSurjective hπ))
    (σ : (GroupExtension.ofSurjective hπ).Section) (hσ : σ 1 = 1) :
    let _ : CommGroup π.ker := subgroupCommGroup π.ker
    (TauCeti.GroupExtension.factorSet σ hσ hact).groupExtension.Equiv
      (GroupExtension.ofSurjective hπ) :=
  let _ : CommGroup π.ker := subgroupCommGroup π.ker
  TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ hact

/-- Evaluation formula for `ofSurjectiveKerFactorSetReconstruction`. -/
theorem ofSurjectiveKerFactorSetReconstruction_apply {π : E →* G}
    (hπ : Function.Surjective π) [IsMulCommutative π.ker] [MulDistribMulAction G π.ker]
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofSurjective hπ))
    (σ : (GroupExtension.ofSurjective hπ).Section) (hσ : σ 1 = 1) :
    let _ : CommGroup π.ker := subgroupCommGroup π.ker
    ∀ x : (TauCeti.GroupExtension.factorSet σ hσ hact).Extension,
      ofSurjectiveKerFactorSetReconstruction hπ hact σ hσ x = (x.left : E) * σ x.right := by
  intro _ x
  simp only [ofSurjectiveKerFactorSetReconstruction,
    TauCeti.GroupExtension.factorSetToGroupExtensionEquiv_apply,
    GroupExtension.ofSurjective_inl, Subgroup.coe_subtype]

/-- A surjective-homomorphism extension `GroupExtension.ofMulEquivKer hπ e` splits if and only if
the factor set of any normalized section is a multiplicative `2`-coboundary. -/
theorem ofMulEquivKer_splits_iff_factorSet_coboundary {π : E →* G} (hπ : Function.Surjective π)
    (e : A ≃* π.ker)
    (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
    (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1) :
    Nonempty (GroupExtension.ofMulEquivKer hπ e).Splitting ↔
      IsMulCoboundary₂ ⇑(TauCeti.GroupExtension.factorSet σ hσ hact) := by
  let F := ofSurjectiveFactorSetReconstruction hπ e hact σ hσ
  have heq : Nonempty (GroupExtension.ofMulEquivKer hπ e).Splitting ↔
      Nonempty (TauCeti.GroupExtension.factorSet σ hσ hact).groupExtension.Splitting :=
    ⟨fun ⟨s⟩ ↦ ⟨transportSplitting F.symm s⟩, fun ⟨s⟩ ↦ ⟨transportSplitting F s⟩⟩
  rw [heq]
  exact ((trivialFactorSet_tfae (TauCeti.GroupExtension.factorSet σ hσ hact)).out 2 1)

end OfSurjectiveReconstruction

/-! ## Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem prodSndHom_surjective :
    Function.Surjective
      (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :=
  fun g ↦ ⟨(1, g), rfl⟩

private def prodKerEquiv :
    Multiplicative (ZMod 2) ≃*
      (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).ker where
  toFun a := ⟨(a, 1), rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.1 x.2).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one 1).symm)

private def prodSection :
    (GroupExtension.ofMulEquivKer prodSndHom_surjective prodKerEquiv).Section where
  toFun g := (1, g)
  rightInverse_rightHom g := by
    rw [GroupExtension.ofMulEquivKer_rightHom]
    rfl

private theorem prodSection_apply (g : Multiplicative (ZMod 3)) : prodSection g = (1, g) := (rfl)

private theorem prodSection_one : prodSection 1 = 1 := by rw [prodSection_apply]; rfl

/-- Witness 1 (direct product reconstruction): the extension `1 → ℤ/2ℤ → ℤ/2ℤ × ℤ/3ℤ → ℤ/3ℤ → 1`
formed via `GroupExtension.ofMulEquivKer` on `MonoidHom.snd` has trivial factor set, reconstructs
via `ofSurjectiveFactorSetReconstruction`, and splits. -/
theorem witness_directProduct_reconstruction :
    let _ : MulDistribMulAction (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
      TauCeti.trivialMulDistribMulAction _ _
    ∃ (hπ : Function.Surjective
        (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
      (e : Multiplicative (ZMod 2) ≃*
        (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).ker)
      (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
      (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1),
      TauCeti.GroupExtension.factorSet σ hσ hact =
        TauCeti.FactorSet.trivial (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) ∧
      Nonempty ((TauCeti.GroupExtension.factorSet σ hσ hact).groupExtension.Equiv
        (GroupExtension.ofMulEquivKer hπ e)) ∧
      Nonempty (GroupExtension.ofMulEquivKer hπ e).Splitting := by
  let _ : MulDistribMulAction (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) :=
    TauCeti.trivialMulDistribMulAction _ _
  have hact : TauCeti.GroupExtension.InducesAction
      (GroupExtension.ofMulEquivKer prodSndHom_surjective prodKerEquiv) := by
    rw [TauCeti.GroupExtension.inducesAction_iff]
    intro e m
    apply (GroupExtension.ofMulEquivKer prodSndHom_surjective prodKerEquiv).inl_injective
    rw [GroupExtension.inl_conjAct_comm, TauCeti.trivialMulDistribMulAction_smul,
      mul_comm e, mul_inv_cancel_right]
  refine ⟨prodSndHom_surjective, prodKerEquiv, hact, prodSection, prodSection_one, ?_,
    ⟨ofSurjectiveFactorSetReconstruction prodSndHom_surjective
      prodKerEquiv hact prodSection prodSection_one⟩, ?_⟩
  · apply TauCeti.FactorSet.ext
    rintro ⟨g, h⟩
    apply (GroupExtension.ofMulEquivKer prodSndHom_surjective prodKerEquiv).inl_injective
    rw [TauCeti.GroupExtension.inl_factorSet, TauCeti.FactorSet.trivial_apply, map_one,
      prodSection_apply, prodSection_apply, prodSection_apply]
    ext <;> simp
  · rw [ofMulEquivKer_splits_iff_factorSet_coboundary prodSndHom_surjective prodKerEquiv hact
      prodSection prodSection_one]
    refine ⟨fun _ ↦ 1, fun g h ↦ ?_⟩
    apply (GroupExtension.ofMulEquivKer prodSndHom_surjective prodKerEquiv).inl_injective
    rw [TauCeti.GroupExtension.inl_factorSet, prodSection_apply, prodSection_apply,
      prodSection_apply]
    simp only [TauCeti.trivialMulDistribMulAction_smul, div_self', mul_one, map_one]
    ext <;> simp

/-- Witness 2 (dihedral inversion action): under `zmod2InversionAction` on `ℤ/3ℤ`, twisting the
canonical section of the trivial extension by a nontrivial `CrossedHom` produces a distinct
normalized section with the exact same factor set, exhibiting
`sectionChange_coboundary_crossedHom`. -/
theorem witness_dihedral_sectionChange_crossedHom :
    let _ : MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
      zmod2InversionAction
    let X : AbelianExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
      AbelianExtension.ofFactorSet (TauCeti.FactorSet.trivial _ _)
    ∃ (σ σ' : X.ext.Section) (hσ : σ 1 = 1) (hσ' : σ' 1 = 1)
      (f : CrossedHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))),
      f ≠ 1 ∧ σ' ≠ σ ∧
      (∀ g : Multiplicative (ZMod 2), TauCeti.GroupExtension.sectionDiff σ' σ g = f g) ∧
      TauCeti.GroupExtension.factorSet σ' hσ' X.inducesAction =
        TauCeti.GroupExtension.factorSet σ hσ X.inducesAction := by
  let _ : MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    zmod2InversionAction
  let X : AbelianExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    AbelianExtension.ofFactorSet (TauCeti.FactorSet.trivial _ _)
  let σ : X.ext.Section := (TauCeti.FactorSet.trivial _ _).canonicalSection
  have hσ : σ 1 = 1 := (TauCeti.FactorSet.trivial _ _).canonicalSection_one
  have _ : Nontrivial (CrossedHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :=
    zmod2InversionAction_nontrivial_crossedHom
  obtain ⟨f, hf_ne⟩ := exists_ne (1 : CrossedHom (Multiplicative (ZMod 2))
    (Multiplicative (ZMod 3)))
  let σ' : X.ext.Section := twistSectionByCrossedHom X σ f
  have hσ' : σ' 1 = 1 := twistSectionByCrossedHom_one X σ hσ f
  have hdiff : ∀ g : Multiplicative (ZMod 2), TauCeti.GroupExtension.sectionDiff σ' σ g = f g :=
    sectionDiff_twistSectionByCrossedHom X σ f
  have hne : σ' ≠ σ := by
    intro heq
    apply hf_ne
    apply CrossedHom.ext
    intro g
    rw [← hdiff g, CrossedHom.one_apply]
    apply X.ext.inl_injective
    rw [TauCeti.GroupExtension.inl_sectionDiff, heq, mul_inv_cancel, map_one]
  exact ⟨σ, σ', hσ, hσ', f, hf_ne, hne, hdiff,
    (sectionChange_coboundary_crossedHom X σ' σ hσ' hσ).2 ⟨f, hdiff⟩⟩

private def zmod4Proj : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

private theorem zmod4Proj_surjective : Function.Surjective zmod4Proj := by
  intro y; fin_cases y
  · exact ⟨Multiplicative.ofAdd 0, by decide⟩
  · exact ⟨Multiplicative.ofAdd 1, by decide⟩

private def zmod2ToZMod4Ker : Multiplicative (ZMod 2) ≃* zmod4Proj.ker where
  toFun x := ⟨Multiplicative.ofAdd ((2 : ZMod 4) * ZMod.cast x.toAdd), by
    rw [MonoidHom.mem_ker]; fin_cases x <;> decide⟩
  invFun y := if y.1 = Multiplicative.ofAdd (0 : ZMod 4) then Multiplicative.ofAdd 0
    else Multiplicative.ofAdd 1
  left_inv x := by fin_cases x <;> decide
  right_inv y := by
    rcases y with ⟨y, hy⟩; rw [MonoidHom.mem_ker] at hy; fin_cases y
    · apply Subtype.ext; decide +revert
    · exact absurd hy (by decide)
    · apply Subtype.ext; decide +revert
    · exact absurd hy (by decide)
  map_mul' x y := by apply Subtype.ext; fin_cases x <;> fin_cases y <;> decide

private def zmod4Section :
    (GroupExtension.ofMulEquivKer zmod4Proj_surjective zmod2ToZMod4Ker).Section where
  toFun g := if g = Multiplicative.ofAdd (0 : ZMod 2) then Multiplicative.ofAdd (0 : ZMod 4)
    else Multiplicative.ofAdd (1 : ZMod 4)
  rightInverse_rightHom g := by
    rw [GroupExtension.ofMulEquivKer_rightHom]; fin_cases g <;> decide

private theorem zmod4Section_one : zmod4Section 1 = 1 := by decide

/-- Witness 3 (non-split central extension & trivial pullback): the extension
`1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1` constructed via `GroupExtension.ofMulEquivKer` has a factor set that
is not a `2`-coboundary, whereas its restriction to the trivial subgroup `⊥ ≤ ℤ/2ℤ` equals the
trivial factor set and the corresponding pullback extension splits. -/
theorem witness_zmod4_nonsplit_and_bot_pullback_splits :
    let _ : MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
      TauCeti.trivialMulDistribMulAction _ _
    ∃ (π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2))
      (hπ : Function.Surjective π)
      (e : Multiplicative (ZMod 2) ≃* π.ker)
      (hact : TauCeti.GroupExtension.InducesAction (GroupExtension.ofMulEquivKer hπ e))
      (σ : (GroupExtension.ofMulEquivKer hπ e).Section) (hσ : σ 1 = 1),
      let α := TauCeti.GroupExtension.factorSet σ hσ hact
      ¬ @IsMulCoboundary₂ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
          (TauCeti.trivialMulDistribMulAction _ _).toSMul (⇑α) ∧
      resFactorSet (⊥ : Subgroup (Multiplicative (ZMod 2))) α =
        TauCeti.FactorSet.trivial (⊥ : Subgroup (Multiplicative (ZMod 2)))
          (Multiplicative (ZMod 2)) ∧
      Nonempty (pullbackGroupExtension (GroupExtension.ofMulEquivKer hπ e)
        (⊥ : Subgroup (Multiplicative (ZMod 2)))).Splitting := by
  let _ : MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    TauCeti.trivialMulDistribMulAction _ _
  let S := GroupExtension.ofMulEquivKer zmod4Proj_surjective zmod2ToZMod4Ker
  have hact : TauCeti.GroupExtension.InducesAction S := by
    rw [TauCeti.GroupExtension.inducesAction_iff]
    intro e m; apply S.inl_injective
    rw [GroupExtension.inl_conjAct_comm, TauCeti.trivialMulDistribMulAction_smul,
      mul_comm e, mul_inv_cancel_right]
  let α := TauCeti.GroupExtension.factorSet zmod4Section zmod4Section_one hact
  have hnot_cob :
      ¬ @IsMulCoboundary₂ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
          (TauCeti.trivialMulDistribMulAction _ _).toSMul (⇑α) := by
    refine (ofMulEquivKer_splits_iff_factorSet_coboundary zmod4Proj_surjective zmod2ToZMod4Ker
      hact zmod4Section zmod4Section_one).not.mp ?_
    rintro ⟨s⟩
    have h1 : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← map_pow]
      have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
      rw [hsq, map_one]
    have hr : zmod4Proj (s (Multiplicative.ofAdd (1 : ZMod 2))) =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      simpa only [GroupExtension.ofMulEquivKer_rightHom] using
        s.rightHom_splitting (Multiplicative.ofAdd (1 : ZMod 2))
    generalize hx : s (Multiplicative.ofAdd (1 : ZMod 2)) = x at h1 hr
    fin_cases x
    · exact absurd hr (by decide)
    · exact absurd h1 (by decide)
    · exact absurd hr (by decide)
    · exact absurd h1 (by decide)
  have hres : resFactorSet (⊥ : Subgroup (Multiplicative (ZMod 2))) α =
      TauCeti.FactorSet.trivial (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (Multiplicative (ZMod 2)) := by
    apply TauCeti.FactorSet.ext
    rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    rw [Subgroup.mem_bot] at hg hh; subst hg hh
    simpa only [resFactorSet_apply, TauCeti.FactorSet.trivial_apply] using α.map_one_one
  have hsplit_bot :
      Nonempty (pullbackGroupExtension S
        (⊥ : Subgroup (Multiplicative (ZMod 2)))).Splitting := by
    let F := ofSurjectiveFactorSetReconstruction zmod4Proj_surjective zmod2ToZMod4Ker
      hact zmod4Section zmod4Section_one
    let P := (resFactorSetPullbackExtensionEquiv
        (H := (⊥ : Subgroup (Multiplicative (ZMod 2)))) (α := α)).trans
      (pullbackExtensionEquiv F)
    have htriv_split :
        Nonempty
          (resFactorSet (⊥ : Subgroup (Multiplicative (ZMod 2))) α).groupExtension.Splitting := by
      rw [hres]
      exact ⟨TauCeti.FactorSet.trivialSplitting _ _⟩
    exact htriv_split.elim fun s ↦ ⟨transportSplitting P s⟩
  exact ⟨zmod4Proj, zmod4Proj_surjective, zmod2ToZMod4Ker, hact, zmod4Section, zmod4Section_one,
    hnot_cob, hres, hsplit_bot⟩

end Witnesses

end GroupTheory.FactorSetSchreierInterop
