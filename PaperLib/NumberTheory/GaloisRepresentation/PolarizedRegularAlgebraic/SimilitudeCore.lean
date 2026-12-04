/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugate-Self-Dual Representations, Character Twists, and Involution Norms

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) and pure Mathlib
imports, this carrier module formalizes outer conjugation `conjRep`, character twisting `charTwist`,
conjugate-self-duality with multiplier `IsConjugateSelfDualWith`, regular/polarized Hodge–Tate
weights (`IsRegularWeight`, `shiftWeight`, `IsPolarizedWeight`), and abelian involution norms and
character ratios (`involutionNorm`, `charRatio`, `IsNormTrivialChar`).
-/

public noncomputable section

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace SimilitudeCore

/-! ### 1. Outer conjugation on group representations and contragredient compatibility -/

section ConjRep

variable {k G H K V W U : Type*} [CommRing k] [Group G] [Group H] [Group K]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- Pullback (outer conjugate) of `ρ : Representation k G V` along `τ : H →* G`, acting by
`(conjRep τ ρ) h = ρ (τ h)`. -/
@[expose] def conjRep (τ : H →* G) (ρ : Representation k G V) : Representation k H V :=
  ρ.comp τ

/-- Definitional unfolding of `conjRep` as monoid-homomorphism composition. -/
theorem conjRep_def (τ : H →* G) (ρ : Representation k G V) : conjRep τ ρ = ρ.comp τ := rfl

/-- Evaluating `conjRep τ ρ` at `h : H` yields `ρ (τ h)`. -/
@[simp]
theorem conjRep_apply (τ : H →* G) (ρ : Representation k G V) (h : H) :
    conjRep τ ρ h = ρ (τ h) := rfl

/-- Pointwise evaluation of `conjRep τ ρ` on `v : V`. -/
theorem conjRep_apply_apply (τ : H →* G) (ρ : Representation k G V) (h : H) (v : V) :
    conjRep τ ρ h v = ρ (τ h) v := rfl

/-- Contravariant composition law: pulling back along `τ` then `σ` equals pulling back along
`τ.comp σ`. -/
@[simp]
theorem conjRep_comp (σ : K →* H) (τ : H →* G) (ρ : Representation k G V) :
    conjRep σ (conjRep τ ρ) = conjRep (τ.comp σ) ρ := rfl

/-- Outer conjugation along `MonoidHom.id G` is the identity on representations. -/
@[simp]
theorem conjRep_id (ρ : Representation k G V) : conjRep (MonoidHom.id G) ρ = ρ := rfl

/-- Outer conjugation preserves the trivial representation. -/
@[simp]
theorem conjRep_trivial (τ : H →* G) :
    conjRep τ (Representation.trivial k G V) = Representation.trivial k H V := by
  ext h v
  rfl

/-- When `τ : G →* G` is involutive, iterating `conjRep τ` twice recovers `ρ`. -/
theorem conjRep_conjRep_of_involutive {τ : G →* G} (hτ : Function.Involutive τ)
    (ρ : Representation k G V) :
    conjRep τ (conjRep τ ρ) = ρ := by
  ext g v
  simp [hτ g]

/-- Iterating `conjRep` along an involutive `τ : G ≃* G` recovers `ρ`. -/
theorem conjRep_mulEquiv_conjRep_of_involutive {τ : G ≃* G} (hτ : Function.Involutive τ)
    (ρ : Representation k G V) :
    conjRep τ.toMonoidHom (conjRep τ.toMonoidHom ρ) = ρ := by
  ext g v
  simp [hτ g]

/-- Pulling back along `τ : H ≃* G` and then `τ.symm` cancels identically. -/
theorem conjRep_symm_conjRep (τ : H ≃* G) (ρ : Representation k G V) :
    conjRep τ.symm.toMonoidHom (conjRep τ.toMonoidHom ρ) = ρ := by
  ext g v
  simp

/-- Pulling back along `τ.symm` and then `τ : H ≃* G` cancels identically. -/
theorem conjRep_conjRep_symm (τ : H ≃* G) (ρ : Representation k H V) :
    conjRep τ.toMonoidHom (conjRep τ.symm.toMonoidHom ρ) = ρ := by
  ext g v
  simp

/-- Functoriality of `conjRep` on intertwining maps (`Representation.IntertwiningMap`). -/
@[expose] def conjRepIntertwiningMap (τ : H →* G) {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) :
    (conjRep τ ρ).IntertwiningMap (conjRep τ σ) where
  toLinearMap := f.toLinearMap
  isIntertwining' h := f.isIntertwining' (τ h)

/-- Underlying linear map of `conjRepIntertwiningMap`. -/
@[simp]
theorem toLinearMap_conjRepIntertwiningMap (τ : H →* G) {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) :
    (conjRepIntertwiningMap τ f).toLinearMap = f.toLinearMap := rfl

/-- Pointwise evaluation of `conjRepIntertwiningMap`. -/
@[simp]
theorem conjRepIntertwiningMap_apply (τ : H →* G) {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) (v : V) :
    conjRepIntertwiningMap τ f v = f v := rfl

/-- Functoriality of `conjRep` on equivalences of representations (`Representation.Equiv`). -/
@[expose] def conjRepEquiv (τ : H →* G) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : (conjRep τ ρ).Equiv (conjRep τ σ) :=
  Representation.Equiv.mk φ.toLinearEquiv fun h ↦ φ.toIntertwiningMap.isIntertwining' (τ h)

/-- Pointwise evaluation of `conjRepEquiv`. -/
@[simp]
theorem conjRepEquiv_apply (τ : H →* G) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (v : V) : conjRepEquiv τ φ v = φ v := rfl

/-- Underlying `LinearEquiv` of `conjRepEquiv`. -/
@[simp]
theorem toLinearEquiv_conjRepEquiv (τ : H →* G) {ρ : Representation k G V}
    {σ : Representation k G W} (φ : ρ.Equiv σ) :
    (conjRepEquiv τ φ).toLinearEquiv = φ.toLinearEquiv := rfl

/-- Symmetry of `conjRepEquiv` commutes with `Representation.Equiv.symm`. -/
@[simp]
theorem conjRepEquiv_symm (τ : H →* G) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : (conjRepEquiv τ φ).symm = conjRepEquiv τ φ.symm := by
  ext v
  rfl

/-- Transitivity of `conjRepEquiv` commutes with `Representation.Equiv.trans`. -/
@[simp]
theorem conjRepEquiv_trans (τ : H →* G) {ρ : Representation k G V} {σ : Representation k G W}
    {π : Representation k G U} (φ : ρ.Equiv σ) (ψ : σ.Equiv π) :
    (conjRepEquiv τ φ).trans (conjRepEquiv τ ψ) = conjRepEquiv τ (φ.trans ψ) := by
  ext v
  rfl

/-- Outer conjugation commutes strictly with direct products of representations. -/
theorem conjRep_prod (τ : H →* G) (ρ : Representation k G V) (σ : Representation k G W) :
    conjRep τ (ρ.prod σ) = (conjRep τ ρ).prod (conjRep τ σ) := rfl

/-- Outer conjugation commutes strictly with internal linear `Hom` representations. -/
theorem conjRep_linHom (τ : H →* G) (ρ : Representation k G V) (σ : Representation k G W) :
    conjRep τ (Representation.linHom ρ σ) = Representation.linHom (conjRep τ ρ) (conjRep τ σ) := by
  ext h f v
  simp

/-- Outer conjugation commutes strictly with `Representation.dual`:
`conjRep τ ρ.dual = (conjRep τ ρ).dual` on `Module.Dual k V`. -/
theorem conjRep_dual (τ : H →* G) (ρ : Representation k G V) :
    conjRep τ ρ.dual = (conjRep τ ρ).dual := by
  ext h f v
  simp [Module.Dual.transpose_apply]

/-- Bundled `Representation.Equiv` between `conjRep τ ρ.dual` and `(conjRep τ ρ).dual`. -/
@[expose] def conjRepDualEquiv (τ : H →* G) (ρ : Representation k G V) :
    (conjRep τ ρ.dual).Equiv (conjRep τ ρ).dual :=
  Representation.Equiv.mk (LinearEquiv.refl k (Module.Dual k V)) fun h ↦ by
    ext f v
    simp [Module.Dual.transpose_apply]

/-- Pointwise evaluation of `conjRepDualEquiv`. -/
@[simp]
theorem conjRepDualEquiv_apply (τ : H →* G) (ρ : Representation k G V) (f : Module.Dual k V) :
    conjRepDualEquiv τ ρ f = f := rfl

end ConjRep

/-! ### 3. Character twists and contragredient functoriality -/

section CharTwist

variable {k G H V W U : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- Twist of `ρ : Representation k G V` by a unit character `χ : G →* kˣ`, acting by
`(charTwist χ ρ) g = (χ g : k) • ρ g`. -/
@[expose] def charTwist (χ : G →* kˣ) (ρ : Representation k G V) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by
    ext v
    simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp,
      LinearMap.smul_apply, map_smul, smul_smul]
    rw [mul_comm]

/-- Evaluating `charTwist χ ρ` at `g : G` yields `(χ g : k) • ρ g`. -/
@[simp]
theorem charTwist_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) :
    charTwist χ ρ g = (χ g : k) • ρ g := rfl

/-- Pointwise evaluation of `charTwist χ ρ` at `g : G` and `v : V`. -/
theorem charTwist_apply_apply (χ : G →* kˣ) (ρ : Representation k G V) (g : G) (v : V) :
    charTwist χ ρ g v = (χ g : k) • ρ g v := rfl

/-- Twisting by `1 : G →* kˣ` leaves `ρ` unchanged. -/
@[simp]
theorem charTwist_one (ρ : Representation k G V) : charTwist 1 ρ = ρ := by
  ext g v
  simp

/-- Twisting by `χ₁ * χ₂` equals iterated twisting. -/
theorem charTwist_mul (χ₁ χ₂ : G →* kˣ) (ρ : Representation k G V) :
    charTwist (χ₁ * χ₂) ρ = charTwist χ₁ (charTwist χ₂ ρ) := by
  ext g v
  simp [mul_smul]

/-- Iterated character twists combine by multiplying the characters in `G →* kˣ`. -/
@[simp]
theorem charTwist_charTwist (χ₁ χ₂ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ₁ (charTwist χ₂ ρ) = charTwist (χ₁ * χ₂) ρ :=
  (charTwist_mul χ₁ χ₂ ρ).symm

/-- Twisting by `χ⁻¹` and then `χ` cancels identically. -/
theorem charTwist_inv_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ⁻¹ (charTwist χ ρ) = ρ := by
  rw [charTwist_charTwist, show χ⁻¹ * χ = 1 from MonoidHom.ext fun g ↦ inv_mul_cancel (χ g),
    charTwist_one]

/-- Twisting by `χ` and then `χ⁻¹` cancels identically. -/
theorem charTwist_charTwist_inv (χ : G →* kˣ) (ρ : Representation k G V) :
    charTwist χ (charTwist χ⁻¹ ρ) = ρ := by
  rw [charTwist_charTwist, show χ * χ⁻¹ = 1 from MonoidHom.ext fun g ↦ mul_inv_cancel (χ g),
    charTwist_one]

/-- Outer conjugation distributes over `charTwist`: `(χ ⊗ ρ)^τ = (χ ∘ τ) ⊗ ρ^τ`. -/
theorem conjRep_charTwist (τ : H →* G) (χ : G →* kˣ) (ρ : Representation k G V) :
    conjRep τ (charTwist χ ρ) = charTwist (χ.comp τ) (conjRep τ ρ) := rfl

/-- Character twisting distributes strictly over direct products of representations. -/
theorem charTwist_prod (χ : G →* kˣ) (ρ : Representation k G V) (σ : Representation k G W) :
    charTwist χ (ρ.prod σ) = (charTwist χ ρ).prod (charTwist χ σ) :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun ⟨v, w⟩ ↦ by simp

/-- Functoriality of `charTwist χ` on `Representation.IntertwiningMap`. -/
@[expose] def charTwistIntertwiningMap (χ : G →* kˣ) {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) :
    (charTwist χ ρ).IntertwiningMap (charTwist χ σ) where
  toLinearMap := f.toLinearMap
  isIntertwining' g := LinearMap.ext fun v ↦ by
    have hf : f (ρ g v) = σ g (f v) := congr($(f.isIntertwining' g) v)
    simp [hf]

/-- Functoriality of `charTwist χ` on `Representation.Equiv`. -/
@[expose] def charTwistEquiv (χ : G →* kˣ) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : (charTwist χ ρ).Equiv (charTwist χ σ) :=
  Representation.Equiv.mk φ.toLinearEquiv fun g ↦ LinearMap.ext fun v ↦ by
    have hφ : φ (ρ g v) = σ g (φ v) := congr($(φ.toIntertwiningMap.isIntertwining' g) v)
    simp [hφ]

/-- Pointwise evaluation of `charTwistEquiv`. -/
@[simp]
theorem charTwistEquiv_apply (χ : G →* kˣ) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) (v : V) : charTwistEquiv χ φ v = φ v := rfl

/-- Symmetry of `charTwistEquiv` commutes with `Representation.Equiv.symm`. -/
@[simp]
theorem charTwistEquiv_symm (χ : G →* kˣ) {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.Equiv σ) : (charTwistEquiv χ φ).symm = charTwistEquiv χ φ.symm := by
  ext v
  rfl

/-- Contravariant functoriality of `Representation.dual` on `Representation.Equiv`. -/
@[expose] def dualEquiv {ρ : Representation k G V} {σ : Representation k G W} (φ : ρ.Equiv σ) :
    σ.dual.Equiv ρ.dual :=
  Representation.Equiv.mk φ.toLinearEquiv.dualMap fun g ↦ LinearMap.ext fun f ↦
    LinearMap.ext fun v ↦ by
      have hφ : φ (ρ g⁻¹ v) = σ g⁻¹ (φ v) := congr($(φ.toIntertwiningMap.isIntertwining' g⁻¹) v)
      simp [Module.Dual.transpose_apply, hφ]

/-- Pointwise evaluation of `dualEquiv`. -/
@[simp]
theorem dualEquiv_apply {ρ : Representation k G V} {σ : Representation k G W} (φ : ρ.Equiv σ)
    (f : Module.Dual k W) (v : V) : dualEquiv φ f v = f (φ v) := rfl

/-- Canonical double-dual intertwining map `V → Module.Dual k (Module.Dual k V)`. -/
@[expose] def bidualIntertwiningMap (ρ : Representation k G V) : ρ.IntertwiningMap ρ.dual.dual where
  toLinearMap := Module.Dual.eval k V
  isIntertwining' g := by
    ext v f
    simp [Module.Dual.transpose_apply]

/-- Canonical biduality `Representation.Equiv` between `ρ` and `ρ.dual.dual` on reflexive
modules. -/
@[expose] noncomputable def bidualEquiv (ρ : Representation k G V) [Module.IsReflexive k V] :
    ρ.Equiv ρ.dual.dual :=
  Representation.Equiv.mk (Module.evalEquiv k V) fun g ↦ by
    ext v f
    simp [Module.Dual.transpose_apply]

/-- Pointwise evaluation of `bidualEquiv`. -/
@[simp]
theorem bidualEquiv_apply (ρ : Representation k G V) [Module.IsReflexive k V] (v : V)
    (f : Module.Dual k V) : bidualEquiv ρ v f = f v := rfl

/-- Exact contragredient identity for character twists:
`(charTwist χ ρ).dual = charTwist χ⁻¹ ρ.dual`. -/
theorem dual_charTwist (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).dual = charTwist χ⁻¹ ρ.dual := by
  ext g f v
  simp [Module.Dual.transpose_apply]

/-- Bundled `Representation.Equiv` between `(charTwist χ ρ).dual` and `charTwist χ⁻¹ ρ.dual`. -/
@[expose] def dualCharTwistEquiv (χ : G →* kˣ) (ρ : Representation k G V) :
    (charTwist χ ρ).dual.Equiv (charTwist χ⁻¹ ρ.dual) :=
  Representation.Equiv.mk (LinearEquiv.refl k (Module.Dual k V)) fun g ↦ by
    ext f v
    simp [Module.Dual.transpose_apply]

/-- Pointwise evaluation of `dualCharTwistEquiv`. -/
@[simp]
theorem dualCharTwistEquiv_apply (χ : G →* kˣ) (ρ : Representation k G V) (f : Module.Dual k V) :
    dualCharTwistEquiv χ ρ f = f := rfl

/-- Contragredient equivalence for a direct product of representations via
`Module.dualProdDualEquivDual`. -/
@[expose] noncomputable def prodDualEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.dual.prod σ.dual).Equiv (ρ.prod σ).dual :=
  Representation.Equiv.mk (Module.dualProdDualEquivDual k V W) fun g ↦
    LinearMap.ext fun ⟨f₁, f₂⟩ ↦ LinearMap.ext fun ⟨v, w⟩ ↦ by
      simp [Module.Dual.transpose_apply]

end CharTwist

/-! ### 4. Conjugate-self-dual representations with multiplier and polarized pairings -/

section ConjugateSelfDual

variable {k G GPlus V W : Type*} [CommRing k] [Group G] [Group GPlus]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `ρ : Representation k G V` is **conjugate-self-dual with multiplier** `μ` under `τ : G →* G` if
`(conjRep τ ρ).Equiv (charTwist μ ρ.dual)` is nonempty
($\rho^\tau \simeq \mu \otimes \rho^\vee$). -/
@[expose] def IsConjugateSelfDualWith (τ : G →* G) (μ : G →* kˣ)
    (ρ : Representation k G V) : Prop :=
  Nonempty ((conjRep τ ρ).Equiv (charTwist μ ρ.dual))

/-- Definitional unfolding of `IsConjugateSelfDualWith`. -/
theorem isConjugateSelfDualWith_def (τ : G →* G) (μ : G →* kˣ) (ρ : Representation k G V) :
    IsConjugateSelfDualWith τ μ ρ = Nonempty ((conjRep τ ρ).Equiv (charTwist μ ρ.dual)) := rfl

/-- Unfolding `IsConjugateSelfDualWith` as an iff. -/
@[simp]
theorem isConjugateSelfDualWith_iff {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V} :
    IsConjugateSelfDualWith τ μ ρ ↔ Nonempty ((conjRep τ ρ).Equiv (charTwist μ ρ.dual)) := Iff.rfl

/-- Transport of a conjugate-self-duality `Equiv` across `ψ : ρ.Equiv σ`. -/
@[expose] def conjSelfDualEquivOfEquiv {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    {σ : Representation k G W} (ψ : ρ.Equiv σ)
    (φ : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)) :
    (conjRep τ σ).Equiv (charTwist μ σ.dual) :=
  (conjRepEquiv τ ψ.symm).trans (φ.trans (charTwistEquiv μ (dualEquiv ψ.symm)))

/-- `IsConjugateSelfDualWith τ μ` transfers forward along `Representation.Equiv`. -/
theorem IsConjugateSelfDualWith.of_equiv {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : IsConjugateSelfDualWith τ μ ρ) (ψ : ρ.Equiv σ) :
    IsConjugateSelfDualWith τ μ σ := by
  obtain ⟨φ⟩ := hρ
  exact ⟨conjSelfDualEquivOfEquiv ψ φ⟩

/-- Isomorphic representations satisfy `IsConjugateSelfDualWith τ μ` simultaneously. -/
theorem isConjugateSelfDualWith_iff_of_equiv {τ : G →* G} {μ : G →* kˣ}
    {ρ : Representation k G V} {σ : Representation k G W} (ψ : ρ.Equiv σ) :
    IsConjugateSelfDualWith τ μ ρ ↔ IsConjugateSelfDualWith τ μ σ :=
  ⟨fun h ↦ h.of_equiv ψ, fun h ↦ h.of_equiv ψ.symm⟩

/-- Contragredient stability: if `IsConjugateSelfDualWith τ μ ρ`, then
`IsConjugateSelfDualWith τ μ⁻¹ ρ.dual`. -/
theorem IsConjugateSelfDualWith.dual {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hρ : IsConjugateSelfDualWith τ μ ρ) :
    IsConjugateSelfDualWith τ μ⁻¹ ρ.dual := by
  obtain ⟨φ⟩ := hρ
  have h1 : (charTwist μ ρ.dual).dual.Equiv (conjRep τ ρ).dual := dualEquiv φ
  rw [dual_charTwist, ← conjRep_dual] at h1
  exact ⟨h1.symm⟩

/-- On a reflexive $k$-module `V`, `IsConjugateSelfDualWith τ μ⁻¹ ρ.dual ↔
IsConjugateSelfDualWith τ μ ρ`. -/
theorem isConjugateSelfDualWith_dual_iff {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    [Module.IsReflexive k V] :
    IsConjugateSelfDualWith τ μ⁻¹ ρ.dual ↔ IsConjugateSelfDualWith τ μ ρ := by
  refine ⟨fun h ↦ ?_, IsConjugateSelfDualWith.dual⟩
  have hdd : IsConjugateSelfDualWith τ (μ⁻¹)⁻¹ ρ.dual.dual := h.dual
  rw [show (μ⁻¹)⁻¹ = μ from MonoidHom.ext fun g ↦ inv_inv (μ g)] at hdd
  exact hdd.of_equiv (bidualEquiv ρ).symm

/-- Conjugate stability: if `IsConjugateSelfDualWith τ μ ρ`, then `conjRep τ ρ` satisfies
`IsConjugateSelfDualWith τ (μ.comp τ) (conjRep τ ρ)`. -/
theorem IsConjugateSelfDualWith.of_conjRep {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (hρ : IsConjugateSelfDualWith τ μ ρ) :
    IsConjugateSelfDualWith τ (μ.comp τ) (conjRep τ ρ) := by
  obtain ⟨φ⟩ := hρ
  have h1 : (conjRep τ (conjRep τ ρ)).Equiv (conjRep τ (charTwist μ ρ.dual)) := conjRepEquiv τ φ
  rw [conjRep_charTwist, conjRep_dual] at h1
  exact ⟨h1⟩

/-- Explicit `Representation.Equiv` shifting a conjugate-self-duality isomorphism under
`charTwist χ`: $(\chi \otimes \rho)^\tau \simeq (\mu \cdot (\chi \cdot (\chi \circ \tau))) \otimes
(\chi \otimes \rho)^\vee$. -/
@[expose] def conjSelfDualCharTwistEquiv {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (χ : G →* kˣ) (φ : (conjRep τ ρ).Equiv (charTwist μ ρ.dual)) :
    (conjRep τ (charTwist χ ρ)).Equiv
      (charTwist (μ * (χ * χ.comp τ)) (charTwist χ ρ).dual) := by
  have hEq :
      charTwist (χ.comp τ) (charTwist μ ρ.dual) =
        charTwist (μ * (χ * χ.comp τ)) (charTwist χ ρ).dual := by
    rw [dual_charTwist, charTwist_charTwist, charTwist_charTwist]
    congr 1
    refine MonoidHom.ext fun g ↦ ?_
    change χ (τ g) * μ g = μ g * (χ g * χ (τ g)) * (χ g)⁻¹
    rw [mul_assoc, mul_comm (χ g), mul_inv_cancel_right, mul_comm]
  exact hEq ▸ charTwistEquiv (χ.comp τ) φ

/-- **Character-twist multiplier shift law**: twisting `ρ` by `χ` shifts the multiplier `μ` to
`μ * (χ * χ.comp τ)`. -/
theorem isConjugateSelfDualWith_charTwist {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    (χ : G →* kˣ) :
    IsConjugateSelfDualWith τ (μ * (χ * χ.comp τ)) (charTwist χ ρ) ↔
      IsConjugateSelfDualWith τ μ ρ := by
  refine ⟨fun ⟨ψ⟩ ↦ ?_, fun ⟨φ⟩ ↦ ⟨conjSelfDualCharTwistEquiv χ φ⟩⟩
  have h1 := conjSelfDualCharTwistEquiv χ⁻¹ ψ
  have hmul : (μ * (χ * χ.comp τ)) * (χ⁻¹ * χ⁻¹.comp τ) = μ := by
    have hinv : χ⁻¹ * χ⁻¹.comp τ = (χ * χ.comp τ)⁻¹ := by
      ext g
      simp [mul_comm]
    rw [hinv, show μ * (χ * χ.comp τ) * (χ * χ.comp τ)⁻¹ = μ from
      MonoidHom.ext fun g ↦ mul_inv_cancel_right (μ g) _]
  rw [charTwist_inv_charTwist, hmul] at h1
  exact ⟨h1⟩

/-- **Inverse character-twist multiplier shift law**: twisting `ρ` by `χ⁻¹` shifts `μ` to
`μ * (χ * χ.comp τ)⁻¹`. -/
theorem isConjugateSelfDualWith_charTwist_inv {τ : G →* G} {μ : G →* kˣ}
    {ρ : Representation k G V} (χ : G →* kˣ) :
    IsConjugateSelfDualWith τ (μ * (χ * χ.comp τ)⁻¹) (charTwist χ⁻¹ ρ) ↔
      IsConjugateSelfDualWith τ μ ρ := by
  have h := isConjugateSelfDualWith_charTwist (τ := τ) (μ := μ) (ρ := ρ) χ⁻¹
  have hmul : χ⁻¹ * χ⁻¹.comp τ = (χ * χ.comp τ)⁻¹ := by
    ext g
    simp [mul_comm]
  rw [hmul] at h
  exact h

/-- **Anticyclotomic twist invariance**: if `χ * χ.comp τ = 1`, twisting `ρ` by `χ` preserves
`IsConjugateSelfDualWith τ μ` with the same multiplier `μ`. -/
theorem isConjugateSelfDualWith_charTwist_of_mul_comp_eq_one {τ : G →* G} {μ χ : G →* kˣ}
    {ρ : Representation k G V} (hχ : χ * χ.comp τ = 1) :
    IsConjugateSelfDualWith τ μ (charTwist χ ρ) ↔ IsConjugateSelfDualWith τ μ ρ := by
  have h := isConjugateSelfDualWith_charTwist (τ := τ) (μ := μ) (ρ := ρ) χ
  rw [hχ, show μ * 1 = μ from MonoidHom.ext fun g ↦ mul_one (μ g)] at h
  exact h

/-- Direct-sum stability of `IsConjugateSelfDualWith τ μ`. -/
theorem IsConjugateSelfDualWith.prod {τ : G →* G} {μ : G →* kˣ} {ρ : Representation k G V}
    {σ : Representation k G W} (hρ : IsConjugateSelfDualWith τ μ ρ)
    (hσ : IsConjugateSelfDualWith τ μ σ) :
    IsConjugateSelfDualWith τ μ (ρ.prod σ) := by
  obtain ⟨φ₁⟩ := hρ
  obtain ⟨φ₂⟩ := hσ
  let eProd : ((conjRep τ ρ).prod (conjRep τ σ)).Equiv
      ((charTwist μ ρ.dual).prod (charTwist μ σ.dual)) :=
    Representation.Equiv.mk (φ₁.toLinearEquiv.prodCongr φ₂.toLinearEquiv) fun g ↦
      LinearMap.ext fun ⟨v, w⟩ ↦
        Prod.ext (congr($(φ₁.toIntertwiningMap.isIntertwining' g) v))
          (congr($(φ₂.toIntertwiningMap.isIntertwining' g) w))
  rw [← conjRep_prod, ← charTwist_prod] at eProd
  exact ⟨eProd.trans (charTwistEquiv μ (prodDualEquiv ρ σ))⟩

/-- **Polarized bilinear pairing criterion (CHT §1.1)**: `B : V →ₗ[k] Module.Dual k V` intertwines
`conjRep τ ρ` with `charTwist μ ρ.dual` iff `B (ρ (τ g) v) (ρ g w) = (μ g : k) • B v w`. -/
theorem isIntertwining_conjRep_charTwist_dual_iff (τ : G →* G) (μ : G →* kˣ)
    (ρ : Representation k G V) (B : V →ₗ[k] Module.Dual k V) :
    Representation.IsIntertwiningMap (conjRep τ ρ) (charTwist μ ρ.dual) B ↔
      ∀ (g : G) (v w : V), B (ρ (τ g) v) (ρ g w) = (μ g : k) • B v w := by
  rw [Representation.isIntertwiningMap_iff]
  refine ⟨fun h g v w ↦ ?_, fun h g v ↦ ?_⟩
  · have hgv := congr($(h g v) (ρ g w))
    simpa [Module.Dual.transpose_apply] using hgv
  · ext u
    have hgu := h g v (ρ g⁻¹ u)
    simpa [Module.Dual.transpose_apply] using hgu

/-- Action of a product of group elements on a vector `v : V` under `ρ`. -/
theorem rep_mul_apply (ρ : Representation k G V) (g₁ g₂ : G) (v : V) :
    ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v) :=
  congr($(ρ.map_mul g₁ g₂) v)

/-- Outer conjugation automorphism `h ↦ c * h * c⁻¹` on a normal subgroup `H ◁ GPlus`. -/
@[expose] def outerConjHom (H : Subgroup GPlus) [H.Normal] (c : GPlus) : H →* H :=
  (MulAut.conjNormal (H := H) c).toMonoidHom

/-- Coercion to `GPlus` of `outerConjHom H c h` is `c * h * c⁻¹`. -/
@[simp]
theorem coe_outerConjHom (H : Subgroup GPlus) [H.Normal] (c : GPlus) (h : H) :
    (outerConjHom H c h : GPlus) = c * (h : GPlus) * c⁻¹ := rfl

/-- The $g_0$-transposed bilinear pairing $B^\top_{g_0}(v, w) := B(\rho(g_0) w, v)$. -/
@[expose] def transposedPairing (ρ : Representation k G V) (g₀ : G) (B : V →ₗ[k] Module.Dual k V) :
    V →ₗ[k] Module.Dual k V :=
  LinearMap.flip (B.comp (ρ g₀))

/-- Pointwise evaluation of `transposedPairing`: `transposedPairing ρ g₀ B v w = B (ρ g₀ w) v`. -/
@[simp]
theorem transposedPairing_apply (ρ : Representation k G V) (g₀ : G)
    (B : V →ₗ[k] Module.Dual k V) (v w : V) :
    transposedPairing ρ g₀ B v w = B (ρ g₀ w) v := rfl

/-- **CHT §1.1 Transposed Pairing Symmetry Law**: when `H` is normal in `GPlus`, `c ^ 2 ∈ H` with
`g₀ = ⟨c ^ 2, hc2⟩`, and `B` is $(\tau, \mu)$-polarized for `τ = outerConjHom H c`, the transposed
pairing `transposedPairing ρ g₀ B` is automatically $(\tau, \mu \circ \tau)$-polarized. -/
theorem transposedPairing_equivariant (H : Subgroup GPlus) [H.Normal] (c : GPlus)
    (hc2 : c ^ 2 ∈ H) (μ : H →* kˣ) (ρ : Representation k H V) (B : V →ₗ[k] Module.Dual k V)
    (hB : ∀ (h : H) (v w : V),
      B (ρ (outerConjHom H c h) v) (ρ h w) = (μ h : k) • B v w)
    (h : H) (v w : V) :
    transposedPairing ρ ⟨c ^ 2, hc2⟩ B (ρ (outerConjHom H c h) v) (ρ h w) =
      (μ (outerConjHom H c h) : k) • transposedPairing ρ ⟨c ^ 2, hc2⟩ B v w := by
  simp only [transposedPairing_apply]
  have hcomm :
      (⟨c ^ 2, hc2⟩ : H) * h =
        outerConjHom H c (outerConjHom H c h) * (⟨c ^ 2, hc2⟩ : H) := by
    ext
    simp [sq, mul_assoc]
  have hact :
      ρ ⟨c ^ 2, hc2⟩ (ρ h w) =
        ρ (outerConjHom H c (outerConjHom H c h)) (ρ ⟨c ^ 2, hc2⟩ w) := by
    rw [← rep_mul_apply, hcomm, rep_mul_apply]
  rw [hact, hB (outerConjHom H c h) (ρ ⟨c ^ 2, hc2⟩ w) v]

end ConjugateSelfDual

/-! ### 6. Regular algebraic Hodge–Tate weights, polarization, and CHT §4.1 parity obstruction -/

section PolarizedWeights

/-- A Hodge–Tate weight vector `w : Fin n → ℤ` is **regular algebraic** if `StrictMono w`
($w_0 < w_1 < \dots < w_{n-1}$). -/
@[expose] def IsRegularWeight {n : ℕ} (w : Fin n → ℤ) : Prop :=
  StrictMono w

/-- Definitional unfolding of `IsRegularWeight`. -/
theorem isRegularWeight_def {n : ℕ} (w : Fin n → ℤ) : IsRegularWeight w = StrictMono w := rfl

/-- `IsRegularWeight w` holds if and only if `StrictMono w`. -/
@[simp]
theorem isRegularWeight_iff {n : ℕ} {w : Fin n → ℤ} : IsRegularWeight w ↔ StrictMono w := Iff.rfl

/-- Order-reversing involution `i ↦ n - 1 - i` on `Fin n`, realized as `Fin.revPerm`. -/
@[expose] def revFin (n : ℕ) : Fin n ≃ Fin n :=
  Fin.revPerm

/-- `revFin n` acts as `Fin.rev`. -/
theorem revFin_apply (n : ℕ) (i : Fin n) : revFin n i = i.rev := rfl

/-- Natural-number value of `revFin n i`: `(revFin n i : ℕ) = n - 1 - i`. -/
theorem val_revFin (n : ℕ) (i : Fin n) : (revFin n i : ℕ) = n - 1 - (i : ℕ) := by
  simp only [revFin_apply, Fin.val_rev]
  omega

/-- Integer coordinate sum identity: `(i : ℤ) + (revFin n i : ℤ) = (n : ℤ) - 1`. -/
theorem natCast_add_natCast_revFin (n : ℕ) (i : Fin n) :
    ((i : ℕ) : ℤ) + ((revFin n i : ℕ) : ℤ) = (n : ℤ) - 1 := by
  have hi : (i : ℕ) < n := i.isLt
  rw [val_revFin]
  omega

/-- `revFin n` is an involution: `revFin n (revFin n i) = i`. -/
@[simp]
theorem revFin_revFin (n : ℕ) (i : Fin n) : revFin n (revFin n i) = i :=
  Fin.rev_rev i

/-- `revFin n` is symmetric as an `Equiv`. -/
@[simp]
theorem revFin_symm (n : ℕ) : (revFin n).symm = revFin n := rfl

/-- `revFin n` is involutive. -/
theorem revFin_involutive (n : ℕ) : Function.Involutive (revFin n) :=
  revFin_revFin n

/-- `revFin n` is strictly antitone (`i < j → revFin n j < revFin n i`). -/
theorem revFin_strictAnti (n : ℕ) : StrictAnti (revFin n) :=
  fun _ _ h ↦ Fin.rev_lt_rev.mpr h

/-- **Contragredient Hodge–Tate weight** `(dualWeight w)_i = -w_{n - 1 - i}`. -/
@[expose] def dualWeight {n : ℕ} (w : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ -w (revFin n i)

/-- Definitional unfolding of `dualWeight`. -/
theorem dualWeight_def {n : ℕ} (w : Fin n → ℤ) : dualWeight w = fun i ↦ -w (revFin n i) := rfl

/-- Coordinatewise evaluation of `dualWeight`. -/
@[simp]
theorem dualWeight_apply {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    dualWeight w i = -w (revFin n i) := rfl

/-- **Tate-shifted Hodge–Tate weight** `(shiftWeight k w)_i = w_i + k`. -/
@[expose] def shiftWeight {n : ℕ} (k : ℤ) (w : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ w i + k

/-- Definitional unfolding of `shiftWeight`. -/
theorem shiftWeight_def {n : ℕ} (k : ℤ) (w : Fin n → ℤ) :
    shiftWeight k w = fun i ↦ w i + k := rfl

/-- Coordinatewise evaluation of `shiftWeight`. -/
@[simp]
theorem shiftWeight_apply {n : ℕ} (k : ℤ) (w : Fin n → ℤ) (i : Fin n) :
    shiftWeight k w i = w i + k := rfl

/-- Taking `dualWeight` twice recovers `w`. -/
@[simp]
theorem dualWeight_dualWeight {n : ℕ} (w : Fin n → ℤ) :
    dualWeight (dualWeight w) = w := by
  ext i
  simp

/-- Shifting by `0` leaves `w` unchanged. -/
@[simp]
theorem shiftWeight_zero {n : ℕ} (w : Fin n → ℤ) : shiftWeight 0 w = w := by
  ext i
  simp

/-- Iterated `shiftWeight` adds the integer shifts. -/
@[simp]
theorem shiftWeight_shiftWeight {n : ℕ} (k₁ k₂ : ℤ) (w : Fin n → ℤ) :
    shiftWeight k₁ (shiftWeight k₂ w) = shiftWeight (k₂ + k₁) w := by
  ext i
  simp [add_assoc]

/-- Contragredient of a shifted weight negates the shift. -/
theorem dualWeight_shiftWeight {n : ℕ} (k : ℤ) (w : Fin n → ℤ) :
    dualWeight (shiftWeight k w) = shiftWeight (-k) (dualWeight w) := by
  ext i
  simp [add_comm]

/-- Contragredient preserves regularity (`StrictMono w → StrictMono (dualWeight w)`). -/
theorem IsRegularWeight.dualWeight {n : ℕ} {w : Fin n → ℤ} (hw : IsRegularWeight w) :
    IsRegularWeight (SimilitudeCore.dualWeight w) := by
  intro i j hij
  simp only [dualWeight_apply, neg_lt_neg_iff]
  exact hw (revFin_strictAnti n hij)

/-- `dualWeight w` is regular if and only if `w` is regular. -/
theorem isRegularWeight_dualWeight_iff {n : ℕ} {w : Fin n → ℤ} :
    IsRegularWeight (dualWeight w) ↔ IsRegularWeight w :=
  ⟨fun h ↦ dualWeight_dualWeight w ▸ h.dualWeight, IsRegularWeight.dualWeight⟩

/-- Tate shifting preserves regularity. -/
theorem IsRegularWeight.shiftWeight {n : ℕ} {w : Fin n → ℤ} (hw : IsRegularWeight w) (k : ℤ) :
    IsRegularWeight (SimilitudeCore.shiftWeight k w) := by
  intro i j hij
  simp only [shiftWeight_apply, add_lt_add_iff_right]
  exact hw hij

/-- `shiftWeight k w` is regular if and only if `w` is regular. -/
theorem isRegularWeight_shiftWeight_iff {n : ℕ} {w : Fin n → ℤ} (k : ℤ) :
    IsRegularWeight (shiftWeight k w) ↔ IsRegularWeight w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shiftWeight k⟩
  have h' := h.shiftWeight (-k)
  simpa using h'

/-- Discrete gap bound for regular integer weights: `i ≤ j → (j : ℤ) - (i : ℤ) ≤ w j - w i`. -/
theorem sub_le_sub_of_isRegularWeight {n : ℕ} {w : Fin n → ℤ} (hw : IsRegularWeight w)
    {i j : Fin n} (hij : i ≤ j) :
    ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ w j - w i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    simp
  | succ d ih =>
    have _hjlt : (j : ℕ) < n := j.isLt
    let j' : Fin n := ⟨(i : ℕ) + d, by omega⟩
    have hj'val : (j' : ℕ) = (i : ℕ) + d := rfl
    have hij' : i ≤ j' := Fin.le_def.mpr (by omega)
    have hj'j : j' < j := Fin.lt_def.mpr (by omega)
    have hstep : w j' + 1 ≤ w j := hw hj'j
    have hprev : ((j' : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ w j' - w i := ih hij' hj'val
    have _hjval : ((j : ℕ) : ℤ) = ((j' : ℕ) : ℤ) + 1 := by omega
    linarith

/-- `w : Fin n → ℤ` is **polarized with purity shift** `m : ℤ` if
$w_i + w_{n - 1 - i} = 1 - n + m$ for every `i : Fin n`. -/
@[expose] def IsPolarizedWeight {n : ℕ} (m : ℤ) (w : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, w i + w (revFin n i) = 1 - (n : ℤ) + m

/-- Definitional unfolding of `IsPolarizedWeight`. -/
theorem isPolarizedWeight_def {n : ℕ} (m : ℤ) (w : Fin n → ℤ) :
    IsPolarizedWeight m w = ∀ i : Fin n, w i + w (revFin n i) = 1 - (n : ℤ) + m := rfl

/-- **Contragredient-shift characterization**: `IsPolarizedWeight m w` holds iff
`dualWeight w = shiftWeight ((n : ℤ) - 1 - m) w`. -/
theorem isPolarizedWeight_iff_dualWeight_eq {n : ℕ} {m : ℤ} {w : Fin n → ℤ} :
    IsPolarizedWeight m w ↔ dualWeight w = shiftWeight ((n : ℤ) - 1 - m) w := by
  rw [isPolarizedWeight_def, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    simp only [dualWeight_apply, shiftWeight_apply]
    omega
  · have hi := h i
    simp only [dualWeight_apply, shiftWeight_apply] at hi
    omega

/-- Tate shifting `w` by `k` shifts the polarization purity parameter `m` to `m + 2 * k`. -/
theorem IsPolarizedWeight.shiftWeight {n : ℕ} {m : ℤ} {w : Fin n → ℤ}
    (hw : IsPolarizedWeight m w) (k : ℤ) :
    IsPolarizedWeight (m + 2 * k) (SimilitudeCore.shiftWeight k w) := by
  intro i
  have hi := hw i
  simp only [shiftWeight_apply]
  omega

/-- Contragredient of a polarized weight of parameter `m` has parameter `2 * ((n : ℤ) - 1) - m`. -/
theorem IsPolarizedWeight.dualWeight {n : ℕ} {m : ℤ} {w : Fin n → ℤ}
    (hw : IsPolarizedWeight m w) :
    IsPolarizedWeight (2 * ((n : ℤ) - 1) - m) (SimilitudeCore.dualWeight w) := by
  intro i
  have hi := hw (revFin n i)
  rw [revFin_revFin] at hi
  simp only [dualWeight_apply, revFin_revFin]
  omega

/-- Global determinant Hodge–Tate trace identity: $2 \sum_{i=0}^{n-1} w_i = n (1 - n + m)$. -/
theorem two_mul_sum_of_isPolarizedWeight {n : ℕ} {m : ℤ} {w : Fin n → ℤ}
    (hw : IsPolarizedWeight m w) :
    2 * ∑ i : Fin n, w i = (n : ℤ) * (1 - (n : ℤ) + m) := by
  have hrev : ∑ i : Fin n, w (revFin n i) = ∑ i : Fin n, w i :=
    Equiv.sum_comp (revFin n) w
  have hsum :
      ∑ i : Fin n, (w i + w (revFin n i)) = (n : ℤ) * (1 - (n : ℤ) + m) := by
    trans ∑ _i : Fin n, (1 - (n : ℤ) + m)
    · exact Finset.sum_congr rfl fun i _ ↦ hw i
    · simp
  rw [Finset.sum_add_distrib, hrev] at hsum
  linarith

/-- **Canonical parallel cohomological Hodge–Tate weight**
`stdCohomologicalWeight n : Fin n → ℤ := fun i ↦ (i : ℤ) - ((n : ℤ) - 1)`. -/
@[expose] def stdCohomologicalWeight (n : ℕ) : Fin n → ℤ :=
  fun i ↦ ((i : ℕ) : ℤ) - ((n : ℤ) - 1)

/-- Coordinatewise evaluation of `stdCohomologicalWeight`. -/
@[simp]
theorem stdCohomologicalWeight_apply (n : ℕ) (i : Fin n) :
    stdCohomologicalWeight n i = ((i : ℕ) : ℤ) - ((n : ℤ) - 1) := rfl

/-- `stdCohomologicalWeight n` is unconditionally regular (`IsRegularWeight`) for every `n : ℕ`. -/
theorem isRegularWeight_stdCohomologicalWeight (n : ℕ) :
    IsRegularWeight (stdCohomologicalWeight n) := by
  intro i j hij
  simp only [stdCohomologicalWeight_apply]
  have _hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  omega

/-- `stdCohomologicalWeight n` is unconditionally pure polarized (`IsPolarizedWeight 0`). -/
theorem isPolarizedWeight_zero_stdCohomologicalWeight (n : ℕ) :
    IsPolarizedWeight 0 (stdCohomologicalWeight n) := by
  intro i
  have hsum := natCast_add_natCast_revFin n i
  simp only [stdCohomologicalWeight_apply]
  omega

/-- Regular polarized weight of even rank `2 * r` and arbitrary `m : ℤ`. -/
@[expose] def evenRankPolarizedWeight (r : ℕ) (m : ℤ) : Fin (2 * r) → ℤ :=
  fun i ↦ ((i : ℕ) : ℤ) - (2 * (r : ℤ) - 1) + m / 2 + if (i : ℕ) < r then 0 else m % 2

/-- `evenRankPolarizedWeight r m` is regular (`IsRegularWeight`) for every `r : ℕ` and `m : ℤ`. -/
theorem isRegularWeight_evenRankPolarizedWeight (r : ℕ) (m : ℤ) :
    IsRegularWeight (evenRankPolarizedWeight r m) := by
  intro i j hij
  have _hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  have _hmod : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
  simp only [evenRankPolarizedWeight]
  by_cases hi : (i : ℕ) < r
  · by_cases hj : (j : ℕ) < r
    · simp only [hi, hj, ↓reduceIte]
      omega
    · simp only [hi, hj, ↓reduceIte]
      omega
  · have hj : ¬ ((j : ℕ) < r) := by omega
    simp only [hi, hj, ↓reduceIte]
    omega

/-- `evenRankPolarizedWeight r m` satisfies `IsPolarizedWeight m` for every `r : ℕ` and `m : ℤ`. -/
theorem isPolarizedWeight_evenRankPolarizedWeight (r : ℕ) (m : ℤ) :
    IsPolarizedWeight m (evenRankPolarizedWeight r m) := by
  intro i
  have _hi : (i : ℕ) < 2 * r := i.isLt
  have hrev : (revFin (2 * r) i : ℕ) = 2 * r - 1 - (i : ℕ) := val_revFin (2 * r) i
  have _hdiv : 2 * (m / 2) + m % 2 = m := by omega
  simp only [evenRankPolarizedWeight, hrev]
  by_cases hlt : (i : ℕ) < r
  · have hge : ¬ (2 * r - 1 - (i : ℕ) < r) := by omega
    simp only [hlt, hge, ↓reduceIte]
    omega
  · have hlt' : 2 * r - 1 - (i : ℕ) < r := by omega
    simp only [hlt, hlt', ↓reduceIte]
    omega

/-- Middle index `⟨r, _⟩ : Fin (2 * r + 1)` in odd rank, fixed by `revFin (2 * r + 1)`. -/
@[expose] def oddMidIndex (r : ℕ) : Fin (2 * r + 1) :=
  ⟨r, by omega⟩

/-- `oddMidIndex r` is fixed by `revFin (2 * r + 1)`. -/
@[simp]
theorem revFin_oddMidIndex (r : ℕ) :
    revFin (2 * r + 1) (oddMidIndex r) = oddMidIndex r := by
  ext
  simp only [oddMidIndex, revFin_apply, Fin.val_rev]
  omega

/-- At the middle index `oddMidIndex r` of an odd-rank polarized weight, $2 w_r = m - 2 r$. -/
theorem two_mul_apply_oddMidIndex_of_isPolarizedWeight {r : ℕ} {m : ℤ}
    {w : Fin (2 * r + 1) → ℤ} (hw : IsPolarizedWeight m w) :
    2 * w (oddMidIndex r) = m - 2 * (r : ℤ) := by
  have hmid := hw (oddMidIndex r)
  rw [revFin_oddMidIndex] at hmid
  push_cast at hmid
  omega

/-- **CHT §4.1 Odd-Rank Purity Parity Obstruction Theorem**: if `Odd n` and `IsPolarizedWeight m w`,
then `Even m`. -/
theorem even_of_odd_of_isPolarizedWeight {n : ℕ} {m : ℤ} {w : Fin n → ℤ}
    (hn : Odd n) (hw : IsPolarizedWeight m w) :
    Even m := by
  obtain ⟨r, rfl⟩ := hn
  have hmid := two_mul_apply_oddMidIndex_of_isPolarizedWeight hw
  exact ⟨w (oddMidIndex r) + (r : ℤ), by omega⟩

/-- **Complete existence criterion for regular polarized weights**:
`(∃ w : Fin n → ℤ, IsRegularWeight w ∧ IsPolarizedWeight m w)` holds iff `Odd n → Even m`. -/
theorem exists_regular_polarizedWeight_iff (n : ℕ) (m : ℤ) :
    (∃ w : Fin n → ℤ, IsRegularWeight w ∧ IsPolarizedWeight m w) ↔ (Odd n → Even m) := by
  refine ⟨fun ⟨w, _, hw⟩ hn ↦ even_of_odd_of_isPolarizedWeight hn hw, fun hpar ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
  · rw [← two_mul] at hr
    subst hr
    exact ⟨evenRankPolarizedWeight r m,
      isRegularWeight_evenRankPolarizedWeight r m,
      isPolarizedWeight_evenRankPolarizedWeight r m⟩
  · obtain ⟨k, rfl⟩ := hpar hodd
    have hk : k + k = 0 + 2 * k := by ring
    exact ⟨shiftWeight k (stdCohomologicalWeight n),
      (isRegularWeight_stdCohomologicalWeight n).shiftWeight k,
      hk ▸ (isPolarizedWeight_zero_stdCohomologicalWeight n).shiftWeight k⟩

end PolarizedWeights

/-! ### 1. Abelian Involution Norms, Fixed Subgroups, and Character Ratio Splitting -/

section InvolutionCharRatio

variable {A B M : Type*} [CommGroup A] [CommGroup B] [CommGroup M]

/-- The $\tau$-norm endomorphism $a \mapsto a \cdot \tau(a)$ on a commutative group $A$. -/
@[expose] def involutionNorm (τ : A ≃* A) : A →* A where
  toFun a := a * τ a
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    exact mul_mul_mul_comm a b (τ a) (τ b)

/-- Unfolding formula for `involutionNorm`. -/
lemma involutionNorm_def (τ : A ≃* A) (a : A) : involutionNorm τ a = a * τ a := rfl

@[simp]
lemma involutionNorm_apply (τ : A ≃* A) (a : A) : involutionNorm τ a = a * τ a := rfl

lemma involutionNorm_refl (a : A) : involutionNorm (MulEquiv.refl A) a = a ^ 2 := by
  rw [involutionNorm_apply, MulEquiv.refl_apply, sq]

/-- The subgroup $A^\tau = \{a \in A \mid \tau(a) = a\}$ of elements fixed by $\tau$. -/
@[expose] def involutionFixedSubgroup (τ : A ≃* A) : Subgroup A where
  carrier := {a : A | τ a = a}
  one_mem' := map_one τ
  mul_mem' {a b} ha hb := by
    change τ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' {a} ha := by
    change τ a⁻¹ = a⁻¹
    rw [map_inv, ha]

/-- Unfolding formula for the carrier of `involutionFixedSubgroup`. -/
lemma involutionFixedSubgroup_def (τ : A ≃* A) :
    (involutionFixedSubgroup τ : Set A) = {a : A | τ a = a} := rfl

@[simp]
lemma mem_involutionFixedSubgroup (τ : A ≃* A) (a : A) :
    a ∈ involutionFixedSubgroup τ ↔ τ a = a := Iff.rfl

@[simp]
lemma involutionFixedSubgroup_refl : involutionFixedSubgroup (MulEquiv.refl A) = ⊤ := by
  ext a
  simp

/-- Every $\tau$-norm $a \cdot \tau(a)$ is fixed by $\tau$ when $\tau$ is involutive. -/
theorem tau_involutionNorm {τ : A ≃* A} (hτ : Function.Involutive τ) (a : A) :
    τ (involutionNorm τ a) = involutionNorm τ a := by
  rw [involutionNorm_apply, map_mul, hτ a, mul_comm]

/-- Precomposing `involutionNorm τ` with $\tau$ leaves it invariant when $\tau$ is involutive. -/
theorem involutionNorm_comp_tau {τ : A ≃* A} (hτ : Function.Involutive τ) :
    (involutionNorm τ).comp τ.toMonoidHom = involutionNorm τ := by
  ext a
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, involutionNorm_apply, hτ a, mul_comm]

/-- Pointwise $\tau$-invariance of `involutionNorm`. -/
theorem involutionNorm_tau_apply {τ : A ≃* A} (hτ : Function.Involutive τ) (a : A) :
    involutionNorm τ (τ a) = involutionNorm τ a := by
  simpa using DFunLike.congr_fun (involutionNorm_comp_tau hτ) a

/-- Every $\tau$-norm lies in `involutionFixedSubgroup τ`. -/
theorem involutionNorm_mem_fixed {τ : A ≃* A} (hτ : Function.Involutive τ) (a : A) :
    involutionNorm τ a ∈ involutionFixedSubgroup τ :=
  tau_involutionNorm hτ a

/-- The image of `involutionNorm τ` is contained in `involutionFixedSubgroup τ`. -/
theorem involutionNorm_range_le_fixed {τ : A ≃* A} (hτ : Function.Involutive τ) :
    (involutionNorm τ).range ≤ involutionFixedSubgroup τ := by
  rintro _ ⟨a, rfl⟩
  exact involutionNorm_mem_fixed hτ a

/-- On $\tau$-fixed elements, `involutionNorm τ` reduces to squaring $a \mapsto a^2$. -/
theorem involutionNorm_eq_sq_of_mem_fixed {τ : A ≃* A} {a : A}
    (ha : a ∈ involutionFixedSubgroup τ) : involutionNorm τ a = a ^ 2 := by
  rw [mem_involutionFixedSubgroup] at ha
  rw [involutionNorm_apply, ha, sq]

/-- Every Hilbert-$90$ ratio $a \cdot \tau(a)^{-1}$ lies in the kernel of `involutionNorm τ`. -/
theorem involutionNorm_mul_inv_tau {τ : A ≃* A} (hτ : Function.Involutive τ) (a : A) :
    involutionNorm τ (a * (τ a)⁻¹) = 1 := by
  rw [map_mul, map_inv, involutionNorm_tau_apply hτ a, mul_inv_cancel]

/-- The $\tau$-conjugate character $\psi^\tau = \psi \circ \tau$ of $\psi : A \to M$. -/
@[expose] def conjChar (τ : A ≃* A) (ψ : A →* M) : A →* M := ψ.comp τ.toMonoidHom

/-- Unfolding formula for `conjChar`. -/
lemma conjChar_def (τ : A ≃* A) (ψ : A →* M) : conjChar τ ψ = ψ.comp τ.toMonoidHom := rfl

@[simp]
lemma conjChar_apply (τ : A ≃* A) (ψ : A →* M) (a : A) : conjChar τ ψ a = ψ (τ a) := rfl

@[simp]
lemma conjChar_one (τ : A ≃* A) : conjChar τ (1 : A →* M) = 1 := by
  ext _
  simp

@[simp]
lemma conjChar_mul (τ : A ≃* A) (ψ₁ ψ₂ : A →* M) :
    conjChar τ (ψ₁ * ψ₂) = conjChar τ ψ₁ * conjChar τ ψ₂ := by
  ext a
  simp

@[simp]
lemma conjChar_inv (τ : A ≃* A) (ψ : A →* M) : conjChar τ ψ⁻¹ = (conjChar τ ψ)⁻¹ := by
  ext a
  simp

@[simp]
lemma conjChar_refl (ψ : A →* M) : conjChar (MulEquiv.refl A) ψ = ψ := by
  ext a
  rfl

/-- Applying `conjChar τ` twice is the identity when $\tau$ is involutive. -/
theorem conjChar_conjChar {τ : A ≃* A} (hτ : Function.Involutive τ) (ψ : A →* M) :
    conjChar τ (conjChar τ ψ) = ψ := by
  ext a
  simp [hτ a]

/-- The similitude character ratio $\psi / \psi^\tau : a \mapsto \psi(a)\,\psi(\tau(a))^{-1}$. -/
@[expose] def charRatio (τ : A ≃* A) (ψ : A →* M) : A →* M := ψ * (conjChar τ ψ)⁻¹

/-- Unfolding formula for `charRatio`. -/
lemma charRatio_def (τ : A ≃* A) (ψ : A →* M) : charRatio τ ψ = ψ * (conjChar τ ψ)⁻¹ := rfl

@[simp]
lemma charRatio_apply (τ : A ≃* A) (ψ : A →* M) (a : A) :
    charRatio τ ψ a = ψ a * (ψ (τ a))⁻¹ := rfl

@[simp]
lemma charRatio_one (τ : A ≃* A) : charRatio τ (1 : A →* M) = 1 := by
  ext a
  simp

lemma charRatio_mul (τ : A ≃* A) (ψ₁ ψ₂ : A →* M) :
    charRatio τ (ψ₁ * ψ₂) = charRatio τ ψ₁ * charRatio τ ψ₂ := by
  ext a
  simp only [charRatio_apply, MonoidHom.mul_apply, mul_inv]
  exact mul_mul_mul_comm (ψ₁ a) (ψ₂ a) (ψ₁ (τ a))⁻¹ (ψ₂ (τ a))⁻¹

lemma charRatio_inv (τ : A ≃* A) (ψ : A →* M) : charRatio τ ψ⁻¹ = (charRatio τ ψ)⁻¹ := by
  ext a
  simp only [charRatio_apply, MonoidHom.inv_apply, inv_inv, mul_inv]

@[simp]
lemma charRatio_refl (ψ : A →* M) : charRatio (MulEquiv.refl A) ψ = 1 := by
  ext a
  simp

/-- Reconstructing $\psi$ from `charRatio τ ψ` and `conjChar τ ψ`. -/
theorem charRatio_mul_conjChar (τ : A ≃* A) (ψ : A →* M) :
    charRatio τ ψ * conjChar τ ψ = ψ := by
  rw [charRatio_def, inv_mul_cancel_right]

/-- Conjugating `charRatio τ ψ` inverts it when $\tau$ is involutive. -/
theorem conjChar_charRatio {τ : A ≃* A} (hτ : Function.Involutive τ) (ψ : A →* M) :
    conjChar τ (charRatio τ ψ) = (charRatio τ ψ)⁻¹ := by
  ext a
  simp only [conjChar_apply, charRatio_apply, hτ a, MonoidHom.inv_apply, mul_inv, inv_inv, mul_comm]

/-- A character has trivial `charRatio` if and only if it is $\tau$-invariant. -/
theorem charRatio_eq_one_iff (τ : A ≃* A) (ψ : A →* M) :
    charRatio τ ψ = 1 ↔ conjChar τ ψ = ψ := by
  rw [charRatio_def, mul_inv_eq_one, eq_comm]

/-- Two characters have equal `charRatio` iff $\psi_1 \psi_2^{-1}$ equals its $\tau$-conjugate. -/
theorem charRatio_eq_charRatio_iff_conjChar (τ : A ≃* A) (ψ₁ ψ₂ : A →* M) :
    charRatio τ ψ₁ = charRatio τ ψ₂ ↔ conjChar τ (ψ₁ * ψ₂⁻¹) = ψ₁ * ψ₂⁻¹ := by
  rw [← charRatio_eq_one_iff, charRatio_mul, charRatio_inv, mul_inv_eq_one]

/-- Uniqueness of character ratio splittings up to pointwise $\tau$-invariant characters. -/
theorem charRatio_eq_charRatio_iff (τ : A ≃* A) (ψ₁ ψ₂ : A →* M) :
    charRatio τ ψ₁ = charRatio τ ψ₂ ↔ ∀ a : A, (ψ₁ * ψ₂⁻¹) (τ a) = (ψ₁ * ψ₂⁻¹) a := by
  rw [charRatio_eq_charRatio_iff_conjChar, DFunLike.ext_iff]
  rfl

/-- Predicate that a character $\mu : A \to M$ vanishes on all $\tau$-norms $a \cdot \tau(a)$. -/
@[expose] def IsNormTrivialChar (τ : A ≃* A) (μ : A →* M) : Prop := ∀ a : A, μ (a * τ a) = 1

/-- Unfolding equivalence for `IsNormTrivialChar`. -/
lemma isNormTrivialChar_def (τ : A ≃* A) (μ : A →* M) :
    IsNormTrivialChar τ μ ↔ ∀ a : A, μ (a * τ a) = 1 := Iff.rfl

/-- `IsNormTrivialChar τ μ` is equivalent to `μ.comp (involutionNorm τ) = 1`. -/
theorem isNormTrivialChar_iff_comp_involutionNorm (τ : A ≃* A) (μ : A →* M) :
    IsNormTrivialChar τ μ ↔ μ.comp (involutionNorm τ) = 1 := by
  rw [isNormTrivialChar_def, DFunLike.ext_iff]
  rfl

/-- `IsNormTrivialChar τ μ` is equivalent to conjugate inversion $\mu^\tau = \mu^{-1}$. -/
theorem isNormTrivialChar_iff_conjChar_eq_inv (τ : A ≃* A) (μ : A →* M) :
    IsNormTrivialChar τ μ ↔ conjChar τ μ = μ⁻¹ := by
  rw [isNormTrivialChar_def, DFunLike.ext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [map_mul, conjChar_apply, MonoidHom.inv_apply, mul_eq_one_iff_inv_eq, eq_comm]

theorem isNormTrivialChar_one (τ : A ≃* A) : IsNormTrivialChar τ (1 : A →* M) := fun _ ↦ rfl

theorem IsNormTrivialChar.mul {τ : A ≃* A} {μ₁ μ₂ : A →* M}
    (h₁ : IsNormTrivialChar τ μ₁) (h₂ : IsNormTrivialChar τ μ₂) :
    IsNormTrivialChar τ (μ₁ * μ₂) := by
  intro a
  rw [MonoidHom.mul_apply, h₁ a, h₂ a, mul_one]

theorem IsNormTrivialChar.inv {τ : A ≃* A} {μ : A →* M} (h : IsNormTrivialChar τ μ) :
    IsNormTrivialChar τ μ⁻¹ := by
  intro a
  rw [MonoidHom.inv_apply, h a, inv_one]

/-- Every norm-trivial character restricts to $2$-torsion ($\mu(a)^2 = 1$) on $\tau$-fixed
elements, isolating the quadratic local sign obstruction of Clozel--Harris--Taylor §4.1. -/
theorem IsNormTrivialChar.sq_eq_one_of_fixed {τ : A ≃* A} {μ : A →* M}
    (h : IsNormTrivialChar τ μ) {a : A} (ha : τ a = a) : μ a ^ 2 = 1 := by
  have hnorm := h a
  rw [ha, map_mul, ← sq] at hnorm
  exact hnorm

/-- Predicate that $\mu : A \to M$ is trivial on the $\tau$-fixed subgroup $A^\tau$. -/
@[expose] def IsFixedTrivialChar (τ : A ≃* A) (μ : A →* M) : Prop := ∀ a : A, τ a = a → μ a = 1

/-- Unfolding equivalence for `IsFixedTrivialChar`. -/
lemma isFixedTrivialChar_def (τ : A ≃* A) (μ : A →* M) :
    IsFixedTrivialChar τ μ ↔ ∀ a : A, τ a = a → μ a = 1 := Iff.rfl

/-- `IsFixedTrivialChar τ μ` holds if and only if `involutionFixedSubgroup τ ≤ μ.ker`. -/
theorem isFixedTrivialChar_iff_fixedSubgroup_le_ker (τ : A ≃* A) (μ : A →* M) :
    IsFixedTrivialChar τ μ ↔ involutionFixedSubgroup τ ≤ μ.ker := Iff.rfl

theorem isFixedTrivialChar_one (τ : A ≃* A) : IsFixedTrivialChar τ (1 : A →* M) := fun _ _ ↦ rfl

theorem IsFixedTrivialChar.mul {τ : A ≃* A} {μ₁ μ₂ : A →* M}
    (h₁ : IsFixedTrivialChar τ μ₁) (h₂ : IsFixedTrivialChar τ μ₂) :
    IsFixedTrivialChar τ (μ₁ * μ₂) := by
  intro a ha
  rw [MonoidHom.mul_apply, h₁ a ha, h₂ a ha, mul_one]

theorem IsFixedTrivialChar.inv {τ : A ≃* A} {μ : A →* M} (h : IsFixedTrivialChar τ μ) :
    IsFixedTrivialChar τ μ⁻¹ := by
  intro a ha
  rw [MonoidHom.inv_apply, h a ha, inv_one]

/-- Predicate that $\mu : A \to M$ splits as $\mu = \psi / \psi^\tau$ for some character $\psi$. -/
@[expose] def AdmitsRatioSplitting (τ : A ≃* A) (μ : A →* M) : Prop :=
  ∃ ψ : A →* M, charRatio τ ψ = μ

/-- Unfolding equivalence for `AdmitsRatioSplitting`. -/
lemma admitsRatioSplitting_def (τ : A ≃* A) (μ : A →* M) :
    AdmitsRatioSplitting τ μ ↔ ∃ ψ : A →* M, charRatio τ ψ = μ := Iff.rfl

theorem admitsRatioSplitting_one (τ : A ≃* A) : AdmitsRatioSplitting τ (1 : A →* M) :=
  ⟨1, charRatio_one τ⟩

theorem AdmitsRatioSplitting.mul {τ : A ≃* A} {μ₁ μ₂ : A →* M}
    (h₁ : AdmitsRatioSplitting τ μ₁) (h₂ : AdmitsRatioSplitting τ μ₂) :
    AdmitsRatioSplitting τ (μ₁ * μ₂) := by
  rcases h₁ with ⟨ψ₁, rfl⟩
  rcases h₂ with ⟨ψ₂, rfl⟩
  exact ⟨ψ₁ * ψ₂, charRatio_mul τ ψ₁ ψ₂⟩

theorem AdmitsRatioSplitting.inv {τ : A ≃* A} {μ : A →* M} (h : AdmitsRatioSplitting τ μ) :
    AdmitsRatioSplitting τ μ⁻¹ := by
  rcases h with ⟨ψ, rfl⟩
  exact ⟨ψ⁻¹, charRatio_inv τ ψ⟩

/-- Every ratio character `charRatio τ ψ` vanishes on all $\tau$-fixed elements. -/
theorem isFixedTrivialChar_charRatio (τ : A ≃* A) (ψ : A →* M) :
    IsFixedTrivialChar τ (charRatio τ ψ) := by
  intro a ha
  rw [charRatio_apply, ha, mul_inv_cancel]

/-- Every ratio character `charRatio τ ψ` is norm-trivial when $\tau$ is involutive. -/
theorem isNormTrivialChar_charRatio {τ : A ≃* A} (hτ : Function.Involutive τ) (ψ : A →* M) :
    IsNormTrivialChar τ (charRatio τ ψ) := by
  rw [isNormTrivialChar_iff_conjChar_eq_inv]
  exact conjChar_charRatio hτ ψ

/-- Any character admitting a ratio splitting $\mu = \psi / \psi^\tau$ is trivial on $A^\tau$. -/
theorem AdmitsRatioSplitting.isFixedTrivialChar {τ : A ≃* A} {μ : A →* M}
    (h : AdmitsRatioSplitting τ μ) : IsFixedTrivialChar τ μ := by
  rcases h with ⟨ψ, rfl⟩
  exact isFixedTrivialChar_charRatio τ ψ

/-- Any character trivial on $A^\tau$ is norm-trivial when $\tau$ is involutive. -/
theorem IsFixedTrivialChar.isNormTrivialChar {τ : A ≃* A} {μ : A →* M}
    (hτ : Function.Involutive τ) (h : IsFixedTrivialChar τ μ) : IsNormTrivialChar τ μ := by
  intro a
  exact h (a * τ a) (tau_involutionNorm hτ a)

/-- Any character admitting a ratio splitting is norm-trivial when $\tau$ is involutive. -/
theorem AdmitsRatioSplitting.isNormTrivialChar {τ : A ≃* A} {μ : A →* M}
    (hτ : Function.Involutive τ) (h : AdmitsRatioSplitting τ μ) : IsNormTrivialChar τ μ :=
  h.isFixedTrivialChar.isNormTrivialChar hτ

end InvolutionCharRatio

end SimilitudeCore

namespace ConjugateDual
export SimilitudeCore (
  conjRep
  conjRep_def
  conjRep_apply
  conjRep_apply_apply
  conjRep_comp
  conjRep_id
  conjRep_trivial
  conjRep_conjRep_of_involutive
  conjRep_mulEquiv_conjRep_of_involutive
  conjRep_symm_conjRep
  conjRep_conjRep_symm
  conjRepIntertwiningMap
  toLinearMap_conjRepIntertwiningMap
  conjRepIntertwiningMap_apply
  conjRepEquiv
  conjRepEquiv_apply
  toLinearEquiv_conjRepEquiv
  conjRepEquiv_symm
  conjRepEquiv_trans
  conjRep_prod
  conjRep_linHom
  conjRep_dual
  conjRepDualEquiv
  conjRepDualEquiv_apply
  charTwist
  charTwist_apply
  charTwist_apply_apply
  charTwist_one
  charTwist_mul
  charTwist_charTwist
  charTwist_inv_charTwist
  charTwist_charTwist_inv
  conjRep_charTwist
  charTwist_prod
  charTwistIntertwiningMap
  charTwistEquiv
  charTwistEquiv_apply
  charTwistEquiv_symm
  dualEquiv
  dualEquiv_apply
  bidualIntertwiningMap
  bidualEquiv
  bidualEquiv_apply
  dual_charTwist
  dualCharTwistEquiv
  dualCharTwistEquiv_apply
  prodDualEquiv
  IsConjugateSelfDualWith
  isConjugateSelfDualWith_def
  isConjugateSelfDualWith_iff
  conjSelfDualEquivOfEquiv
  isConjugateSelfDualWith_iff_of_equiv
  isConjugateSelfDualWith_dual_iff
  conjSelfDualCharTwistEquiv
  isConjugateSelfDualWith_charTwist
  isConjugateSelfDualWith_charTwist_inv
  isConjugateSelfDualWith_charTwist_of_mul_comp_eq_one
  isIntertwining_conjRep_charTwist_dual_iff
  transposedPairing
  transposedPairing_apply
  transposedPairing_equivariant
  IsRegularWeight
  isRegularWeight_def
  isRegularWeight_iff
  revFin
  revFin_apply
  val_revFin
  natCast_add_natCast_revFin
  revFin_revFin
  revFin_symm
  revFin_involutive
  revFin_strictAnti
  dualWeight
  dualWeight_def
  dualWeight_apply
  shiftWeight
  shiftWeight_def
  shiftWeight_apply
  dualWeight_dualWeight
  shiftWeight_zero
  shiftWeight_shiftWeight
  dualWeight_shiftWeight
  isRegularWeight_dualWeight_iff
  isRegularWeight_shiftWeight_iff
  sub_le_sub_of_isRegularWeight
  IsPolarizedWeight
  isPolarizedWeight_def
  isPolarizedWeight_iff_dualWeight_eq
  two_mul_sum_of_isPolarizedWeight
  stdCohomologicalWeight
  stdCohomologicalWeight_apply
  isRegularWeight_stdCohomologicalWeight
  isPolarizedWeight_zero_stdCohomologicalWeight
  evenRankPolarizedWeight
  isRegularWeight_evenRankPolarizedWeight
  isPolarizedWeight_evenRankPolarizedWeight
  oddMidIndex
  revFin_oddMidIndex
  two_mul_apply_oddMidIndex_of_isPolarizedWeight
  even_of_odd_of_isPolarizedWeight
  exists_regular_polarizedWeight_iff
  rep_mul_apply
  outerConjHom
  coe_outerConjHom
)
end ConjugateDual

namespace SimilitudeTwist
export SimilitudeCore (
  involutionNorm
  involutionNorm_def
  involutionNorm_apply
  involutionNorm_refl
  involutionFixedSubgroup
  involutionFixedSubgroup_def
  mem_involutionFixedSubgroup
  involutionFixedSubgroup_refl
  tau_involutionNorm
  involutionNorm_comp_tau
  involutionNorm_tau_apply
  involutionNorm_mem_fixed
  involutionNorm_range_le_fixed
  involutionNorm_eq_sq_of_mem_fixed
  involutionNorm_mul_inv_tau
  conjChar
  conjChar_def
  conjChar_apply
  conjChar_one
  conjChar_mul
  conjChar_inv
  conjChar_refl
  conjChar_conjChar
  charRatio
  charRatio_def
  charRatio_apply
  charRatio_one
  charRatio_mul
  charRatio_inv
  charRatio_refl
  charRatio_mul_conjChar
  conjChar_charRatio
  charRatio_eq_one_iff
  charRatio_eq_charRatio_iff_conjChar
  charRatio_eq_charRatio_iff
  IsNormTrivialChar
  isNormTrivialChar_def
  isNormTrivialChar_iff_comp_involutionNorm
  isNormTrivialChar_iff_conjChar_eq_inv
  isNormTrivialChar_one
  IsFixedTrivialChar
  isFixedTrivialChar_def
  isFixedTrivialChar_iff_fixedSubgroup_le_ker
  isFixedTrivialChar_one
  AdmitsRatioSplitting
  admitsRatioSplitting_def
  admitsRatioSplitting_one
  isFixedTrivialChar_charRatio
  isNormTrivialChar_charRatio
)
end SimilitudeTwist

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
