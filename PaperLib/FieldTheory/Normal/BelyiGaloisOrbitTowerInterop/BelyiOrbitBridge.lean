module

public import PaperLib.FieldTheory.IntermediateField.DegBoundedTower
public import TauCeti.Algebra.Polynomial.Belyi
public import TauCeti.FieldTheory.FunctionField.Belyi.FiniteDescent
public import TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.Bundled

import PaperLib.FieldTheory.Galois.Compositum
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.FieldTheory.FunctionField.Belyi.Embeddings
import TauCeti.FieldTheory.FunctionField.Belyi.Invariants
import TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.FieldOfModuli
import TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.GaloisAction
import TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.Model
import TauCeti.FieldTheory.FunctionField.Belyi.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.Normal.Closure

/-!
# Algebraic Belyi Galois Orbits, Fields of Moduli, Normal Closures, and Degree-Bounded Towers

This module bridges Tau Ceti's Galois action on algebraic Belyi pairs
(`TauCeti.FieldTheory.FunctionField.Belyi.GaloisAction`,
`TauCeti.FieldTheory.FunctionField.Belyi.FieldOfModuli`,
`TauCeti.FieldTheory.FunctionField.Belyi.FiniteDescent`,
`TauCeti.FieldTheory.FunctionField.Belyi.Polynomial.Bundled`) with degree-bounded intermediate
field towers (`PaperLib.FieldTheory.IntermediateField.DegBoundedTower`):

1. **Functoriality of conjugation**: identity, composition, inverse, evaluation
   (`conjAlgEquiv_symm_conjRingEquiv`), and naturality identities for `conjAlgHom`, `conjAlgEquiv`,
   `conjCurveAlgEquiv`, `conjRefl`, and `conjTrans`.
2. **Galois `MulAction` and `IsoClass` bridges**: lift compatibility (`isoClass_smul_lift`),
   injectivity and bijectivity of `IsoClass.conj`, general `MulAction G (IsoClass k)` compatibility
   (`belyiConj_mulAction_isoClass`), equivariance under intertwined group actions and field
   isomorphisms, stabilizer conjugation (`stabilizer_isoClass_smul`), and invariance of
   `trueOrbitSize` under arbitrary field isomorphisms.
3. **Invariance of ramification indices, relative degrees, and local data**: invariance under
   `conjRingEquiv`, `conjAlgEquiv` (`ramificationIdx_conjAlgEquiv`, `relativeDegree_conjAlgEquiv`),
   and their composition (`ramificationIdx_conjRingEquiv_map_conjAlgEquiv`,
   `relativeDegree_conjRingEquiv_map_conjAlgEquiv`), together with local-data and degree invariance.
4. **Degree-bounded tower composita and normal closures**: symmetric compositum stability and
   transitivity, finite-dimensional degree-boundedness criteria, and preservation of
   `IsDegBoundedTower` and `IsDegBoundedSolvable` under normal closures.
5. **Belyi stabilizers, fields of moduli, and normal-closure towers**: identification of the
   fixing subgroup of the normal closure of the field of moduli as the intersection of conjugate
   orbit stabilizers, normality, factorial degree divisibility by `(c.trueOrbitSize)!`,
   degree-bounded tower bounds for the field of moduli, the curve field of moduli, and their
   normal closures, prime-divisor orbit bounds for fields of definition (both towers and
   degree-bounded solvable fields), and a bundled orbit/stabilizer/tower package.
6. **Non-vacuity witnesses**: concrete positive and negative witnesses via the cubic Belyi
   polynomial `B_{2,1}`, the cubic power map `y ^ 3 = t`, and the normal closure of `ℚ(2^{1/3})`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Polynomial IntermediateField TauCeti

namespace FieldTheory.BelyiQuinticTowerInterop

/-! ### 1. Functoriality of conjugation -/

section ConjugationFunctoriality

universe u

variable {k k' k'' : Type u} [Field k] [CharZero k] [Field k'] [CharZero k'] [Field k'']
  [CharZero k'']

/-- Conjugation of morphisms of algebraic Belyi pairs sends the identity to the identity. -/
theorem conjAlgHom_id (σ : k ≃+* k') (X : AlgebraicBelyiPair k) :
    AlgebraicBelyiPair.conjAlgHom σ (AlgHom.id (RatFunc k) X) =
      AlgHom.id (RatFunc k') (X.conj σ) := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Conjugation of morphisms of algebraic Belyi pairs respects composition. -/
theorem conjAlgHom_comp (σ : k ≃+* k') {X Y Z : AlgebraicBelyiPair k}
    (g : Y →ₐ[RatFunc k] Z) (f : X →ₐ[RatFunc k] Y) :
    AlgebraicBelyiPair.conjAlgHom σ (g.comp f) =
      (AlgebraicBelyiPair.conjAlgHom σ g).comp (AlgebraicBelyiPair.conjAlgHom σ f) := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Conjugation of isomorphisms of algebraic Belyi pairs sends `AlgEquiv.refl` to
`AlgEquiv.refl`. -/
theorem conjAlgEquiv_refl (σ : k ≃+* k') (X : AlgebraicBelyiPair k) :
    AlgebraicBelyiPair.conjAlgEquiv σ (AlgEquiv.refl : X ≃ₐ[RatFunc k] X) = AlgEquiv.refl := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Conjugation of isomorphisms of algebraic Belyi pairs commutes with `.symm`. -/
theorem conjAlgEquiv_symm (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k} (e : X ≃ₐ[RatFunc k] Y) :
    AlgebraicBelyiPair.conjAlgEquiv σ e.symm = (AlgebraicBelyiPair.conjAlgEquiv σ e).symm := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ Y).surjective y
  symm
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- Conjugation of isomorphisms of algebraic Belyi pairs respects `.trans`. -/
theorem belyiConjAlgEquiv_comp_simp (σ : k ≃+* k') {X Y Z : AlgebraicBelyiPair k}
    (e₁ : X ≃ₐ[RatFunc k] Y) (e₂ : Y ≃ₐ[RatFunc k] Z) :
    AlgebraicBelyiPair.conjAlgEquiv σ (e₁.trans e₂) =
      (AlgebraicBelyiPair.conjAlgEquiv σ e₁).trans (AlgebraicBelyiPair.conjAlgEquiv σ e₂) := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Evaluating `(conjAlgEquiv σ e).symm` at `conjRingEquiv σ Y y` recovers
`conjRingEquiv σ X (e.symm y)`. -/
theorem conjAlgEquiv_symm_conjRingEquiv (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) (y : Y) :
    (AlgebraicBelyiPair.conjAlgEquiv σ e).symm (AlgebraicBelyiPair.conjRingEquiv σ Y y) =
      AlgebraicBelyiPair.conjRingEquiv σ X (e.symm y) := by
  rw [← conjAlgEquiv_symm, AlgebraicBelyiPair.conjAlgEquiv_conjRingEquiv]

/-- Conjugation of curve isomorphisms over constants sends `AlgEquiv.refl` to `AlgEquiv.refl`. -/
theorem conjCurveAlgEquiv_refl (σ : k ≃+* k') (X : AlgebraicBelyiPair k) :
    AlgebraicBelyiPair.conjCurveAlgEquiv σ (AlgEquiv.refl : X ≃ₐ[k] X) = AlgEquiv.refl := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Conjugation of curve isomorphisms over constants commutes with `.symm`. -/
theorem conjCurveAlgEquiv_symm (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k} (e : X ≃ₐ[k] Y) :
    AlgebraicBelyiPair.conjCurveAlgEquiv σ e.symm =
      (AlgebraicBelyiPair.conjCurveAlgEquiv σ e).symm := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ Y).surjective y
  symm
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- Conjugation of curve isomorphisms over constants respects `.trans`. -/
theorem conjCurveAlgEquiv_trans (σ : k ≃+* k') {X Y Z : AlgebraicBelyiPair k}
    (e₁ : X ≃ₐ[k] Y) (e₂ : Y ≃ₐ[k] Z) :
    AlgebraicBelyiPair.conjCurveAlgEquiv σ (e₁.trans e₂) =
      (AlgebraicBelyiPair.conjCurveAlgEquiv σ e₁).trans
        (AlgebraicBelyiPair.conjCurveAlgEquiv σ e₂) := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective y
  simp

/-- Naturality of `conjTrans` with respect to `conjAlgHom`. -/
theorem conjAlgHom_conjTrans (σ : k ≃+* k') (τ : k' ≃+* k'') {X Y : AlgebraicBelyiPair k}
    (f : X →ₐ[RatFunc k] Y) :
    (AlgebraicBelyiPair.conjTrans σ Y τ).toAlgHom.comp
        (AlgebraicBelyiPair.conjAlgHom τ (AlgebraicBelyiPair.conjAlgHom σ f)) =
      (AlgebraicBelyiPair.conjAlgHom (σ.trans τ) f).comp
        (AlgebraicBelyiPair.conjTrans σ X τ).toAlgHom := by
  ext y
  obtain ⟨x', rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv τ (X.conj σ)).surjective y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective x'
  simp

/-- Naturality of `conjTrans` with respect to `conjAlgEquiv`. -/
theorem conjAlgEquiv_conjTrans (σ : k ≃+* k') (τ : k' ≃+* k'') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) :
    (AlgebraicBelyiPair.conjAlgEquiv τ (AlgebraicBelyiPair.conjAlgEquiv σ e)).trans
        (AlgebraicBelyiPair.conjTrans σ Y τ) =
      (AlgebraicBelyiPair.conjTrans σ X τ).trans
        (AlgebraicBelyiPair.conjAlgEquiv (σ.trans τ) e) := by
  ext y
  obtain ⟨x', rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv τ (X.conj σ)).surjective y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv σ X).surjective x'
  simp

/-- Naturality of `conjRefl` with respect to `conjAlgEquiv`. -/
theorem conjAlgEquiv_conjRefl {X Y : AlgebraicBelyiPair k} (e : X ≃ₐ[RatFunc k] Y) :
    (AlgebraicBelyiPair.conjAlgEquiv (RingEquiv.refl k) e).trans
        (AlgebraicBelyiPair.conjRefl Y) =
      (AlgebraicBelyiPair.conjRefl X).trans e := by
  ext y
  obtain ⟨x, rfl⟩ := (AlgebraicBelyiPair.conjRingEquiv (RingEquiv.refl k) X).surjective y
  simp

end ConjugationFunctoriality

/-! ### 2. Galois `MulAction` and `IsoClass` bridge -/

section IsoClassAction

universe u

variable {k k' : Type u} [Field k] [CharZero k] [Field k'] [CharZero k']

/-- Lifting an isomorphism-invariant function on conjugates agrees with lifting along
`IsoClass.conj`. -/
theorem isoClass_conj_lift {α : Sort*} (f : AlgebraicBelyiPair k' → α)
    (hf : ∀ X Y : AlgebraicBelyiPair k', (X ≃ₐ[RatFunc k'] Y) → f X = f Y)
    (σ : k ≃+* k') (c : AlgebraicBelyiPair.IsoClass k) :
    AlgebraicBelyiPair.IsoClass.lift f hf (c.conj σ) =
      AlgebraicBelyiPair.IsoClass.lift (fun X ↦ f (X.conj σ))
        (fun _ _ e ↦ hf _ _ (AlgebraicBelyiPair.conjAlgEquiv σ e)) c := by
  induction c using AlgebraicBelyiPair.IsoClass.ind with
  | h X => simp

/-- Lifting an isomorphism-invariant function along `g • c` equals lifting the conjugated
pair function on `c`. -/
theorem isoClass_smul_lift {G : Type*} [Group G] [MulSemiringAction G k] {α : Sort*}
    (f : AlgebraicBelyiPair k → α)
    (hf : ∀ X Y : AlgebraicBelyiPair k, (X ≃ₐ[RatFunc k] Y) → f X = f Y)
    (g : G) (c : AlgebraicBelyiPair.IsoClass k) :
    AlgebraicBelyiPair.IsoClass.lift f hf (g • c) =
      AlgebraicBelyiPair.IsoClass.lift
        (fun X ↦ f (X.conj (MulSemiringAction.toRingEquiv G k g)))
        (fun _ _ e ↦ hf _ _
          (AlgebraicBelyiPair.conjAlgEquiv (MulSemiringAction.toRingEquiv G k g) e)) c := by
  rw [AlgebraicBelyiPair.IsoClass.smul_def, isoClass_conj_lift]

/-- Conjugation of isomorphism classes along `σ : k ≃+* k'` satisfies
`c.conj σ = c' ↔ c = c'.conj σ.symm`. -/
theorem isoClass_conj_eq_iff (σ : k ≃+* k') (c : AlgebraicBelyiPair.IsoClass k)
    (c' : AlgebraicBelyiPair.IsoClass k') :
    c.conj σ = c' ↔ c = c'.conj σ.symm := by
  constructor
  · rintro rfl
    rw [AlgebraicBelyiPair.IsoClass.conj_conj, RingEquiv.self_trans_symm,
      AlgebraicBelyiPair.IsoClass.conj_refl]
  · rintro rfl
    rw [AlgebraicBelyiPair.IsoClass.conj_conj, RingEquiv.symm_trans_self,
      AlgebraicBelyiPair.IsoClass.conj_refl]

/-- Conjugation of isomorphism classes along `σ : k ≃+* k'` is injective. -/
theorem isoClass_conj_injective (σ : k ≃+* k') :
    Function.Injective (AlgebraicBelyiPair.IsoClass.conj σ) := by
  intro c₁ c₂ h
  have h' := congrArg (fun d : AlgebraicBelyiPair.IsoClass k' ↦ d.conj σ.symm) h
  simpa only [AlgebraicBelyiPair.IsoClass.conj_conj, RingEquiv.self_trans_symm,
    AlgebraicBelyiPair.IsoClass.conj_refl] using h'

/-- Conjugation of isomorphism classes along `σ : k ≃+* k'` is bijective. -/
theorem isoClass_conj_bijective (σ : k ≃+* k') :
    Function.Bijective (AlgebraicBelyiPair.IsoClass.conj σ) :=
  Function.bijective_iff_has_inverse.mpr ⟨AlgebraicBelyiPair.IsoClass.conj σ.symm,
    fun c ↦ by
      rw [AlgebraicBelyiPair.IsoClass.conj_conj, RingEquiv.self_trans_symm,
        AlgebraicBelyiPair.IsoClass.conj_refl],
    fun c' ↦ by
      rw [AlgebraicBelyiPair.IsoClass.conj_conj, RingEquiv.symm_trans_self,
        AlgebraicBelyiPair.IsoClass.conj_refl]⟩

/-- The Galois group action on `IsoClass k` is injective on each fixed group element. -/
theorem isoClass_smul_eq_smul_iff {G : Type*} [Group G] [MulSemiringAction G k]
    (g : G) (c₁ c₂ : AlgebraicBelyiPair.IsoClass k) :
    g • c₁ = g • c₂ ↔ c₁ = c₂ :=
  smul_left_cancel_iff g

/-- General `MulAction G (IsoClass k)` compatibility on representatives: `g • [X] = [Y]` iff
`X` conjugated by `g` is isomorphic to `Y` over `k(t)`. -/
theorem belyiConj_mulAction_isoClass {G : Type*} [Group G] [MulSemiringAction G k]
    (g : G) (X Y : AlgebraicBelyiPair k) :
    g • AlgebraicBelyiPair.IsoClass.mk X = AlgebraicBelyiPair.IsoClass.mk Y ↔
      Nonempty (X.conj (MulSemiringAction.toRingEquiv G k g) ≃ₐ[RatFunc k] Y) := by
  rw [AlgebraicBelyiPair.IsoClass.smul_mk, AlgebraicBelyiPair.IsoClass.mk_eq_mk_iff]

/-- Equivariance of `IsoClass.conj` under an intertwined map `φ : G → H` and field isomorphism
`σ : k ≃+* k'`. -/
theorem isoClass_conj_equivariant {G H : Type*} [Group G] [Group H]
    [MulSemiringAction G k] [MulSemiringAction H k']
    (φ : G → H) (σ : k ≃+* k') (hφσ : ∀ (g : G) (x : k), σ (g • x) = φ g • σ x)
    (g : G) (c : AlgebraicBelyiPair.IsoClass k) :
    (g • c).conj σ = φ g • c.conj σ := by
  rw [AlgebraicBelyiPair.IsoClass.smul_def, AlgebraicBelyiPair.IsoClass.smul_def,
    AlgebraicBelyiPair.IsoClass.conj_conj, AlgebraicBelyiPair.IsoClass.conj_conj]
  congr 1
  ext x
  exact hφσ g x

/-- Conjugating a class `c` by `g : G` conjugates its stabilizer in `G`. -/
theorem stabilizer_isoClass_smul {G : Type*} [Group G] [MulSemiringAction G k]
    (g : G) (c : AlgebraicBelyiPair.IsoClass k) :
    MulAction.stabilizer G (g • c) =
      (MulAction.stabilizer G c).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g c

/-- Conjugation along a field isomorphism `σ : k ≃+* k'` preserves `trueOrbitSize`. -/
theorem trueOrbitSize_conj_eq (σ : k ≃+* k') (c : AlgebraicBelyiPair.IsoClass k) :
    (c.conj σ).trueOrbitSize = c.trueOrbitSize := by
  let φ : (k ≃ₐ[ℚ] k) →* (k' ≃ₐ[ℚ] k') :=
    MonoidHom.mk' (fun g ↦ AlgEquiv.ofRingEquiv (f := σ.symm.trans ((g : k ≃+* k).trans σ))
      fun q ↦ by simp) fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ by simp
  let ψ : (k' ≃ₐ[ℚ] k') →* (k ≃ₐ[ℚ] k) :=
    MonoidHom.mk' (fun g ↦ AlgEquiv.ofRingEquiv (f := σ.trans ((g : k' ≃+* k').trans σ.symm))
      fun q ↦ by simp) fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ by simp
  let e : (k ≃ₐ[ℚ] k) ≃* (k' ≃ₐ[ℚ] k') :=
    { toFun := φ
      invFun := ψ
      left_inv := fun g ↦ AlgEquiv.ext fun x ↦ by simp [φ, ψ]
      right_inv := fun g' ↦ AlgEquiv.ext fun x' ↦ by simp [φ, ψ]
      map_mul' := φ.map_mul }
  have heq : ∀ (g : k ≃ₐ[ℚ] k) (d : AlgebraicBelyiPair.IsoClass k),
      (g • d).conj σ = e g • d.conj σ :=
    isoClass_conj_equivariant e σ fun g x ↦ by simp [e, φ]
  have hstab : MulAction.stabilizer (k' ≃ₐ[ℚ] k') (c.conj σ) =
      (MulAction.stabilizer (k ≃ₐ[ℚ] k) c).map e.toMonoidHom := by
    ext g'
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg'
      refine ⟨e.symm g', ?_, e.apply_symm_apply g'⟩
      apply isoClass_conj_injective σ
      rw [heq, e.apply_symm_apply, hg']
    · rintro ⟨g, hg, rfl⟩
      rw [← heq, hg]
  rw [AlgebraicBelyiPair.IsoClass.trueOrbitSize_eq_index,
    AlgebraicBelyiPair.IsoClass.trueOrbitSize_eq_index, hstab]
  exact Subgroup.index_map_equiv (MulAction.stabilizer (k ≃ₐ[ℚ] k) c) e

end IsoClassAction

/-! ### 3. Ramification index, relative degree, and local data invariance -/

section LocalInvariants

universe u

variable {k k' : Type u} [Field k] [CharZero k] [Field k'] [CharZero k']

/-- Ramification index is invariant under `conjRingEquiv σ X`. -/
theorem ramificationIdx_conjRingEquiv (σ : k ≃+* k') (X : AlgebraicBelyiPair k)
    (P : Place k X) :
    Place.ramificationIdx (RatFunc k')
        (Place.equivOfRingEquiv σ (AlgebraicBelyiPair.conjRingEquiv σ X)
          (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) P) =
      Place.ramificationIdx (RatFunc k) P :=
  Place.ramificationIdx_equivOfRingEquiv_of_comm σ (AlgebraicBelyiPair.conjRingEquiv σ X)
    (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) (TauCeti.RatFunc.mapRingEquiv σ)
    (AlgebraicBelyiPair.conjRingEquiv_algebraMap_ratFunc σ X) P

/-- Relative degree is invariant under `conjRingEquiv σ X`. -/
theorem relativeDegree_conjRingEquiv (σ : k ≃+* k') (X : AlgebraicBelyiPair k)
    (P : Place k X) :
    Place.relativeDegree k' (RatFunc k')
        (Place.equivOfRingEquiv σ (AlgebraicBelyiPair.conjRingEquiv σ X)
          (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) P) =
      Place.relativeDegree k (RatFunc k) P :=
  Place.relativeDegree_equivOfRingEquiv_of_comm σ (AlgebraicBelyiPair.conjRingEquiv σ X)
    (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) (TauCeti.RatFunc.mapRingEquiv σ)
    (AlgebraicBelyiPair.conjRingEquiv_algebraMap_ratFunc σ X) P

/-- Ramification index is invariant under `conjAlgEquiv σ e`. -/
theorem ramificationIdx_conjAlgEquiv (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) (Q : Place k' (X.conj σ)) :
    Place.ramificationIdx (RatFunc k')
        (Q.map ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')) =
      Place.ramificationIdx (RatFunc k') Q :=
  Place.ramificationIdx_map ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')
    (RingEquiv.refl (RatFunc k')) (fun r ↦ (AlgebraicBelyiPair.conjAlgEquiv σ e).commutes r) Q

/-- Relative degree is invariant under `conjAlgEquiv σ e`. -/
theorem relativeDegree_conjAlgEquiv (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) (Q : Place k' (X.conj σ)) :
    Place.relativeDegree k' (RatFunc k')
        (Q.map ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')) =
      Place.relativeDegree k' (RatFunc k') Q :=
  Place.relativeDegree_map ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')
    (RingEquiv.refl (RatFunc k')) (fun r ↦ (AlgebraicBelyiPair.conjAlgEquiv σ e).commutes r) Q

/-- Ramification index is invariant under the composite transport via `conjRingEquiv σ X`
followed by `conjAlgEquiv σ e`. -/
theorem ramificationIdx_conjRingEquiv_map_conjAlgEquiv (σ : k ≃+* k')
    {X Y : AlgebraicBelyiPair k} (e : X ≃ₐ[RatFunc k] Y) (P : Place k X) :
    Place.ramificationIdx (RatFunc k')
        ((Place.equivOfRingEquiv σ (AlgebraicBelyiPair.conjRingEquiv σ X)
          (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) P).map
            ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')) =
      Place.ramificationIdx (RatFunc k) P := by
  rw [ramificationIdx_conjAlgEquiv, ramificationIdx_conjRingEquiv]

/-- Relative degree is invariant under the composite transport via `conjRingEquiv σ X`
followed by `conjAlgEquiv σ e`. -/
theorem relativeDegree_conjRingEquiv_map_conjAlgEquiv (σ : k ≃+* k')
    {X Y : AlgebraicBelyiPair k} (e : X ≃ₐ[RatFunc k] Y) (P : Place k X) :
    Place.relativeDegree k' (RatFunc k')
        ((Place.equivOfRingEquiv σ (AlgebraicBelyiPair.conjRingEquiv σ X)
          (AlgebraicBelyiPair.conjRingEquiv_algebraMap σ X) P).map
            ((AlgebraicBelyiPair.conjAlgEquiv σ e).restrictScalars k')) =
      Place.relativeDegree k (RatFunc k) P := by
  rw [relativeDegree_conjAlgEquiv, relativeDegree_conjRingEquiv]

/-- Local data over each marked place are invariant under conjugation of an algebraic Belyi pair. -/
theorem localData_markedPlace_conj (σ : k ≃+* k') (X : AlgebraicBelyiPair k) (i : Fin 3) :
    Place.localData (k' := k') (F' := X.conj σ) k' (RatFunc k') (Place.markedPlace k' i) =
      Place.localData (k' := k) (F' := X) k (RatFunc k) (Place.markedPlace k i) :=
  AlgebraicBelyiPair.localData_markedPlace_conj σ X i

/-- Local data over each marked place are invariant under isomorphism of algebraic Belyi pairs. -/
theorem localData_markedPlace_eq_of_algEquiv {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) (i : Fin 3) :
    Place.localData (k' := k) (F' := Y) k (RatFunc k) (Place.markedPlace k i) =
      Place.localData (k' := k) (F' := X) k (RatFunc k) (Place.markedPlace k i) := by
  rw [← AlgebraicBelyiPair.IsoClass.localData_mk (X := Y) i,
    ← AlgebraicBelyiPair.IsoClass.localData_mk (X := X) i,
    AlgebraicBelyiPair.IsoClass.mk_eq_mk e]

/-- Local data over each marked place are invariant under `conjAlgEquiv σ e`. -/
theorem localData_markedPlace_conjAlgEquiv (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) (i : Fin 3) :
    Place.localData (k' := k') (F' := Y.conj σ) k' (RatFunc k') (Place.markedPlace k' i) =
      Place.localData (k' := k') (F' := X.conj σ) k' (RatFunc k') (Place.markedPlace k' i) :=
  localData_markedPlace_eq_of_algEquiv (AlgebraicBelyiPair.conjAlgEquiv σ e) i

/-- Conjugate isomorphic pairs have equal extension degrees over their rational function fields. -/
theorem finrank_eq_of_conjAlgEquiv (σ : k ≃+* k') {X Y : AlgebraicBelyiPair k}
    (e : X ≃ₐ[RatFunc k] Y) :
    Module.finrank (RatFunc k') (X.conj σ) = Module.finrank (RatFunc k') (Y.conj σ) :=
  (AlgebraicBelyiPair.conjAlgEquiv σ e).toLinearEquiv.finrank_eq

end LocalInvariants

/-! ### 4. Degree-bounded towers: composita and normal closures -/

section DegBoundedNormalClosure

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Symmetric compositum stability for `IntermediateField.IsDegBoundedTower`. -/
theorem isDegBoundedTower_sup_sup {k : ℕ} {K₁ L₁ K₂ L₂ : IntermediateField F E}
    (h₁ : IsDegBoundedTower k K₁ L₁) (h₂ : IsDegBoundedTower k K₂ L₂) :
    IsDegBoundedTower k (K₁ ⊔ K₂) (L₁ ⊔ L₂) :=
  (h₁.sup_right K₂).trans (h₂.sup_left L₁)

/-- Binary compositum closure for `IntermediateField.IsDegBoundedSolvable`. -/
theorem isDegBoundedSolvable_sup {k : ℕ} {K L₁ L₂ : IntermediateField F E}
    (h₁ : IsDegBoundedSolvable k K L₁) (h₂ : IsDegBoundedSolvable k K L₂) :
    IsDegBoundedSolvable k K (L₁ ⊔ L₂) := by
  rcases isDegBoundedSolvable_iff k K L₁ |>.mp h₁ with ⟨M₁, hL₁M₁, hKM₁⟩
  rcases isDegBoundedSolvable_iff k K L₂ |>.mp h₂ with ⟨M₂, hL₂M₂, hKM₂⟩
  exact isDegBoundedSolvable_iff k K (L₁ ⊔ L₂) |>.mpr
    ⟨M₁ ⊔ M₂, sup_le_sup hL₁M₁ hL₂M₂, hKM₁.sup hKM₂⟩

/-- Compositum-transitivity for `IntermediateField.IsDegBoundedTower`: combining
`K₁ ↦ L₁`, `K₂ ↦ L₂`, and `L₁ ⊔ L₂ ↦ M` produces `K₁ ⊔ K₂ ↦ M`. -/
theorem degBoundedTower_trans_compositum {k : ℕ} {K₁ L₁ K₂ L₂ M : IntermediateField F E}
    (h₁ : IsDegBoundedTower k K₁ L₁) (h₂ : IsDegBoundedTower k K₂ L₂)
    (h₃ : IsDegBoundedTower k (L₁ ⊔ L₂) M) : IsDegBoundedTower k (K₁ ⊔ K₂) M :=
  (isDegBoundedTower_sup_sup h₁ h₂).trans h₃

/-- Common-base specialization of `degBoundedTower_trans_compositum`. -/
theorem degBoundedTower_trans_compositum_base {k : ℕ} {K L₁ L₂ M : IntermediateField F E}
    (h₁ : IsDegBoundedTower k K L₁) (h₂ : IsDegBoundedTower k K L₂)
    (h₃ : IsDegBoundedTower k (L₁ ⊔ L₂) M) : IsDegBoundedTower k K M := by
  simpa only [sup_idem] using degBoundedTower_trans_compositum h₁ h₂ h₃

private theorem isDegBoundedTower_bot_top_of_finrank_le {A B : Type*} [Field A] [Field B]
    [Algebra A B] [FiniteDimensional A B] {k : ℕ} (hdeg : Module.finrank A B ≤ k) :
    IsDegBoundedTower k (⊥ : IntermediateField A B) ⊤ := by
  let b := Module.finBasis A B
  let f : Fin (Module.finrank A B) → IntermediateField A B := fun i ↦ A⟮b i⟯
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank A B))),
      IsDegBoundedTower k (⊥ : IntermediateField A B) (f i) := by
    intro i _
    have hx : IsIntegral A (b i) := Algebra.IsIntegral.isIntegral (b i)
    have hmin_le : (minpoly A (b i)).natDegree ≤ k := by
      rw [← IntermediateField.adjoin.finrank hx]
      exact (Submodule.finrank_le A⟮b i⟯.toSubalgebra.toSubmodule).trans hdeg
    exact isDegBoundedTower_bot_adjoin_simple_of_natDegree_le (minpoly.ne_zero hx) hmin_le
      (minpoly.aeval A (b i))
  have hsup_eq : (⊥ : IntermediateField A B) ⊔ Finset.univ.sup f = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have hrepr : z = ∑ i, algebraMap A B (b.repr z i) * b i := by
      have h := (b.sum_repr z).symm
      simpa [Algebra.smul_def] using h
    rw [hrepr]
    refine sum_mem fun i _ ↦ mul_mem ?_ ?_
    · exact (le_sup_left : (⊥ : IntermediateField A B) ≤ (⊥ ⊔ Finset.univ.sup f))
        (IntermediateField.algebraMap_mem ⊥ (b.repr z i))
    · exact (le_sup_right : Finset.univ.sup f ≤ (⊥ ⊔ Finset.univ.sup f))
        ((Finset.le_sup (f := f) (Finset.mem_univ i)) (mem_adjoin_simple_self A (b i)))
  rw [← hsup_eq]
  exact IsDegBoundedTower.sup_finsetSup Finset.univ ⊥ hf

/-- Any finite-dimensional intermediate extension `M / K` with `[M : K] ≤ k` forms a
degree-`k`-bounded tower over `K`. -/
theorem isDegBoundedTower_of_finiteDimensional_le {k : ℕ} {K M : IntermediateField F E}
    (hKM : K ≤ M) [FiniteDimensional K ↥(IntermediateField.extendScalars hKM)]
    (hdeg : Module.finrank K ↥(IntermediateField.extendScalars hKM) ≤ k) :
    IsDegBoundedTower k K M := by
  have hbot : IsDegBoundedTower k (⊥ : IntermediateField K E)
      (IntermediateField.extendScalars hKM) := by
    have htop := isDegBoundedTower_bot_top_of_finrank_le (A := K)
      (B := ↥(IntermediateField.extendScalars hKM)) hdeg
    have hmap := htop.map (IntermediateField.extendScalars hKM).val
    rw [IntermediateField.map_bot, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val] at hmap
    exact hmap
  have hres := hbot.restrictScalars
  rwa [restrictScalars_bot_eq_self, extendScalars_restrictScalars] at hres

private theorem isDegBoundedTower_bot_of_finiteDimensional_le {k : ℕ}
    {M : IntermediateField F E} [FiniteDimensional F M] (hdeg : Module.finrank F M ≤ k) :
    IsDegBoundedTower k (⊥ : IntermediateField F E) M := by
  have htop := isDegBoundedTower_bot_top_of_finrank_le (A := F) (B := M) hdeg
  have hmap := htop.map M.val
  rwa [IntermediateField.map_bot, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val] at hmap

/-- If `M` is a degree-`k`-bounded tower over `⊥`, then its normal closure `normalClosure F M E`
is also a degree-`k`-bounded tower over `⊥`. -/
theorem isDegBoundedTower_normalClosure_of_bot {k : ℕ} {M : IntermediateField F E}
    (h : IsDegBoundedTower k (⊥ : IntermediateField F E) M) :
    IsDegBoundedTower k (⊥ : IntermediateField F E) (normalClosure F M E) := by
  have : FiniteDimensional F M := h.finiteDimensional_of_bot
  let : Fintype (M →ₐ[F] E) := Fintype.ofFinite (M →ₐ[F] E)
  have hsup : (⊥ : IntermediateField F E) ⊔
      (Finset.univ : Finset (M →ₐ[F] E)).sup (fun f ↦ f.fieldRange) = normalClosure F M E := by
    rw [bot_sup_eq, normalClosure_def, ← Finset.sup_univ_eq_iSup]
  rw [← hsup]
  exact IsDegBoundedTower.sup_finsetSup Finset.univ ⊥ fun f _ ↦ h.fieldRange f

private lemma isDegBoundedTower_normalClosure_sup_fieldRange {k : ℕ}
    {K M : IntermediateField F E} (h : IsDegBoundedTower k K M) (f : M →ₐ[F] E) :
    IsDegBoundedTower k (normalClosure F K E) (normalClosure F K E ⊔ f.fieldRange) := by
  have hmap := (h.comap_val).map f
  rw [← AlgHom.fieldRange_eq_map] at hmap
  have hle : (K.comap M.val).map f ≤ normalClosure F K E := by
    rintro _ ⟨⟨x, hxM⟩, hxK, rfl⟩
    exact (f.comp (IntermediateField.inclusion h.le)).fieldRange_le_normalClosure
      ⟨⟨x, hxK⟩, rfl⟩
  have hsup := hmap.sup_left (normalClosure F K E)
  rwa [sup_eq_left.mpr hle] at hsup

private lemma isDegBoundedTower_normalClosure_sup_finsetSup {k : ℕ}
    {K M : IntermediateField F E} (h : IsDegBoundedTower k K M) (s : Finset (M →ₐ[F] E)) :
    IsDegBoundedTower k (normalClosure F K E)
      (normalClosure F K E ⊔ s.sup AlgHom.fieldRange) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert f s _ ih =>
    have hsup := (isDegBoundedTower_normalClosure_sup_fieldRange h f).sup ih
    have heq : (normalClosure F K E ⊔ f.fieldRange) ⊔
        (normalClosure F K E ⊔ s.sup AlgHom.fieldRange) =
          normalClosure F K E ⊔ (insert f s).sup AlgHom.fieldRange := by
      rw [Finset.sup_insert, sup_sup_sup_comm, sup_idem]
    rwa [heq] at hsup

/-- If `K` is finite-dimensional over `F` and `E / F` is normal, then `IsDegBoundedTower k K M`
lifts to `IsDegBoundedTower k (normalClosure F K E) (normalClosure F M E)`. -/
theorem isDegBoundedTower_normalClosure_of_finiteDimensional [Normal F E] {k : ℕ}
    {K M : IntermediateField F E} [FiniteDimensional F K] (h : IsDegBoundedTower k K M) :
    IsDegBoundedTower k (normalClosure F K E) (normalClosure F M E) := by
  have hKM := h.le
  have hfinKM : FiniteDimensional K ↥(IntermediateField.extendScalars hKM) := h.finiteDimensional
  have : FiniteDimensional F M := by
    let e : ↥(IntermediateField.extendScalars hKM) ≃ₗ[F] M :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional F ↥(IntermediateField.extendScalars hKM) :=
      FiniteDimensional.trans F K ↥(IntermediateField.extendScalars hKM)
    exact e.finiteDimensional
  let : Fintype (M →ₐ[F] E) := Fintype.ofFinite (M →ₐ[F] E)
  have htower := isDegBoundedTower_normalClosure_sup_finsetSup h Finset.univ
  have hsup_eq : normalClosure F K E ⊔
      (Finset.univ : Finset (M →ₐ[F] E)).sup AlgHom.fieldRange = normalClosure F M E := by
    rw [Finset.sup_univ_eq_iSup, ← normalClosure_def]
    exact sup_eq_right.mpr (IntermediateField.normalClosure_mono K M hKM)
  rwa [hsup_eq] at htower

/-- If `E / F` is normal and `L` is degree-`k`-bounded solvable over `⊥`, then
`normalClosure F L E` is degree-`k`-bounded solvable over `⊥`. -/
theorem isDegBoundedSolvable_normalClosure_of_bot [Normal F E] {k : ℕ}
    {L : IntermediateField F E} (h : IsDegBoundedSolvable k (⊥ : IntermediateField F E) L) :
    IsDegBoundedSolvable k (⊥ : IntermediateField F E) (normalClosure F L E) := by
  rcases isDegBoundedSolvable_iff k ⊥ L |>.mp h with ⟨M, hLM, hKM⟩
  exact isDegBoundedSolvable_iff k ⊥ (normalClosure F L E) |>.mpr
    ⟨normalClosure F M E, IntermediateField.normalClosure_mono L M hLM,
      isDegBoundedTower_normalClosure_of_bot hKM⟩

/-- If `E / F` is normal, `K` is finite-dimensional over `F`, and `L` is degree-`k`-bounded
solvable over `K`, then `normalClosure F L E` is degree-`k`-bounded solvable over
`normalClosure F K E`. -/
theorem isDegBoundedSolvable_normalClosure [Normal F E] {k : ℕ}
    {K L : IntermediateField F E} [FiniteDimensional F K] (h : IsDegBoundedSolvable k K L) :
    IsDegBoundedSolvable k (normalClosure F K E) (normalClosure F L E) := by
  rcases isDegBoundedSolvable_iff k K L |>.mp h with ⟨M, hLM, hKM⟩
  exact isDegBoundedSolvable_iff k (normalClosure F K E) (normalClosure F L E) |>.mpr
    ⟨normalClosure F M E, IntermediateField.normalClosure_mono L M hLM,
      isDegBoundedTower_normalClosure_of_finiteDimensional hKM⟩

private theorem finrank_extendScalars_sup_left_eq_inf (K L : IntermediateField F E)
    [IsGalois F L] [FiniteDimensional F L] :
    Module.finrank K ↥(IntermediateField.extendScalars (le_sup_left : K ≤ K ⊔ L)) =
      Module.finrank ↥(K ⊓ L)
        ↥(IntermediateField.extendScalars (inf_le_right : K ⊓ L ≤ L)) := by
  have : IsGalois K ↥(IntermediateField.extendScalars (le_sup_left : K ≤ K ⊔ L)) :=
    IntermediateField.isGalois_extendScalars_sup_left K L
  have : FiniteDimensional K ↥(IntermediateField.extendScalars (le_sup_left : K ≤ K ⊔ L)) :=
    IntermediateField.finiteDimensional_extendScalars_sup_left K L
  have : IsGalois ↥(K ⊓ L) ↥(IntermediateField.extendScalars (inf_le_right : K ⊓ L ≤ L)) :=
    IntermediateField.isGalois_extendScalars inf_le_right
  have : FiniteDimensional ↥(K ⊓ L)
      ↥(IntermediateField.extendScalars (inf_le_right : K ⊓ L ≤ L)) :=
    IntermediateField.finiteDimensional_extendScalars inf_le_right
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (IntermediateField.galExtendScalarsSupLeftInfEquiv K L).toEquiv

private theorem finrank_inf_le_of_isGalois_right {K₁ K₂ L : IntermediateField F E}
    [IsGalois F L] [FiniteDimensional F L] (hK : K₁ ≤ K₂)
    [FiniteDimensional K₁ ↥(IntermediateField.extendScalars hK)] :
    Module.finrank ↥(K₁ ⊓ L)
        ↥(IntermediateField.extendScalars (inf_le_inf_right L hK)) ≤
      Module.finrank K₁ ↥(IntermediateField.extendScalars hK) := by
  rw [← IntermediateField.relfinrank_eq_finrank_of_le (inf_le_inf_right L hK),
    ← IntermediateField.relfinrank_eq_finrank_of_le hK]
  have : FiniteDimensional ↥(K₂ ⊓ L)
      ↥(IntermediateField.extendScalars (inf_le_right : K₂ ⊓ L ≤ L)) :=
    IntermediateField.finiteDimensional_extendScalars inf_le_right
  have hpos2 : 0 < (K₂ ⊓ L).relfinrank L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le (inf_le_right : K₂ ⊓ L ≤ L)]
    exact Module.finrank_pos
  have hposK : 0 < K₁.relfinrank K₂ := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hK]
    exact Module.finrank_pos
  have hA : (K₁ ⊓ L).relfinrank (K₂ ⊓ L) * (K₂ ⊓ L).relfinrank L = (K₁ ⊓ L).relfinrank L :=
    IntermediateField.relfinrank_mul_relfinrank (inf_le_inf_right L hK) inf_le_right
  have hB : K₁.relfinrank K₂ * K₂.relfinrank (K₂ ⊔ L) = K₁.relfinrank (K₂ ⊔ L) :=
    IntermediateField.relfinrank_mul_relfinrank hK le_sup_left
  have hC : K₁.relfinrank (K₁ ⊔ L) * (K₁ ⊔ L).relfinrank (K₂ ⊔ L) = K₁.relfinrank (K₂ ⊔ L) :=
    IntermediateField.relfinrank_mul_relfinrank le_sup_left (sup_le_sup_right hK L)
  have heq1 : K₁.relfinrank (K₁ ⊔ L) = (K₁ ⊓ L).relfinrank L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le le_sup_left,
      IntermediateField.relfinrank_eq_finrank_of_le inf_le_right,
      finrank_extendScalars_sup_left_eq_inf K₁ L]
  have heq2 : K₂.relfinrank (K₂ ⊔ L) = (K₂ ⊓ L).relfinrank L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le le_sup_left,
      IntermediateField.relfinrank_eq_finrank_of_le inf_le_right,
      finrank_extendScalars_sup_left_eq_inf K₂ L]
  have hpos_sup : 0 < K₁.relfinrank (K₂ ⊔ L) := by
    rw [← hB, heq2]
    exact Nat.mul_pos hposK hpos2
  have hpos_step : 0 < (K₁ ⊔ L).relfinrank (K₂ ⊔ L) :=
    Nat.pos_of_mul_pos_left (hC.symm ▸ hpos_sup)
  have hle_sup : K₁.relfinrank (K₁ ⊔ L) ≤ K₁.relfinrank (K₂ ⊔ L) := by
    rw [← hC]
    exact Nat.le_mul_of_pos_right _ hpos_step
  have hle_mul : (K₁ ⊓ L).relfinrank (K₂ ⊓ L) * (K₂ ⊓ L).relfinrank L ≤
      K₁.relfinrank K₂ * (K₂ ⊓ L).relfinrank L := by
    calc (K₁ ⊓ L).relfinrank (K₂ ⊓ L) * (K₂ ⊓ L).relfinrank L
        = (K₁ ⊓ L).relfinrank L := hA
      _ = K₁.relfinrank (K₁ ⊔ L) := heq1.symm
      _ ≤ K₁.relfinrank (K₂ ⊔ L) := hle_sup
      _ = K₁.relfinrank K₂ * (K₂ ⊓ L).relfinrank L := by rw [← hB, heq2]
  exact Nat.le_of_mul_le_mul_right hle_mul hpos2

private theorem isDegBoundedTower_of_le_of_isGalois {m : ℕ} {N L : IntermediateField F E}
    [IsGalois F L] [FiniteDimensional F L] (hLN : L ≤ N)
    (hN : IsDegBoundedTower m (⊥ : IntermediateField F E) N) :
    IsDegBoundedTower m (⊥ : IntermediateField F E) L := by
  suffices ∀ {M : IntermediateField F E}, IsDegBoundedTower m (⊥ : IntermediateField F E) M →
      IsDegBoundedTower m (⊥ : IntermediateField F E) (M ⊓ L) by
    simpa [inf_of_le_right hLN] using this hN
  intro M hM
  induction hM with
  | refl => simp
  | @step P x hP hx ih =>
    rcases hx with ⟨Q, hQ1, hQm, hQae⟩
    have hstep : IsDegBoundedStep m P (P ⊔ F⟮x⟯) x := ⟨Q, hQ1, hQm, hQae, rfl⟩
    have hfin_step : FiniteDimensional P ↥(IntermediateField.extendScalars hstep.le) :=
      (IsDegBoundedTower.refl.snoc_step hstep).finiteDimensional
    have hle_deg := finrank_inf_le_of_isGalois_right (L := L) hstep.le
    have : FiniteDimensional ↥(P ⊓ L)
        ↥(IntermediateField.extendScalars (inf_le_right : P ⊓ L ≤ L)) :=
      IntermediateField.finiteDimensional_extendScalars inf_le_right
    have hle_sub : IntermediateField.extendScalars (inf_le_inf_right L hstep.le) ≤
        IntermediateField.extendScalars (inf_le_right : P ⊓ L ≤ L) :=
      fun _ hx ↦ hx.2
    have : FiniteDimensional ↥(P ⊓ L)
        ↥(IntermediateField.extendScalars (inf_le_inf_right L hstep.le)) :=
      Module.Finite.of_injective (IntermediateField.inclusion hle_sub).toLinearMap
        (IntermediateField.inclusion_injective hle_sub)
    exact ih.trans (isDegBoundedTower_of_finiteDimensional_le (inf_le_inf_right L hstep.le)
      (hle_deg.trans hstep.finrank_le))

end DegBoundedNormalClosure

/-! ### 5. Belyi stabilizers, fields of moduli, and normal closures -/

section BelyiModuliTower

variable {k : Type*} [Field k] [CharZero k]

private lemma fixingSubgroup_fieldOfModuli_eq_stabilizer [IsGalois ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    c.fieldOfModuli.fixingSubgroup = MulAction.stabilizer (k ≃ₐ[ℚ] k) c := by
  rw [AlgebraicBelyiPair.IsoClass.fieldOfModuli_def,
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ c.isOpen_stabilizer⟩]

/-- In a Galois extension `k / ℚ`, the fixing subgroup of the normal closure of `c.fieldOfModuli`
is the intersection of the stabilizers of all Galois conjugates `g • c`. -/
theorem fixingSubgroup_normalClosure_fieldOfModuli_eq_iInf_stabilizer [IsGalois ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    (IntermediateField.normalClosure ℚ c.fieldOfModuli k).fixingSubgroup =
      ⨅ g : k ≃ₐ[ℚ] k, MulAction.stabilizer (k ≃ₐ[ℚ] k) (g • c) := by
  rw [IntermediateField.fixingSubgroup_normalClosure, fixingSubgroup_fieldOfModuli_eq_stabilizer,
    Subgroup.normalCore_eq_iInf_map_conj]
  refine iInf_congr fun g ↦ ?_
  exact (stabilizer_isoClass_smul g c).symm

/-- In a normal extension `k / ℚ`, the fixing subgroup of `normalClosure ℚ c.fieldOfModuli k` is a
normal subgroup of `Gal(k/ℚ)`. -/
theorem normal_fixingSubgroup_normalClosure_fieldOfModuli [Normal ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    (IntermediateField.normalClosure ℚ c.fieldOfModuli k).fixingSubgroup.Normal :=
  IntermediateField.fixingSubgroup_normal (IntermediateField.normalClosure ℚ c.fieldOfModuli k)

/-- Over a Galois extension `k / ℚ`, `c.fieldOfModuli` is a degree-`c.trueOrbitSize`-bounded
tower over `⊥`. -/
theorem isDegBoundedTower_fieldOfModuli [IsGalois ℚ k] (c : AlgebraicBelyiPair.IsoClass k) :
    IsDegBoundedTower c.trueOrbitSize (⊥ : IntermediateField ℚ k) c.fieldOfModuli := by
  have := c.finiteDimensional_fieldOfModuli
  exact isDegBoundedTower_bot_of_finiteDimensional_le c.finrank_fieldOfModuli_eq_trueOrbitSize.le

/-- Over a Galois extension `k / ℚ`, `normalClosure ℚ c.fieldOfModuli k` is a
degree-`c.trueOrbitSize`-bounded tower over `⊥`. -/
theorem isDegBoundedTower_normalClosure_fieldOfModuli [IsGalois ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    IsDegBoundedTower c.trueOrbitSize (⊥ : IntermediateField ℚ k)
      (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
  isDegBoundedTower_normalClosure_of_bot (isDegBoundedTower_fieldOfModuli c)

/-- Over a Galois extension `k / ℚ`, the degree of `normalClosure ℚ c.fieldOfModuli k` over `ℚ`
divides `(c.trueOrbitSize)!`. -/
theorem finrank_normalClosure_fieldOfModuli_dvd_factorial_trueOrbitSize [IsGalois ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    Module.finrank ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) ∣
      Nat.factorial c.trueOrbitSize := by
  have := c.finiteDimensional_fieldOfModuli
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
    normalClosure.is_finiteDimensional ℚ c.fieldOfModuli k
  have hfinIdx : c.fieldOfModuli.fixingSubgroup.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_normalClosure]
  have hdvd := Subgroup.index_normalCore_dvd_factorial_index (H := c.fieldOfModuli.fixingSubgroup)
  rwa [← IntermediateField.finrank_eq_fixingSubgroup_index,
    c.finrank_fieldOfModuli_eq_trueOrbitSize] at hdvd

/-- If `c` is defined over a degree-`m`-bounded tower `K` over `⊥` in `[IsGalois ℚ k]`, then
`normalClosure ℚ c.fieldOfModuli k` is also a degree-`m`-bounded tower over `⊥`. -/
theorem isDegBoundedTower_normalClosure_of_isDefinedOver [IsGalois ℚ k]
    {c : AlgebraicBelyiPair.IsoClass k} {K : IntermediateField ℚ k} {m : ℕ}
    (hc : c.IsDefinedOver K) (hK : IsDegBoundedTower m (⊥ : IntermediateField ℚ k) K) :
    IsDegBoundedTower m (⊥ : IntermediateField ℚ k)
      (IntermediateField.normalClosure ℚ c.fieldOfModuli k) := by
  have : IsGalois K k := IsGalois.tower_top_of_isGalois ℚ K k
  have hle : IntermediateField.normalClosure ℚ c.fieldOfModuli k ≤
      IntermediateField.normalClosure ℚ K k :=
    IntermediateField.normalClosure_mono c.fieldOfModuli K hc.fieldOfModuli_le
  have := c.finiteDimensional_fieldOfModuli
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
    normalClosure.is_finiteDimensional ℚ c.fieldOfModuli k
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
    IsGalois.normalClosure_of_isSeparable ℚ c.fieldOfModuli k
  exact isDegBoundedTower_of_le_of_isGalois hle (isDegBoundedTower_normalClosure_of_bot hK)

/-- If `c` is defined over a degree-`m`-bounded tower `K` over `⊥` in `[Normal ℚ k]`, then every
prime dividing `c.trueOrbitSize` satisfies `p ≤ m`. -/
theorem prime_dvd_trueOrbitSize_le_of_isDefinedOver_degBoundedTower [Normal ℚ k]
    {c : AlgebraicBelyiPair.IsoClass k} {K : IntermediateField ℚ k} {m : ℕ}
    (hc : c.IsDefinedOver K) (hK : IsDegBoundedTower m (⊥ : IntermediateField ℚ k) K)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ c.trueOrbitSize) : p ≤ m := by
  have : FiniteDimensional ℚ K := hK.finiteDimensional_of_bot
  have hfin_eq : Module.finrank ↥(⊥ : IntermediateField ℚ k)
      ↥(IntermediateField.extendScalars hK.le) = Module.finrank ℚ K := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le hK.le,
      IntermediateField.relfinrank_bot_left]
  have hdvdK : p ∣ Module.finrank ↥(⊥ : IntermediateField ℚ k)
      ↥(IntermediateField.extendScalars hK.le) := by
    rw [hfin_eq]
    exact hdvd.trans hc.trueOrbitSize_dvd_finrank
  exact hK.prime_dvd_finrank_le hp hdvdK

/-- If `c` is defined over `K` and `K` is degree-`m`-bounded solvable over `⊥` in `[IsGalois ℚ k]`,
then `normalClosure ℚ c.fieldOfModuli k` is a degree-`m`-bounded tower over `⊥`. -/
theorem isDegBoundedTower_normalClosure_of_isDegBoundedSolvable [IsGalois ℚ k]
    {c : AlgebraicBelyiPair.IsoClass k} {K : IntermediateField ℚ k} {m : ℕ}
    (hc : c.IsDefinedOver K)
    (hK : IsDegBoundedSolvable m (⊥ : IntermediateField ℚ k) K) :
    IsDegBoundedTower m (⊥ : IntermediateField ℚ k)
      (IntermediateField.normalClosure ℚ c.fieldOfModuli k) := by
  rcases isDegBoundedSolvable_iff m ⊥ K |>.mp hK with ⟨M, hKM, hM⟩
  have hle : IntermediateField.normalClosure ℚ c.fieldOfModuli k ≤
      IntermediateField.normalClosure ℚ M k :=
    IntermediateField.normalClosure_mono c.fieldOfModuli M (hc.fieldOfModuli_le.trans hKM)
  have := c.finiteDimensional_fieldOfModuli
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
    normalClosure.is_finiteDimensional ℚ c.fieldOfModuli k
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
    IsGalois.normalClosure_of_isSeparable ℚ c.fieldOfModuli k
  exact isDegBoundedTower_of_le_of_isGalois hle (isDegBoundedTower_normalClosure_of_bot hM)

/-- If `c` is defined over a degree-`m`-bounded solvable field `K` over `⊥` in `[Normal ℚ k]`,
then every prime dividing `c.trueOrbitSize` satisfies `p ≤ m`. -/
theorem prime_dvd_trueOrbitSize_le_of_isDefinedOver_degBoundedSolvable [Normal ℚ k]
    {c : AlgebraicBelyiPair.IsoClass k} {K : IntermediateField ℚ k} {m : ℕ}
    (hc : c.IsDefinedOver K)
    (hK : IsDegBoundedSolvable m (⊥ : IntermediateField ℚ k) K)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ c.trueOrbitSize) : p ≤ m := by
  rcases isDegBoundedSolvable_iff m ⊥ K |>.mp hK with ⟨M, hKM, hM⟩
  have : FiniteDimensional ℚ M := hM.finiteDimensional_of_bot
  have hfin_eq : Module.finrank ↥(⊥ : IntermediateField ℚ k)
      ↥(IntermediateField.extendScalars hM.le) = Module.finrank ℚ M := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le hM.le,
      IntermediateField.relfinrank_bot_left]
  have hdvdM : p ∣ Module.finrank ↥(⊥ : IntermediateField ℚ k)
      ↥(IntermediateField.extendScalars hM.le) := by
    rw [hfin_eq]
    exact hdvd.trans
      (hc.trueOrbitSize_dvd_finrank.trans (IntermediateField.finrank_dvd_of_le_right hKM))
  exact hM.prime_dvd_finrank_le hp hdvdM

/-- Over a Galois extension `k / ℚ`, the normal closure of the curve field of moduli
`X.curveFieldOfModuli` is a degree-`(IsoClass.mk X).trueOrbitSize`-bounded tower over `⊥`. -/
theorem isDegBoundedTower_normalClosure_curveFieldOfModuli [IsGalois ℚ k]
    (X : AlgebraicBelyiPair k) :
    IsDegBoundedTower (AlgebraicBelyiPair.IsoClass.mk X).trueOrbitSize
      (⊥ : IntermediateField ℚ k)
      (IntermediateField.normalClosure ℚ X.curveFieldOfModuli k) := by
  let c := AlgebraicBelyiPair.IsoClass.mk X
  have hle_fom : X.curveFieldOfModuli ≤ c.fieldOfModuli :=
    AlgebraicBelyiPair.curveFieldOfModuli_le_fieldOfModuli X
  have : FiniteDimensional ℚ c.fieldOfModuli := c.finiteDimensional_fieldOfModuli
  have : FiniteDimensional ℚ X.curveFieldOfModuli :=
    Module.Finite.of_injective (IntermediateField.inclusion hle_fom).toLinearMap
      (IntermediateField.inclusion_injective hle_fom)
  have : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ X.curveFieldOfModuli k) :=
    normalClosure.is_finiteDimensional ℚ X.curveFieldOfModuli k
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ X.curveFieldOfModuli k) :=
    IsGalois.normalClosure_of_isSeparable ℚ X.curveFieldOfModuli k
  have hle : IntermediateField.normalClosure ℚ X.curveFieldOfModuli k ≤
      IntermediateField.normalClosure ℚ c.fieldOfModuli k :=
    IntermediateField.normalClosure_mono X.curveFieldOfModuli c.fieldOfModuli hle_fom
  exact isDegBoundedTower_of_le_of_isGalois hle (isDegBoundedTower_normalClosure_fieldOfModuli c)

/-- Bundled orbit, stabilizer, factorial degree bound, and degree-bounded tower theorem for an
isomorphism class of algebraic Belyi pairs over a Galois extension `k / ℚ`. -/
theorem belyiStabilizer_finiteOrbit_normalClosure [IsGalois ℚ k]
    (c : AlgebraicBelyiPair.IsoClass k) :
    (MulAction.orbit (k ≃ₐ[ℚ] k) c).Finite ∧
      (IntermediateField.normalClosure ℚ c.fieldOfModuli k).fixingSubgroup ≤
        MulAction.stabilizer (k ≃ₐ[ℚ] k) c ∧
      Module.finrank ℚ (IntermediateField.normalClosure ℚ c.fieldOfModuli k) ∣
        Nat.factorial c.trueOrbitSize ∧
      IntermediateField.IsDegBoundedTower c.trueOrbitSize (⊥ : IntermediateField ℚ k)
        (IntermediateField.normalClosure ℚ c.fieldOfModuli k) :=
  ⟨c.finite_orbit,
    (IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure c.fieldOfModuli)).trans
      (fixingSubgroup_fieldOfModuli_eq_stabilizer c).le,
    finrank_normalClosure_fieldOfModuli_dvd_factorial_trueOrbitSize c,
    isDegBoundedTower_normalClosure_fieldOfModuli c⟩

end BelyiModuliTower

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

private lemma not_exists_rat_sq_eq_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp
    (⟨q, by push_cast; linear_combination -hq⟩ : IsSquare ((2 : ℤ) : ℚ))
  exact (by decide : ∀ z : ZMod 3, z * z ≠ 2) (k : ZMod 3)
    (by simpa using (congr_arg (Int.cast : ℤ → ZMod 3) hk).symm)

private lemma not_exists_rat_cube_eq_two : ¬ ∃ q : ℚ, q ^ 3 = 2 := by
  rintro ⟨q, hq⟩
  have hnum : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← Rat.num_div_den q, div_pow, div_eq_iff (pow_ne_zero 3 hden0)] at hq
    exact hq
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  obtain ⟨m, hm⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩
  have hm3 : q.den ^ 3 = 2 * (2 * m ^ 3) := by rw [hm, mul_pow] at hnat; omega
  have hdvd2 : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * m ^ 3, hm3⟩
  have hcop : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨m, hm⟩ hdvd2
  rw [q.reduced] at hcop
  omega

private lemma not_exists_rat_sq_add_add_one : ¬ ∃ q : ℚ, q ^ 2 + q + 1 = 0 := by
  rintro ⟨q, hq⟩
  nlinarith [sq_nonneg (2 * q + 1)]

private lemma finrank_adjoin_cbrt_two_eq_three (r₃ : AlgebraicClosure ℚ) (hr₃ : r₃ ^ 3 = 2) :
    Module.finrank ℚ ↥ℚ⟮r₃⟯ = 3 := by
  have hint : IsIntegral ℚ r₃ := ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 (by decide), by simp [hr₃]⟩
  rw [adjoin.finrank hint]
  have hpos : 1 ≤ (minpoly ℚ r₃).natDegree := minpoly.natDegree_pos hint
  have hdvd_poly : minpoly ℚ r₃ ∣ X ^ 3 - C (2 : ℚ) := minpoly.dvd ℚ r₃ (by simp [hr₃])
  have hP0 : (X ^ 3 - C (2 : ℚ) : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 2
  have hle : (minpoly ℚ r₃).natDegree ≤ 3 := by
    simpa [natDegree_X_pow_sub_C] using natDegree_le_of_dvd hdvd_poly hP0
  by_contra hne3
  rcases show (minpoly ℚ r₃).natDegree = 1 ∨ (minpoly ℚ r₃).natDegree = 2 by omega with
      hd1 | hd2
  · obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hd1
    have hq' := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_poly hq
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq'
    exact not_exists_rat_cube_eq_two ⟨q, hq'⟩
  · rcases hdvd_poly with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h0 ↦ by subst h0; rw [mul_zero] at hQ; exact hP0 hQ
    have hdegQ : Q.natDegree = 1 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [natDegree_X_pow_sub_C, natDegree_mul (minpoly.ne_zero hint) hQ0, hd2] at hdeg
      omega
    obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hdegQ
    have hq' : (X ^ 3 - C (2 : ℚ)).eval q = 0 := by rw [hQ, eval_mul, hq, mul_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq'
    exact not_exists_rat_cube_eq_two ⟨q, hq'⟩

private lemma finrank_adjoin_omega_eq_two (ω : AlgebraicClosure ℚ) (hω : ω ^ 2 + ω + 1 = 0) :
    Module.finrank ℚ ↥ℚ⟮ω⟯ = 2 := by
  have hint : IsIntegral ℚ ω :=
    ⟨X ^ 2 + X + 1, by monicity!, by simpa using hω⟩
  rw [adjoin.finrank hint]
  have hpos : 1 ≤ (minpoly ℚ ω).natDegree := minpoly.natDegree_pos hint
  have hdvd_poly : minpoly ℚ ω ∣ (X ^ 2 + X + 1 : ℚ[X]) :=
    minpoly.dvd ℚ ω (by simpa using hω)
  have hP0 : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℚ[X] ↦ p.eval 0) h0
    norm_num at this
  have hle : (minpoly ℚ ω).natDegree ≤ 2 := by
    have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [← hdeg]
    exact natDegree_le_of_dvd hdvd_poly hP0
  by_contra hne2
  have hd1 : (minpoly ℚ ω).natDegree = 1 := by omega
  obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hd1
  have hq' := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_poly hq
  simp only [eval_add, eval_pow, eval_X, eval_one] at hq'
  exact not_exists_rat_sq_add_add_one ⟨q, hq'⟩

private lemma degree_mk_ofPolynomial.{u} {k : Type u} [Field k] [CharZero k] (q : k[X])
    (hq : 0 < q.natDegree)
    (hcrit : ∀ (L : Type u) [Field L] [Algebra k L], q.criticalValues L ⊆ {0, 1}) :
    (AlgebraicBelyiPair.IsoClass.mk (AlgebraicBelyiPair.ofPolynomial q hq hcrit)).degree =
      q.natDegree := by
  let Xq := AlgebraicBelyiPair.ofPolynomial q hq hcrit
  rw [AlgebraicBelyiPair.IsoClass.degree_mk, ← TauCeti.finrank_adjoin_algebraMap_X,
    AlgebraicBelyiPair.algebraMap_ofPolynomial_X]
  let e := AlgebraicBelyiPair.ofPolynomialEquiv q hq hcrit
  let sub1 := k⟮aeval (AlgebraicBelyiPair.ofPolynomialGen q hq hcrit) q⟯
  let sub2 := k⟮algebraMap k[X] (RatFunc k) q⟯
  have hmap : sub1.map e.toAlgHom = sub2 := by
    dsimp only [sub1, sub2, e]
    rw [IntermediateField.adjoin_map, Set.image_singleton, AlgEquiv.toAlgHom_apply,
      ← Polynomial.aeval_algHom_apply, AlgebraicBelyiPair.ofPolynomialEquiv_ofPolynomialGen,
      RatFunc.aeval_X_left_eq_algebraMap]
  let e_base : sub1 ≃ₐ[k] sub2 :=
    (sub1.equivMap e.toAlgHom).trans (IntermediateField.equivOfEq hmap)
  have hfin_eq : Module.finrank ↥sub1 Xq = Module.finrank ↥sub2 (RatFunc k) :=
    Algebra.finrank_eq_of_equiv_equiv e_base.toRingEquiv e.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  rw [hfin_eq]
  dsimp only [sub2]
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_one, Nat.max_zero]

/-- Concrete orbit, stabilizer, and degree-bounded tower witness using the Belyi polynomials
`B_{2,1}` and `B_{1,1}` over `AlgebraicClosure ℚ`. -/
theorem belyiPolynomial_two_one_orbit_stabilizer_witness :
    let k := AlgebraicClosure ℚ
    let q₁ := belyiPolynomial k 2 1
    let q₂ := belyiPolynomial k 1 1
    ∃ (hq₁ : 0 < q₁.natDegree)
      (hcrit₁ : ∀ (L : Type) [Field L] [Algebra k L], q₁.criticalValues L ⊆ {0, 1})
      (hq₂ : 0 < q₂.natDegree)
      (hcrit₂ : ∀ (L : Type) [Field L] [Algebra k L], q₂.criticalValues L ⊆ {0, 1}),
      let c₁ := AlgebraicBelyiPair.IsoClass.mk (AlgebraicBelyiPair.ofPolynomial q₁ hq₁ hcrit₁)
      let c₂ := AlgebraicBelyiPair.IsoClass.mk (AlgebraicBelyiPair.ofPolynomial q₂ hq₂ hcrit₂)
      c₁ ≠ c₂ ∧
      c₁.degree = 3 ∧
      c₂.degree = 2 ∧
      c₁.IsDefinedOver ℚ ∧
      MulAction.stabilizer (k ≃ₐ[ℚ] k) c₁ = ⊤ ∧
      c₁.trueOrbitSize = 1 ∧
      c₁.fieldOfModuli = ⊥ ∧
      IntermediateField.normalClosure ℚ c₁.fieldOfModuli k = ⊥ ∧
      (MulAction.orbit (k ≃ₐ[ℚ] k) c₁).Finite ∧
      IsDegBoundedTower 1 (⊥ : IntermediateField ℚ k)
        (IntermediateField.normalClosure ℚ c₁.fieldOfModuli k) := by
  let k := AlgebraicClosure ℚ
  let q₁ := belyiPolynomial k 2 1
  let q₂ := belyiPolynomial k 1 1
  have hq₁ : 0 < q₁.natDegree := by simp [q₁]
  have hq₂ : 0 < q₂.natDegree := by simp [q₂]
  have hcrit₁ : ∀ (L : Type) [Field L] [Algebra k L], q₁.criticalValues L ⊆ {0, 1} :=
    fun L _ _ ↦ criticalValues_belyiPolynomial_subset L 2 1
  have hcrit₂ : ∀ (L : Type) [Field L] [Algebra k L], q₂.criticalValues L ⊆ {0, 1} :=
    fun L _ _ ↦ criticalValues_belyiPolynomial_subset L 1 1
  let c₁ := AlgebraicBelyiPair.IsoClass.mk (AlgebraicBelyiPair.ofPolynomial q₁ hq₁ hcrit₁)
  let c₂ := AlgebraicBelyiPair.IsoClass.mk (AlgebraicBelyiPair.ofPolynomial q₂ hq₂ hcrit₂)
  have hℚ₁ : q₁ ∈ lifts (algebraMap ℚ k) :=
    (mem_lifts q₁).mpr ⟨belyiPolynomial ℚ 2 1, map_belyiPolynomial (algebraMap ℚ k) 2 1⟩
  have hne : c₁ ≠ c₂ := by
    intro heq
    obtain ⟨a, b, ha, hab⟩ :=
      (AlgebraicBelyiPair.IsoClass.mk_ofPolynomial_eq_mk_ofPolynomial_iff hq₁ hcrit₁ hq₂ hcrit₂).mp
        heq
    have hdeg := congrArg Polynomial.natDegree hab
    have hlin : (C a * X + C b : k[X]).natDegree = 1 := by
      rw [add_comm, natDegree_C_add, natDegree_C_mul_X a ha]
    rw [natDegree_comp, hlin, mul_one] at hdeg
    simp [q₁, q₂] at hdeg
  have hdeg₁ : c₁.degree = 3 := (degree_mk_ofPolynomial q₁ hq₁ hcrit₁).trans (by simp [q₁])
  have hdeg₂ : c₂.degree = 2 := (degree_mk_ofPolynomial q₂ hq₂ hcrit₂).trans (by simp [q₂])
  have hdef : c₁.IsDefinedOver ℚ :=
    AlgebraicBelyiPair.IsoClass.isDefinedOver_mk_ofPolynomial
      (fun L _ _ ↦ criticalValues_belyiPolynomial_subset L 2 1) hq₁ hcrit₁
      (map_belyiPolynomial (algebraMap ℚ k) 2 1)
  have hstab : MulAction.stabilizer (k ≃ₐ[ℚ] k) c₁ = ⊤ :=
    AlgebraicBelyiPair.IsoClass.stabilizer_mk_ofPolynomial_eq_top hq₁ hcrit₁ hℚ₁
  have horb : c₁.trueOrbitSize = 1 :=
    AlgebraicBelyiPair.IsoClass.trueOrbitSize_mk_ofPolynomial hq₁ hcrit₁ hℚ₁
  have hfom : c₁.fieldOfModuli = ⊥ :=
    AlgebraicBelyiPair.IsoClass.fieldOfModuli_mk_ofPolynomial hq₁ hcrit₁ hℚ₁
  have hnc : IntermediateField.normalClosure ℚ c₁.fieldOfModuli k = ⊥ := by
    rw [hfom, IntermediateField.normalClosure_of_normal]
  refine ⟨hq₁, hcrit₁, hq₂, hcrit₂, hne, hdeg₁, hdeg₂, hdef, hstab, horb, hfom, hnc,
    c₁.finite_orbit, ?_⟩
  simpa [horb] using isDegBoundedTower_normalClosure_fieldOfModuli c₁

/-- Concrete ramification and conjugation-invariance witness for the cubic radical Belyi cover
`y ^ 3 = t` over `AlgebraicClosure ℚ` with a nontrivial Galois automorphism `g ≠ 1`. -/
theorem radicalCubicBelyi_ramification_conj_witness :
    let k := AlgebraicClosure ℚ
    ∃ (X : AlgebraicBelyiPair k) (g : k ≃ₐ[ℚ] k) (P₀ P₁ : Place k X),
      X.carrier = AdjoinRoot (Polynomial.X ^ 3 - C (RatFunc.X : RatFunc k)) ∧
      g ≠ 1 ∧
      P₀ ≠ P₁ ∧
      P₀.restrict k (RatFunc k) = Place.markedPlace k 0 ∧
      P₁.restrict k (RatFunc k) = Place.markedPlace k 1 ∧
      Place.ramificationIdx (RatFunc k) P₀ = 3 ∧
      Place.ramificationIdx (RatFunc k) P₁ = 1 ∧
      Place.relativeDegree k (RatFunc k) P₁ = 1 ∧
      Place.ramificationIdx (RatFunc k)
          (Place.equivOfRingEquiv (g : k ≃+* k)
            (AlgebraicBelyiPair.conjRingEquiv (g : k ≃+* k) X)
            (AlgebraicBelyiPair.conjRingEquiv_algebraMap (g : k ≃+* k) X) P₀) = 3 ∧
      Place.relativeDegree k (RatFunc k)
          (Place.equivOfRingEquiv (g : k ≃+* k)
            (AlgebraicBelyiPair.conjRingEquiv (g : k ≃+* k) X)
            (AlgebraicBelyiPair.conjRingEquiv_algebraMap (g : k ≃+* k) X) P₁) = 1 ∧
      (∀ i : Fin 3,
        Place.localData (k' := k) (F' := X.conj (g : k ≃+* k)) k (RatFunc k)
            (Place.markedPlace k i) =
          Place.localData (k' := k) (F' := X) k (RatFunc k) (Place.markedPlace k i)) ∧
      Module.finrank (RatFunc k) (X.conj (g : k ≃+* k)) = 3 := by
  let k := AlgebraicClosure ℚ
  let X : AlgebraicBelyiPair k :=
    { carrier := AdjoinRoot (Polynomial.X ^ 3 - C (RatFunc.X : RatFunc k))
      isAlgebraicBelyiPair := isAlgebraicBelyiPair_adjoinRoot_X_pow_sub_C_X k 3 }
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) two_pos
  have hr_not_bot : r ∉ (⊥ : IntermediateField ℚ k) := by
    intro hbot
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
    have hq2 : (algebraMap ℚ k) (q ^ 2) = (algebraMap ℚ k) 2 := by
      rw [map_pow, hq, hr, map_ofNat]
    exact not_exists_rat_sq_eq_two ⟨q, (algebraMap ℚ k).injective hq2⟩
  obtain ⟨g, hg⟩ : ∃ g : k ≃ₐ[ℚ] k, g r ≠ r := by
    by_contra h
    push Not at h
    exact hr_not_bot ((InfiniteGalois.mem_bot_iff_fixed r).mpr h)
  have hg1 : g ≠ 1 := fun h1 ↦ hg (by rw [h1, AlgEquiv.one_apply])
  have hF : IsFunctionField k X := isFunctionField_iff_functionField.mpr inferInstance
  obtain ⟨P₀, hP₀⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k)
    hF (Place.markedPlace k 0)
  obtain ⟨P₁, hP₁⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k)
    hF (Place.markedPlace k 1)
  dsimp only at hP₀ hP₁
  have he₀ : Place.ramificationIdx (RatFunc k) P₀ = 3 := by
    have htot := isTotallyRamified_adjoinRoot_X_pow_sub_C_X k 3 (by norm_num) (P := P₀)
      (Or.inl (hP₀.trans Place.markedPlace_zero))
    rw [Place.isTotallyRamified_iff, finrank_adjoinRoot_X_pow_sub_C_X] at htot
    exact htot
  have he₁ : Place.ramificationIdx (RatFunc k) P₁ = 1 := by
    refine ramificationIdx_adjoinRoot_X_pow_sub_C_X_eq_one k 3 (by norm_num) (P := P₁) ?_ ?_
    · rw [hP₁, Place.markedPlace_one]
      intro h01
      have hord := congrArg (fun P : Place k (RatFunc k) ↦ P.ord (RatFunc.X : RatFunc k)) h01
      rw [Place.ord_adicOfIrreducible_X_self, Place.ord_adicOfIrreducible_X_of_not_associated _
        fun hass ↦ ?_] at hord
      · norm_num at hord
      · obtain ⟨u, hu⟩ := hass
        have hu' := congrArg (fun p : k[X] ↦ p.eval 0) hu
        simp only [eval_mul, eval_sub, eval_X, zero_sub, eval_C] at hu'
        have hu0 : (u : k[X]).eval 0 = 0 := by
          have : (u : k[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          rw [Polynomial.eq_C_of_natDegree_eq_zero this] at hu' ⊢
          have : (-1 : k) * (u : k[X]).coeff 0 = 0 := by simpa using hu'.symm
          have hc0 : (u : k[X]).coeff 0 = 0 := by linear_combination -this
          simp [hc0]
        have : (u : k[X]) = 0 := by
          have hdeg : (u : k[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hu0 ⊢
          simp [by simpa using hu0]
        exact u.ne_zero this
    · rw [hP₁, Place.markedPlace_one]
      exact Place.adicOfIrreducible_ne_infty _
  have hneP : P₀ ≠ P₁ := fun heq ↦ by
    have h31 : (3 : ℕ) = 1 := he₀.symm.trans (heq ▸ he₁)
    omega
  have hrel₁ : Place.relativeDegree k (RatFunc k) P₁ = 1 := by
    have hdegP := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k (RatFunc k) P₁
    have h1 : P₁.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P₁ hF
    have h2 : (P₁.restrict k (RatFunc k)).degree = 1 :=
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P₁.restrict k (RatFunc k))
        (IsFunctionField.ratFunc k)
    rw [Module.finrank_self, h1, h2, one_mul, mul_one] at hdegP
    exact hdegP.symm
  refine ⟨X, g, P₀, P₁, rfl, hg1, hneP, hP₀, hP₁, he₀, he₁, hrel₁, ?_, ?_, ?_, ?_⟩
  · rw [ramificationIdx_conjRingEquiv, he₀]
  · rw [relativeDegree_conjRingEquiv, hrel₁]
  · intro i
    exact localData_markedPlace_conj (g : k ≃+* k) X i
  · rw [AlgebraicBelyiPair.finrank_conj, finrank_adjoinRoot_X_pow_sub_C_X]

/-- Concrete separation witness for normal closures and degree-bounded towers over `ℚ`:
`K = ℚ(2^{1/3})` has degree `3`, its normal closure `N` in `AlgebraicClosure ℚ` is strictly
larger with `[N : ℚ] = 6` and `IsGalois ℚ N`, satisfies `IsDegBoundedTower 3 ⊥ N`, and is neither
`IsDegBoundedSolvable 2 ⊥ N` nor `IsDegBoundedTower 1 ⊥ N`. -/
theorem normalClosure_cbrtTwo_degBounded_witness :
    ∃ r₃ : AlgebraicClosure ℚ,
      r₃ ^ 3 = 2 ∧
      let K : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮r₃⟯
      let N : IntermediateField ℚ (AlgebraicClosure ℚ) :=
        IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
      K < N ∧
      Module.finrank ℚ K = 3 ∧
      Module.finrank ℚ N = 6 ∧
      IsGalois ℚ N ∧
      IsDegBoundedTower 3 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) K ∧
      IsDegBoundedTower 3 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N ∧
      ¬ IsDegBoundedSolvable 2 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N ∧
      ¬ IsDegBoundedTower 1 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) N := by
  let k := AlgebraicClosure ℚ
  obtain ⟨r₃, hr₃⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (by decide : 0 < 3)
  have hdegω : (X ^ 2 + X + 1 : ℚ[X]).degree ≠ 0 := by
    have : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨ω, hω0⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective k (algebraMap ℚ k).injective
    (X ^ 2 + X + 1 : ℚ[X]) hdegω
  have hω : ω ^ 2 + ω + 1 = 0 := by simpa using hω0
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h] at hω
    norm_num at hω
  let K : IntermediateField ℚ k := ℚ⟮r₃⟯
  let N : IntermediateField ℚ k := IntermediateField.normalClosure ℚ K k
  have hfinK : Module.finrank ℚ K = 3 := finrank_adjoin_cbrt_two_eq_three r₃ hr₃
  have hfinω : Module.finrank ℚ ↥ℚ⟮ω⟯ = 2 := finrank_adjoin_omega_eq_two ω hω
  have htowerK : IsDegBoundedTower 3 (⊥ : IntermediateField ℚ k) K :=
    isDegBoundedTower_bot_of_finiteDimensional_le hfinK.le
  have htowerN : IsDegBoundedTower 3 (⊥ : IntermediateField ℚ k) N :=
    isDegBoundedTower_normalClosure_of_bot htowerK
  have hωr₃ : (ω * r₃) ^ 3 = 2 := by rw [mul_pow, hω3, hr₃, one_mul]
  have hintr₃ : IsIntegral ℚ r₃ := ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 (by decide), by simp [hr₃]⟩
  have hminr₃ : minpoly ℚ r₃ = X ^ 3 - C 2 := by
    have hdvd := minpoly.dvd ℚ r₃ (show Polynomial.aeval r₃ (X ^ 3 - C 2) = 0 by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, hr₃, sub_self])
    have hdeg_min : (minpoly ℚ r₃).natDegree = 3 := by
      rw [← adjoin.finrank hintr₃]
      exact hfinK
    have hP0 : (X ^ 3 - C 2 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 2
    have hdegP : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C 2
    rcases hdvd with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h ↦ by subst h; rw [mul_zero] at hQ; exact hP0 hQ
    have hdegQ : Q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hdegP, natDegree_mul (minpoly.ne_zero hintr₃) hQ0, hdeg_min] at hd
      omega
    have hQ1 : Q = 1 := by
      have hmQ : Q.Monic := by
        have hmP : (X ^ 3 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by decide)
        rw [hQ] at hmP
        exact (minpoly.monic hintr₃).of_mul_monic_left hmP
      exact Polynomial.eq_one_of_monic_natDegree_zero hmQ hdegQ
    rw [hQ1, mul_one] at hQ
    exact hQ.symm
  have hω_not_K : ω ∉ K := by
    intro hmem
    have hle : ℚ⟮ω⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hmem
    have hdvd := IntermediateField.finrank_dvd_of_le_right hle
    rw [hfinω, hfinK] at hdvd
    omega
  have hωr₃_mem_N : ω * r₃ ∈ N := by
    let pb := IntermediateField.adjoin.powerBasis hintr₃
    have hroot_pb : Polynomial.aeval (ω * r₃) (minpoly ℚ pb.gen) = 0 := by
      have hmin_gen : minpoly ℚ pb.gen = minpoly ℚ r₃ := by
        have := minpoly.algHom_eq K.val K.val.injective pb.gen
        simpa [pb, IntermediateField.adjoin.powerBasis_gen] using this.symm
      rw [hmin_gen, hminr₃]
      simp [hωr₃]
    let φ : K →ₐ[ℚ] k := pb.lift (ω * r₃) hroot_pb
    have hφgen : φ (AdjoinSimple.gen ℚ r₃) = ω * r₃ := by
      simpa [pb, IntermediateField.adjoin.powerBasis_gen] using pb.lift_gen (ω * r₃) hroot_pb
    exact φ.fieldRange_le_normalClosure ⟨AdjoinSimple.gen ℚ r₃, hφgen⟩
  have hω_mem_N : ω ∈ N := by
    have hr₃_mem_N : r₃ ∈ N := IntermediateField.le_normalClosure K (mem_adjoin_simple_self ℚ r₃)
    have hr₃_ne : r₃ ≠ 0 := by
      intro h0
      rw [h0] at hr₃
      norm_num at hr₃
    have hdiv : (ω * r₃) / r₃ = ω := mul_div_cancel_right₀ ω hr₃_ne
    rw [← hdiv]
    exact N.div_mem hωr₃_mem_N hr₃_mem_N
  have hlt : K < N := lt_of_le_of_ne (IntermediateField.le_normalClosure K) fun hKN ↦
    hω_not_K (hKN ▸ hω_mem_N)
  have hN_eq : N = K ⊔ ℚ⟮ω⟯ := by
    refine le_antisymm ?_ (sup_le (IntermediateField.le_normalClosure K)
      (IntermediateField.adjoin_simple_le_iff.mpr hω_mem_N))
    dsimp only [N, K]
    rw [TauCeti.normalClosure_adjoin_simple_eq_adjoin_rootSet hintr₃,
      IntermediateField.adjoin_le_iff]
    intro y hy
    rw [mem_rootSet_of_ne (minpoly.ne_zero hintr₃), hminr₃] at hy
    have hy3 : y ^ 3 = 2 := by
      have : y ^ 3 - 2 = 0 := by simpa using hy
      linear_combination this
    have hr₃_ne : r₃ ≠ 0 := fun h0 ↦ by rw [h0] at hr₃; norm_num at hr₃
    let z := y / r₃
    have hz3 : z ^ 3 = 1 := by
      rw [div_pow, hy3, hr₃, div_self two_ne_zero]
    have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz3
    have hz_mem : z ∈ ℚ⟮ω⟯ := by
      rcases mul_eq_zero.mp hfac with hz1 | hz2
      · rw [sub_eq_zero.mp hz1]
        exact one_mem _
      · have hquad : (z - ω) * (z + ω + 1) = 0 := by linear_combination hz2 - hω
        rcases mul_eq_zero.mp hquad with hzw | hzw'
        · rw [sub_eq_zero.mp hzw]
          exact mem_adjoin_simple_self ℚ ω
        · have hz_eq : z = -ω - 1 := by linear_combination hzw'
          rw [hz_eq]
          exact sub_mem (neg_mem (mem_adjoin_simple_self ℚ ω)) (one_mem _)
    have hy_eq : y = r₃ * z := (mul_div_cancel₀ y hr₃_ne).symm
    rw [hy_eq]
    exact mul_mem ((le_sup_left : K ≤ K ⊔ ℚ⟮ω⟯) (mem_adjoin_simple_self ℚ r₃))
      ((le_sup_right : ℚ⟮ω⟯ ≤ K ⊔ ℚ⟮ω⟯) hz_mem)
  have hfinN : Module.finrank ℚ N = 6 := by
    have : FiniteDimensional ℚ K := htowerK.finiteDimensional_of_bot
    have : FiniteDimensional ℚ ↥ℚ⟮ω⟯ :=
      adjoin.finiteDimensional ⟨X ^ 2 + X + 1, by monicity!, by simpa using hω⟩
    have hdisj : K.LinearDisjoint ℚ⟮ω⟯ :=
      IntermediateField.LinearDisjoint.of_finrank_coprime (by rw [hfinK, hfinω]; decide)
    rw [hN_eq, hdisj.finrank_sup, hfinK, hfinω]
  refine ⟨r₃, hr₃, hlt, hfinK, hfinN, inferInstance, htowerK, htowerN, ?_, ?_⟩
  · intro hsolv
    have : FiniteDimensional ℚ N := htowerN.finiteDimensional_of_bot
    have hdvd : 3 ∣ Module.finrank ↥(⊥ : IntermediateField ℚ k)
        ↥(IntermediateField.extendScalars htowerN.le) := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le htowerN.le,
        IntermediateField.relfinrank_bot_left, hfinN]
      exact ⟨2, rfl⟩
    have hle2 := hsolv.prime_dvd_finrank_le bot_le Nat.prime_three hdvd
    omega
  · intro h1
    rw [isDegBoundedTower_one_iff] at h1
    have hfin := congrArg (fun M : IntermediateField ℚ k ↦ Module.finrank ℚ M) h1
    rw [IntermediateField.finrank_bot, hfinN] at hfin
    omega

end Witnesses

end FieldTheory.BelyiQuinticTowerInterop
