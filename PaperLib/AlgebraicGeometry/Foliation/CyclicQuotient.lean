/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Diagonal Cyclic-Quotient Actions and Semi-Invariant Polynomial Derivations

Given a commutative ring `k`, a unit `ζ : kˣ`, and nonnegative integer weights `a₁ a₂ : ℕ`, this
module constructs the diagonal linear action `g_{ζ, a₁, a₂}` on `k × k`, the diagonal `k`-algebra
automorphism `σ_{ζ, a₁, a₂}` of `MvPolynomial (Fin 2) k`, and the induced affine-plane scheme
automorphism on `Spec (.of (MvPolynomial (Fin 2) k))`. For a general commutative `k`-algebra `A`,
building on `Derivation.conjAlgEquiv` (`σ_* D = σ ∘ D ∘ σ⁻¹`), we define `χ`-semi-invariance
`PaperLib.Derivation.IsSemiInvariant` (`σ_* D = χ • D`) and the origin evaluation
`PaperLib.Derivation.evalOrigin` on bivariate polynomial derivations.

When `k` is an integral domain and `ζ` has finite multiplicative order `r ≥ 2` coprime to both `a₁`
and `a₂`, we prove that `(0, 0)` is the unique fixed point of `diagonalLinearAction ζ a₁ a₂` and
establish the origin semi-invariance relation `g_{ζ⁻¹, a₁, a₂}(ev₀(D)) = χ • ev₀(D)`, showing that
every `σ`-semi-invariant derivation nonvanishing at the origin has nontrivial character `χ ≠ 1` and
every strictly `σ`-invariant derivation (`χ = 1`) vanishes at the origin. Concrete positive and
negative witnesses are exhibited over `ℚ`. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.Foliation.diagonalLinearAction`: diagonal `k`-linear action
  `(u₀, u₁) ↦ ((ζ ^ a₁ : kˣ) • u₀, (ζ ^ a₂ : kˣ) • u₁)` on `k × k`.
* `PaperLib.AlgebraicGeometry.Foliation.diagonalPolyAlgEquiv`: diagonal `k`-algebra automorphism of
  `MvPolynomial (Fin 2) k` sending `X 0 ↦ (ζ ^ a₁ : kˣ) • X 0` and `X 1 ↦ (ζ ^ a₂ : kˣ) • X 1`,
  with explicit inverse `diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂`.
* `PaperLib.AlgebraicGeometry.Foliation.diagonalPlaneAut`: induced automorphism of the affine plane
  `Spec (.of (MvPolynomial (Fin 2) k))`.
* `PaperLib.Derivation.IsSemiInvariant`: `χ`-semi-invariance `D.conjAlgEquiv σ = (χ : k) • D` of
  an algebra derivation `D : Derivation k A A` under `σ : A ≃ₐ[k] A`.
* `PaperLib.Derivation.evalOrigin`: origin value `(D(X 0)(0, 0), D(X 1)(0, 0)) : k × k` of a
  bivariate polynomial derivation.

## Main results

* `PaperLib.AlgebraicGeometry.Foliation.diagonalLinearAction_eq_self_iff`: isolated origin
  fixed-point criterion under coprime finite order `r ≥ 2`.
* `PaperLib.AlgebraicGeometry.Foliation.diagonalLinearAction_inv_evalOrigin_of_isSemiInvariant`,
  `PaperLib.AlgebraicGeometry.Foliation.evalOrigin_eq_smul_diagonalLinearAction_of_isSemiInvariant`,
  `PaperLib.AlgebraicGeometry.Foliation.ne_one_of_isSemiInvariant_diagonalPolyAlgEquiv`, and
  `evalOrigin_eq_zero_of_isSemiInvariant_diagonalPolyAlgEquiv_one` (in
  `PaperLib.AlgebraicGeometry.Foliation`): character transformation of `evalOrigin`, character
  nontriviality when `evalOrigin ≠ (0, 0)`, and origin vanishing when `χ = 1`, together with
  rational witnesses over `ℚ`.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II, §2,
  ISBN 0-387-90244-9, MR463157.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §25,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics, Ch. 16,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.

## Tags

cyclic quotient, affine plane, polynomial derivation, semi-invariant derivation, fixed point
-/

public section

universe u

namespace PaperLib

namespace AlgebraicGeometry.Foliation

open _root_.AlgebraicGeometry

section DiagonalActions

variable {k : Type u} [CommRing k]

/-- The diagonal cyclic-quotient `k`-linear action `(u₀, u₁) ↦ (ζ^{a₁} • u₀, ζ^{a₂} • u₁)` on
`k × k` associated to a unit `ζ : kˣ` and weights `a₁ a₂ : ℕ`. -/
def diagonalLinearAction (ζ : kˣ) (a₁ a₂ : ℕ) : (k × k) →ₗ[k] (k × k) where
  toFun p := ((ζ ^ a₁ : kˣ) • p.1, (ζ ^ a₂ : kˣ) • p.2)
  map_add' _ _ := Prod.ext (smul_add _ _ _) (smul_add _ _ _)
  map_smul' r p := Prod.ext (smul_comm _ r p.1) (smul_comm _ r p.2)

/-- Definitional formula for the underlying function of `diagonalLinearAction ζ a₁ a₂`. -/
theorem diagonalLinearAction_def (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalLinearAction ζ a₁ a₂ : (k × k) → (k × k)) =
      fun p ↦ ((ζ ^ a₁ : kˣ) • p.1, (ζ ^ a₂ : kˣ) • p.2) := by
  rfl

/-- Evaluation of `diagonalLinearAction ζ a₁ a₂` on a pair `p : k × k`. -/
@[simp, grind =]
theorem diagonalLinearAction_apply (ζ : kˣ) (a₁ a₂ : ℕ) (p : k × k) :
    diagonalLinearAction ζ a₁ a₂ p = ((ζ ^ a₁ : kˣ) • p.1, (ζ ^ a₂ : kˣ) • p.2) := by
  rfl

/-- First coordinate of `diagonalLinearAction ζ a₁ a₂ p`. -/
@[grind =]
theorem diagonalLinearAction_fst (ζ : kˣ) (a₁ a₂ : ℕ) (p : k × k) :
    (diagonalLinearAction ζ a₁ a₂ p).1 = (ζ ^ a₁ : kˣ) • p.1 := by
  rfl

/-- Second coordinate of `diagonalLinearAction ζ a₁ a₂ p`. -/
@[grind =]
theorem diagonalLinearAction_snd (ζ : kˣ) (a₁ a₂ : ℕ) (p : k × k) :
    (diagonalLinearAction ζ a₁ a₂ p).2 = (ζ ^ a₂ : kˣ) • p.2 := by
  rfl

/-- The diagonal linear action associated to `ζ = 1` is the identity map. -/
@[simp, grind =]
theorem diagonalLinearAction_one (a₁ a₂ : ℕ) :
    diagonalLinearAction (1 : kˣ) a₁ a₂ = LinearMap.id := by
  ext <;> simp

/-- Multiplicativity of `diagonalLinearAction` in the acting unit `ζ`. -/
theorem diagonalLinearAction_mul (ζ₁ ζ₂ : kˣ) (a₁ a₂ : ℕ) :
    diagonalLinearAction (ζ₁ * ζ₂) a₁ a₂ =
      (diagonalLinearAction ζ₁ a₁ a₂).comp (diagonalLinearAction ζ₂ a₁ a₂) := by
  ext <;> simp [mul_pow, mul_smul]

/-- Applying `diagonalLinearAction ζ⁻¹ a₁ a₂` inverts `diagonalLinearAction ζ a₁ a₂`. -/
@[grind =]
theorem diagonalLinearAction_inv_apply (ζ : kˣ) (a₁ a₂ : ℕ) (p : k × k) :
    diagonalLinearAction ζ⁻¹ a₁ a₂ (diagonalLinearAction ζ a₁ a₂ p) = p := by
  ext <;> simp [inv_pow]

/-- Applying `diagonalLinearAction ζ a₁ a₂` inverts `diagonalLinearAction ζ⁻¹ a₁ a₂`. -/
@[grind =]
theorem diagonalLinearAction_apply_inv (ζ : kˣ) (a₁ a₂ : ℕ) (p : k × k) :
    diagonalLinearAction ζ a₁ a₂ (diagonalLinearAction ζ⁻¹ a₁ a₂ p) = p := by
  ext <;> simp [inv_pow]

private noncomputable def diagonalPolyAlgHom (ζ : kˣ) (a₁ a₂ : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    if i = 0 then (ζ ^ a₁ : kˣ) • MvPolynomial.X 0 else (ζ ^ a₂ : kˣ) • MvPolynomial.X 1

private theorem diagonalPolyAlgHom_X_zero (ζ : kˣ) (a₁ a₂ : ℕ) :
    diagonalPolyAlgHom ζ a₁ a₂ (MvPolynomial.X 0) = (ζ ^ a₁ : kˣ) • MvPolynomial.X 0 := by
  simp [diagonalPolyAlgHom]

private theorem diagonalPolyAlgHom_X_one (ζ : kˣ) (a₁ a₂ : ℕ) :
    diagonalPolyAlgHom ζ a₁ a₂ (MvPolynomial.X 1) = (ζ ^ a₂ : kˣ) • MvPolynomial.X 1 := by
  simp [diagonalPolyAlgHom]

private theorem diagonalPolyAlgHom_comp_inv (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalPolyAlgHom ζ a₁ a₂).comp (diagonalPolyAlgHom ζ⁻¹ a₁ a₂) = AlgHom.id k _ := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;>
    simp [diagonalPolyAlgHom, Units.smul_def, smul_smul, ← mul_pow]

/-- The diagonal cyclic-quotient `k`-algebra automorphism of `MvPolynomial (Fin 2) k` sending
`X 0 ↦ (ζ ^ a₁ : kˣ) • X 0` and `X 1 ↦ (ζ ^ a₂ : kˣ) • X 1`, with explicit inverse
`diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂`. -/
noncomputable def diagonalPolyAlgEquiv (ζ : kˣ) (a₁ a₂ : ℕ) :
    MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom (diagonalPolyAlgHom ζ a₁ a₂) (diagonalPolyAlgHom ζ⁻¹ a₁ a₂)
    (diagonalPolyAlgHom_comp_inv ζ a₁ a₂)
    (by simpa only [inv_inv] using diagonalPolyAlgHom_comp_inv ζ⁻¹ a₁ a₂)

/-- Definitional `MvPolynomial.aeval` formula for `diagonalPolyAlgEquiv ζ a₁ a₂`. -/
theorem diagonalPolyAlgEquiv_def (ζ : kˣ) (a₁ a₂ : ℕ) (P : MvPolynomial (Fin 2) k) :
    diagonalPolyAlgEquiv ζ a₁ a₂ P =
      MvPolynomial.aeval
        (fun i : Fin 2 ↦
          if i = 0 then (ζ ^ a₁ : kˣ) • MvPolynomial.X 0 else (ζ ^ a₂ : kˣ) • MvPolynomial.X 1)
        P := by
  rfl

/-- Action of `diagonalPolyAlgEquiv ζ a₁ a₂` on the first indeterminate `MvPolynomial.X 0`. -/
@[simp, grind =]
theorem diagonalPolyAlgEquiv_X_zero (ζ : kˣ) (a₁ a₂ : ℕ) :
    diagonalPolyAlgEquiv ζ a₁ a₂ (MvPolynomial.X 0) = (ζ ^ a₁ : kˣ) • MvPolynomial.X 0 :=
  diagonalPolyAlgHom_X_zero ζ a₁ a₂

/-- Action of `diagonalPolyAlgEquiv ζ a₁ a₂` on the second indeterminate `MvPolynomial.X 1`. -/
@[simp, grind =]
theorem diagonalPolyAlgEquiv_X_one (ζ : kˣ) (a₁ a₂ : ℕ) :
    diagonalPolyAlgEquiv ζ a₁ a₂ (MvPolynomial.X 1) = (ζ ^ a₂ : kˣ) • MvPolynomial.X 1 :=
  diagonalPolyAlgHom_X_one ζ a₁ a₂

/-- The inverse of `diagonalPolyAlgEquiv ζ a₁ a₂` is `diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂`. -/
@[simp, grind =]
theorem diagonalPolyAlgEquiv_symm (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalPolyAlgEquiv ζ a₁ a₂).symm = diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂ := by
  rfl

/-- The diagonal polynomial automorphism associated to `ζ = 1` is the identity equivalence. -/
@[simp, grind =]
theorem diagonalPolyAlgEquiv_one (a₁ a₂ : ℕ) :
    diagonalPolyAlgEquiv (1 : kˣ) a₁ a₂ = AlgEquiv.refl := by
  have heq : (diagonalPolyAlgEquiv (1 : kˣ) a₁ a₂).toAlgHom = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp
  exact AlgEquiv.ext fun P ↦ AlgHom.congr_fun heq P

/-- Multiplicativity of `diagonalPolyAlgEquiv` in the acting unit `ζ`. -/
theorem diagonalPolyAlgEquiv_mul (ζ₁ ζ₂ : kˣ) (a₁ a₂ : ℕ) :
    diagonalPolyAlgEquiv (ζ₁ * ζ₂) a₁ a₂ =
      (diagonalPolyAlgEquiv ζ₁ a₁ a₂).trans (diagonalPolyAlgEquiv ζ₂ a₁ a₂) := by
  have heq : (diagonalPolyAlgEquiv (ζ₁ * ζ₂) a₁ a₂).toAlgHom =
      ((diagonalPolyAlgEquiv ζ₁ a₁ a₂).trans (diagonalPolyAlgEquiv ζ₂ a₁ a₂)).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;>
      simp [Units.smul_def, smul_smul, mul_pow]
  exact AlgEquiv.ext fun P ↦ AlgHom.congr_fun heq P

/-- Evaluation at the origin `(0, 0)` is invariant under `diagonalPolyAlgEquiv ζ a₁ a₂`. -/
@[grind =]
theorem eval_zero_diagonalPolyAlgEquiv (ζ : kˣ) (a₁ a₂ : ℕ) (P : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval 0 (diagonalPolyAlgEquiv ζ a₁ a₂ P) = MvPolynomial.eval 0 P := by
  have heq : (MvPolynomial.eval (0 : Fin 2 → k)).comp (diagonalPolyAlgEquiv ζ a₁ a₂).toRingHom =
      MvPolynomial.eval (0 : Fin 2 → k) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · change MvPolynomial.eval 0 (diagonalPolyAlgEquiv ζ a₁ a₂ (MvPolynomial.C c)) =
        MvPolynomial.eval 0 (MvPolynomial.C c)
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    · fin_cases i <;> simp [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact RingHom.congr_fun heq P

/-- The constant term of a bivariate polynomial is invariant under `diagonalPolyAlgEquiv`. -/
@[simp, grind =]
theorem constantCoeff_diagonalPolyAlgEquiv (ζ : kˣ) (a₁ a₂ : ℕ) (P : MvPolynomial (Fin 2) k) :
    MvPolynomial.constantCoeff (diagonalPolyAlgEquiv ζ a₁ a₂ P) = MvPolynomial.constantCoeff P := by
  simpa only [MvPolynomial.eval_zero] using eval_zero_diagonalPolyAlgEquiv ζ a₁ a₂ P

/-- The affine-plane scheme automorphism `Spec(σ_{ζ, a₁, a₂})` of `𝔸²_k` induced by
`diagonalPolyAlgEquiv ζ a₁ a₂`. -/
noncomputable def diagonalPlaneAut (ζ : kˣ) (a₁ a₂ : ℕ) :
    Spec (.of (MvPolynomial (Fin 2) k)) ≅ Spec (.of (MvPolynomial (Fin 2) k)) where
  hom := Spec.map (CommRingCat.ofHom (diagonalPolyAlgEquiv ζ a₁ a₂).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (diagonalPolyAlgEquiv ζ a₁ a₂).toRingHom.comp
        (diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂).toRingHom = RingHom.id _ :=
      RingHom.ext fun P ↦ (diagonalPolyAlgEquiv ζ a₁ a₂).apply_symm_apply P
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂).toRingHom.comp
        (diagonalPolyAlgEquiv ζ a₁ a₂).toRingHom = RingHom.id _ :=
      RingHom.ext fun P ↦ (diagonalPolyAlgEquiv ζ a₁ a₂).symm_apply_apply P
    rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- The forward morphism of `diagonalPlaneAut ζ a₁ a₂` is `Spec.map` of `diagonalPolyAlgEquiv`. -/
@[simp, grind =]
theorem diagonalPlaneAut_hom (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalPlaneAut ζ a₁ a₂).hom =
      Spec.map (CommRingCat.ofHom (diagonalPolyAlgEquiv ζ a₁ a₂).toRingHom) := by
  rfl

/-- The inverse morphism of `diagonalPlaneAut ζ a₁ a₂` is `Spec.map` for `ζ⁻¹`. -/
@[simp, grind =]
theorem diagonalPlaneAut_inv (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalPlaneAut ζ a₁ a₂).inv =
      Spec.map (CommRingCat.ofHom (diagonalPolyAlgEquiv ζ⁻¹ a₁ a₂).toRingHom) := by
  rfl

/-- The symmetric isomorphism of `diagonalPlaneAut ζ a₁ a₂` is `diagonalPlaneAut ζ⁻¹ a₁ a₂`. -/
@[simp, grind =]
theorem diagonalPlaneAut_symm (ζ : kˣ) (a₁ a₂ : ℕ) :
    (diagonalPlaneAut ζ a₁ a₂).symm = diagonalPlaneAut ζ⁻¹ a₁ a₂ := by
  ext : 1
  simp

/-- The affine-plane automorphism `diagonalPlaneAut 1 a₁ a₂` is the identity isomorphism. -/
@[simp, grind =]
theorem diagonalPlaneAut_one (a₁ a₂ : ℕ) :
    diagonalPlaneAut (1 : kˣ) a₁ a₂ = CategoryTheory.Iso.refl _ := by
  ext : 1
  rw [diagonalPlaneAut_hom, diagonalPolyAlgEquiv_one]
  exact Spec.map_id _

end DiagonalActions

end AlgebraicGeometry.Foliation

/-! ### Semi-invariant derivations and evaluation at the origin -/

namespace Derivation

section SemiInvariance

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Conjugation pushforward along an algebra automorphism `σ` sends `0` to `0`. -/
@[simp, grind =]
theorem conjAlgEquiv_zero (σ : A ≃ₐ[k] A) :
    (0 : _root_.Derivation k A A).conjAlgEquiv σ = 0 := by
  ext a
  simp

/-- Conjugation pushforward along an algebra automorphism `σ` preserves addition. -/
@[simp, grind =]
theorem conjAlgEquiv_add (D₁ D₂ : _root_.Derivation k A A) (σ : A ≃ₐ[k] A) :
    (D₁ + D₂).conjAlgEquiv σ = D₁.conjAlgEquiv σ + D₂.conjAlgEquiv σ := by
  ext a
  simp

/-- Conjugation pushforward along an algebra automorphism `σ` preserves negation. -/
@[simp, grind =]
theorem conjAlgEquiv_neg (D : _root_.Derivation k A A) (σ : A ≃ₐ[k] A) :
    (-D).conjAlgEquiv σ = -D.conjAlgEquiv σ := by
  ext a
  simp

/-- Conjugation pushforward along an algebra automorphism `σ` preserves subtraction. -/
@[simp, grind =]
theorem conjAlgEquiv_sub (D₁ D₂ : _root_.Derivation k A A) (σ : A ≃ₐ[k] A) :
    (D₁ - D₂).conjAlgEquiv σ = D₁.conjAlgEquiv σ - D₂.conjAlgEquiv σ := by
  ext a
  simp

/-- Conjugation pushforward along an algebra automorphism `σ` commutes with `k`-scalar action. -/
@[simp, grind =]
theorem conjAlgEquiv_smul (c : k) (D : _root_.Derivation k A A) (σ : A ≃ₐ[k] A) :
    (c • D).conjAlgEquiv σ = c • D.conjAlgEquiv σ := by
  ext a
  simp

/-- A derivation `D : Derivation k A A` is `χ`-semi-invariant under an algebra automorphism
`σ : A ≃ₐ[k] A` (for `χ : kˣ`) if its conjugation pushforward `σ ∘ D ∘ σ⁻¹` equals
`(χ : k) • D`. -/
def IsSemiInvariant (σ : A ≃ₐ[k] A) (χ : kˣ) (D : _root_.Derivation k A A) : Prop :=
  D.conjAlgEquiv σ = (χ : k) • D

/-- Definitional unfolding of `PaperLib.Derivation.IsSemiInvariant`. -/
theorem isSemiInvariant_def (σ : A ≃ₐ[k] A) (χ : kˣ) (D : _root_.Derivation k A A) :
    IsSemiInvariant σ χ D = (D.conjAlgEquiv σ = (χ : k) • D) := by
  rfl

/-- `D` is `χ`-semi-invariant under `σ` if and only if `D.conjAlgEquiv σ = (χ : k) • D`. -/
@[grind =]
theorem isSemiInvariant_iff {σ : A ≃ₐ[k] A} {χ : kˣ} {D : _root_.Derivation k A A} :
    IsSemiInvariant σ χ D ↔ D.conjAlgEquiv σ = (χ : k) • D :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Derivation.IsSemiInvariant`. -/
theorem isSemiInvariant_iff_forall {σ : A ≃ₐ[k] A} {χ : kˣ} {D : _root_.Derivation k A A} :
    IsSemiInvariant σ χ D ↔ ∀ a : A, σ (D (σ.symm a)) = (χ : k) • D a :=
  isSemiInvariant_iff.trans _root_.Derivation.ext_iff

/-- The zero derivation is `χ`-semi-invariant under any automorphism `σ` and character `χ`. -/
@[simp]
theorem isSemiInvariant_zero (σ : A ≃ₐ[k] A) (χ : kˣ) :
    IsSemiInvariant σ χ (0 : _root_.Derivation k A A) := by
  simp [isSemiInvariant_iff]

/-- Semi-invariant derivations of fixed character `χ` are closed under addition. -/
theorem IsSemiInvariant.add {σ : A ≃ₐ[k] A} {χ : kˣ} {D₁ D₂ : _root_.Derivation k A A}
    (h₁ : IsSemiInvariant σ χ D₁) (h₂ : IsSemiInvariant σ χ D₂) :
    IsSemiInvariant σ χ (D₁ + D₂) := by
  rw [isSemiInvariant_iff, conjAlgEquiv_add, isSemiInvariant_iff.mp h₁, isSemiInvariant_iff.mp h₂,
    smul_add]

/-- Semi-invariant derivations of fixed character `χ` are closed under negation. -/
theorem IsSemiInvariant.neg {σ : A ≃ₐ[k] A} {χ : kˣ} {D : _root_.Derivation k A A}
    (h : IsSemiInvariant σ χ D) : IsSemiInvariant σ χ (-D) := by
  rw [isSemiInvariant_iff, conjAlgEquiv_neg, isSemiInvariant_iff.mp h, smul_neg]

/-- Semi-invariant derivations of fixed character `χ` are closed under `k`-scalar multiplication. -/
theorem IsSemiInvariant.smul {σ : A ≃ₐ[k] A} {χ : kˣ} {D : _root_.Derivation k A A}
    (c : k) (h : IsSemiInvariant σ χ D) : IsSemiInvariant σ χ (c • D) := by
  rw [isSemiInvariant_iff, conjAlgEquiv_smul, isSemiInvariant_iff.mp h, smul_comm]

/-- If `D` is `χ`-semi-invariant under `σ`, then `D` is `χ⁻¹`-semi-invariant under `σ.symm`. -/
theorem IsSemiInvariant.symm {σ : A ≃ₐ[k] A} {χ : kˣ} {D : _root_.Derivation k A A}
    (h : IsSemiInvariant σ χ D) : IsSemiInvariant σ.symm χ⁻¹ D := by
  rw [isSemiInvariant_iff] at h ⊢
  have h' := congrArg (fun E : _root_.Derivation k A A ↦ (χ⁻¹ : kˣ) • E.conjAlgEquiv σ.symm) h
  rw [← _root_.Derivation.conjAlgEquiv_trans, σ.self_trans_symm,
    _root_.Derivation.conjAlgEquiv_refl, conjAlgEquiv_smul, ← Units.smul_def, smul_smul,
    inv_mul_cancel, one_smul] at h'
  exact h'.symm

/-- Every derivation is `1`-semi-invariant under `AlgEquiv.refl`. -/
@[simp]
theorem isSemiInvariant_refl_one (D : _root_.Derivation k A A) :
    IsSemiInvariant AlgEquiv.refl 1 D := by
  simp [isSemiInvariant_iff]

end SemiInvariance

section EvalOrigin

variable {k : Type*} [CommRing k]

/-- The origin value `(D(X 0)(0, 0), D(X 1)(0, 0)) : k × k` of a bivariate polynomial derivation
`D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)`. -/
noncomputable def evalOrigin
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) : k × k :=
  (MvPolynomial.eval 0 (D (MvPolynomial.X 0)), MvPolynomial.eval 0 (D (MvPolynomial.X 1)))

/-- Definitional formula for `PaperLib.Derivation.evalOrigin`. -/
theorem evalOrigin_def
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin D =
      (MvPolynomial.eval 0 (D (MvPolynomial.X 0)), MvPolynomial.eval 0 (D (MvPolynomial.X 1))) := by
  rfl

/-- First coordinate of `evalOrigin D`, namely `D (MvPolynomial.X 0)` evaluated at `0`. -/
@[simp, grind =]
theorem evalOrigin_fst
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    (evalOrigin D).1 = MvPolynomial.eval 0 (D (MvPolynomial.X 0)) := by
  rfl

/-- Second coordinate of `evalOrigin D`, namely `D (MvPolynomial.X 1)` evaluated at `0`. -/
@[simp, grind =]
theorem evalOrigin_snd
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    (evalOrigin D).2 = MvPolynomial.eval 0 (D (MvPolynomial.X 1)) := by
  rfl

/-- The origin value of the zero derivation is `(0, 0)`. -/
@[simp, grind =]
theorem evalOrigin_zero :
    evalOrigin (0 : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) =
      (0, 0) := by
  ext <;> simp

/-- `PaperLib.Derivation.evalOrigin` preserves addition of derivations. -/
@[simp, grind =]
theorem evalOrigin_add
    (D₁ D₂ : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin (D₁ + D₂) = evalOrigin D₁ + evalOrigin D₂ := by
  ext <;> simp

/-- `PaperLib.Derivation.evalOrigin` preserves negation of derivations. -/
@[simp, grind =]
theorem evalOrigin_neg
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin (-D) = -evalOrigin D := by
  ext <;> simp

/-- `PaperLib.Derivation.evalOrigin` preserves subtraction of derivations. -/
@[simp, grind =]
theorem evalOrigin_sub
    (D₁ D₂ : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin (D₁ - D₂) = evalOrigin D₁ - evalOrigin D₂ := by
  ext <;> simp

/-- `PaperLib.Derivation.evalOrigin` turns polynomial scaling `f • D` into scaling by `f(0, 0)`. -/
@[simp, grind =]
theorem evalOrigin_smul
    (f : MvPolynomial (Fin 2) k)
    (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin (f • D) = MvPolynomial.eval 0 f • evalOrigin D := by
  ext <;> simp [smul_eq_mul]

/-- `PaperLib.Derivation.evalOrigin` is `k`-homogeneous under scalar multiplication. -/
@[simp, grind =]
theorem evalOrigin_smul_scalar
    (c : k) (D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) :
    evalOrigin (c • D) = c • evalOrigin D := by
  ext <;> simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- The origin value of `MvPolynomial.pderiv 0` is `(1, 0)`. -/
@[simp, grind =]
theorem evalOrigin_pderiv_zero :
    evalOrigin (MvPolynomial.pderiv (0 : Fin 2) :
      _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) = (1, 0) := by
  ext <;> simp [MvPolynomial.pderiv_X]

/-- The origin value of `MvPolynomial.pderiv 1` is `(0, 1)`. -/
@[simp, grind =]
theorem evalOrigin_pderiv_one :
    evalOrigin (MvPolynomial.pderiv (1 : Fin 2) :
      _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) = (0, 1) := by
  ext <;> simp [MvPolynomial.pderiv_X]

end EvalOrigin

end Derivation

/-! ### Fixed-point isolation and character semi-invariance at the origin -/

namespace AlgebraicGeometry.Foliation

section CyclicSemiInvariance

section CommRing

variable {k : Type u} [CommRing k]

/-- If `D` is `χ`-semi-invariant under `diagonalPolyAlgEquiv ζ a₁ a₂`, then its origin value
satisfies `diagonalLinearAction ζ⁻¹ a₁ a₂ (evalOrigin D) = (χ : k) • evalOrigin D`. -/
theorem diagonalLinearAction_inv_evalOrigin_of_isSemiInvariant
    {ζ χ : kˣ} {a₁ a₂ : ℕ}
    {D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    (hD : Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ a₁ a₂) χ D) :
    diagonalLinearAction ζ⁻¹ a₁ a₂ (Derivation.evalOrigin D) =
      (χ : k) • Derivation.evalOrigin D := by
  have h0 := congrArg (MvPolynomial.eval 0)
    (Derivation.isSemiInvariant_iff_forall.mp hD (MvPolynomial.X 0))
  have h1 := congrArg (MvPolynomial.eval 0)
    (Derivation.isSemiInvariant_iff_forall.mp hD (MvPolynomial.X 1))
  rw [eval_zero_diagonalPolyAlgEquiv, diagonalPolyAlgEquiv_symm, diagonalPolyAlgEquiv_X_zero,
    Units.smul_def, D.map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C] at h0
  rw [eval_zero_diagonalPolyAlgEquiv, diagonalPolyAlgEquiv_symm, diagonalPolyAlgEquiv_X_one,
    Units.smul_def, D.map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C] at h1
  refine Prod.ext ?_ ?_
  · simpa only [diagonalLinearAction_fst, Units.smul_def, smul_eq_mul, Prod.smul_fst,
      Derivation.evalOrigin_fst] using h0
  · simpa only [diagonalLinearAction_snd, Units.smul_def, smul_eq_mul, Prod.smul_snd,
      Derivation.evalOrigin_snd] using h1

/-- Equivalent inverted form of origin semi-invariance: if `D` is `χ`-semi-invariant under
`diagonalPolyAlgEquiv ζ a₁ a₂`, then
`evalOrigin D = (χ : k) • diagonalLinearAction ζ a₁ a₂ (evalOrigin D)`. -/
theorem evalOrigin_eq_smul_diagonalLinearAction_of_isSemiInvariant
    {ζ χ : kˣ} {a₁ a₂ : ℕ}
    {D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    (hD : Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ a₁ a₂) χ D) :
    Derivation.evalOrigin D =
      (χ : k) • diagonalLinearAction ζ a₁ a₂ (Derivation.evalOrigin D) := by
  have h := congrArg (diagonalLinearAction ζ a₁ a₂)
    (diagonalLinearAction_inv_evalOrigin_of_isSemiInvariant hD)
  rwa [diagonalLinearAction_apply_inv, LinearMap.map_smul] at h

end CommRing

section IsDomain

variable {k : Type u} [CommRing k] [IsDomain k]

private theorem eq_zero_of_pow_smul_eq_self {ζ : kˣ} {a : ℕ} {u : k}
    (hζ : 2 ≤ orderOf ζ) (ha : (orderOf ζ).Coprime a) (hu : (ζ ^ a : kˣ) • u = u) :
    u = 0 := by
  by_contra hne
  have hmul : ((ζ ^ a : kˣ) : k) * u = 1 * u := by
    simpa only [Units.smul_def, smul_eq_mul, one_mul] using hu
  have hpow : ζ ^ a = 1 := Units.ext (mul_right_cancel₀ hne hmul)
  have hdvd : orderOf ζ ∣ a := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have h1 : orderOf ζ ∣ 1 := by
    rw [← ha.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)

/-- Over an integral domain `k`, if `ζ : kˣ` has finite multiplicative order `r ≥ 2` coprime to
both `a₁` and `a₂`, then `(0, 0)` is the unique fixed point of `diagonalLinearAction ζ a₁ a₂`. -/
theorem diagonalLinearAction_eq_self_iff {ζ : kˣ} {a₁ a₂ : ℕ}
    (hζ : 2 ≤ orderOf ζ) (ha₁ : (orderOf ζ).Coprime a₁) (ha₂ : (orderOf ζ).Coprime a₂)
    (p : k × k) :
    diagonalLinearAction ζ a₁ a₂ p = p ↔ p = (0, 0) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by rw [hp]; simp⟩
  exact Prod.ext
    (eq_zero_of_pow_smul_eq_self hζ ha₁ (congrArg Prod.fst hp))
    (eq_zero_of_pow_smul_eq_self hζ ha₂ (congrArg Prod.snd hp))

/-- Over an integral domain `k` with `2 ≤ orderOf ζ` coprime to `a₁` and `a₂`, every strictly
`diagonalPolyAlgEquiv ζ a₁ a₂`-invariant bivariate derivation (`χ = 1`) vanishes at the origin. -/
theorem evalOrigin_eq_zero_of_isSemiInvariant_diagonalPolyAlgEquiv_one
    {ζ χ : kˣ} {a₁ a₂ : ℕ}
    {D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    (hζ : 2 ≤ orderOf ζ) (ha₁ : (orderOf ζ).Coprime a₁) (ha₂ : (orderOf ζ).Coprime a₂)
    (hD : Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ a₁ a₂) χ D) (hχ : χ = 1) :
    Derivation.evalOrigin D = (0, 0) := by
  have heq := evalOrigin_eq_smul_diagonalLinearAction_of_isSemiInvariant hD
  rw [hχ, Units.val_one, one_smul] at heq
  exact (diagonalLinearAction_eq_self_iff hζ ha₁ ha₂ (Derivation.evalOrigin D)).mp heq.symm

/-- Over an integral domain `k` with `2 ≤ orderOf ζ` coprime to `a₁` and `a₂`, every
`χ`-semi-invariant bivariate derivation under `diagonalPolyAlgEquiv ζ a₁ a₂` that does not vanish
at the origin has nontrivial character `χ ≠ 1`. -/
theorem ne_one_of_isSemiInvariant_diagonalPolyAlgEquiv
    {ζ χ : kˣ} {a₁ a₂ : ℕ}
    {D : _root_.Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    (hζ : 2 ≤ orderOf ζ) (ha₁ : (orderOf ζ).Coprime a₁) (ha₂ : (orderOf ζ).Coprime a₂)
    (hD : Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ a₁ a₂) χ D)
    (hev : Derivation.evalOrigin D ≠ (0, 0)) :
    χ ≠ 1 :=
  fun hχ ↦ hev (evalOrigin_eq_zero_of_isSemiInvariant_diagonalPolyAlgEquiv_one hζ ha₁ ha₂ hD hχ)

end IsDomain

section Witnesses

/-- Over `ℚ` with the involution `ζ = -1 : ℚˣ` and weights `(1, 1)`, the coordinate derivation
`MvPolynomial.pderiv 0` is `(-1)`-semi-invariant with nonzero origin value `(1, 0)`. -/
theorem isSemiInvariant_pderiv_zero_diagonalPolyAlgEquiv_neg_one :
    Derivation.IsSemiInvariant (diagonalPolyAlgEquiv (-1 : ℚˣ) 1 1) (-1 : ℚˣ)
      (MvPolynomial.pderiv (0 : Fin 2) :
        _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ∧
      Derivation.evalOrigin (MvPolynomial.pderiv (0 : Fin 2) :
        _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ≠ (0, 0) := by
  refine ⟨?_, ?_⟩
  · rw [Derivation.isSemiInvariant_iff]
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [MvPolynomial.pderiv_X, Units.smul_def]
  · rw [Derivation.evalOrigin_pderiv_zero]
    intro h
    exact one_ne_zero (congrArg Prod.fst h)

/-- Over `ℚ` with `ζ = -1 : ℚˣ` and weights `(1, 1)`, the nonzero Euler-type derivation
`X 0 • pderiv 0` is strictly invariant (`χ = 1`) and vanishes at the origin. -/
theorem isSemiInvariant_X_zero_smul_pderiv_zero_diagonalPolyAlgEquiv_one :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv (0 : Fin 2) :
      _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ≠ 0 ∧
    Derivation.IsSemiInvariant (diagonalPolyAlgEquiv (-1 : ℚˣ) 1 1) 1
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv (0 : Fin 2) :
        _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ∧
    Derivation.evalOrigin
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv (0 : Fin 2) :
        _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = (0, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hX := _root_.Derivation.congr_fun h (MvPolynomial.X 0)
    simp [MvPolynomial.pderiv_X, MvPolynomial.X_ne_zero] at hX
  · rw [Derivation.isSemiInvariant_iff]
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [MvPolynomial.pderiv_X, Units.smul_def]
  · ext <;> simp

/-- Over `ℚ`, the mixed-parity derivation `pderiv 0 + X 0 • pderiv 0` is not `χ`-semi-invariant
under `diagonalPolyAlgEquiv (-1 : ℚˣ) 1 1` for any character `χ : ℚˣ` (including `χ = 1`). -/
theorem not_isSemiInvariant_pderiv_add_X_smul_pderiv (χ : ℚˣ) :
    ¬ Derivation.IsSemiInvariant (diagonalPolyAlgEquiv (-1 : ℚˣ) 1 1) χ
      (MvPolynomial.pderiv (0 : Fin 2) +
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv (0 : Fin 2) :
      _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) := by
  intro h
  have hX := Derivation.isSemiInvariant_iff_forall.mp h (MvPolynomial.X 0)
  rw [diagonalPolyAlgEquiv_symm, inv_neg, inv_one, diagonalPolyAlgEquiv_X_zero, pow_one,
    Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, map_neg, add_apply, smul_apply,
    MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, map_neg, map_add, map_one,
    diagonalPolyAlgEquiv_X_zero, pow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_smul] at hX
  have hev0 := congrArg (MvPolynomial.eval 0) hX
  have hev1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) hX
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hev0 hev1
  simp only [map_neg, map_add, map_one, MvPolynomial.eval_X, Pi.zero_apply, map_mul,
    MvPolynomial.eval_C] at hev0 hev1
  linarith

/-- Non-vacuity witness over `ℚ`: there exist a finite-order unit `ζ : ℚˣ` (`2 ≤ orderOf ζ`,
coprime to `(1, 1)`), a semi-invariant derivation with `evalOrigin ≠ (0, 0)`, a nonzero strictly
invariant derivation (`χ = 1`), and a derivation that is not `1`-semi-invariant. -/
private theorem exists_nontrivial_cyclicQuotient_semiInvariant_witnesses_rat :
    ∃ (ζ : ℚˣ)
      (D₁ D₂ D₃ : _root_.Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (χ₁ : ℚˣ),
      2 ≤ orderOf ζ ∧ (orderOf ζ).Coprime 1 ∧
      Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ 1 1) χ₁ D₁ ∧
      Derivation.evalOrigin D₁ ≠ (0, 0) ∧ χ₁ ≠ 1 ∧
      D₂ ≠ 0 ∧ Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ 1 1) 1 D₂ ∧
      Derivation.evalOrigin D₂ = (0, 0) ∧
      ¬ Derivation.IsSemiInvariant (diagonalPolyAlgEquiv ζ 1 1) 1 D₃ := by
  have hord : 2 ≤ orderOf (-1 : ℚˣ) := by simp
  have hcop : (orderOf (-1 : ℚˣ)).Coprime 1 := Nat.coprime_one_right _
  obtain ⟨hD₁, hev₁⟩ := isSemiInvariant_pderiv_zero_diagonalPolyAlgEquiv_neg_one
  obtain ⟨hD₂_ne, hD₂, hev₂⟩ := isSemiInvariant_X_zero_smul_pderiv_zero_diagonalPolyAlgEquiv_one
  refine ⟨-1, MvPolynomial.pderiv 0, MvPolynomial.X 0 • MvPolynomial.pderiv 0,
    MvPolynomial.pderiv 0 + MvPolynomial.X 0 • MvPolynomial.pderiv 0, -1,
    hord, hcop, hD₁, hev₁,
    ne_one_of_isSemiInvariant_diagonalPolyAlgEquiv hord hcop hcop hD₁ hev₁,
    hD₂_ne, hD₂, hev₂,
    not_isSemiInvariant_pderiv_add_X_smul_pderiv 1⟩

end Witnesses

end CyclicSemiInvariance

end AlgebraicGeometry.Foliation

end PaperLib
