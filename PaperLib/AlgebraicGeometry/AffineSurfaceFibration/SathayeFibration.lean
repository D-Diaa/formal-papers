module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlinthValuation
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.Basic

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.SathayeProof
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFibrationProof

/-!
# Sathaye $\mathbb{A}^1$- and $\mathbb{A}^2$-Fibration Theorems and Frobenius Sharpness Obstructions

This module defines schematic and geometric affine line and affine plane fiber predicates
(`Algebra.HasAffineLineFibers`, `Algebra.HasGeometricAffineLineFibers`,
`Algebra.HasGeometricAffinePlaneFibers`), proves the characteristic-zero
Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-Fibration Theorem under standard Lean axioms,
declares the
Sathaye $\mathbb{A}^2$-Fibration Theorem as a canonical `megatheorem`, proves their consequences
(including coordinate criteria), and constructs (under standard Lean axioms) base-case witnesses,
characteristic-two
Frobenius sharpness counterexamples, and characteristic-zero non-flat, non-finite-type, non-reduced
`TrivSqZeroExt` obstructions.

## Main declarations

- Fiber predicates & API: `Algebra.HasAffineLineFibers`, `Algebra.HasGeometricAffineLineFibers`,
  `Algebra.HasGeometricAffinePlaneFibers` (`_def`, `_iff`, `.of_algEquiv`, `AlgEquiv.*_iff`,
  base cases, base-change bridges, negative witnesses, and `[Nontrivial]` witnesses).
- standard Lean axioms $\mathbb{A}^1$-fibration theorem, canonical $\mathbb{A}^2$-fibration
  `megatheorem`, and
  consequences: `Algebra.nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers`,
  `Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers`,
  `Algebra.sathayeAffinePlaneFibrationProperty`, the schematic/iff forms, and
  `Algebra.isCoordinate_algebraMap_X_of_hasGeometricAffinePlaneFibers` /
  `Algebra.isCoordinate_algebraMap_X_of_hasGeometricAffineLineFibers`.
- Witnesses (under standard Lean axioms) & sharpness counterexamples: trivial and twisted base-case
  witnesses
  (`exists_sathayeLineFibration_baseCase_polynomial`,
  `sathayeLineFibration_baseCase_twistedQuotient`,
  `exists_sathayePlaneFibration_baseCase_mvPolynomial`,
  `sathayePlaneFibration_baseCase_twistedQuotient`), char-2 Frobenius obstructions
  (`charTwoFrobeniusLineIdeal`, `not_nonempty_algEquiv_polynomial_charTwoFrobeniusLine`,
  `not_nonempty_algEquiv_mvPolynomial_fin_two_charTwoFrobeniusPlane`), and char-0 non-flat /
  non-finite-type obstructions (`exists_charZero_hasAffineLineFibers_not_algEquiv_polynomial`,
  `exists_charZero_hasAffinePlaneFibers_not_algEquiv_mvPolynomial_fin_two`).
-/

@[expose] public section

open scoped TensorProduct
universe u

/-! ### 1. Schematic and geometric affine line and plane fiber predicates -/
namespace Algebra
section Predicates
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
/-- A commutative `R`-algebra `B` *has affine line fibers* over $\mathrm{Spec}(R)$ if for every
prime ideal $\mathfrak{p}$ of $R$, $\kappa(\mathfrak{p}) \otimes_R B \cong \kappa(\mathfrak{p})[Y]$
over $\kappa(\mathfrak{p})$. -/
def HasAffineLineFibers : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] Polynomial p.ResidueField)

/-- Definitional unfolding of `Algebra.HasAffineLineFibers`. -/
theorem hasAffineLineFibers_def : HasAffineLineFibers R B = ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] Polynomial p.ResidueField) := rfl

@[simp, grind =]
theorem hasAffineLineFibers_iff : HasAffineLineFibers R B ↔ ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] Polynomial p.ResidueField) := Iff.rfl

/-- A commutative `R`-algebra `B` *has geometric affine line fibers* over $\mathrm{Spec}(R)$ if for
every prime ideal $\mathfrak{p}$ of $R$, $\overline{\kappa(\mathfrak{p})} \otimes_R B \cong
\overline{\kappa(\mathfrak{p})}[Y]$ over `AlgebraicClosure p.ResidueField`. -/
def HasGeometricAffineLineFibers : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
      Polynomial (AlgebraicClosure p.ResidueField))

/-- Definitional unfolding of `Algebra.HasGeometricAffineLineFibers`. -/
theorem hasGeometricAffineLineFibers_def :
    HasGeometricAffineLineFibers R B = ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
        Polynomial (AlgebraicClosure p.ResidueField)) := rfl

@[simp, grind =]
theorem hasGeometricAffineLineFibers_iff :
    HasGeometricAffineLineFibers R B ↔ ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
        Polynomial (AlgebraicClosure p.ResidueField)) := Iff.rfl

/-- A commutative `R`-algebra `B` *has geometric affine plane fibers* over $\mathrm{Spec}(R)$ if for
every prime ideal $\mathfrak{p}$ of $R$, $\overline{\kappa(\mathfrak{p})} \otimes_R B \cong
\overline{\kappa(\mathfrak{p})}[Y_0, Y_1]$ over `AlgebraicClosure p.ResidueField`. -/
def HasGeometricAffinePlaneFibers : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
      MvPolynomial (Fin 2) (AlgebraicClosure p.ResidueField))

/-- Definitional unfolding of `Algebra.HasGeometricAffinePlaneFibers`. -/
theorem hasGeometricAffinePlaneFibers_def :
    HasGeometricAffinePlaneFibers R B = ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
        MvPolynomial (Fin 2) (AlgebraicClosure p.ResidueField)) := rfl

@[simp, grind =]
theorem hasGeometricAffinePlaneFibers_iff :
    HasGeometricAffinePlaneFibers R B ↔ ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((AlgebraicClosure p.ResidueField ⊗[R] B) ≃ₐ[AlgebraicClosure p.ResidueField]
        MvPolynomial (Fin 2) (AlgebraicClosure p.ResidueField)) := Iff.rfl
end Predicates
private noncomputable def mvPolynomialFinOneEquivPolynomial (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i ↦ Fin.cases Polynomial.X Fin.elim0 i)
    (Polynomial.aeval (MvPolynomial.X 0)) (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

/-- Over every commutative ring `R`, `Polynomial R` has affine line fibers. -/
theorem hasAffineLineFibers_polynomial (R : Type*) [CommRing R] :
    HasAffineLineFibers R (Polynomial R) := fun p _ ↦ ⟨(polyEquivTensor' R p.ResidueField).symm⟩

/-- Over every commutative ring `R`, `Polynomial R` has geometric affine line fibers. -/
theorem hasGeometricAffineLineFibers_polynomial (R : Type*) [CommRing R] :
    HasGeometricAffineLineFibers R (Polynomial R) :=
  fun p _ ↦ ⟨(polyEquivTensor' R (AlgebraicClosure p.ResidueField)).symm⟩

/-- Over every commutative ring `R`, `MvPolynomial (Fin 2) R` has geometric affine plane fibers. -/
theorem hasGeometricAffinePlaneFibers_mvPolynomial_fin_two (R : Type*) [CommRing R] :
    HasGeometricAffinePlaneFibers R (MvPolynomial (Fin 2) R) :=
  fun p _ ↦ ⟨MvPolynomial.algebraTensorAlgEquiv R (AlgebraicClosure p.ResidueField)⟩
section Transfer
variable {R B₁ B₂ : Type*} [CommRing R] [CommRing B₁] [CommRing B₂] [Algebra R B₁] [Algebra R B₂]
/-- `Algebra.HasAffineLineFibers` transfers forward along any `R`-algebra isomorphism. -/
theorem HasAffineLineFibers.of_algEquiv (h : HasAffineLineFibers R B₁) (e : B₁ ≃ₐ[R] B₂) :
    HasAffineLineFibers R B₂ := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; exact ⟨(Algebra.TensorProduct.congr
    (AlgEquiv.refl : p.ResidueField ≃ₐ[p.ResidueField] p.ResidueField) e.symm).trans φ⟩

/-- `Algebra.HasGeometricAffineLineFibers` transfers forward along any `R`-algebra isomorphism. -/
theorem HasGeometricAffineLineFibers.of_algEquiv (h : HasGeometricAffineLineFibers R B₁)
    (e : B₁ ≃ₐ[R] B₂) : HasGeometricAffineLineFibers R B₂ := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; let L := AlgebraicClosure p.ResidueField
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e.symm).trans φ⟩

/-- `Algebra.HasGeometricAffinePlaneFibers` transfers forward along any `R`-algebra isomorphism. -/
theorem HasGeometricAffinePlaneFibers.of_algEquiv (h : HasGeometricAffinePlaneFibers R B₁)
    (e : B₁ ≃ₐ[R] B₂) : HasGeometricAffinePlaneFibers R B₂ := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; let L := AlgebraicClosure p.ResidueField
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e.symm).trans φ⟩
end Transfer
end Algebra

namespace AlgEquiv
section FiberInvariance
variable {R B₁ B₂ : Type*} [CommRing R] [CommRing B₁] [CommRing B₂] [Algebra R B₁] [Algebra R B₂]
/-- Invariance of `Algebra.HasAffineLineFibers` across `R`-algebra isomorphisms. -/
theorem hasAffineLineFibers_iff (e : B₁ ≃ₐ[R] B₂) :
    Algebra.HasAffineLineFibers R B₁ ↔ Algebra.HasAffineLineFibers R B₂ :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- Invariance of `Algebra.HasGeometricAffineLineFibers` across `R`-algebra isomorphisms. -/
theorem hasGeometricAffineLineFibers_iff (e : B₁ ≃ₐ[R] B₂) :
    Algebra.HasGeometricAffineLineFibers R B₁ ↔ Algebra.HasGeometricAffineLineFibers R B₂ :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- Invariance of `Algebra.HasGeometricAffinePlaneFibers` across `R`-algebra isomorphisms. -/
theorem hasGeometricAffinePlaneFibers_iff (e : B₁ ≃ₐ[R] B₂) :
    Algebra.HasGeometricAffinePlaneFibers R B₁ ↔ Algebra.HasGeometricAffinePlaneFibers R B₂ :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩
end FiberInvariance
end AlgEquiv

namespace Algebra
section FiberBridges
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
/-- Every `R`-algebra isomorphic over `R` to `Polynomial R` has affine line fibers. -/
theorem hasAffineLineFibers_of_nonempty_algEquiv :
    Nonempty (B ≃ₐ[R] Polynomial R) → HasAffineLineFibers R B :=
  fun ⟨e⟩ ↦ (hasAffineLineFibers_polynomial R).of_algEquiv e.symm

/-- Every `R`-algebra isomorphic over `R` to `Polynomial R` has geometric affine line fibers. -/
theorem hasGeometricAffineLineFibers_of_nonempty_algEquiv :
    Nonempty (B ≃ₐ[R] Polynomial R) → HasGeometricAffineLineFibers R B :=
  fun ⟨e⟩ ↦ (hasGeometricAffineLineFibers_polynomial R).of_algEquiv e.symm

/-- Every `R`-algebra isomorphic over `R` to `MvPolynomial (Fin 2) R` has geometric affine plane
fibers. -/
theorem hasGeometricAffinePlaneFibers_of_nonempty_algEquiv :
    Nonempty (B ≃ₐ[R] MvPolynomial (Fin 2) R) → HasGeometricAffinePlaneFibers R B :=
  fun ⟨e⟩ ↦ (hasGeometricAffinePlaneFibers_mvPolynomial_fin_two R).of_algEquiv e.symm

/-- Schematic affine line fibers imply geometric affine line fibers by base change. -/
theorem HasAffineLineFibers.hasGeometricAffineLineFibers (h : HasAffineLineFibers R B) :
    HasGeometricAffineLineFibers R B := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; let K := p.ResidueField; let L := AlgebraicClosure K
  exact ⟨(((Algebra.TensorProduct.cancelBaseChange R K L L B).symm).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) φ)).trans
    (polyEquivTensor' K L).symm⟩

/-- Schematic affine plane fibers imply geometric affine plane fibers by base change. -/
theorem HasAffinePlaneFibers.hasGeometricAffinePlaneFibers (h : HasAffinePlaneFibers R B) :
    HasGeometricAffinePlaneFibers R B := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; let K := p.ResidueField; let L := AlgebraicClosure K
  exact ⟨(((Algebra.TensorProduct.cancelBaseChange R K L L B).symm).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) φ)).trans
    (MvPolynomial.algebraTensorAlgEquiv K L)⟩

/-- Adjoining one polynomial indeterminate to an `R`-algebra with geometric affine line fibers
yields an `R`-algebra with geometric affine plane fibers. -/
theorem HasGeometricAffineLineFibers.polynomial (h : HasGeometricAffineLineFibers R B) :
    HasGeometricAffinePlaneFibers R (Polynomial B) := fun p _ ↦ by
  obtain ⟨φ⟩ := h p; let L := AlgebraicClosure p.ResidueField
  exact ⟨((((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
    ((polyEquivTensor' R B).restrictScalars R)).trans
      (Algebra.TensorProduct.assoc R R L L B (Polynomial R)).symm).trans
      ((polyEquivTensor' R (L ⊗[R] B)).symm.restrictScalars L)).trans
      (Polynomial.mapAlgEquiv φ)).trans
      (((mvPolynomialFinOneEquivPolynomial (Polynomial L)).symm.restrictScalars L).trans
        (MvPolynomial.finZeroPolynomialEquiv L 1).symm)⟩
end FiberBridges
/-- Over every integral domain `R`, `R` does not have geometric affine line fibers. -/
theorem not_hasGeometricAffineLineFibers_self (R : Type*) [CommRing R] [IsDomain R] :
    ¬ HasGeometricAffineLineFibers R R := fun h ↦ by
  obtain ⟨φ⟩ := h (⊥ : Ideal R); let L := AlgebraicClosure (⊥ : Ideal R).ResidueField
  let ψ : L ≃ₐ[L] Polynomial L := (Algebra.TensorProduct.rid R L L).symm.trans φ
  have hdeg := congr_arg Polynomial.natDegree
    ((ψ.apply_symm_apply Polynomial.X).symm.trans (ψ.commutes _))
  simp at hdeg

/-- Over every integral domain `R`, `R` does not have affine line fibers. -/
theorem not_hasAffineLineFibers_self (R : Type*) [CommRing R] [IsDomain R] :
    ¬ HasAffineLineFibers R R :=
  fun h ↦ not_hasGeometricAffineLineFibers_self R h.hasGeometricAffineLineFibers

/-- Over every integral domain `R`, `Polynomial R` does not have geometric affine plane fibers,
since its geometric generic fiber has transcendence degree `1 ≠ 2`. -/
theorem not_hasGeometricAffinePlaneFibers_polynomial (R : Type*) [CommRing R] [IsDomain R] :
    ¬ HasGeometricAffinePlaneFibers R (Polynomial R) := fun h ↦ by
  obtain ⟨φ⟩ := h (⊥ : Ideal R); let L := AlgebraicClosure (⊥ : Ideal R).ResidueField
  have htr :=
    (((mvPolynomialFinOneEquivPolynomial L).trans (polyEquivTensor' R L)).trans φ).trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr; simp at htr

/-- Non-degenerate `[Nontrivial]` positive witness for `Algebra.HasAffineLineFibers`. -/
theorem exists_nontrivial_hasAffineLineFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), HasAffineLineFibers R B :=
  ⟨ℤ, Polynomial ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasAffineLineFibers_polynomial ℤ⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Algebra.HasAffineLineFibers`. -/
theorem exists_nontrivial_not_hasAffineLineFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), ¬ HasAffineLineFibers R B :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasAffineLineFibers_self ℤ⟩

/-- Non-degenerate `[Nontrivial]` positive witness for `Algebra.HasGeometricAffineLineFibers`. -/
theorem exists_nontrivial_hasGeometricAffineLineFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), HasGeometricAffineLineFibers R B :=
  ⟨ℤ, Polynomial ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasGeometricAffineLineFibers_polynomial ℤ⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Algebra.HasGeometricAffineLineFibers`. -/
theorem exists_nontrivial_not_hasGeometricAffineLineFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), ¬ HasGeometricAffineLineFibers R B :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasGeometricAffineLineFibers_self ℤ⟩

/-- Non-degenerate `[Nontrivial]` positive witness for `Algebra.HasGeometricAffinePlaneFibers`. -/
theorem exists_nontrivial_hasGeometricAffinePlaneFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), HasGeometricAffinePlaneFibers R B :=
  ⟨ℤ, MvPolynomial (Fin 2) ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hasGeometricAffinePlaneFibers_mvPolynomial_fin_two ℤ⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Algebra.HasGeometricAffinePlaneFibers`. -/
theorem exists_nontrivial_not_hasGeometricAffinePlaneFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), ¬ HasGeometricAffinePlaneFibers R B :=
  ⟨ℤ, Polynomial ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasGeometricAffinePlaneFibers_polynomial ℤ⟩

/-! ### 2. Sathaye $\mathbb{A}^1$- and $\mathbb{A}^2$-fibration megatheorems and corollaries -/
/-- **Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-Fibration Theorem** (Kambayashi–Miyanishi
1978; Sathaye 1983): over a characteristic-zero field `k`, every flat finite-type `k[T]`-algebra
`B` with geometric affine line fibers over $\mathrm{Spec}(k[T])$ is isomorphic over `k[T]` to
`Polynomial (Polynomial k)`. -/
theorem nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra (Polynomial k) B] [Algebra.FiniteType (Polynomial k) B]
    [Module.Flat (Polynomial k) B]
    (hfib : HasGeometricAffineLineFibers (Polynomial k) B) :
    Nonempty (B ≃ₐ[Polynomial k] Polynomial (Polynomial k)) := by
  -- Prove this A1 triviality through char-0 residue reduction,
  -- discrete valuation coordinate construction together with principal-ideal globalization for B.
  exact nonempty_algEquiv_polynomial_of_charZero_geometricAffineLineFibers hfib

/-- **Sathaye $\mathbb{A}^2$-Fibration Theorem** (Sathaye 1983, *Polynomial Ring in Two Variables
over a D.V.R.: A Criterion*, Invent. Math. 74, 159–168): over a characteristic-zero field `k`,
every flat finite-type `k[T]`-algebra `B` with geometric affine plane fibers over
$\mathrm{Spec}(k[T])$ is isomorphic over `k[T]` to `MvPolynomial (Fin 2) (Polynomial k)`. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra (Polynomial k) B] [Algebra.FiniteType (Polynomial k) B]
    [Module.Flat (Polynomial k) B]
    (hfib : HasGeometricAffinePlaneFibers (Polynomial k) B) :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) :=
  Polynomial.PlaneFibration.nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers
    ((hasGeometricAffinePlaneFibers_iff _ _).mp hfib)
section Corollaries
variable {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B] [Algebra (Polynomial k) B]
  [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B]
/-- Over a characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with schematic
affine line fibers is isomorphic over `k[T]` to `(k[T])[Y]`. -/
theorem nonempty_algEquiv_polynomial_of_hasAffineLineFibers
    (hfib : HasAffineLineFibers (Polynomial k) B) :
    Nonempty (B ≃ₐ[Polynomial k] Polynomial (Polynomial k)) :=
  nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers hfib.hasGeometricAffineLineFibers

/-- Over a characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` is isomorphic over
`k[T]` to `(k[T])[Y]` iff it has affine line fibers over $\mathrm{Spec}(k[T])$. -/
theorem nonempty_algEquiv_polynomial_iff_hasAffineLineFibers :
    Nonempty (B ≃ₐ[Polynomial k] Polynomial (Polynomial k)) ↔
      HasAffineLineFibers (Polynomial k) B :=
  ⟨hasAffineLineFibers_of_nonempty_algEquiv, nonempty_algEquiv_polynomial_of_hasAffineLineFibers⟩

/-- Over a characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` is isomorphic over
`k[T]` to `(k[T])[Y]` iff it has geometric affine line fibers over $\mathrm{Spec}(k[T])$. -/
theorem nonempty_algEquiv_polynomial_iff_hasGeometricAffineLineFibers :
    Nonempty (B ≃ₐ[Polynomial k] Polynomial (Polynomial k)) ↔
      HasGeometricAffineLineFibers (Polynomial k) B :=
  ⟨hasGeometricAffineLineFibers_of_nonempty_algEquiv,
    nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers⟩

/-- Over a characteristic-zero field `k`, every flat finite-type `k[T]`-algebra `B` with schematic
affine plane fibers is isomorphic over `k[T]` to `(k[T])[Y_0, Y_1]`. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_hasAffinePlaneFibers
    (hfib : HasAffinePlaneFibers (Polynomial k) B) :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) :=
  nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers
    hfib.hasGeometricAffinePlaneFibers

/-- Over a characteristic-zero field `k`, a flat finite-type `k[T]`-algebra `B` is isomorphic over
`k[T]` to `(k[T])[Y_0, Y_1]` iff it has geometric affine plane fibers over
$\mathrm{Spec}(k[T])$. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_iff_hasGeometricAffinePlaneFibers :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) ↔
      HasGeometricAffinePlaneFibers (Polynomial k) B :=
  ⟨hasGeometricAffinePlaneFibers_of_nonempty_algEquiv,
    nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers⟩

/-- Sathaye's $\mathbb{A}^2$-fibration theorem implies `Algebra.SathayeAffinePlaneFibrationProperty`
in every universe `u`. -/
theorem sathayeAffinePlaneFibrationProperty : SathayeAffinePlaneFibrationProperty.{u} :=
  fun _ _ _ _ _ _ _ _ hfib ↦ nonempty_algEquiv_mvPolynomial_fin_two_of_hasAffinePlaneFibers hfib
end Corollaries
private theorem finiteType_and_flat_of_algEquiv_mvPolynomial {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B] {n : ℕ}
    (e : B ≃ₐ[k] MvPolynomial (Fin n) k)
    (hgen : Nontrivial (AlgebraicClosure (⊥ : Ideal (Polynomial k)).ResidueField ⊗[Polynomial k]
      B)) : Algebra.FiniteType (Polynomial k) B ∧ Module.Flat (Polynomial k) B := by
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have hdom : IsDomain B := Function.Injective.isDomain e.toRingHom e.injective
  have hinj : Function.Injective (algebraMap (Polynomial k) B) := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf_ne
    let K := (⊥ : Ideal (Polynomial k)).ResidueField; let L := AlgebraicClosure K
    have hfL : algebraMap (Polynomial k) L f ≠ 0 := fun h0 ↦ by
      rw [IsScalarTower.algebraMap_apply (Polynomial k) K L] at h0
      exact (by simp [K, hf_ne] : algebraMap (Polynomial k) K f ≠ 0)
        ((algebraMap K L).injective (by simpa using h0))
    have h10 : (1 : L ⊗[Polynomial k] B) = 0 := by
      have : (1 : L ⊗[Polynomial k] B) =
          (algebraMap (Polynomial k) L f * (algebraMap (Polynomial k) L f)⁻¹) ⊗ₜ[Polynomial k]
            (1 : B) := by rw [mul_inv_cancel₀ hfL]; rfl
      rw [this, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, hf, zero_mul,
        TensorProduct.tmul_zero]
    exact zero_ne_one h10.symm
  refine ⟨Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) B, ?_⟩
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot]; ext b
  simp only [Submodule.mem_bot, Submodule.mem_torsion_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hb ↦ ⟨1, by simp [hb]⟩⟩
  change (r : Polynomial k) • b = 0 at hr; rw [Algebra.smul_def] at hr
  exact (mul_eq_zero.mp hr).resolve_left
    fun hr0 ↦ nonZeroDivisors.ne_zero r.2 (hinj (hr0.trans (map_zero _).symm))

/-- By Sathaye's $\mathbb{A}^2$-fibration theorem, if a `k[T]`-algebra `B` over a
characteristic-zero field `k` has geometric affine plane fibers and admits a compatible `k`-algebra
isomorphism `e : B ≃ₐ[k] MvPolynomial (Fin 3) k`, then
`e (algebraMap (Polynomial k) B Polynomial.X)` is a coordinate of `k[X_0, X_1, X_2]`. -/
theorem isCoordinate_algebraMap_X_of_hasGeometricAffinePlaneFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
    (hfib : HasGeometricAffinePlaneFibers (Polynomial k) B)
    (e : B ≃ₐ[k] MvPolynomial (Fin 3) k) :
    (e (algebraMap (Polynomial k) B Polynomial.X)).IsCoordinate := by
  obtain ⟨φ₀⟩ := (hasGeometricAffinePlaneFibers_iff _ _).mp hfib (⊥ : Ideal (Polynomial k))
  obtain ⟨_, _⟩ := finiteType_and_flat_of_algEquiv_mvPolynomial e φ₀.toEquiv.nontrivial
  obtain ⟨ψ⟩ := nonempty_algEquiv_mvPolynomial_fin_two_of_hasGeometricAffinePlaneFibers hfib
  refine ⟨0, (MvPolynomial.finZeroPolynomialEquiv k 2).trans ((ψ.symm.restrictScalars k).trans e),
    by simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
      MvPolynomial.finZeroPolynomialEquiv_X_zero]; rw [← MvPolynomial.algebraMap_eq,
      ψ.symm.commutes Polynomial.X]⟩

/-- By the Sathaye–Kambayashi–Miyanishi–Takeuchi $\mathbb{A}^1$-fibration theorem, if a
`k[T]`-algebra `B` over a characteristic-zero field `k` has geometric affine line fibers and admits
a compatible `k`-algebra isomorphism `e : B ≃ₐ[k] MvPolynomial (Fin 2) k`, then
`e (algebraMap (Polynomial k) B Polynomial.X)` is a coordinate of `k[X_0, X_1]`. -/
theorem isCoordinate_algebraMap_X_of_hasGeometricAffineLineFibers
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
    (hfib : HasGeometricAffineLineFibers (Polynomial k) B)
    (e : B ≃ₐ[k] MvPolynomial (Fin 2) k) :
    (e (algebraMap (Polynomial k) B Polynomial.X)).IsCoordinate := by
  obtain ⟨φ₀⟩ := (hasGeometricAffineLineFibers_iff _ _).mp hfib (⊥ : Ideal (Polynomial k))
  obtain ⟨_, _⟩ := finiteType_and_flat_of_algEquiv_mvPolynomial e φ₀.toEquiv.nontrivial
  obtain ⟨ψ⟩ := nonempty_algEquiv_polynomial_of_hasGeometricAffineLineFibers hfib
  let τ : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
    (MvPolynomial.finZeroPolynomialEquiv k 1).trans
      ((mvPolynomialFinOneEquivPolynomial (Polynomial k)).restrictScalars k)
  refine ⟨0, τ.trans ((ψ.symm.restrictScalars k).trans e), ?_⟩
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    show τ (MvPolynomial.X 0) = Polynomial.C Polynomial.X by
      simp [τ, mvPolynomialFinOneEquivPolynomial]]
  rw [← Polynomial.algebraMap_eq, ψ.symm.commutes Polynomial.X]

/-! ### 3. Base-case (under standard Lean axioms) witnesses for $\mathbb{A}^1$- and
$\mathbb{A}^2$-fibrations -/
/-- Under standard Lean axioms, trivial base-case witness for the $\mathbb{A}^1$-fibration
theorem. -/
theorem exists_sathayeLineFibration_baseCase_polynomial :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra (Polynomial ℚ) B),
      Algebra.FiniteType (Polynomial ℚ) B ∧ Module.Flat (Polynomial ℚ) B ∧
      HasGeometricAffineLineFibers (Polynomial ℚ) B ∧
      Nonempty (B ≃ₐ[Polynomial ℚ] Polynomial (Polynomial ℚ)) :=
  ⟨Polynomial (Polynomial ℚ), inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Flat.of_free, hasGeometricAffineLineFibers_polynomial (Polynomial ℚ), ⟨AlgEquiv.refl⟩⟩

private noncomputable def quotientGraphEquiv (R : Type*) [CommRing R] {n : ℕ}
    (g : MvPolynomial (Fin n) R) :
    (MvPolynomial (Fin (n + 1)) R ⧸
      Ideal.span {MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc g}) ≃ₐ[R]
        MvPolynomial (Fin n) R := by
  let p := MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc g
  let I := Ideal.span ({p} : Set (MvPolynomial (Fin (n + 1)) R))
  let fwd0 : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
    MvPolynomial.aeval (Fin.lastCases g MvPolynomial.X)
  have hren : ∀ q : MvPolynomial (Fin n) R, fwd0 (MvPolynomial.rename Fin.castSucc q) = q :=
    fun q ↦ by
      have h : fwd0.comp (MvPolynomial.rename Fin.castSucc) = AlgHom.id R _ :=
        MvPolynomial.algHom_ext fun i ↦ by simp [fwd0]
      exact congr_arg (fun f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R ↦ f q) h
  have hfwd0 : ∀ a ∈ I, fwd0 a = 0 := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, show fwd0 p = 0 by rw [show p = _ from rfl, map_sub, hren]; simp [fwd0], zero_mul]
  refine AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ I fwd0 hfwd0)
    ((Ideal.Quotient.mkₐ R I).comp (MvPolynomial.rename Fin.castSucc))
    (MvPolynomial.algHom_ext fun i ↦ hren _)
    (Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun i ↦
      Fin.lastCases (by
        change Ideal.Quotient.mk I (MvPolynomial.rename Fin.castSucc (fwd0 (MvPolynomial.X _))) =
          Ideal.Quotient.mk I (MvPolynomial.X (Fin.last n))
        rw [show fwd0 (MvPolynomial.X (Fin.last n)) = g by simp [fwd0], Ideal.Quotient.eq,
          show MvPolynomial.rename Fin.castSucc g - MvPolynomial.X (Fin.last n) = -p by
            simp only [p]; ring]
        exact I.neg_mem (Ideal.subset_span rfl))
      (fun j ↦ by
        change Ideal.Quotient.mk I (MvPolynomial.rename Fin.castSucc (fwd0 (MvPolynomial.X _))) =
          Ideal.Quotient.mk I (MvPolynomial.X j.castSucc)
        simp [fwd0]) i)

/-- Under standard Lean axioms, twisted linear quotient isomorphism: over any commutative ring `R`
and any `f, g : R`,
`R[X_0, X_1] ⧸ (X_1 - f X_0 - g)` is isomorphic over `R` to `Polynomial R`. -/
theorem nonempty_algEquiv_polynomial_twistedLineQuotient (R : Type*) [CommRing R] (f g : R) :
    Nonempty ((MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 1 - MvPolynomial.C f * MvPolynomial.X 0 - MvPolynomial.C g})
        ≃ₐ[R] Polynomial R) := by
  let h : MvPolynomial (Fin 1) R := MvPolynomial.C f * MvPolynomial.X 0 + MvPolynomial.C g
  have heq : Ideal.span {MvPolynomial.X 1 - MvPolynomial.C f * MvPolynomial.X 0 - MvPolynomial.C g}
      = Ideal.span {MvPolynomial.X (Fin.last 1) - MvPolynomial.rename Fin.castSucc h} := by
    congr 1; ext q; simp [h, Fin.last, sub_sub]
  exact ⟨(Ideal.quotientEquivAlgOfEq R heq).trans
    ((quotientGraphEquiv R h).trans (mvPolynomialFinOneEquivPolynomial R))⟩

/-- Under standard Lean axioms, nontrivial twisted base-case witness for the
$\mathbb{A}^1$-fibration theorem:
the twisted quotient `(ℚ[T])[X_0, X_1] ⧸ (X_1 - T X_0 - 1)` is nontrivial, of finite type, flat,
has geometric affine line fibers, and is isomorphic over `ℚ[T]` to `(ℚ[T])[Y]`. -/
theorem sathayeLineFibration_baseCase_twistedQuotient :
    let B := MvPolynomial (Fin 2) (Polynomial ℚ) ⧸
      Ideal.span {MvPolynomial.X 1 - MvPolynomial.C (Polynomial.X : Polynomial ℚ) *
        MvPolynomial.X 0 - MvPolynomial.C 1}
    Nontrivial B ∧ Algebra.FiniteType (Polynomial ℚ) B ∧ Module.Flat (Polynomial ℚ) B ∧
      HasGeometricAffineLineFibers (Polynomial ℚ) B ∧
      Nonempty (B ≃ₐ[Polynomial ℚ] Polynomial (Polynomial ℚ)) := by
  intro B
  obtain ⟨e⟩ := nonempty_algEquiv_polynomial_twistedLineQuotient (Polynomial ℚ) Polynomial.X 1
  have : Module.Flat (Polynomial ℚ) (Polynomial (Polynomial ℚ)) := Module.Flat.of_free
  exact ⟨e.toEquiv.nontrivial,
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective,
    Module.Flat.of_linearEquiv e.toLinearEquiv,
    hasGeometricAffineLineFibers_of_nonempty_algEquiv ⟨e⟩, ⟨e⟩⟩

/-- Under standard Lean axioms, trivial base-case witness for the $\mathbb{A}^2$-fibration
theorem. -/
theorem exists_sathayePlaneFibration_baseCase_mvPolynomial :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra (Polynomial ℚ) B),
      Algebra.FiniteType (Polynomial ℚ) B ∧ Module.Flat (Polynomial ℚ) B ∧
      HasGeometricAffinePlaneFibers (Polynomial ℚ) B ∧
      Nonempty (B ≃ₐ[Polynomial ℚ] MvPolynomial (Fin 2) (Polynomial ℚ)) := by
  have : Module.Free (Polynomial ℚ) (MvPolynomial (Fin 2) (Polynomial ℚ)) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (Fin 2) (Polynomial ℚ))
  exact ⟨MvPolynomial (Fin 2) (Polynomial ℚ), inferInstance, inferInstance, inferInstance,
    inferInstance, Module.Flat.of_free,
    hasGeometricAffinePlaneFibers_mvPolynomial_fin_two (Polynomial ℚ), ⟨AlgEquiv.refl⟩⟩

/-- Under standard Lean axioms, twisted nonlinear quotient isomorphism: over any commutative ring
`R` and any `f : R`,
`R[X_0, X_1, X_2] ⧸ (X_2 - f X_0 - X_1^2)` is isomorphic over `R` to `MvPolynomial (Fin 2) R`. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_twistedPlaneQuotient (R : Type*) [CommRing R]
    (f : R) :
    Nonempty ((MvPolynomial (Fin 3) R ⧸
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.C f * MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2})
        ≃ₐ[R] MvPolynomial (Fin 2) R) := by
  let h : MvPolynomial (Fin 2) R := MvPolynomial.C f * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2
  have heq :
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.C f * MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2} =
      Ideal.span {MvPolynomial.X (Fin.last 2) - MvPolynomial.rename Fin.castSucc h} := by
    congr 1; ext q; simp [h, Fin.last, sub_sub]
  exact ⟨(Ideal.quotientEquivAlgOfEq R heq).trans (quotientGraphEquiv R h)⟩

/-- Under standard Lean axioms, nontrivial twisted base-case witness for the
$\mathbb{A}^2$-fibration theorem:
the twisted quotient `(ℚ[T])[X_0, X_1, X_2] ⧸ (X_2 - T X_0 - X_1^2)` is nontrivial, of finite
type, flat, has geometric affine plane fibers, and is isomorphic over `ℚ[T]` to
`(ℚ[T])[Y_0, Y_1]`. -/
theorem sathayePlaneFibration_baseCase_twistedQuotient :
    let B := MvPolynomial (Fin 3) (Polynomial ℚ) ⧸
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.C (Polynomial.X : Polynomial ℚ) *
        MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2}
    Nontrivial B ∧ Algebra.FiniteType (Polynomial ℚ) B ∧ Module.Flat (Polynomial ℚ) B ∧
      HasGeometricAffinePlaneFibers (Polynomial ℚ) B ∧
      Nonempty (B ≃ₐ[Polynomial ℚ] MvPolynomial (Fin 2) (Polynomial ℚ)) := by
  intro B
  obtain ⟨e⟩ :=
    nonempty_algEquiv_mvPolynomial_fin_two_twistedPlaneQuotient (Polynomial ℚ) Polynomial.X
  have : Module.Free (Polynomial ℚ) (MvPolynomial (Fin 2) (Polynomial ℚ)) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (Fin 2) (Polynomial ℚ))
  have : Module.Flat (Polynomial ℚ) (MvPolynomial (Fin 2) (Polynomial ℚ)) := Module.Flat.of_free
  exact ⟨e.toEquiv.nontrivial,
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective,
    Module.Flat.of_linearEquiv e.toLinearEquiv,
    hasGeometricAffinePlaneFibers_of_nonempty_algEquiv ⟨e⟩, ⟨e⟩⟩

/-! ### 4. Under standard Lean axioms, characteristic-two Frobenius sharpness counterexamples -/
/-- The characteristic-two inseparable Frobenius ideal
`(X_1^2 - X_0 - T X_0^2)` in `𝔽_2[T][X_0, X_1]`. -/
noncomputable def charTwoFrobeniusLineIdeal : Ideal (MvPolynomial (Fin 2) (Polynomial (ZMod 2))) :=
  Ideal.span {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 -
    MvPolynomial.C (Polynomial.X : Polynomial (ZMod 2)) * MvPolynomial.X 0 ^ 2}

/-- Definitional unfolding of `Algebra.charTwoFrobeniusLineIdeal`. -/
theorem charTwoFrobeniusLineIdeal_def :
    charTwoFrobeniusLineIdeal =
      Ideal.span {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 -
        MvPolynomial.C (Polynomial.X : Polynomial (ZMod 2)) * MvPolynomial.X 0 ^ 2} := rfl

private theorem two_eq_zero_polyZMod2 : (2 : Polynomial (ZMod 2)) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0; rw [show (2 : ZMod 2) = 0 by decide, map_zero]

private theorem charTwoFrobeniusLine_rel :
    Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 1) ^ 2 =
      Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0) +
        algebraMap (Polynomial (ZMod 2)) _ Polynomial.X *
          Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0) ^ 2 := by
  have h0 : Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 1) ^ 2 -
      Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0) -
      Ideal.Quotient.mk charTwoFrobeniusLineIdeal
        (MvPolynomial.C (Polynomial.X : Polynomial (ZMod 2))) *
        Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      charTwoFrobeniusLineIdeal_def]
    exact Ideal.subset_span rfl
  change _ = _ + Ideal.Quotient.mk charTwoFrobeniusLineIdeal
    (MvPolynomial.C (Polynomial.X : Polynomial (ZMod 2))) * _
  exact sub_eq_zero.mp (by rw [← h0]; ring)

/-- `𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2)` is of finite type over `𝔽_2[T]`. -/
theorem finiteType_charTwoFrobeniusLine :
    Algebra.FiniteType (Polynomial (ZMod 2))
      (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal) :=
  Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (Polynomial (ZMod 2)) charTwoFrobeniusLineIdeal)
    Ideal.Quotient.mk_surjective

/-- `𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2)` is flat over `𝔽_2[T]` (free of rank `2` over
`(𝔽_2[T])[X_0]`). -/
theorem flat_charTwoFrobeniusLine :
    Module.Flat (Polynomial (ZMod 2))
      (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal) := by
  let B := MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal
  let S := Polynomial (Polynomial (ZMod 2))
  let c : S := Polynomial.X + Polynomial.C (Polynomial.X : Polynomial (ZMod 2)) * Polynomial.X ^ 2
  let q : Polynomial S := Polynomial.X ^ 2 - Polynomial.C c
  have hq_monic : q.Monic := (Polynomial.monic_X_pow 2).sub_of_left <| by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide : (0 : WithBot ℕ) < 2)
  let fwd0 : MvPolynomial (Fin 2) (Polynomial (ZMod 2)) →ₐ[Polynomial (ZMod 2)] AdjoinRoot q :=
    MvPolynomial.aeval ![algebraMap S (AdjoinRoot q) Polynomial.X, AdjoinRoot.root q]
  have hfwd0 : ∀ a ∈ charTwoFrobeniusLineIdeal, fwd0 a = 0 := fun a ha ↦ by
    rw [charTwoFrobeniusLineIdeal_def] at ha; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hroot : AdjoinRoot.root q ^ 2 = algebraMap S _ c := sub_eq_zero.mp <| by
      simpa only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using
        (AdjoinRoot.aeval_eq q).trans AdjoinRoot.mk_self
    have hT : algebraMap S (AdjoinRoot q) (Polynomial.C (Polynomial.X : Polynomial (ZMod 2))) =
        algebraMap (Polynomial (ZMod 2)) (AdjoinRoot q) Polynomial.X := by
      rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (Polynomial (ZMod 2)) S (AdjoinRoot q)]
    simp only [map_mul, map_sub, map_pow, fwd0, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, hroot, c, map_add, hT]; ring
  let fwd := Ideal.Quotient.liftₐ charTwoFrobeniusLineIdeal fwd0 hfwd0
  let invS : Polynomial (Polynomial (ZMod 2)) →ₐ[Polynomial (ZMod 2)] B :=
    Polynomial.aeval (Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0))
  let inv0 : Polynomial S →ₐ[Polynomial (ZMod 2)] B :=
    Polynomial.eval₂AlgHom invS (Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 1))
      (fun _ ↦ mul_comm _ _)
  have hinv0 : ∀ a ∈ Ideal.span ({q} : Set (Polynomial S)), inv0 a = 0 := fun a ha ↦ by
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hq0 : inv0 q = 0 := by
      rw [show q = Polynomial.X ^ 2 - Polynomial.C c from rfl, map_sub, map_pow,
        show inv0 Polynomial.X = _ from Polynomial.eval₂_X _ _,
        show inv0 (Polynomial.C c) = invS c from Polynomial.eval₂_C _ _]
      simp only [c, invS, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [charTwoFrobeniusLine_rel, sub_self]
    rw [map_mul, hq0, zero_mul]
  let inv : AdjoinRoot q →ₐ[Polynomial (ZMod 2)] B :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) inv0 hinv0
  have hfwd0_0 : fwd0 (MvPolynomial.X 0) =
      Ideal.Quotient.mk (Ideal.span {q}) (Polynomial.C Polynomial.X) := by
    rw [show fwd0 (MvPolynomial.X 0) = algebraMap S (AdjoinRoot q) Polynomial.X by simp [fwd0]]; rfl
  have hfwd0_1 : fwd0 (MvPolynomial.X 1) = Ideal.Quotient.mk (Ideal.span {q}) Polynomial.X := by
    rw [show fwd0 (MvPolynomial.X 1) = AdjoinRoot.root q by simp [fwd0]]; rfl
  let e : B ≃ₐ[Polynomial (ZMod 2)] AdjoinRoot q :=
    AlgEquiv.ofAlgHom fwd inv
      (Ideal.Quotient.algHom_ext (Polynomial (ZMod 2)) <| Polynomial.algHom_ext'
        (Polynomial.algHom_ext <| by
          change fwd (inv0 (Polynomial.C Polynomial.X)) = _
          rw [show inv0 (Polynomial.C Polynomial.X) = invS Polynomial.X from Polynomial.eval₂_C _ _,
            show invS Polynomial.X = _ from Polynomial.aeval_X _]; exact hfwd0_0)
        (by change fwd (inv0 Polynomial.X) = _
            rw [show inv0 Polynomial.X = _ from Polynomial.eval₂_X _ _]; exact hfwd0_1))
      (Ideal.Quotient.algHom_ext (Polynomial (ZMod 2)) <| MvPolynomial.algHom_ext fun i ↦ by
        fin_cases i
        · change inv (fwd0 (MvPolynomial.X 0)) = _
          rw [hfwd0_0]; exact (Polynomial.eval₂_C _ _).trans (Polynomial.aeval_X _)
        · change inv (fwd0 (MvPolynomial.X 1)) = _; rw [hfwd0_1]; exact Polynomial.eval₂_X _ _)
  have : Module.Free S (AdjoinRoot q) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hq_monic).basis
  have : Module.Flat S (AdjoinRoot q) := Module.Flat.of_free
  have : Module.Flat (Polynomial (ZMod 2)) S := Module.Flat.of_free
  have : Module.Flat (Polynomial (ZMod 2)) (AdjoinRoot q) :=
    Module.Flat.trans (Polynomial (ZMod 2)) S (AdjoinRoot q)
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- Every geometric fiber of `𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2)` over
$\mathrm{Spec}(\mathbb{F}_2[T])$ is isomorphic to the affine line via `U = X_1 + s X_0`
(`s^2 = T`). -/
theorem hasGeometricAffineLineFibers_charTwoFrobeniusLine :
    HasGeometricAffineLineFibers (Polynomial (ZMod 2))
      (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal) := fun p _ ↦ by
  let R := Polynomial (ZMod 2); let B := MvPolynomial (Fin 2) R ⧸ charTwoFrobeniusLineIdeal
  let L := AlgebraicClosure p.ResidueField
  have h2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap R L) 2, two_eq_zero_polyZMod2, map_zero]
  have h2P : (2 : Polynomial L) = 0 := by
    rw [← map_ofNat (Polynomial.C : L →+* Polynomial L) 2, h2L, map_zero]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R L Polynomial.X) zero_lt_two
  let φ0 : MvPolynomial (Fin 2) R →ₐ[R] Polynomial L :=
    MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X + Polynomial.C s * Polynomial.X ^ 2]
  have hφ0 : ∀ a ∈ charTwoFrobeniusLineIdeal, φ0 a = 0 := fun a ha ↦ by
    rw [charTwoFrobeniusLineIdeal_def] at ha; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp only [map_mul, map_sub, map_pow, φ0, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply R L (Polynomial L)]
    rw [← hs, map_pow, show (Polynomial.X + Polynomial.C s * Polynomial.X ^ 2) ^ 2 -
      Polynomial.X ^ 2 - Polynomial.C s ^ 2 * (Polynomial.X ^ 2) ^ 2 =
      (2 : Polynomial L) * (Polynomial.C s * Polynomial.X ^ 3) by ring, h2P, zero_mul, zero_mul]
  let fwd : (L ⊗[R] B) →ₐ[L] Polynomial L :=
    Algebra.TensorProduct.lift (Algebra.ofId L (Polynomial L))
      (Ideal.Quotient.liftₐ charTwoFrobeniusLineIdeal φ0 hφ0) (fun _ _ ↦ mul_comm _ _)
  let x0 : B := Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0)
  let x1 : B := Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 1)
  let inv : Polynomial L →ₐ[L] (L ⊗[R] B) := Polynomial.aeval ((1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0)
  refine ⟨AlgEquiv.ofAlgHom fwd inv (Polynomial.algHom_ext <| by
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, inv, Polynomial.aeval_X,
      map_add]
    change Polynomial.C 1 * φ0 (MvPolynomial.X 1) + Polynomial.C s * φ0 (MvPolynomial.X 0) = _
    simp only [map_one, one_mul, φ0, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show Polynomial.X + Polynomial.C s * Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X ^ 2 =
      Polynomial.X + (2 : Polynomial L) * (Polynomial.C s * Polynomial.X ^ 2) by ring,
      h2P, zero_mul, add_zero]) ?_⟩
  refine Algebra.TensorProduct.ext (by ext) (Ideal.Quotient.algHom_ext R <|
    MvPolynomial.algHom_ext fun i ↦ ?_)
  have h2T : (2 : L ⊗[R] B) = 0 := by
    rw [← map_ofNat (algebraMap L (L ⊗[R] B)) 2, h2L, map_zero]
  have h2B : (2 : B) = 0 := by rw [← map_ofNat (algebraMap R B) 2, two_eq_zero_polyZMod2, map_zero]
  have hx0_eq : x1 ^ 2 + algebraMap R B Polynomial.X * x0 ^ 2 = x0 := by
    rw [charTwoFrobeniusLine_rel, show x0 + algebraMap R B Polynomial.X * x0 ^ 2 +
      algebraMap R B Polynomial.X * x0 ^ 2 = x0 + (2 : B) * (algebraMap R B Polynomial.X * x0 ^ 2)
      by ring, h2B, zero_mul, add_zero]
  have hu2 : ((1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0) ^ 2 = (1 : L) ⊗ₜ[R] x0 := by
    rw [show ((1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0) ^ 2 = ((1 : L) ⊗ₜ[R] x1) ^ 2 +
      (2 : L ⊗[R] B) * ((1 : L) ⊗ₜ[R] x1 * (s ⊗ₜ[R] x0)) + (s ⊗ₜ[R] x0) ^ 2 by ring,
      h2T, zero_mul, add_zero, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, hs, show algebraMap R L Polynomial.X = (Polynomial.X : R) • (1 : L) by
        rw [Algebra.smul_def, mul_one], TensorProduct.smul_tmul, Algebra.smul_def,
      ← TensorProduct.tmul_add, hx0_eq]
  fin_cases i
  · change inv (Polynomial.C 1 * φ0 (MvPolynomial.X 0)) = (1 : L) ⊗ₜ[R] x0
    rw [map_one, one_mul, show φ0 (MvPolynomial.X 0) = Polynomial.X ^ 2 by simp [φ0], map_pow,
      show inv Polynomial.X = (1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0 by simp [inv], hu2]
  · change inv (Polynomial.C 1 * φ0 (MvPolynomial.X 1)) = (1 : L) ⊗ₜ[R] x1
    rw [map_one, one_mul, show φ0 (MvPolynomial.X 1) = Polynomial.X + Polynomial.C s *
      Polynomial.X ^ 2 by simp [φ0], map_add, map_mul, map_pow, Polynomial.aeval_C,
      show inv Polynomial.X = (1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0 by simp [inv], hu2,
      Algebra.TensorProduct.algebraMap_apply, show algebraMap L L s = s from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      show (1 : L) ⊗ₜ[R] x1 + s ⊗ₜ[R] x0 + s ⊗ₜ[R] x0 =
        (1 : L) ⊗ₜ[R] x1 + (2 : L ⊗[R] B) * (s ⊗ₜ[R] x0) by ring, h2T, zero_mul, add_zero]

private theorem not_injective_algHom_mvPolynomial_charTwoFrobeniusLine {ι : Type*}
    (φ : (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal)
      →ₐ[Polynomial (ZMod 2)] MvPolynomial ι (Polynomial (ZMod 2))) :
    ¬ Function.Injective φ := fun hinj ↦ by
  classical
  let B := MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal
  let x0 : B := Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 0)
  let f := φ x0; let g := φ (Ideal.Quotient.mk charTwoFrobeniusLineIdeal (MvPolynomial.X 1))
  have hfg : g ^ 2 = f + MvPolynomial.C (Polynomial.X : Polynomial (ZMod 2)) * f ^ 2 := by
    have h1 := congr_arg φ charTwoFrobeniusLine_rel
    rwa [map_pow, map_add, map_mul, map_pow, φ.commutes (Polynomial.X : Polynomial (ZMod 2)),
      MvPolynomial.algebraMap_eq] at h1
  have hf_deg : f.totalDegree = 0 := by
    by_contra hne
    obtain ⟨β, hβ_mem, hβ_deg⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.mpr fun h0 ↦ hne (by simp [h0])) (fun s ↦ s.sum fun _ e ↦ e)
    have hc_ne : f.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ_mem
    have h2β_zero : f.coeff (2 • β) = 0 := by
      by_contra hnz
      have hle : (2 • β).sum (fun _ e ↦ e) ≤ f.totalDegree :=
        Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e)
          (MvPolynomial.mem_support_iff.mpr hnz)
      have h2sum : (2 • β).sum (fun _ e ↦ e) = 2 * β.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_of_support_subset _ (Finsupp.support_smul (b := 2) (g := β)) _
          (fun _ _ ↦ rfl)]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finsupp.sum]
      have : β.sum (fun _ e ↦ e) = f.totalDegree := hβ_deg.symm; omega
    have hcoeff : (g.coeff β) ^ 2 = Polynomial.X * (f.coeff β) ^ 2 := by
      have h1 := congr_arg (fun p : MvPolynomial ι (Polynomial (ZMod 2)) ↦ p.coeff (2 • β)) hfg
      rwa [MvPolynomial.coeff_sq_two_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h2β_zero,
        zero_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sq_two_smul] at h1
    have hc2_ne : (f.coeff β) ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
    have ha_ne : g.coeff β ≠ 0 := fun ha0 ↦ mul_ne_zero Polynomial.X_ne_zero hc2_ne
      (by rw [← hcoeff, ha0, zero_pow (by decide : 2 ≠ 0)])
    have hdeg_eq := congr_arg Polynomial.natDegree hcoeff
    rw [sq, Polynomial.natDegree_mul ha_ne ha_ne, Polynomial.natDegree_mul Polynomial.X_ne_zero
      hc2_ne, Polynomial.natDegree_X, sq, Polynomial.natDegree_mul hc_ne hc_ne] at hdeg_eq; omega
  have hx0_alg : x0 = algebraMap (Polynomial (ZMod 2)) B (f.coeff 0) := hinj (by
    rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf_deg)
  let ev0 : MvPolynomial (Fin 2) (Polynomial (ZMod 2)) →+* Polynomial (ZMod 2) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom 0))
      ![Polynomial.X ^ 2, Polynomial.X]
  have hev0 : ∀ a ∈ charTwoFrobeniusLineIdeal, ev0 a = 0 := fun a ha ↦ by
    rw [charTwoFrobeniusLineIdeal_def] at ha; obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp only [map_mul, map_sub, map_pow, ev0, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_zero, zero_mul, sub_self]
  let ev : B →+* Polynomial (ZMod 2) := Ideal.Quotient.lift charTwoFrobeniusLineIdeal ev0 hev0
  have hev_eq := congr_arg ev hx0_alg
  rw [show ev x0 = Polynomial.X ^ 2 by change ev0 (MvPolynomial.X 0) = _; simp [ev0],
    show ev (algebraMap (Polynomial (ZMod 2)) B (f.coeff 0)) = Polynomial.C ((f.coeff 0).eval 0)
      by change ev0 (MvPolynomial.C (f.coeff 0)) = _; simp [ev0]] at hev_eq
  have hdeg := congr_arg Polynomial.natDegree hev_eq; simp at hdeg

/-- **Characteristic-two sharpness for Sathaye's $\mathbb{A}^1$-fibration theorem**:
`𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2)` is not isomorphic over `𝔽_2[T]` to
`Polynomial (Polynomial (ZMod 2))`. -/
theorem not_nonempty_algEquiv_polynomial_charTwoFrobeniusLine :
    ¬ Nonempty ((MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal)
      ≃ₐ[Polynomial (ZMod 2)] Polynomial (Polynomial (ZMod 2))) := fun ⟨e⟩ ↦
  not_injective_algHom_mvPolynomial_charTwoFrobeniusLine
    (((mvPolynomialFinOneEquivPolynomial (Polynomial (ZMod 2))).symm.toAlgHom).comp e.toAlgHom)
    ((mvPolynomialFinOneEquivPolynomial _).symm.injective.comp e.injective)

/-- `(𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2))[Z]` is of finite type over `𝔽_2[T]`. -/
theorem finiteType_charTwoFrobeniusPlane :
    Algebra.FiniteType (Polynomial (ZMod 2))
      (Polynomial (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal)) := by
  have := finiteType_charTwoFrobeniusLine; infer_instance

/-- `(𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2))[Z]` is flat over `𝔽_2[T]`. -/
theorem flat_charTwoFrobeniusPlane :
    Module.Flat (Polynomial (ZMod 2))
      (Polynomial (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal)) := by
  let B₁ := MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal
  have := flat_charTwoFrobeniusLine; have : Module.Flat B₁ (Polynomial B₁) := Module.Flat.of_free
  exact Module.Flat.trans (Polynomial (ZMod 2)) B₁ (Polynomial B₁)

/-- Every geometric fiber of `(𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2))[Z]` over
$\mathrm{Spec}(\mathbb{F}_2[T])$ is isomorphic to the affine plane. -/
theorem hasGeometricAffinePlaneFibers_charTwoFrobeniusPlane :
    HasGeometricAffinePlaneFibers (Polynomial (ZMod 2))
      (Polynomial (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal)) :=
  hasGeometricAffineLineFibers_charTwoFrobeniusLine.polynomial

/-- **Characteristic-two sharpness for Sathaye's $\mathbb{A}^2$-fibration theorem**:
`(𝔽_2[T][X_0, X_1] ⧸ (X_1^2 - X_0 - T X_0^2))[Z]` is not isomorphic over `𝔽_2[T]` to
`MvPolynomial (Fin 2) (Polynomial (ZMod 2))`. -/
theorem not_nonempty_algEquiv_mvPolynomial_fin_two_charTwoFrobeniusPlane :
    ¬ Nonempty (Polynomial (MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸
      charTwoFrobeniusLineIdeal) ≃ₐ[Polynomial (ZMod 2)]
        MvPolynomial (Fin 2) (Polynomial (ZMod 2))) := fun ⟨e⟩ ↦
  let B₁ := MvPolynomial (Fin 2) (Polynomial (ZMod 2)) ⧸ charTwoFrobeniusLineIdeal
  let ιC : B₁ →ₐ[Polynomial (ZMod 2)] Polynomial B₁ :=
    { Polynomial.C with commutes' := fun _ ↦ rfl }
  not_injective_algHom_mvPolynomial_charTwoFrobeniusLine (e.toAlgHom.comp ιC)
    (e.injective.comp Polynomial.C_injective)

/-! ### 5. Under standard Lean axioms, characteristic-zero non-flat / non-finite-type
`TrivSqZeroExt` obstructions -/
private theorem trivSqZeroExt_sharpness_aux (A : Type) [CommRing A] [IsDomain A]
    [Algebra (Polynomial ℚ) A] (ε : A →ₐ[Polynomial ℚ] Polynomial ℚ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial ℚ) B),
      (∀ (K : Type) [Field K] [Algebra (Polynomial ℚ) K],
        Nonempty ((K ⊗[Polynomial ℚ] B) ≃ₐ[K] (K ⊗[Polynomial ℚ] A))) ∧
      ¬ IsReduced B ∧ ¬ Module.Flat (Polynomial ℚ) B ∧ ¬ Algebra.FiniteType (Polynomial ℚ) B ∧
      ¬ Nonempty (B ≃ₐ[Polynomial ℚ] A) := by
  classical
  let X : Polynomial ℚ := Polynomial.X
  let L := Localization.Away X
  let M := L ⧸ LinearMap.range (Algebra.linearMap (Polynomial ℚ) L)
  let : Module A M := Module.compHom M ε.toRingHom
  let εOp : Aᵐᵒᵖ →+* Polynomial ℚ :=
    { toFun := fun a ↦ ε a.unop, map_one' := map_one ε, map_zero' := map_zero ε,
      map_mul' := fun a b ↦ by rw [MulOpposite.unop_mul, map_mul, mul_comm],
      map_add' := fun a b ↦ map_add ε a.unop b.unop }
  let : Module Aᵐᵒᵖ M := Module.compHom M εOp
  let : IsCentralScalar A M := ⟨fun _ _ ↦ rfl⟩
  let : SMulCommClass A Aᵐᵒᵖ M := ⟨fun a b m ↦ smul_comm (ε a) (ε b.unop) m⟩
  let : IsScalarTower (Polynomial ℚ) A M :=
    ⟨fun r a m ↦ (congr_arg (· • m) (map_smul ε r a)).trans (smul_assoc r (ε a) m)⟩
  let : IsScalarTower (Polynomial ℚ) Aᵐᵒᵖ M :=
    ⟨fun r a m ↦ (congr_arg (· • m) (map_smul ε r a.unop)).trans (smul_assoc r (ε a.unop) m)⟩
  let B := TrivSqZeroExt A M; let : CommRing B := TrivSqZeroExt.commRing
  let : Algebra (Polynomial ℚ) B := TrivSqZeroExt.algebra' (Polynomial ℚ) A M
  have hX_ne : X ≠ 0 := Polynomial.X_ne_zero
  have hinj_loc : Function.Injective (algebraMap (Polynomial ℚ) L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hX_ne))
  let invX : L := IsLocalization.Away.invSelf (S := L) X
  have hX_invX : algebraMap (Polynomial ℚ) L X * invX = 1 :=
    IsLocalization.Away.mul_invSelf (S := L) X
  let m0 : M := Submodule.Quotient.mk invX
  have hm0_ne : m0 ≠ 0 := fun h0 ↦ by
    rw [Submodule.Quotient.mk_eq_zero] at h0; obtain ⟨f, hf⟩ := h0
    have h1 : algebraMap (Polynomial ℚ) L (X * f) = algebraMap (Polynomial ℚ) L 1 := by
      rw [map_mul, map_one, show algebraMap (Polynomial ℚ) L f = invX from hf, hX_invX]
    simpa [X] using congr_arg (Polynomial.eval 0) (hinj_loc h1)
  have hXm0 : X • m0 = 0 := by
    change Submodule.Quotient.mk (X • invX) = 0
    rw [Submodule.Quotient.mk_eq_zero, Algebra.smul_def, hX_invX]
    exact ⟨1, map_one (algebraMap (Polynomial ℚ) L)⟩
  have hM_torsion : ∀ m : M, ∃ n : ℕ, X ^ n • m = 0 := fun m ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers X) x
    obtain ⟨n, hn⟩ := s.2; refine ⟨n, ?_⟩
    change Submodule.Quotient.mk (X ^ n • x) = 0
    rw [Submodule.Quotient.mk_eq_zero, Algebra.smul_def, mul_comm]
    exact ⟨a, by simpa [← hn] using hs.symm⟩
  have hM_div : ∀ m : M, ∃ m' : M, X • m' = m := fun m ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨Submodule.Quotient.mk (invX * x), ?_⟩
    change Submodule.Quotient.mk (X • (invX * x)) = _
    rw [Algebra.smul_def, ← mul_assoc, hX_invX, one_mul]
  have hfib : ∀ (K : Type) [Field K] [Algebra (Polynomial ℚ) K],
      Nonempty ((K ⊗[Polynomial ℚ] B) ≃ₐ[K] (K ⊗[Polynomial ℚ] A)) := fun K _ _ ↦ by
    have hinr_zero : ∀ (c : K) (m : M), c ⊗ₜ[Polynomial ℚ] (TrivSqZeroExt.inr m : B) = 0 :=
      fun c m ↦ by
        by_cases hX0 : algebraMap (Polynomial ℚ) K X = 0
        · obtain ⟨m', hm'⟩ := hM_div m
          rw [← hm', TrivSqZeroExt.inr_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, hX0,
            zero_mul, TensorProduct.zero_tmul]
        · obtain ⟨n, hn⟩ := hM_torsion m
          have hXn_ne : algebraMap (Polynomial ℚ) K (X ^ n) ≠ 0 := by
            rw [map_pow]; exact pow_ne_zero n hX0
          have hc : c = X ^ n • ((algebraMap (Polynomial ℚ) K (X ^ n))⁻¹ * c) := by
            rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hXn_ne, one_mul]
          conv_lhs => rw [hc]
          rw [TensorProduct.smul_tmul, ← TrivSqZeroExt.inr_smul, hn, TrivSqZeroExt.inr_zero,
            TensorProduct.tmul_zero]
    refine ⟨AlgEquiv.ofAlgHom
      (Algebra.TensorProduct.map (AlgHom.id K K) (TrivSqZeroExt.fstHom (Polynomial ℚ) A M))
      (Algebra.TensorProduct.map (AlgHom.id K K) (TrivSqZeroExt.inlAlgHom (Polynomial ℚ) A M))
      (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun _ ↦ rfl))
      (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun x ↦ by
        change (1 : K) ⊗ₜ[Polynomial ℚ] TrivSqZeroExt.inl x.fst = (1 : K) ⊗ₜ[Polynomial ℚ] x
        conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, TensorProduct.tmul_add,
          hinr_zero, add_zero]))⟩
  let z : B := TrivSqZeroExt.inr m0
  have hz_ne : z ≠ 0 := fun h0 ↦ hm0_ne (by simpa [z] using congr_arg TrivSqZeroExt.snd h0)
  have hz_sq : z ^ 2 = 0 := by rw [sq]; exact TrivSqZeroExt.inr_mul_inr _ m0 m0
  have hnot_flat : ¬ Module.Flat (Polynomial ℚ) B := fun hflat ↦
    hz_ne (Module.Flat.isSMulRegular_of_nonZeroDivisors (R := Polynomial ℚ) (M := B)
      (mem_nonZeroDivisors_of_ne_zero hX_ne) (by
        dsimp only; rw [smul_zero, ← TrivSqZeroExt.inr_smul, hXm0, TrivSqZeroExt.inr_zero]))
  have hnot_ft : ¬ Algebra.FiniteType (Polynomial ℚ) B := fun hft ↦ by
    obtain ⟨s, hs⟩ := hft.out; choose deg hdeg using fun x : s ↦ hM_torsion x.1.snd
    let N : ℕ := s.attach.sup deg
    have hcomm : ∀ (a : A) (m : M), (X ^ N • a) • m = a • (X ^ N • m) := fun a m ↦ by
      change ε (X ^ N • a) • m = ε a • (X ^ N • m); rw [map_smul, smul_assoc, smul_comm]
    let Ssub : Subalgebra (Polynomial ℚ) B :=
      { carrier := {y : B | X ^ N • y.snd = 0}
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change X ^ N • (y₁.fst • y₂.snd + MulOpposite.op y₂.fst • y₁.snd) = 0
          rw [smul_add, ← smul_assoc, ← smul_assoc, hcomm,
            show (X ^ N • MulOpposite.op y₂.fst) • y₁.snd = y₂.fst • (X ^ N • y₁.snd) from
              hcomm y₂.fst y₁.snd, hy₁, hy₂, smul_zero, smul_zero, add_zero]
        one_mem' := smul_zero _, zero_mem' := smul_zero _, algebraMap_mem' := fun _ ↦ smul_zero _
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change X ^ N • (y₁.snd + y₂.snd) = 0; rw [smul_add, hy₁, hy₂, add_zero] }
    have htop_le : (⊤ : Subalgebra (Polynomial ℚ) B) ≤ Ssub := by
      rw [← hs, Algebra.adjoin_le_iff]; intro x hx; change X ^ N • x.snd = 0
      have hle : deg ⟨x, hx⟩ ≤ N := Finset.le_sup (f := deg) (Finset.mem_attach s ⟨x, hx⟩)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hdeg ⟨x, hx⟩, smul_zero]
    have hy : X ^ N • (TrivSqZeroExt.inr (Submodule.Quotient.mk (invX ^ (N + 1))) : B).snd = 0 :=
      htop_le Algebra.mem_top
    have hpow : X ^ N • Submodule.Quotient.mk (invX ^ (N + 1)) = m0 := by
      change Submodule.Quotient.mk (X ^ N • invX ^ (N + 1)) = m0
      rw [Algebra.smul_def, map_pow, pow_succ, ← mul_assoc, ← mul_pow, hX_invX, one_pow, one_mul]
    exact hm0_ne (hpow.symm.trans hy)
  have hnot_iso : ¬ Nonempty (B ≃ₐ[Polynomial ℚ] A) := fun ⟨e⟩ ↦ by
    have hez2 : e z ^ 2 = 0 := by rw [← map_pow, hz_sq, map_zero]
    exact hz_ne (e.injective ((eq_zero_of_pow_eq_zero hez2).trans (map_zero e).symm))
  exact ⟨B, inferInstance, inferInstance, hfib, fun hred ↦ hz_ne (hred.eq_zero z ⟨2, hz_sq⟩),
    hnot_flat, hnot_ft, hnot_iso⟩

/-- **Characteristic-zero flatness / finiteness sharpness for Sathaye's $\mathbb{A}^1$-fibration
theorem**: over `Polynomial ℚ` (`CharZero ℚ`), there exists a commutative `ℚ[T]`-algebra `B`
having both schematic and geometric affine line fibers, yet `B` is neither reduced, nor flat, nor
of finite type over `ℚ[T]`, and is not isomorphic over `ℚ[T]` to `(ℚ[T])[Y]`. -/
theorem exists_charZero_hasAffineLineFibers_not_algEquiv_polynomial :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial ℚ) B),
      HasAffineLineFibers (Polynomial ℚ) B ∧ HasGeometricAffineLineFibers (Polynomial ℚ) B ∧
      ¬ IsReduced B ∧ ¬ Module.Flat (Polynomial ℚ) B ∧ ¬ Algebra.FiniteType (Polynomial ℚ) B ∧
      ¬ Nonempty (B ≃ₐ[Polynomial ℚ] Polynomial (Polynomial ℚ)) := by
  obtain ⟨B, _, _, hfib, hnot_red, hnot_flat, hnot_ft, hnot_iso⟩ :=
    trivSqZeroExt_sharpness_aux (Polynomial (Polynomial ℚ)) (Polynomial.aeval (0 : Polynomial ℚ))
  have hline : HasAffineLineFibers (Polynomial ℚ) B := fun p _ ↦ by
    obtain ⟨φ⟩ := hfib p.ResidueField
    exact ⟨φ.trans (polyEquivTensor' (Polynomial ℚ) p.ResidueField).symm⟩
  exact ⟨B, inferInstance, inferInstance, hline, hline.hasGeometricAffineLineFibers,
    hnot_red, hnot_flat, hnot_ft, hnot_iso⟩

/-- **Characteristic-zero flatness / finiteness sharpness for Sathaye's $\mathbb{A}^2$-fibration
theorem**: over `Polynomial ℚ` (`CharZero ℚ`), there exists a commutative `ℚ[T]`-algebra `B`
having both schematic and geometric affine plane fibers, yet `B` is neither reduced, nor flat, nor
of finite type over `ℚ[T]`, and is not isomorphic over `ℚ[T]` to `(ℚ[T])[Y_0, Y_1]`. -/
theorem exists_charZero_hasAffinePlaneFibers_not_algEquiv_mvPolynomial_fin_two :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial ℚ) B),
      HasAffinePlaneFibers (Polynomial ℚ) B ∧ HasGeometricAffinePlaneFibers (Polynomial ℚ) B ∧
      ¬ IsReduced B ∧ ¬ Module.Flat (Polynomial ℚ) B ∧ ¬ Algebra.FiniteType (Polynomial ℚ) B ∧
      ¬ Nonempty (B ≃ₐ[Polynomial ℚ] MvPolynomial (Fin 2) (Polynomial ℚ)) := by
  obtain ⟨B, _, _, hfib, hnot_red, hnot_flat, hnot_ft, hnot_iso⟩ :=
    trivSqZeroExt_sharpness_aux (MvPolynomial (Fin 2) (Polynomial ℚ))
      (MvPolynomial.aeval (0 : Fin 2 → Polynomial ℚ))
  have hplane : HasAffinePlaneFibers (Polynomial ℚ) B := fun p _ ↦ by
    obtain ⟨φ⟩ := hfib p.ResidueField
    exact ⟨φ.trans (MvPolynomial.algebraTensorAlgEquiv (Polynomial ℚ) p.ResidueField)⟩
  exact ⟨B, inferInstance, inferInstance, hplane, hplane.hasGeometricAffinePlaneFibers,
    hnot_red, hnot_flat, hnot_ft, hnot_iso⟩
end Algebra
