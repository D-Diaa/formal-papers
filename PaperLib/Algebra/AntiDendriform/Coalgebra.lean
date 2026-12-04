module

public import PaperLib.Algebra.AntiDendriform.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Anti-Dendriform Coalgebras and Coboundary D-Bialgebras

This module develops anti-dendriform coalgebras, anti-dendriform D-bialgebras, and coboundary
anti-dendriform comultiplications over an arbitrary commutative ring `R`, proving coassociativity
of the total coproduct `Δ = ΔSucc + ΔPrec`, the six compatibility characterizations `(CD1)`–`(CD6)`
for coboundary comultiplications, automatic compatibility in the skew-symmetric equal-tensor case,
and nontrivial positive and negative witnesses.

## Main declarations

- `AntiDendriform.IsCoalgebra`: anti-dendriform coalgebra predicate `(Ca1)` and `(Ca2)` for a pair
  of linear maps `ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A`, together with total-coproduct coassociativity
  `AntiDendriform.IsCoalgebra.coassoc_add`.
- `AntiDendriform.IsCompatD1`, `AntiDendriform.IsCompatD2`, `AntiDendriform.IsCompatD3`,
  `AntiDendriform.IsCompatD4`, `AntiDendriform.IsCompatD5`, `AntiDendriform.IsCompatD6`,
  `AntiDendriform.IsBialgebraCompat`, `AntiDendriform.IsDBialgebra`: individual and bundled
  compatibility equations `(D1)`–`(D6)` and anti-dendriform D-bialgebra predicate.
- `AntiDendriform.coboundaryComulSucc`, `AntiDendriform.coboundaryComulPrec`: coboundary
  comultiplications associated to tensors `rSucc rPrec : A ⊗[R] A`, automatic `(D1)` and `(D2)`
  compatibility, exact `(D3)`–`(D6)` characterizations, and automatic `IsBialgebraCompat` for
  skew-symmetric `r` (`r + τ r = 0`).
- `AntiDendriform.exists_nontrivial_isCoalgebra`, `AntiDendriform.not_isCoalgebra_offDiag_zero`,
  `AntiDendriform.QuadraticNilpotent.isDBialgebra_comulSucc`,
  `AntiDendriform.QuadraticNilpotent.isCoalgebra_and_not_isDBialgebra_coord₁`: nontrivial positive
  and negative witnesses for `IsCoalgebra` and `IsDBialgebra`.
-/

@[expose] public section

open scoped TensorProduct

namespace AntiDendriform

/-! ### 1. Anti-dendriform coalgebras -/

section Coalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-module `A` equipped with linear maps `ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A` is an
*anti-dendriform coalgebra* if `(Ca1)` and the three signed equalities `(Ca2)` hold (written in the
canonical right-associated triple tensor product `A ⊗[R] (A ⊗[R] A)` via `TensorProduct.assoc`),
where `Δ = ΔSucc + ΔPrec`. -/
def IsCoalgebra (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔSucc.rTensor A ∘ₗ ΔPrec =
      ΔPrec.lTensor A ∘ₗ ΔSucc ∧
    ΔSucc.lTensor A ∘ₗ ΔSucc =
      -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) ∧
    -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec ∧
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec =
      -((ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec)

/-- Definitional formula for `AntiDendriform.IsCoalgebra`. -/
theorem isCoalgebra_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra ΔSucc ΔPrec =
      ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔSucc.rTensor A ∘ₗ ΔPrec =
          ΔPrec.lTensor A ∘ₗ ΔSucc ∧
        ΔSucc.lTensor A ∘ₗ ΔSucc =
          -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) ∧
        -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) =
          (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec ∧
        (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec =
          -((ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec)) := rfl

/-- Equational characterization of `AntiDendriform.IsCoalgebra`. -/
@[simp, grind =] theorem isCoalgebra_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra ΔSucc ΔPrec ↔
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔSucc.rTensor A ∘ₗ ΔPrec =
          ΔPrec.lTensor A ∘ₗ ΔSucc ∧
        ΔSucc.lTensor A ∘ₗ ΔSucc =
          -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) ∧
        -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) =
          (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec ∧
        (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec =
          -((ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec) := Iff.rfl

/-- Coalgebra identity `(Ca1)`: `assoc ∘ (Δ_≻ ⊗ id) ∘ Δ_≺ = (id ⊗ Δ_≺) ∘ Δ_≻`. -/
theorem IsCoalgebra.rTensor_succ_comp_prec {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔSucc.rTensor A ∘ₗ ΔPrec =
      ΔPrec.lTensor A ∘ₗ ΔSucc :=
  h.1

/-- First coalgebra identity of `(Ca2)`: `(id ⊗ Δ_≻) ∘ Δ_≻ = -(assoc ∘ (Δ ⊗ id) ∘ Δ_≻)`. -/
theorem IsCoalgebra.lTensor_succ_comp_succ {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    ΔSucc.lTensor A ∘ₗ ΔSucc =
      -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) :=
  h.2.1

/-- Equivalent form of the first `(Ca2)` identity:
`assoc ∘ (Δ ⊗ id) ∘ Δ_≻ = -((id ⊗ Δ_≻) ∘ Δ_≻)`. -/
theorem IsCoalgebra.rTensor_add_comp_succ {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc =
      -(ΔSucc.lTensor A ∘ₗ ΔSucc) := by
  rw [h.lTensor_succ_comp_succ, neg_neg]

/-- Second coalgebra identity of `(Ca2)`:
`-(assoc ∘ (Δ ⊗ id) ∘ Δ_≻) = assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺`. -/
theorem IsCoalgebra.neg_rTensor_add_comp_succ_eq {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec :=
  h.2.2.1

/-- Derived `(Ca2)` equality `(id ⊗ Δ_≻) ∘ Δ_≻ = assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺`. -/
theorem IsCoalgebra.lTensor_succ_eq_rTensor_prec {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    ΔSucc.lTensor A ∘ₗ ΔSucc =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec :=
  h.2.1.trans h.2.2.1

/-- Third coalgebra identity of `(Ca2)`:
`assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺ = -((id ⊗ Δ) ∘ Δ_≺)`. -/
theorem IsCoalgebra.rTensor_prec_comp_prec {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec =
      -((ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec) :=
  h.2.2.2

/-- Equivalent form of the third `(Ca2)` identity:
`(id ⊗ Δ) ∘ Δ_≺ = -(assoc ∘ (Δ_≺ ⊗ id) ∘ Δ_≺)`. -/
theorem IsCoalgebra.lTensor_add_comp_prec {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec =
      -((TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec) := by
  rw [h.rTensor_prec_comp_prec, neg_neg]

/-- Derived `(Ca2)` equality `(id ⊗ Δ) ∘ Δ_≺ = -((id ⊗ Δ_≻) ∘ Δ_≻)`. -/
theorem IsCoalgebra.lTensor_add_comp_prec_eq_neg_lTensor_succ {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec = -(ΔSucc.lTensor A ∘ₗ ΔSucc) := by
  rw [h.lTensor_add_comp_prec, ← h.lTensor_succ_eq_rTensor_prec]

/-- Left-iterated total coproduct `assoc ∘ (Δ ⊗ id) ∘ Δ` equals `(id ⊗ Δ_≺) ∘ Δ_≻`. -/
theorem IsCoalgebra.rTensor_add_comp_add_eq {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ (ΔSucc + ΔPrec) =
      ΔPrec.lTensor A ∘ₗ ΔSucc := by
  have hexp :
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ (ΔSucc + ΔPrec) =
        ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc) +
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔSucc.rTensor A ∘ₗ ΔPrec) +
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ ΔPrec.rTensor A ∘ₗ ΔPrec) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_add, map_add, add_assoc]
  rw [hexp, h.rTensor_add_comp_succ, h.rTensor_succ_comp_prec, ← h.lTensor_succ_eq_rTensor_prec]
  abel

/-- Right-iterated total coproduct `(id ⊗ Δ) ∘ Δ` equals `(id ⊗ Δ_≺) ∘ Δ_≻`. -/
theorem IsCoalgebra.lTensor_add_comp_add_eq {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (ΔSucc + ΔPrec).lTensor A ∘ₗ (ΔSucc + ΔPrec) = ΔPrec.lTensor A ∘ₗ ΔSucc := by
  have hexp :
      (ΔSucc + ΔPrec).lTensor A ∘ₗ (ΔSucc + ΔPrec) =
        (ΔSucc.lTensor A ∘ₗ ΔSucc) + (ΔPrec.lTensor A ∘ₗ ΔSucc) +
          ((ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.lTensor_add, map_add, add_assoc]
  rw [hexp, h.lTensor_add_comp_prec_eq_neg_lTensor_succ]
  abel

/-- In any anti-dendriform coalgebra, the total coproduct `Δ = ΔSucc + ΔPrec` is coassociative:
`assoc ∘ (Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
theorem IsCoalgebra.coassoc_add {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsCoalgebra ΔSucc ΔPrec) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (ΔSucc + ΔPrec).rTensor A ∘ₗ (ΔSucc + ΔPrec) =
      (ΔSucc + ΔPrec).lTensor A ∘ₗ (ΔSucc + ΔPrec) :=
  h.rTensor_add_comp_add_eq.trans h.lTensor_add_comp_add_eq.symm

/-- The zero pair `(0, 0)` forms an anti-dendriform coalgebra on any `R`-module `A`. -/
theorem isCoalgebra_zero : IsCoalgebra (0 : A →ₗ[R] A ⊗[R] A) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp

/-- Simultaneously negating `(ΔSucc, ΔPrec)` preserves `IsCoalgebra`. -/
theorem isCoalgebra_neg_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra (-ΔSucc) (-ΔPrec) ↔ IsCoalgebra ΔSucc ΔPrec := by
  have h1 : ((-ΔSucc).rTensor A) ∘ₗ (-ΔPrec) = ΔSucc.rTensor A ∘ₗ ΔPrec := by ext x; simp
  have h2 : ((-ΔPrec).lTensor A) ∘ₗ (-ΔSucc) = ΔPrec.lTensor A ∘ₗ ΔSucc := by ext x; simp
  have h3 : ((-ΔSucc).lTensor A) ∘ₗ (-ΔSucc) = ΔSucc.lTensor A ∘ₗ ΔSucc := by ext x; simp
  have h4 : ((-ΔSucc + -ΔPrec).rTensor A) ∘ₗ (-ΔSucc) = (ΔSucc + ΔPrec).rTensor A ∘ₗ ΔSucc := by
    ext x; simp [add_comm]
  have h5 : ((-ΔPrec).rTensor A) ∘ₗ (-ΔPrec) = ΔPrec.rTensor A ∘ₗ ΔPrec := by ext x; simp
  have h6 : ((-ΔSucc + -ΔPrec).lTensor A) ∘ₗ (-ΔPrec) = (ΔSucc + ΔPrec).lTensor A ∘ₗ ΔPrec := by
    ext x; simp [add_comm]
  simp only [isCoalgebra_iff, h1, h2, h3, h4, h5, h6]

end Coalgebra

/-! ### 2. Anti-dendriform D-bialgebras -/

section DBialgebra
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Compatibility condition `(D1)` of an anti-dendriform D-bialgebra:
`Δ_≺(x · y) = (R_·(y) ⊗ id) Δ_≺(x) - (id ⊗ L_≻(x)) Δ_≺(y)`. -/
def IsCompatD1 (ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    ΔPrec (AntiDendriformRing.dot x y) =
      (AntiDendriformModule.rDot R y).rTensor A (ΔPrec x) -
        (AntiDendriformModule.lSucc R x).lTensor A (ΔPrec y)

/-- Definitional formula for `AntiDendriform.IsCompatD1`. -/
theorem isCompatD1_def (ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD1 ΔPrec =
      (∀ x y : A,
        ΔPrec (AntiDendriformRing.dot x y) =
          (AntiDendriformModule.rDot R y).rTensor A (ΔPrec x) -
            (AntiDendriformModule.lSucc R x).lTensor A (ΔPrec y)) := rfl

/-- Characterization of `AntiDendriform.IsCompatD1`. -/
@[simp, grind =] theorem isCompatD1_iff (ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD1 ΔPrec ↔
      ∀ x y : A,
        ΔPrec (AntiDendriformRing.dot x y) =
          (AntiDendriformModule.rDot R y).rTensor A (ΔPrec x) -
            (AntiDendriformModule.lSucc R x).lTensor A (ΔPrec y) := Iff.rfl

/-- Compatibility condition `(D2)` of an anti-dendriform D-bialgebra:
`Δ_≻(x · y) = (id ⊗ L_·(x)) Δ_≻(y) - (R_≺(y) ⊗ id) Δ_≻(x)`. -/
def IsCompatD2 (ΔSucc : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    ΔSucc (AntiDendriformRing.dot x y) =
      (AntiDendriformModule.lDot R x).lTensor A (ΔSucc y) -
        (AntiDendriformModule.rPrec R y).rTensor A (ΔSucc x)

/-- Definitional formula for `AntiDendriform.IsCompatD2`. -/
theorem isCompatD2_def (ΔSucc : A →ₗ[R] A ⊗[R] A) :
    IsCompatD2 ΔSucc =
      (∀ x y : A,
        ΔSucc (AntiDendriformRing.dot x y) =
          (AntiDendriformModule.lDot R x).lTensor A (ΔSucc y) -
            (AntiDendriformModule.rPrec R y).rTensor A (ΔSucc x)) := rfl

/-- Characterization of `AntiDendriform.IsCompatD2`. -/
@[simp, grind =] theorem isCompatD2_iff (ΔSucc : A →ₗ[R] A ⊗[R] A) :
    IsCompatD2 ΔSucc ↔
      ∀ x y : A,
        ΔSucc (AntiDendriformRing.dot x y) =
          (AntiDendriformModule.lDot R x).lTensor A (ΔSucc y) -
            (AntiDendriformModule.rPrec R y).rTensor A (ΔSucc x) := Iff.rfl

/-- Compatibility condition `(D3)` of an anti-dendriform D-bialgebra:
`(id ⊗ R_·(y)) Δ_≻(x) + (L_≻(y) ⊗ id) Δ_≻(x)
  - τ((id ⊗ R_≺(x)) Δ_≺(y)) - τ((L_·(x) ⊗ id) Δ_≺(y)) = 0`. -/
def IsCompatD3 (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    (AntiDendriformModule.rDot R y).lTensor A (ΔSucc x) +
        (AntiDendriformModule.lSucc R y).rTensor A (ΔSucc x) -
        TensorProduct.comm R A A ((AntiDendriformModule.rPrec R x).lTensor A (ΔPrec y)) -
        TensorProduct.comm R A A ((AntiDendriformModule.lDot R x).rTensor A (ΔPrec y)) = 0

/-- Definitional formula for `AntiDendriform.IsCompatD3`. -/
theorem isCompatD3_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD3 ΔSucc ΔPrec =
      (∀ x y : A,
        (AntiDendriformModule.rDot R y).lTensor A (ΔSucc x) +
            (AntiDendriformModule.lSucc R y).rTensor A (ΔSucc x) -
            TensorProduct.comm R A A ((AntiDendriformModule.rPrec R x).lTensor A (ΔPrec y)) -
            TensorProduct.comm R A A ((AntiDendriformModule.lDot R x).rTensor A (ΔPrec y)) = 0) :=
  rfl

/-- Characterization of `AntiDendriform.IsCompatD3`. -/
@[simp, grind =] theorem isCompatD3_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD3 ΔSucc ΔPrec ↔
      ∀ x y : A,
        (AntiDendriformModule.rDot R y).lTensor A (ΔSucc x) +
            (AntiDendriformModule.lSucc R y).rTensor A (ΔSucc x) -
            TensorProduct.comm R A A ((AntiDendriformModule.rPrec R x).lTensor A (ΔPrec y)) -
            TensorProduct.comm R A A ((AntiDendriformModule.lDot R x).rTensor A (ΔPrec y)) = 0 :=
  Iff.rfl

/-- Compatibility condition `(D4)` of an anti-dendriform D-bialgebra:
`Δ(x ≺ y) = (R_≺(y) ⊗ id) Δ(x) - (id ⊗ L_≺(x)) Δ_≻(y)` where `Δ = Δ_≻ + Δ_≺`. -/
def IsCompatD4 (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    (ΔSucc + ΔPrec) (AntiDendriformRing.prec x y) =
      (AntiDendriformModule.rPrec R y).rTensor A ((ΔSucc + ΔPrec) x) -
        (AntiDendriformModule.lPrec R x).lTensor A (ΔSucc y)

/-- Definitional formula for `AntiDendriform.IsCompatD4`. -/
theorem isCompatD4_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD4 ΔSucc ΔPrec =
      (∀ x y : A,
        (ΔSucc + ΔPrec) (AntiDendriformRing.prec x y) =
          (AntiDendriformModule.rPrec R y).rTensor A ((ΔSucc + ΔPrec) x) -
            (AntiDendriformModule.lPrec R x).lTensor A (ΔSucc y)) := rfl

/-- Characterization of `AntiDendriform.IsCompatD4`. -/
@[simp, grind =] theorem isCompatD4_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD4 ΔSucc ΔPrec ↔
      ∀ x y : A,
        (ΔSucc + ΔPrec) (AntiDendriformRing.prec x y) =
          (AntiDendriformModule.rPrec R y).rTensor A ((ΔSucc + ΔPrec) x) -
            (AntiDendriformModule.lPrec R x).lTensor A (ΔSucc y) := Iff.rfl

/-- Compatibility condition `(D5)` of an anti-dendriform D-bialgebra:
`Δ(x ≻ y) = (id ⊗ L_≻(x)) Δ(y) - (R_≻(y) ⊗ id) Δ_≺(x)` where `Δ = Δ_≻ + Δ_≺`. -/
def IsCompatD5 (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    (ΔSucc + ΔPrec) (AntiDendriformRing.succ x y) =
      (AntiDendriformModule.lSucc R x).lTensor A ((ΔSucc + ΔPrec) y) -
        (AntiDendriformModule.rSucc R y).rTensor A (ΔPrec x)

/-- Definitional formula for `AntiDendriform.IsCompatD5`. -/
theorem isCompatD5_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD5 ΔSucc ΔPrec =
      (∀ x y : A,
        (ΔSucc + ΔPrec) (AntiDendriformRing.succ x y) =
          (AntiDendriformModule.lSucc R x).lTensor A ((ΔSucc + ΔPrec) y) -
            (AntiDendriformModule.rSucc R y).rTensor A (ΔPrec x)) := rfl

/-- Characterization of `AntiDendriform.IsCompatD5`. -/
@[simp, grind =] theorem isCompatD5_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD5 ΔSucc ΔPrec ↔
      ∀ x y : A,
        (ΔSucc + ΔPrec) (AntiDendriformRing.succ x y) =
          (AntiDendriformModule.lSucc R x).lTensor A ((ΔSucc + ΔPrec) y) -
            (AntiDendriformModule.rSucc R y).rTensor A (ΔPrec x) := Iff.rfl

/-- Compatibility condition `(D6)` of an anti-dendriform D-bialgebra:
`(L_≻(x) ⊗ id) Δ(y) + (R_≻(y) ⊗ id) (τ Δ_≻(x))
  - (id ⊗ L_≺(y)) (τ Δ_≺(x)) - (id ⊗ R_≺(x)) Δ(y) = 0`. -/
def IsCompatD6 (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    (AntiDendriformModule.lSucc R x).rTensor A ((ΔSucc + ΔPrec) y) +
        (AntiDendriformModule.rSucc R y).rTensor A (TensorProduct.comm R A A (ΔSucc x)) -
        (AntiDendriformModule.lPrec R y).lTensor A (TensorProduct.comm R A A (ΔPrec x)) -
        (AntiDendriformModule.rPrec R x).lTensor A ((ΔSucc + ΔPrec) y) = 0

/-- Definitional formula for `AntiDendriform.IsCompatD6`. -/
theorem isCompatD6_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD6 ΔSucc ΔPrec =
      (∀ x y : A,
        (AntiDendriformModule.lSucc R x).rTensor A ((ΔSucc + ΔPrec) y) +
            (AntiDendriformModule.rSucc R y).rTensor A (TensorProduct.comm R A A (ΔSucc x)) -
            (AntiDendriformModule.lPrec R y).lTensor A (TensorProduct.comm R A A (ΔPrec x)) -
            (AntiDendriformModule.rPrec R x).lTensor A ((ΔSucc + ΔPrec) y) = 0) := rfl

/-- Characterization of `AntiDendriform.IsCompatD6`. -/
@[simp, grind =] theorem isCompatD6_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsCompatD6 ΔSucc ΔPrec ↔
      ∀ x y : A,
        (AntiDendriformModule.lSucc R x).rTensor A ((ΔSucc + ΔPrec) y) +
            (AntiDendriformModule.rSucc R y).rTensor A (TensorProduct.comm R A A (ΔSucc x)) -
            (AntiDendriformModule.lPrec R y).lTensor A (TensorProduct.comm R A A (ΔPrec x)) -
            (AntiDendriformModule.rPrec R x).lTensor A ((ΔSucc + ΔPrec) y) = 0 := Iff.rfl

/-- Combined algebraic compatibility predicate `(D1)`–`(D6)` for an anti-dendriform D-bialgebra. -/
def IsBialgebraCompat (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsCompatD1 ΔPrec ∧ IsCompatD2 ΔSucc ∧ IsCompatD3 ΔSucc ΔPrec ∧
    IsCompatD4 ΔSucc ΔPrec ∧ IsCompatD5 ΔSucc ΔPrec ∧ IsCompatD6 ΔSucc ΔPrec

/-- Definitional formula for `AntiDendriform.IsBialgebraCompat`. -/
theorem isBialgebraCompat_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat ΔSucc ΔPrec =
      (IsCompatD1 ΔPrec ∧ IsCompatD2 ΔSucc ∧ IsCompatD3 ΔSucc ΔPrec ∧
        IsCompatD4 ΔSucc ΔPrec ∧ IsCompatD5 ΔSucc ΔPrec ∧ IsCompatD6 ΔSucc ΔPrec) := rfl

/-- Characterization of `AntiDendriform.IsBialgebraCompat`. -/
@[simp, grind =] theorem isBialgebraCompat_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat ΔSucc ΔPrec ↔
      IsCompatD1 ΔPrec ∧ IsCompatD2 ΔSucc ∧ IsCompatD3 ΔSucc ΔPrec ∧
        IsCompatD4 ΔSucc ΔPrec ∧ IsCompatD5 ΔSucc ΔPrec ∧ IsCompatD6 ΔSucc ΔPrec := Iff.rfl

/-- Extract `(D1)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD1 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD1 ΔPrec := h.1

/-- Extract `(D2)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD2 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD2 ΔSucc := h.2.1

/-- Extract `(D3)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD3 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD3 ΔSucc ΔPrec := h.2.2.1

/-- Extract `(D4)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD4 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD4 ΔSucc ΔPrec := h.2.2.2.1

/-- Extract `(D5)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD5 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD5 ΔSucc ΔPrec := h.2.2.2.2.1

/-- Extract `(D6)` from `IsBialgebraCompat`. -/
theorem IsBialgebraCompat.compatD6 {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsBialgebraCompat ΔSucc ΔPrec) : IsCompatD6 ΔSucc ΔPrec := h.2.2.2.2.2

/-- An *anti-dendriform D-bialgebra* over `R` is an anti-dendriform `R`-algebra `A` equipped with
linear maps `ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A` forming an anti-dendriform coalgebra and satisfying
compatibility equations `(D1)`–`(D6)`. -/
def IsDBialgebra (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsCoalgebra ΔSucc ΔPrec ∧ IsBialgebraCompat ΔSucc ΔPrec

/-- Definitional formula for `AntiDendriform.IsDBialgebra`. -/
theorem isDBialgebra_def (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsDBialgebra ΔSucc ΔPrec = (IsCoalgebra ΔSucc ΔPrec ∧ IsBialgebraCompat ΔSucc ΔPrec) := rfl

/-- Characterization of `AntiDendriform.IsDBialgebra`. -/
@[simp, grind =] theorem isDBialgebra_iff (ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A) :
    IsDBialgebra ΔSucc ΔPrec ↔ IsCoalgebra ΔSucc ΔPrec ∧ IsBialgebraCompat ΔSucc ΔPrec := Iff.rfl

/-- Extract the anti-dendriform coalgebra structure from `IsDBialgebra`. -/
theorem IsDBialgebra.isCoalgebra {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsDBialgebra ΔSucc ΔPrec) : IsCoalgebra ΔSucc ΔPrec := h.1

/-- Extract the bialgebra compatibility equations `(D1)`–`(D6)` from `IsDBialgebra`. -/
theorem IsDBialgebra.isBialgebraCompat {ΔSucc ΔPrec : A →ₗ[R] A ⊗[R] A}
    (h : IsDBialgebra ΔSucc ΔPrec) : IsBialgebraCompat ΔSucc ΔPrec := h.2

/-- The zero coproducts `(0, 0)` satisfy `IsBialgebraCompat` on any anti-dendriform algebra. -/
theorem isBialgebraCompat_zero : IsBialgebraCompat (0 : A →ₗ[R] A ⊗[R] A) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x y <;> simp

/-- The zero coproducts `(0, 0)` form an anti-dendriform D-bialgebra on any anti-dendriform
algebra. -/
theorem isDBialgebra_zero : IsDBialgebra (0 : A →ₗ[R] A ⊗[R] A) 0 :=
  ⟨isCoalgebra_zero, isBialgebraCompat_zero⟩

/-! ### 3. Coboundary comultiplications and compatibility characterizations -/

/-- Coboundary right comultiplication `Δ_≻(x) = -((R_≺(x) ⊗ id + id ⊗ L_·(x)) r_≻)` associated to
`rSucc : A ⊗[R] A` (`(CD1)`). -/
def coboundaryComulSucc (rSucc : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x :=
    -((AntiDendriformModule.rPrec R x).rTensor A rSucc +
      (AntiDendriformModule.lDot R x).lTensor A rSucc)
  map_add' x y := by
    simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add, smul_neg]

/-- Definitional formula for `AntiDendriform.coboundaryComulSucc`. -/
theorem coboundaryComulSucc_def (rSucc : A ⊗[R] A) (x : A) :
    coboundaryComulSucc rSucc x =
      -((AntiDendriformModule.rPrec R x).rTensor A rSucc +
        (AntiDendriformModule.lDot R x).lTensor A rSucc) := rfl

/-- Evaluation formula for `AntiDendriform.coboundaryComulSucc`. -/
@[simp, grind =] theorem coboundaryComulSucc_apply (rSucc : A ⊗[R] A) (x : A) :
    coboundaryComulSucc rSucc x =
      -((AntiDendriformModule.rPrec R x).rTensor A rSucc +
        (AntiDendriformModule.lDot R x).lTensor A rSucc) := rfl

/-- `coboundaryComulSucc` at `rSucc = 0` is the zero linear map. -/
@[simp] theorem coboundaryComulSucc_zero :
    coboundaryComulSucc (0 : A ⊗[R] A) = (0 : A →ₗ[R] A ⊗[R] A) := by
  ext x; simp

/-- `coboundaryComulSucc` is additive in the tensor `rSucc`. -/
theorem coboundaryComulSucc_add (r₁ r₂ : A ⊗[R] A) :
    coboundaryComulSucc (r₁ + r₂) = coboundaryComulSucc r₁ + coboundaryComulSucc r₂ := by
  ext x; simp only [coboundaryComulSucc_apply, map_add, LinearMap.add_apply]; abel

/-- `coboundaryComulSucc` commutes with negation in `rSucc`. -/
@[simp] theorem coboundaryComulSucc_neg (rSucc : A ⊗[R] A) :
    coboundaryComulSucc (-rSucc) = -coboundaryComulSucc rSucc := by
  ext x; simp only [coboundaryComulSucc_apply, map_neg, LinearMap.neg_apply]; abel

/-- Coboundary left comultiplication `Δ_≺(x) = (R_·(x) ⊗ id + id ⊗ L_≻(x)) r_≺` associated to
`rPrec : A ⊗[R] A` (`(CD2)`). -/
def coboundaryComulPrec (rPrec : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x :=
    (AntiDendriformModule.rDot R x).rTensor A rPrec +
      (AntiDendriformModule.lSucc R x).lTensor A rPrec
  map_add' x y := by
    simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.add_apply]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]

/-- Definitional formula for `AntiDendriform.coboundaryComulPrec`. -/
theorem coboundaryComulPrec_def (rPrec : A ⊗[R] A) (x : A) :
    coboundaryComulPrec rPrec x =
      (AntiDendriformModule.rDot R x).rTensor A rPrec +
        (AntiDendriformModule.lSucc R x).lTensor A rPrec := rfl

/-- Evaluation formula for `AntiDendriform.coboundaryComulPrec`. -/
@[simp, grind =] theorem coboundaryComulPrec_apply (rPrec : A ⊗[R] A) (x : A) :
    coboundaryComulPrec rPrec x =
      (AntiDendriformModule.rDot R x).rTensor A rPrec +
        (AntiDendriformModule.lSucc R x).lTensor A rPrec := rfl

/-- `coboundaryComulPrec` at `rPrec = 0` is the zero linear map. -/
@[simp] theorem coboundaryComulPrec_zero :
    coboundaryComulPrec (0 : A ⊗[R] A) = (0 : A →ₗ[R] A ⊗[R] A) := by
  ext x; simp

/-- `coboundaryComulPrec` is additive in the tensor `rPrec`. -/
theorem coboundaryComulPrec_add (r₁ r₂ : A ⊗[R] A) :
    coboundaryComulPrec (r₁ + r₂) = coboundaryComulPrec r₁ + coboundaryComulPrec r₂ := by
  ext x; simp only [coboundaryComulPrec_apply, map_add, LinearMap.add_apply]; abel

/-- `coboundaryComulPrec` commutes with negation in `rPrec`. -/
@[simp] theorem coboundaryComulPrec_neg (rPrec : A ⊗[R] A) :
    coboundaryComulPrec (-rPrec) = -coboundaryComulPrec rPrec := by
  ext x; simp only [coboundaryComulPrec_apply, map_neg, LinearMap.neg_apply]; abel

/-- Compatibility `(D1)` holds automatically for `coboundaryComulPrec rPrec` for every
`rPrec : A ⊗[R] A`. -/
theorem isCompatD1_coboundaryComulPrec (rPrec : A ⊗[R] A) :
    IsCompatD1 (coboundaryComulPrec rPrec) := by
  intro x y
  simp only [coboundaryComulPrec_apply, map_add, ← LinearMap.rTensor_comp_apply,
    ← LinearMap.lTensor_comp_apply, AntiDendriformModule.rDot_dot,
    AntiDendriformModule.lSucc_comp_lSucc, LinearMap.lTensor_neg, LinearMap.neg_apply]
  have hcomm :
      (AntiDendriformModule.rDot R y).rTensor A
          ((AntiDendriformModule.lSucc R x).lTensor A rPrec) =
        (AntiDendriformModule.lSucc R x).lTensor A
          ((AntiDendriformModule.rDot R y).rTensor A rPrec) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply]
  rw [hcomm]
  abel

/-- Compatibility `(D2)` holds automatically for `coboundaryComulSucc rSucc` for every
`rSucc : A ⊗[R] A`. -/
theorem isCompatD2_coboundaryComulSucc (rSucc : A ⊗[R] A) :
    IsCompatD2 (coboundaryComulSucc rSucc) := by
  intro x y
  simp only [coboundaryComulSucc_apply, map_neg, map_add, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.rTensor_comp_apply, AntiDendriformModule.lDot_dot,
    AntiDendriformModule.rPrec_comp_rPrec, LinearMap.rTensor_neg, LinearMap.neg_apply]
  have hcomm :
      (AntiDendriformModule.lDot R x).lTensor A
          ((AntiDendriformModule.rPrec R y).rTensor A rSucc) =
        (AntiDendriformModule.rPrec R y).rTensor A
          ((AntiDendriformModule.lDot R x).lTensor A rSucc) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply]
  rw [hcomm]
  abel

private lemma map_add_right_tmul {f g₁ g₂ : A →ₗ[R] A} :
    TensorProduct.map f (g₁ + g₂) = TensorProduct.map f g₁ + TensorProduct.map f g₂ :=
  TensorProduct.map_add_right f g₁ g₂

private lemma map_add_left_tmul {f₁ f₂ g : A →ₗ[R] A} :
    TensorProduct.map (f₁ + f₂) g = TensorProduct.map f₁ g + TensorProduct.map f₂ g :=
  TensorProduct.map_add_left f₁ f₂ g

/-- Algebraic expansion of the left-hand side of `(D3)` for coboundary comultiplications
`coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec`. -/
theorem compatD3_coboundary_lhs_eq (rSucc rPrec : A ⊗[R] A) (x y : A) :
    (AntiDendriformModule.rDot R y).lTensor A (coboundaryComulSucc rSucc x) +
        (AntiDendriformModule.lSucc R y).rTensor A (coboundaryComulSucc rSucc x) -
        TensorProduct.comm R A A
          ((AntiDendriformModule.rPrec R x).lTensor A (coboundaryComulPrec rPrec y)) -
        TensorProduct.comm R A A
          ((AntiDendriformModule.lDot R x).rTensor A (coboundaryComulPrec rPrec y)) =
      -(((AntiDendriformModule.rPrec R x).rTensor A +
            (AntiDendriformModule.lDot R x).lTensor A)
          (((AntiDendriformModule.lSucc R y).rTensor A +
              (AntiDendriformModule.rDot R y).lTensor A)
            (rSucc + TensorProduct.comm R A A rPrec))) := by
  let L : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.rDot R y).lTensor A + (AntiDendriformModule.lSucc R y).rTensor A) ∘ₗ
      (-((AntiDendriformModule.rPrec R x).rTensor A + (AntiDendriformModule.lDot R x).lTensor A))
  let M : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    (TensorProduct.comm R A A).toLinearMap ∘ₗ
      ((AntiDendriformModule.rPrec R x).lTensor A + (AntiDendriformModule.lDot R x).rTensor A) ∘ₗ
      ((AntiDendriformModule.rDot R y).rTensor A + (AntiDendriformModule.lSucc R y).lTensor A)
  let N' : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.rPrec R x).rTensor A + (AntiDendriformModule.lDot R x).lTensor A) ∘ₗ
      ((AntiDendriformModule.lSucc R y).rTensor A + (AntiDendriformModule.rDot R y).lTensor A)
  have hL : L = -N' := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [L, N', LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, map_neg,
      map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, AntiDendriformModule.rDot_apply,
      AntiDendriformModule.lSucc_apply, AntiDendriformModule.rPrec_apply,
      AntiDendriformModule.lDot_apply]
    rw [← AntiDendriformRing.succ_prec y a x, AntiDendriformRing.dot_assoc x b y]
    abel
  have hM : M = N' ∘ₗ (TensorProduct.comm R A A).toLinearMap := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [M, N', LinearMap.comp_apply, LinearMap.add_apply, map_add,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      AntiDendriformModule.rDot_apply, AntiDendriformModule.lSucc_apply,
      AntiDendriformModule.rPrec_apply, AntiDendriformModule.lDot_apply]
    abel
  have hlhs :
      (AntiDendriformModule.rDot R y).lTensor A (coboundaryComulSucc rSucc x) +
          (AntiDendriformModule.lSucc R y).rTensor A (coboundaryComulSucc rSucc x) -
          TensorProduct.comm R A A
            ((AntiDendriformModule.rPrec R x).lTensor A (coboundaryComulPrec rPrec y)) -
          TensorProduct.comm R A A
            ((AntiDendriformModule.lDot R x).rTensor A (coboundaryComulPrec rPrec y)) =
        L rSucc - M rPrec := by
    simp only [L, M, coboundaryComulSucc_apply, coboundaryComulPrec_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, LinearMap.add_apply, LinearEquiv.coe_coe, map_add, map_neg]
    abel
  have hrhs :
      -(((AntiDendriformModule.rPrec R x).rTensor A +
            (AntiDendriformModule.lDot R x).lTensor A)
          (((AntiDendriformModule.lSucc R y).rTensor A +
              (AntiDendriformModule.rDot R y).lTensor A)
            (rSucc + TensorProduct.comm R A A rPrec))) =
        -N' (rSucc + TensorProduct.comm R A A rPrec) := rfl
  rw [hlhs, hrhs, hL, hM]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add]
  abel

/-- Compatibility `(D3)` for `coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec` holds if
and only if `(CD3)` holds for all `x, y : A`. -/
theorem isCompatD3_coboundary_iff (rSucc rPrec : A ⊗[R] A) :
    IsCompatD3 (coboundaryComulSucc rSucc) (coboundaryComulPrec rPrec) ↔
      ∀ x y : A,
        ((AntiDendriformModule.rPrec R x).rTensor A +
            (AntiDendriformModule.lDot R x).lTensor A)
          (((AntiDendriformModule.lSucc R y).rTensor A +
              (AntiDendriformModule.rDot R y).lTensor A)
            (rSucc + TensorProduct.comm R A A rPrec)) = 0 := by
  simp only [isCompatD3_iff, compatD3_coboundary_lhs_eq, neg_eq_zero]

/-- Algebraic expansion of `(R_≺(y) ⊗ id) Δ(x) - (id ⊗ L_≺(x)) Δ_≻(y) - Δ(x ≺ y)` for coboundary
comultiplications, yielding the `(CD4)` operator applied to `rSucc - rPrec`. -/
theorem compatD4_coboundary_diff_eq (rSucc rPrec : A ⊗[R] A) (x y : A) :
    (AntiDendriformModule.rPrec R y).rTensor A
        ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) x) -
      (AntiDendriformModule.lPrec R x).lTensor A (coboundaryComulSucc rSucc y) -
      (coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) (AntiDendriformRing.prec x y) =
      ((AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A -
          TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) +
          (AntiDendriformModule.rPrec R
            (AntiDendriformRing.prec x y + AntiDendriformRing.dot x y)).rTensor A)
        (rSucc - rPrec) := by
  let P : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    (AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A -
      TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) +
      (AntiDendriformModule.rPrec R
        (AntiDendriformRing.prec x y + AntiDendriformRing.dot x y)).rTensor A
  let FSucc : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    -((AntiDendriformModule.rPrec R y).rTensor A ∘ₗ
        ((AntiDendriformModule.rPrec R x).rTensor A + (AntiDendriformModule.lDot R x).lTensor A)) +
      (AntiDendriformModule.lPrec R x).lTensor A ∘ₗ
        ((AntiDendriformModule.rPrec R y).rTensor A + (AntiDendriformModule.lDot R y).lTensor A) +
      ((AntiDendriformModule.rPrec R (AntiDendriformRing.prec x y)).rTensor A +
        (AntiDendriformModule.lDot R (AntiDendriformRing.prec x y)).lTensor A)
  let FPrec : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    (AntiDendriformModule.rPrec R y).rTensor A ∘ₗ
        ((AntiDendriformModule.rDot R x).rTensor A + (AntiDendriformModule.lSucc R x).lTensor A) -
      ((AntiDendriformModule.rDot R (AntiDendriformRing.prec x y)).rTensor A +
        (AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A)
  have hFSucc : FSucc = P := by
    have hcomp1 : (AntiDendriformModule.rPrec R y).comp (AntiDendriformModule.rPrec R x) =
        -AntiDendriformModule.rPrec R (AntiDendriformRing.dot x y) :=
      AntiDendriformModule.rPrec_comp_rPrec R x y
    have hcomp2 : (AntiDendriformModule.lPrec R x).comp (AntiDendriformModule.lDot R y) =
        -AntiDendriformModule.lPrec R (AntiDendriformRing.prec x y) := by
      ext z; simp [AntiDendriformRing.prec_dot_eq_neg_prec_prec]
    simp only [FSucc, P, LinearMap.comp_add, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp, ← LinearMap.lTensor_comp,
      hcomp1, hcomp2]
    simp only [AntiDendriformModule.lDot_eq_lSucc_add_lPrec, LinearMap.add_apply,
      map_add, LinearMap.rTensor_neg, LinearMap.lTensor_neg, LinearMap.rTensor_add,
      LinearMap.lTensor_add, map_add_right_tmul]
    abel
  have hFPrec : FPrec = -P := by
    have hcomp :
        (AntiDendriformModule.rPrec R y).comp (AntiDendriformModule.rDot R x) -
          AntiDendriformModule.rDot R (AntiDendriformRing.prec x y) =
        -AntiDendriformModule.rPrec R
          (AntiDendriformRing.prec x y + AntiDendriformRing.dot x y) := by
      ext z
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_add,
        LinearMap.add_apply, AntiDendriformModule.rPrec_apply, AntiDendriformModule.rDot_apply]
      rw [AntiDendriformRing.dot_def z x, AntiDendriformRing.add_prec,
        AntiDendriformRing.succ_prec, AntiDendriformRing.dot_def z (AntiDendriformRing.prec x y),
        ← AntiDendriformRing.succ_prec, AntiDendriformRing.prec_prec_eq_neg_prec_dot]
      abel
    have h1 := congr_arg (LinearMap.rTensor A) hcomp
    simp only [LinearMap.rTensor_sub, LinearMap.rTensor_neg, LinearMap.rTensor_comp] at h1
    simp only [FPrec, P, LinearMap.comp_add, LinearMap.rTensor_comp_lTensor]
    rw [show ((AntiDendriformModule.rPrec R y).rTensor A ∘ₗ
          (AntiDendriformModule.rDot R x).rTensor A +
        TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x)) -
      ((AntiDendriformModule.rDot R (AntiDendriformRing.prec x y)).rTensor A +
        (AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A) =
      ((AntiDendriformModule.rPrec R y).rTensor A ∘ₗ
          (AntiDendriformModule.rDot R x).rTensor A -
        (AntiDendriformModule.rDot R (AntiDendriformRing.prec x y)).rTensor A) +
      TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) -
      (AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A by abel]
    rw [h1]
    abel
  have hval :
      (AntiDendriformModule.rPrec R y).rTensor A
          ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) x) -
        (AntiDendriformModule.lPrec R x).lTensor A (coboundaryComulSucc rSucc y) -
        (coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) (AntiDendriformRing.prec x y) =
        FSucc rSucc + FPrec rPrec := by
    simp only [FSucc, FPrec, coboundaryComulSucc_apply, coboundaryComulPrec_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      map_add, map_neg]
    abel
  rw [hval, hFSucc, hFPrec, LinearMap.neg_apply, ← sub_eq_add_neg, ← map_sub]

/-- Compatibility `(D4)` for `coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec` holds if
and only if `(CD4)` holds for all `x, y : A`. -/
theorem isCompatD4_coboundary_iff (rSucc rPrec : A ⊗[R] A) :
    IsCompatD4 (coboundaryComulSucc rSucc) (coboundaryComulPrec rPrec) ↔
      ∀ x y : A,
        ((AntiDendriformModule.lSucc R (AntiDendriformRing.prec x y)).lTensor A -
            TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) +
            (AntiDendriformModule.rPrec R
              (AntiDendriformRing.prec x y + AntiDendriformRing.dot x y)).rTensor A)
          (rSucc - rPrec) = 0 := by
  rw [isCompatD4_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [eq_comm, ← sub_eq_zero, compatD4_coboundary_diff_eq]

/-- Algebraic expansion of `(id ⊗ L_≻(x)) Δ(y) - (R_≻(y) ⊗ id) Δ_≺(x) - Δ(x ≻ y)` for coboundary
comultiplications, yielding the `(CD5)` operator applied to `rSucc - rPrec`. -/
theorem compatD5_coboundary_diff_eq (rSucc rPrec : A ⊗[R] A) (x y : A) :
    (AntiDendriformModule.lSucc R x).lTensor A
        ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) -
      (AntiDendriformModule.rSucc R y).rTensor A (coboundaryComulPrec rPrec x) -
      (coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) (AntiDendriformRing.succ x y) =
      ((AntiDendriformModule.lSucc R
            (AntiDendriformRing.succ x y + AntiDendriformRing.dot x y)).lTensor A +
          (AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A -
          TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x))
        (rSucc - rPrec) := by
  let Q : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    (AntiDendriformModule.lSucc R
        (AntiDendriformRing.succ x y + AntiDendriformRing.dot x y)).lTensor A +
      (AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A -
      TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x)
  let GSucc : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    -((AntiDendriformModule.lSucc R x).lTensor A ∘ₗ
        ((AntiDendriformModule.rPrec R y).rTensor A + (AntiDendriformModule.lDot R y).lTensor A)) +
      ((AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A +
        (AntiDendriformModule.lDot R (AntiDendriformRing.succ x y)).lTensor A)
  let GPrec : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    (AntiDendriformModule.lSucc R x).lTensor A ∘ₗ
        ((AntiDendriformModule.rDot R y).rTensor A + (AntiDendriformModule.lSucc R y).lTensor A) -
      (AntiDendriformModule.rSucc R y).rTensor A ∘ₗ
        ((AntiDendriformModule.rDot R x).rTensor A + (AntiDendriformModule.lSucc R x).lTensor A) -
      ((AntiDendriformModule.rDot R (AntiDendriformRing.succ x y)).rTensor A +
        (AntiDendriformModule.lSucc R (AntiDendriformRing.succ x y)).lTensor A)
  have hGSucc : GSucc = Q := by
    have hcomp :
        -(AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.lDot R y) +
          AntiDendriformModule.lDot R (AntiDendriformRing.succ x y) =
        AntiDendriformModule.lSucc R
          (AntiDendriformRing.succ x y + AntiDendriformRing.dot x y) := by
      ext z
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add,
        AntiDendriformModule.lSucc_apply, AntiDendriformModule.lDot_apply]
      rw [AntiDendriformRing.dot_def y z, AntiDendriformRing.succ_add,
        ← AntiDendriformRing.succ_prec, AntiDendriformRing.dot_def (AntiDendriformRing.succ x y) z,
        AntiDendriformRing.succ_succ_eq_neg_succ_dot]
      abel
    have h1 := congr_arg (LinearMap.lTensor A) hcomp
    simp only [LinearMap.lTensor_add, LinearMap.lTensor_neg, LinearMap.lTensor_comp] at h1
    simp only [GSucc, Q, LinearMap.comp_add, LinearMap.lTensor_comp_rTensor]
    rw [show -(TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) +
          (AntiDendriformModule.lSucc R x).lTensor A ∘ₗ
            (AntiDendriformModule.lDot R y).lTensor A) +
      ((AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A +
        (AntiDendriformModule.lDot R (AntiDendriformRing.succ x y)).lTensor A) =
      (-((AntiDendriformModule.lSucc R x).lTensor A ∘ₗ
          (AntiDendriformModule.lDot R y).lTensor A) +
        (AntiDendriformModule.lDot R (AntiDendriformRing.succ x y)).lTensor A) +
      (AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A -
      TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x) by abel]
    rw [h1]
  have hGPrec : GPrec = -Q := by
    have hcomp1 : (AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.lSucc R y) =
        -AntiDendriformModule.lSucc R (AntiDendriformRing.dot x y) :=
      AntiDendriformModule.lSucc_comp_lSucc R x y
    have hcomp2 : (AntiDendriformModule.rSucc R y).comp (AntiDendriformModule.rDot R x) =
        -AntiDendriformModule.rSucc R (AntiDendriformRing.succ x y) := by
      ext z; simp [AntiDendriformRing.succ_dot]
    simp only [GPrec, Q, LinearMap.comp_add, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp, ← LinearMap.rTensor_comp,
      hcomp1, hcomp2]
    simp only [AntiDendriformModule.rDot_eq_rSucc_add_rPrec, LinearMap.add_apply,
      map_add, LinearMap.lTensor_neg, LinearMap.rTensor_neg, LinearMap.lTensor_add,
      LinearMap.rTensor_add, map_add_left_tmul]
    abel
  have hval :
      (AntiDendriformModule.lSucc R x).lTensor A
          ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) -
        (AntiDendriformModule.rSucc R y).rTensor A (coboundaryComulPrec rPrec x) -
        (coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) (AntiDendriformRing.succ x y) =
        GSucc rSucc + GPrec rPrec := by
    simp only [GSucc, GPrec, coboundaryComulSucc_apply, coboundaryComulPrec_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      map_add, map_neg]
    abel
  rw [hval, hGSucc, hGPrec, LinearMap.neg_apply, ← sub_eq_add_neg, ← map_sub]

/-- Compatibility `(D5)` for `coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec` holds if
and only if `(CD5)` holds for all `x, y : A`. -/
theorem isCompatD5_coboundary_iff (rSucc rPrec : A ⊗[R] A) :
    IsCompatD5 (coboundaryComulSucc rSucc) (coboundaryComulPrec rPrec) ↔
      ∀ x y : A,
        ((AntiDendriformModule.lSucc R
              (AntiDendriformRing.succ x y + AntiDendriformRing.dot x y)).lTensor A +
            (AntiDendriformModule.rPrec R (AntiDendriformRing.succ x y)).rTensor A -
            TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.lSucc R x))
          (rSucc - rPrec) = 0 := by
  rw [isCompatD5_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [eq_comm, ← sub_eq_zero, compatD5_coboundary_diff_eq]

/-- Algebraic expansion of the left-hand side of `(D6)` for coboundary comultiplications
`coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec`. Note that the third `(rSucc - rPrec)`
bracket carries a minus sign `-`. -/
theorem compatD6_coboundary_lhs_eq (rSucc rPrec : A ⊗[R] A) (x y : A) :
    (AntiDendriformModule.lSucc R x).rTensor A
        ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) +
      (AntiDendriformModule.rSucc R y).rTensor A
        (TensorProduct.comm R A A (coboundaryComulSucc rSucc x)) -
      (AntiDendriformModule.lPrec R y).lTensor A
        (TensorProduct.comm R A A (coboundaryComulPrec rPrec x)) -
      (AntiDendriformModule.rPrec R x).lTensor A
        ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) =
      (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rSucc R y)).rTensor A -
          TensorProduct.map (AntiDendriformModule.rSucc R y) (AntiDendriformModule.rPrec R x))
        (rPrec + TensorProduct.comm R A A rSucc) +
      (((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lPrec R y)).lTensor A -
          TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lPrec R y))
        (rSucc + TensorProduct.comm R A A rPrec) -
      (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rPrec R y)).rTensor A -
          TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.rPrec R x) +
          TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lSucc R y) -
          ((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lSucc R y)).lTensor A)
        (rSucc - rPrec) := by
  let A₁ : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rSucc R y)).rTensor A -
      TensorProduct.map (AntiDendriformModule.rSucc R y) (AntiDendriformModule.rPrec R x)
  let A₂ : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lPrec R y)).lTensor A -
      TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lPrec R y)
  let A₃ : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rPrec R y)).rTensor A -
      TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.rPrec R x) +
      TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lSucc R y) -
      ((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lSucc R y)).lTensor A
  let HSucc : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    -(((AntiDendriformModule.lSucc R x).rTensor A -
          (AntiDendriformModule.rPrec R x).lTensor A) ∘ₗ
        ((AntiDendriformModule.rPrec R y).rTensor A + (AntiDendriformModule.lDot R y).lTensor A))
  let HSuccTau : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    -((AntiDendriformModule.rSucc R y).rTensor A ∘ₗ
        (TensorProduct.comm R A A).toLinearMap ∘ₗ
        ((AntiDendriformModule.rPrec R x).rTensor A + (AntiDendriformModule.lDot R x).lTensor A))
  let HPrec : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    ((AntiDendriformModule.lSucc R x).rTensor A -
        (AntiDendriformModule.rPrec R x).lTensor A) ∘ₗ
      ((AntiDendriformModule.rDot R y).rTensor A + (AntiDendriformModule.lSucc R y).lTensor A)
  let HPrecTau : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
    -((AntiDendriformModule.lPrec R y).lTensor A ∘ₗ
        (TensorProduct.comm R A A).toLinearMap ∘ₗ
        ((AntiDendriformModule.rDot R x).rTensor A + (AntiDendriformModule.lSucc R x).lTensor A))
  have hHSucc : HSucc = A₂ - A₃ := by
    simp only [HSucc, A₂, A₃, LinearMap.sub_comp, LinearMap.comp_add,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp, ← LinearMap.lTensor_comp]
    simp only [AntiDendriformModule.lDot_eq_lSucc_add_lPrec, LinearMap.add_apply,
      LinearMap.comp_add, LinearMap.lTensor_add, map_add_right_tmul]
    abel
  have hHPrec : HPrec = A₁ + A₃ := by
    simp only [HPrec, A₁, A₃, LinearMap.sub_comp, LinearMap.comp_add,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp, ← LinearMap.lTensor_comp]
    simp only [AntiDendriformModule.rDot_eq_rSucc_add_rPrec, LinearMap.add_apply,
      LinearMap.comp_add, LinearMap.rTensor_add, map_add_left_tmul]
    abel
  have hHSuccTau : HSuccTau = A₁ ∘ₗ (TensorProduct.comm R A A).toLinearMap := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [HSuccTau, A₁, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, map_add,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    have h1 : (AntiDendriformModule.rSucc R y) ((AntiDendriformModule.lDot R x) b) =
        -((AntiDendriformModule.lSucc R x) ((AntiDendriformModule.rSucc R y) b)) := by
      have hc := congr_arg Neg.neg
        (LinearMap.congr_fun (AntiDendriformModule.lSucc_comp_rSucc R x y) b)
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, neg_neg] at hc
      exact hc.symm
    rw [h1, TensorProduct.neg_tmul]
    abel
  have hHPrecTau : HPrecTau = A₂ ∘ₗ (TensorProduct.comm R A A).toLinearMap := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [HPrecTau, A₂, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, map_add,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    have h1 : (AntiDendriformModule.lPrec R y) ((AntiDendriformModule.rDot R x) a) =
        -((AntiDendriformModule.rPrec R x) ((AntiDendriformModule.lPrec R y) a)) := by
      have hc := LinearMap.congr_fun (AntiDendriformModule.lPrec_comp_rDot R y x) a
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc
      exact hc
    rw [h1, TensorProduct.tmul_neg]
    abel
  have hval :
      (AntiDendriformModule.lSucc R x).rTensor A
          ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) +
        (AntiDendriformModule.rSucc R y).rTensor A
          (TensorProduct.comm R A A (coboundaryComulSucc rSucc x)) -
        (AntiDendriformModule.lPrec R y).lTensor A
          (TensorProduct.comm R A A (coboundaryComulPrec rPrec x)) -
        (AntiDendriformModule.rPrec R x).lTensor A
          ((coboundaryComulSucc rSucc + coboundaryComulPrec rPrec) y) =
        HSucc rSucc + HPrec rPrec + HSuccTau rSucc + HPrecTau rPrec := by
    simp only [HSucc, HSuccTau, HPrec, HPrecTau, coboundaryComulSucc_apply,
      coboundaryComulPrec_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearEquiv.coe_coe, map_add, map_neg]
    abel
  have hrhs :
      (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rSucc R y)).rTensor A -
          TensorProduct.map (AntiDendriformModule.rSucc R y) (AntiDendriformModule.rPrec R x))
        (rPrec + TensorProduct.comm R A A rSucc) +
      (((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lPrec R y)).lTensor A -
          TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lPrec R y))
        (rSucc + TensorProduct.comm R A A rPrec) -
      (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rPrec R y)).rTensor A -
          TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.rPrec R x) +
          TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lSucc R y) -
          ((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lSucc R y)).lTensor A)
        (rSucc - rPrec) =
      A₁ (rPrec + TensorProduct.comm R A A rSucc) +
        A₂ (rSucc + TensorProduct.comm R A A rPrec) -
        A₃ (rSucc - rPrec) := rfl
  rw [hval, hrhs, hHSucc, hHPrec, hHSuccTau, hHPrecTau]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_add, map_sub]
  abel

/-- Compatibility `(D6)` for `coboundaryComulSucc rSucc` and `coboundaryComulPrec rPrec` holds if
and only if the sharp `(CD6)` equation holds for all `x, y : A` (note that the third
`(rSucc - rPrec)` bracket carries a minus sign `-`). -/
theorem isCompatD6_coboundary_iff (rSucc rPrec : A ⊗[R] A) :
    IsCompatD6 (coboundaryComulSucc rSucc) (coboundaryComulPrec rPrec) ↔
      ∀ x y : A,
        (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rSucc R y)).rTensor A -
            TensorProduct.map (AntiDendriformModule.rSucc R y) (AntiDendriformModule.rPrec R x))
          (rPrec + TensorProduct.comm R A A rSucc) +
        (((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lPrec R y)).lTensor A -
            TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lPrec R y))
          (rSucc + TensorProduct.comm R A A rPrec) -
        (((AntiDendriformModule.lSucc R x).comp (AntiDendriformModule.rPrec R y)).rTensor A -
            TensorProduct.map (AntiDendriformModule.rPrec R y) (AntiDendriformModule.rPrec R x) +
            TensorProduct.map (AntiDendriformModule.lSucc R x) (AntiDendriformModule.lSucc R y) -
            ((AntiDendriformModule.rPrec R x).comp (AntiDendriformModule.lSucc R y)).lTensor A)
          (rSucc - rPrec) = 0 := by
  simp only [isCompatD6_iff, compatD6_coboundary_lhs_eq]

/-- Characteristic-free skew-symmetry (`r + τ r = 0`) for `rSucc = rPrec = r` implies that all six
compatibility equations `(D1)`–`(D6)` (`IsBialgebraCompat`) hold automatically for
`coboundaryComulSucc r` and `coboundaryComulPrec r`. -/
theorem isBialgebraCompat_coboundary_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsBialgebraCompat (coboundaryComulSucc r) (coboundaryComulPrec r) := by
  refine ⟨isCompatD1_coboundaryComulPrec r, isCompatD2_coboundaryComulSucc r, ?_, ?_, ?_, ?_⟩
  · rw [isCompatD3_coboundary_iff]
    intro x y
    rw [hr, map_zero, map_zero]
  · rw [isCompatD4_coboundary_iff]
    intro x y
    rw [sub_self, map_zero]
  · rw [isCompatD5_coboundary_iff]
    intro x y
    rw [sub_self, map_zero]
  · rw [isCompatD6_coboundary_iff]
    intro x y
    rw [hr, sub_self, map_zero, map_zero, map_zero, add_zero, sub_zero]

/-- Variant of `isBialgebraCompat_coboundary_of_skewSymm` phrased with `τ r = -r`. -/
theorem isBialgebraCompat_coboundary_of_comm_eq_neg {r : A ⊗[R] A}
    (hr : TensorProduct.comm R A A r = -r) :
    IsBialgebraCompat (coboundaryComulSucc r) (coboundaryComulPrec r) :=
  isBialgebraCompat_coboundary_of_skewSymm (by rw [hr, add_neg_cancel])

/-- For skew-symmetric `r : A ⊗[R] A` (`r + τ r = 0`), the coboundary pair
`(coboundaryComulSucc r, coboundaryComulPrec r)` forms an anti-dendriform D-bialgebra if and only
if it forms an anti-dendriform coalgebra. -/
theorem isDBialgebra_coboundary_iff_isCoalgebra_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) :
    IsDBialgebra (coboundaryComulSucc r) (coboundaryComulPrec r) ↔
      IsCoalgebra (coboundaryComulSucc r) (coboundaryComulPrec r) :=
  ⟨IsDBialgebra.isCoalgebra, fun h ↦ ⟨h, isBialgebraCompat_coboundary_of_skewSymm hr⟩⟩

end DBialgebra

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

private def projFst (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] R :=
  LinearMap.proj (0 : Fin 2)

private def projSnd (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] R :=
  LinearMap.proj (1 : Fin 2)

private def vec₀ (R : Type*) [CommRing R] : Fin 2 → R :=
  Pi.single (0 : Fin 2) 1

private def vec₁ (R : Type*) [CommRing R] : Fin 2 → R :=
  Pi.single (1 : Fin 2) 1

private lemma tmul_vec₁_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (vec₁ R ⊗ₜ[R] vec₁ R : (Fin 2 → R) ⊗[R] (Fin 2 → R)) ≠ 0 := by
  intro h
  have h1 := congr_arg
    ((TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (projSnd R) (projSnd R)) h
  simp [vec₁, projSnd] at h1

/-- Nonzero right comultiplication `x ↦ x(0) • (e₁ ⊗ e₁)` on `Fin 2 → R`. -/
def witnessComulSucc (R : Type*) [CommRing R] :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R) :=
  (LinearMap.proj (0 : Fin 2)).smulRight (Pi.single (1 : Fin 2) 1 ⊗ₜ[R] Pi.single (1 : Fin 2) 1)

/-- Definitional formula for `AntiDendriform.witnessComulSucc`. -/
theorem witnessComulSucc_def (R : Type*) [CommRing R] :
    witnessComulSucc R =
      (LinearMap.proj (0 : Fin 2)).smulRight
        (Pi.single (1 : Fin 2) 1 ⊗ₜ[R] Pi.single (1 : Fin 2) 1) := rfl

/-- Evaluation formula for `AntiDendriform.witnessComulSucc`. -/
@[simp, grind =] theorem witnessComulSucc_apply {R : Type*} [CommRing R] (x : Fin 2 → R) :
    witnessComulSucc R x =
      x 0 • (Pi.single (1 : Fin 2) 1 ⊗ₜ[R] Pi.single (1 : Fin 2) 1) := rfl

/-- Over any commutative ring `R`, `(witnessComulSucc R, 0)` forms an anti-dendriform coalgebra on
`Fin 2 → R`. -/
theorem isCoalgebra_witnessComulSucc (R : Type*) [CommRing R] :
    IsCoalgebra (witnessComulSucc R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R)) := by
  have hvan : witnessComulSucc R (Pi.single (1 : Fin 2) 1) = 0 := by
    simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [hvan]

/-- Over any nontrivial commutative ring `R`, `(witnessComulSucc R, 0)` is a nonzero
anti-dendriform coalgebra on the nontrivial `R`-module `Fin 2 → R`. -/
theorem exists_nontrivial_isCoalgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (_ : Nontrivial (Fin 2 → R))
      (ΔSucc ΔPrec : (Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R)),
      ΔSucc ≠ 0 ∧ IsCoalgebra ΔSucc ΔPrec := by
  refine ⟨inferInstance, witnessComulSucc R, 0, ?_, isCoalgebra_witnessComulSucc R⟩
  intro h
  have h0 := LinearMap.congr_fun h (vec₀ R)
  simp only [witnessComulSucc_apply, vec₀, Pi.single_eq_same, one_smul, LinearMap.zero_apply] at h0
  exact tmul_vec₁_ne_zero R h0

/-- Characteristic-free negative `[Nontrivial]` witness for `IsCoalgebra`: the off-diagonal map
`x ↦ x(0) • (e₀ ⊗ e₁)` with `ΔPrec = 0` on `Fin 2 → R` violates `(Ca2)`. -/
theorem not_isCoalgebra_offDiag_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCoalgebra
        ((LinearMap.proj (0 : Fin 2)).smulRight
          (Pi.single (0 : Fin 2) (1 : R) ⊗ₜ[R] Pi.single (1 : Fin 2) (1 : R)))
        (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R)) := by
  intro h
  let ev : ((Fin 2 → R) ⊗[R] ((Fin 2 → R) ⊗[R] (Fin 2 → R))) →ₗ[R] R :=
    TensorProduct.lift ((projFst R).smulRight
      (TensorProduct.lift ((projSnd R).smulRight (projSnd R))))
  have heq := congr_arg ev (LinearMap.congr_fun h.lTensor_succ_comp_succ (vec₀ R))
  simp [ev, projFst, projSnd, vec₀] at heq

/-- First coordinate functional `x ↦ x 0` on `QuadraticNilpotent`. -/
def QuadraticNilpotent.coord₀ : QuadraticNilpotent →ₗ[ℚ] ℚ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Second coordinate functional `x ↦ x 1` on `QuadraticNilpotent`. -/
def QuadraticNilpotent.coord₁ : QuadraticNilpotent →ₗ[ℚ] ℚ where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `QuadraticNilpotent.coord₀`. -/
@[simp, grind =] theorem QuadraticNilpotent.coord₀_apply (x : QuadraticNilpotent) :
    QuadraticNilpotent.coord₀ x = x 0 := rfl

/-- Evaluation of `QuadraticNilpotent.coord₁`. -/
@[simp, grind =] theorem QuadraticNilpotent.coord₁_apply (x : QuadraticNilpotent) :
    QuadraticNilpotent.coord₁ x = x 1 := rfl

/-- Second standard basis vector `e₁` of `QuadraticNilpotent`. -/
def QuadraticNilpotent.e₁ : QuadraticNilpotent := fun i ↦ if i = 1 then 1 else 0

/-- Evaluation of `QuadraticNilpotent.e₁`. -/
@[simp, grind =] theorem QuadraticNilpotent.e₁_apply (i : Fin 2) :
    QuadraticNilpotent.e₁ i = if i = 1 then 1 else 0 := rfl

private lemma quadraticNilpotent_prec_eq_zero (x y : QuadraticNilpotent) :
    AntiDendriformRing.prec x y = 0 := rfl

private lemma quadraticNilpotent_e₁_eq_succ :
    QuadraticNilpotent.e₁ =
      AntiDendriformRing.succ QuadraticNilpotent.e₀ QuadraticNilpotent.e₀ := by
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => exact (mul_one (1 : ℚ)).symm

private lemma quadraticNilpotent_succ_e₁_left (x : QuadraticNilpotent) :
    AntiDendriformRing.succ QuadraticNilpotent.e₁ x = 0 := by
  have heq : x = QuadraticNilpotent.coord₀ x • QuadraticNilpotent.e₀ +
      QuadraticNilpotent.coord₁ x • QuadraticNilpotent.e₁ := by
    ext i; fin_cases i <;> simp
  rw [heq, AntiDendriformRing.succ_add, AntiDendriformModule.succ_smul,
    AntiDendriformModule.succ_smul]
  have h1 : AntiDendriformRing.succ QuadraticNilpotent.e₁ QuadraticNilpotent.e₀ = 0 := by
    rw [quadraticNilpotent_e₁_eq_succ]
    have hs := AntiDendriformRing.succ_succ QuadraticNilpotent.e₀ QuadraticNilpotent.e₀
      QuadraticNilpotent.e₀
    rw [quadraticNilpotent_prec_eq_zero, zero_add,
      AntiDendriformRing.prec_prec QuadraticNilpotent.e₀ QuadraticNilpotent.e₀
        QuadraticNilpotent.e₀,
      quadraticNilpotent_prec_eq_zero] at hs
    exact neg_eq_zero.mp hs.symm
  have h2 : AntiDendriformRing.succ QuadraticNilpotent.e₁ QuadraticNilpotent.e₁ = 0 := by
    nth_rw 2 [quadraticNilpotent_e₁_eq_succ]
    rw [AntiDendriformRing.prec_prec QuadraticNilpotent.e₁
        QuadraticNilpotent.e₀ QuadraticNilpotent.e₀,
      quadraticNilpotent_prec_eq_zero]
  rw [h1, h2, smul_zero, smul_zero, add_zero]

private lemma quadraticNilpotent_succ_e₁_right (x : QuadraticNilpotent) :
    AntiDendriformRing.succ x QuadraticNilpotent.e₁ = 0 := by
  rw [quadraticNilpotent_e₁_eq_succ, AntiDendriformRing.prec_prec,
    quadraticNilpotent_prec_eq_zero]

private lemma quadraticNilpotent_succ_e₀_right (x : QuadraticNilpotent) :
    AntiDendriformRing.succ x QuadraticNilpotent.e₀ =
      QuadraticNilpotent.coord₀ x • QuadraticNilpotent.e₁ := by
  have heq : x = QuadraticNilpotent.coord₀ x • QuadraticNilpotent.e₀ +
      QuadraticNilpotent.coord₁ x • QuadraticNilpotent.e₁ := by
    ext i; fin_cases i <;> simp
  nth_rw 1 [heq]
  rw [AntiDendriformRing.add_succ, AntiDendriformModule.smul_succ,
    AntiDendriformModule.smul_succ, quadraticNilpotent_succ_e₁_left, smul_zero, add_zero,
    ← quadraticNilpotent_e₁_eq_succ]

private lemma quadraticNilpotent_succ_e₀_left (x : QuadraticNilpotent) :
    AntiDendriformRing.succ QuadraticNilpotent.e₀ x =
      QuadraticNilpotent.coord₀ x • QuadraticNilpotent.e₁ := by
  have heq : x = QuadraticNilpotent.coord₀ x • QuadraticNilpotent.e₀ +
      QuadraticNilpotent.coord₁ x • QuadraticNilpotent.e₁ := by
    ext i; fin_cases i <;> simp
  nth_rw 1 [heq]
  rw [AntiDendriformRing.succ_add, AntiDendriformModule.succ_smul,
    AntiDendriformModule.succ_smul, quadraticNilpotent_succ_e₁_right, smul_zero, add_zero,
    ← quadraticNilpotent_e₁_eq_succ]

private lemma quadraticNilpotent_dot_eq_succ (x y : QuadraticNilpotent) :
    AntiDendriformRing.dot x y = AntiDendriformRing.succ x y := by
  rw [AntiDendriformRing.dot_def, quadraticNilpotent_prec_eq_zero, add_zero]

/-- Nonzero right comultiplication `x ↦ x(0) • (e₁ ⊗ e₁)` on `QuadraticNilpotent`. -/
def QuadraticNilpotent.comulSucc :
    QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent ⊗[ℚ] QuadraticNilpotent :=
  QuadraticNilpotent.coord₀.smulRight
    (QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₁)

/-- Definitional formula for `QuadraticNilpotent.comulSucc`. -/
theorem QuadraticNilpotent.comulSucc_def :
    QuadraticNilpotent.comulSucc =
      QuadraticNilpotent.coord₀.smulRight
        (QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₁) := rfl

/-- Evaluation of `QuadraticNilpotent.comulSucc`. -/
@[simp, grind =] theorem QuadraticNilpotent.comulSucc_apply (x : QuadraticNilpotent) :
    QuadraticNilpotent.comulSucc x =
      QuadraticNilpotent.coord₀ x •
        (QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₁) := rfl

/-- Coboundary realization on `QuadraticNilpotent`: for the skew-symmetric tensor
`r = e₀ ⊗ e₁ - e₁ ⊗ e₀`, `coboundaryComulSucc r = QuadraticNilpotent.comulSucc` and
`coboundaryComulPrec r = 0`. -/
theorem QuadraticNilpotent.coboundary_skew_eq_comulSucc :
    coboundaryComulSucc
        (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
          QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀) =
      QuadraticNilpotent.comulSucc ∧
    coboundaryComulPrec
        (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
          QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀) = 0 := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [coboundaryComulSucc_apply, QuadraticNilpotent.comulSucc_apply, map_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, AntiDendriformModule.rPrec_apply,
      AntiDendriformModule.lDot_apply, quadraticNilpotent_prec_eq_zero,
      quadraticNilpotent_dot_eq_succ, quadraticNilpotent_succ_e₁_right,
      quadraticNilpotent_succ_e₀_right, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      sub_zero, zero_add, zero_sub, neg_neg]
    rw [TensorProduct.tmul_smul]
  · ext x
    simp only [coboundaryComulPrec_apply, LinearMap.zero_apply, map_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, AntiDendriformModule.rDot_apply,
      AntiDendriformModule.lSucc_apply, quadraticNilpotent_dot_eq_succ,
      quadraticNilpotent_succ_e₁_left, quadraticNilpotent_succ_e₁_right,
      quadraticNilpotent_succ_e₀_left, quadraticNilpotent_succ_e₀_right,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub]
    rw [TensorProduct.smul_tmul, add_neg_cancel]

/-- Positive `[Nontrivial]` witness for `IsDBialgebra`: `(QuadraticNilpotent.comulSucc, 0)` is a
nonzero coboundary anti-dendriform D-bialgebra on `QuadraticNilpotent`. -/
theorem QuadraticNilpotent.isDBialgebra_comulSucc :
    QuadraticNilpotent.comulSucc ≠ 0 ∧
      IsDBialgebra QuadraticNilpotent.comulSucc 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congr_arg
      ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map QuadraticNilpotent.coord₁ QuadraticNilpotent.coord₁)
      (LinearMap.congr_fun h QuadraticNilpotent.e₀)
    simp at h0
  · let r : QuadraticNilpotent ⊗[ℚ] QuadraticNilpotent :=
      QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
        QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀
    have hr : r + TensorProduct.comm ℚ QuadraticNilpotent QuadraticNilpotent r = 0 := by
      simp only [r, map_sub, TensorProduct.comm_tmul]
      abel
    have hcoalg : IsCoalgebra QuadraticNilpotent.comulSucc 0 := by
      have hvan : QuadraticNilpotent.comulSucc QuadraticNilpotent.e₁ = 0 := by simp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [hvan]
    rcases QuadraticNilpotent.coboundary_skew_eq_comulSucc with ⟨hS, hP⟩
    exact ⟨hcoalg, hS ▸ hP ▸ isBialgebraCompat_coboundary_of_skewSymm hr⟩

/-- Negative `[Nontrivial]` witness for `IsDBialgebra` separating `IsCoalgebra` from
`IsDBialgebra`: `(coord₁.smulRight (e₀ ⊗ e₀), 0)` on `QuadraticNilpotent` is an anti-dendriform
coalgebra that fails `(D2)` and hence fails `IsDBialgebra`. -/
theorem QuadraticNilpotent.isCoalgebra_and_not_isDBialgebra_coord₁ :
    IsCoalgebra
        (QuadraticNilpotent.coord₁.smulRight
          (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₀)) 0 ∧
      ¬ IsCompatD2
          (QuadraticNilpotent.coord₁.smulRight
            (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₀)) ∧
      ¬ IsDBialgebra
          (QuadraticNilpotent.coord₁.smulRight
            (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₀)) 0 := by
  let Δ : QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent ⊗[ℚ] QuadraticNilpotent :=
    QuadraticNilpotent.coord₁.smulRight
      (QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₀)
  have hcoalg : IsCoalgebra Δ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [Δ]
  have hnotD2 : ¬ IsCompatD2 Δ := by
    intro hD2
    have heq := hD2 QuadraticNilpotent.e₀ QuadraticNilpotent.e₀
    rw [quadraticNilpotent_dot_eq_succ, ← quadraticNilpotent_e₁_eq_succ] at heq
    have h1 := congr_arg
      ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        TensorProduct.map QuadraticNilpotent.coord₀ QuadraticNilpotent.coord₀) heq
    simp [Δ] at h1
  exact ⟨hcoalg, hnotD2, fun hDB ↦ hnotD2 hDB.isBialgebraCompat.compatD2⟩

end Witnesses

end AntiDendriform
