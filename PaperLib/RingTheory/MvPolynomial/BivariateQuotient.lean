/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-!
# Bivariate Polynomial Quotients, Monic Extensions, and Hyperbola Smoothings

This module develops structural equivalences and flatness/freeness criteria for principal quotients
of bivariate polynomial rings `MvPolynomial (Fin 2) R` over an arbitrary commutative ring `R`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.MvPolynomial.bivarPolyEquiv`: canonical `R`-algebra equivalence
  `MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X]` sending `X 0 ↦ C X` and `X 1 ↦ X`.
* `PaperLib.RingTheory.MvPolynomial.bivarQuotEquivAdjoinRoot`: canonical `R`-algebra equivalence
  `(MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) ≃ₐ[R] AdjoinRoot (bivarPolyEquiv R f)`.
* `PaperLib.RingTheory.MvPolynomial.bivarAlgEquivAdjoinRoot`: lift of an `R`-algebra equivalence
  `A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f})` to an `R[X]`-algebra equivalence
  `A ≃ₐ[R[X]] AdjoinRoot (bivarPolyEquiv R f)` when `algebraMap R[X] A X` corresponds to `[X 0]`.
* `PaperLib.RingTheory.MvPolynomial.powerBasisOfAlgEquivAdjoinRoot`: transport of the canonical
  power basis of `AdjoinRoot p` across any `S`-algebra equivalence `A ≃ₐ[S] AdjoinRoot p` for
  monic `p : S[X]`.
* `PaperLib.RingTheory.MvPolynomial.hyperbolaQuotEquivLaurent`: canonical `R`-algebra equivalence
  `(MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C c}) ≃ₐ[R] LaurentPolynomial R` for
  `c : Rˣ`.

## Main results

* `PaperLib.RingTheory.MvPolynomial.adjoinRoot_base_flat`,
  `PaperLib.RingTheory.MvPolynomial.bivarQuot_flat_of_monic`: flatness over `R` of `AdjoinRoot p`
  for monic `p : R[X][X]` and of `MvPolynomial (Fin 2) R ⧸ Ideal.span {f}` when
  `bivarPolyEquiv R f` is monic.
* `PaperLib.RingTheory.MvPolynomial.module_free_of_algEquiv_adjoinRoot`,
  `PaperLib.RingTheory.MvPolynomial.module_finite_of_algEquiv_adjoinRoot`,
  `PaperLib.RingTheory.MvPolynomial.module_flat_of_algEquiv_adjoinRoot`,
  `PaperLib.RingTheory.MvPolynomial.module_flat_base_of_algEquiv_adjoinRoot`,
  `PaperLib.RingTheory.MvPolynomial.finrank_of_algEquiv_adjoinRoot`: transport of freeness,
  finiteness, flatness, base-flatness, and rank along an `S`-algebra equivalence with
  `AdjoinRoot p` for monic `p`.
* `PaperLib.RingTheory.MvPolynomial.isDomain_hyperbolaQuot_of_isUnit`,
  `PaperLib.RingTheory.MvPolynomial.not_isDomain_hyperbolaQuot_zero`: integral-domain dichotomy for
  the hyperbola fibers `X 0 * X 1 = c` when `c` is a unit versus `c = 0`.

## References

* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI `10.1017/cbo9781139171762`, ISBN `9781139171762`.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  DOI `10.1007/978-1-4612-5350-1`, ISBN `978-0-387-94268-1`.

## Tags

bivariate polynomial, quotient ring, AdjoinRoot, flatness, power basis, Laurent polynomial,
hyperbola smoothing
-/

public section

open scoped Polynomial

namespace PaperLib.RingTheory.MvPolynomial

/-! ### Bivariate-to-univariate polynomial equivalence -/

section BivarPolyEquiv

private noncomputable def bivarPolyToHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def bivarPolyInvHom (R : Type*) [CommRing R] :
    R[X][X] →ₐ[R] MvPolynomial (Fin 2) R where
  toRingHom :=
    Polynomial.eval₂RingHom
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))).toRingHom
      (MvPolynomial.X 1)
  commutes' r := by
    change Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))).toRingHom
      (MvPolynomial.X 1) (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r
    simp

/-- Canonical `R`-algebra equivalence `MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X]` sending
`X 0 ↦ Polynomial.C Polynomial.X` and `X 1 ↦ Polynomial.X`. -/
noncomputable def bivarPolyEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  AlgEquiv.ofAlgHom (bivarPolyToHom R) (bivarPolyInvHom R)
    (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext r
          simp [bivarPolyToHom, bivarPolyInvHom]
        · simp [bivarPolyToHom, bivarPolyInvHom]
      · simp [bivarPolyToHom, bivarPolyInvHom])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [bivarPolyToHom, bivarPolyInvHom])

@[simp, grind =]
theorem bivarPolyEquiv_C {R : Type*} [CommRing R] (r : R) :
    bivarPolyEquiv R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simp [bivarPolyEquiv, bivarPolyToHom]

@[simp, grind =]
theorem bivarPolyEquiv_X_zero {R : Type*} [CommRing R] :
    bivarPolyEquiv R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [bivarPolyEquiv, bivarPolyToHom]

@[simp, grind =]
theorem bivarPolyEquiv_X_one {R : Type*} [CommRing R] :
    bivarPolyEquiv R (MvPolynomial.X 1) = Polynomial.X := by
  simp [bivarPolyEquiv, bivarPolyToHom]

@[simp, grind =]
theorem bivarPolyEquiv_symm_C {R : Type*} [CommRing R] (p : R[X]) :
    (bivarPolyEquiv R).symm (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X 0) p := by
  simp [bivarPolyEquiv, bivarPolyInvHom]

/-- Evaluation of `(bivarPolyEquiv R).symm` on an iterated constant `C (C r)`. -/
@[grind =]
theorem bivarPolyEquiv_symm_C_C {R : Type*} [CommRing R] (r : R) :
    (bivarPolyEquiv R).symm (Polynomial.C (Polynomial.C r)) = MvPolynomial.C r := by
  simp

/-- Evaluation of `(bivarPolyEquiv R).symm` on `C X`. -/
@[grind =]
theorem bivarPolyEquiv_symm_C_X {R : Type*} [CommRing R] :
    (bivarPolyEquiv R).symm (Polynomial.C Polynomial.X) = MvPolynomial.X 0 := by
  simp

@[simp, grind =]
theorem bivarPolyEquiv_symm_X {R : Type*} [CommRing R] :
    (bivarPolyEquiv R).symm Polynomial.X = MvPolynomial.X 1 := by
  simp [bivarPolyEquiv, bivarPolyInvHom]

end BivarPolyEquiv

/-! ### Principal bivariate quotients via `AdjoinRoot` and flatness -/

section BivarQuotAdjoinRoot

/-- Canonical `R`-algebra equivalence between the principal quotient
`MvPolynomial (Fin 2) R ⧸ Ideal.span {f}` and `AdjoinRoot (bivarPolyEquiv R f)`. -/
noncomputable def bivarQuotEquivAdjoinRoot {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) ≃ₐ[R] AdjoinRoot (bivarPolyEquiv R f) :=
  Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {bivarPolyEquiv R f}) (bivarPolyEquiv R)
    (by
      rw [Ideal.map_span, Set.image_singleton]
      rfl)

/-- Evaluation of `bivarQuotEquivAdjoinRoot f` on a quotient class `Ideal.Quotient.mk _ g`. -/
theorem bivarQuotEquivAdjoinRoot_mk {R : Type*} [CommRing R] (f g : MvPolynomial (Fin 2) R) :
    bivarQuotEquivAdjoinRoot f (Ideal.Quotient.mk _ g) =
      AdjoinRoot.mk (bivarPolyEquiv R f) (bivarPolyEquiv R g) := by
  rfl

@[simp, grind =]
theorem bivarQuotEquivAdjoinRoot_mk_X_zero {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    bivarQuotEquivAdjoinRoot f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      AdjoinRoot.of (bivarPolyEquiv R f) Polynomial.X := by
  rw [bivarQuotEquivAdjoinRoot_mk, bivarPolyEquiv_X_zero]
  rfl

@[simp, grind =]
theorem bivarQuotEquivAdjoinRoot_mk_X_one {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    bivarQuotEquivAdjoinRoot f (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      AdjoinRoot.root (bivarPolyEquiv R f) := by
  rw [bivarQuotEquivAdjoinRoot_mk, bivarPolyEquiv_X_one]
  rfl

@[simp, grind =]
theorem bivarQuotEquivAdjoinRoot_symm_root {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    (bivarQuotEquivAdjoinRoot f).symm (AdjoinRoot.root (bivarPolyEquiv R f)) =
      Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
  rw [← bivarQuotEquivAdjoinRoot_mk_X_one f, AlgEquiv.symm_apply_apply]

@[simp, grind =]
theorem bivarQuotEquivAdjoinRoot_symm_of {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (p : R[X]) :
    (bivarQuotEquivAdjoinRoot f).symm (AdjoinRoot.of (bivarPolyEquiv R f) p) =
      Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X 0) p) := by
  apply (bivarQuotEquivAdjoinRoot f).injective
  rw [AlgEquiv.apply_symm_apply, bivarQuotEquivAdjoinRoot_mk, ← bivarPolyEquiv_symm_C,
    AlgEquiv.apply_symm_apply]
  rfl

/-- If `p : R[X][X]` is monic, then `AdjoinRoot p` is flat as an `R`-module. -/
theorem adjoinRoot_base_flat {R : Type*} [CommRing R] {p : R[X][X]} (hp : p.Monic) :
    Module.Flat R (AdjoinRoot p) := by
  have hfree : Module.Free R[X] (AdjoinRoot p) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hp).basis
  have hflat : Module.Flat R[X] (AdjoinRoot p) := Module.Flat.of_free
  exact Module.Flat.trans R R[X] (AdjoinRoot p)

/-- If `bivarPolyEquiv R f` is monic in `R[X][X]`, then the bivariate quotient
`MvPolynomial (Fin 2) R ⧸ Ideal.span {f}` is flat as an `R`-module. -/
theorem bivarQuot_flat_of_monic {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R}
    (hf : (bivarPolyEquiv R f).Monic) :
    Module.Flat R (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) := by
  have : Module.Flat R (AdjoinRoot (bivarPolyEquiv R f)) := adjoinRoot_base_flat hf
  exact Module.Flat.of_linearEquiv (bivarQuotEquivAdjoinRoot f).toLinearEquiv

/-- Lift an `R`-algebra equivalence `e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f})` to an
`R[X]`-algebra equivalence `A ≃ₐ[R[X]] AdjoinRoot (bivarPolyEquiv R f)` whenever
`algebraMap R[X] A Polynomial.X` corresponds to `[X 0]` under `e`. -/
noncomputable def bivarAlgEquivAdjoinRoot {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :
    A ≃ₐ[R[X]] AdjoinRoot (bivarPolyEquiv R f) :=
  let φ : A ≃ₐ[R] AdjoinRoot (bivarPolyEquiv R f) := e.trans (bivarQuotEquivAdjoinRoot f)
  { φ.toRingEquiv with
    commutes' := fun q ↦ by
      let lhs : R[X] →ₐ[R] AdjoinRoot (bivarPolyEquiv R f) :=
        φ.toAlgHom.comp (IsScalarTower.toAlgHom R R[X] A)
      let rhs : R[X] →ₐ[R] AdjoinRoot (bivarPolyEquiv R f) :=
        IsScalarTower.toAlgHom R R[X] (AdjoinRoot (bivarPolyEquiv R f))
      have heq : lhs = rhs := by
        apply Polynomial.algHom_ext
        change φ (algebraMap R[X] A Polynomial.X) = AdjoinRoot.of (bivarPolyEquiv R f) Polynomial.X
        rw [hX]
        simp [φ]
      exact AlgHom.congr_fun heq q }

/-- Underlying function of `bivarAlgEquivAdjoinRoot`. -/
theorem bivarAlgEquivAdjoinRoot_apply {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
    (a : A) :
    bivarAlgEquivAdjoinRoot f e hX a = bivarQuotEquivAdjoinRoot f (e a) := by
  rfl

@[simp]
theorem bivarAlgEquivAdjoinRoot_symm_mk_X_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :
    bivarAlgEquivAdjoinRoot f e hX (e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
      AdjoinRoot.of (bivarPolyEquiv R f) Polynomial.X := by
  rw [bivarAlgEquivAdjoinRoot_apply, AlgEquiv.apply_symm_apply, bivarQuotEquivAdjoinRoot_mk_X_zero]

@[simp]
theorem bivarAlgEquivAdjoinRoot_symm_mk_X_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :
    bivarAlgEquivAdjoinRoot f e hX (e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
      AdjoinRoot.root (bivarPolyEquiv R f) := by
  rw [bivarAlgEquivAdjoinRoot_apply, AlgEquiv.apply_symm_apply, bivarQuotEquivAdjoinRoot_mk_X_one]

@[simp]
theorem bivarAlgEquivAdjoinRoot_symm_root {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :
    (bivarAlgEquivAdjoinRoot f e hX).symm (AdjoinRoot.root (bivarPolyEquiv R f)) =
      e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 1)) := by
  rw [← bivarAlgEquivAdjoinRoot_symm_mk_X_one f e hX, AlgEquiv.symm_apply_apply]

@[simp]
theorem bivarAlgEquivAdjoinRoot_symm_of {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A] (f : MvPolynomial (Fin 2) R)
    (e : A ≃ₐ[R] (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}))
    (hX : algebraMap R[X] A Polynomial.X = e.symm (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
    (p : R[X]) :
    (bivarAlgEquivAdjoinRoot f e hX).symm (AdjoinRoot.of (bivarPolyEquiv R f) p) =
      e.symm (Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X 0) p)) := by
  apply (bivarAlgEquivAdjoinRoot f e hX).injective
  rw [AlgEquiv.apply_symm_apply, bivarAlgEquivAdjoinRoot_apply, AlgEquiv.apply_symm_apply,
    ← bivarQuotEquivAdjoinRoot_symm_of f p, AlgEquiv.apply_symm_apply]

end BivarQuotAdjoinRoot

/-! ### Power-basis and module-property transport along monic `AdjoinRoot` equivalences -/

section AdjoinRootTransport

variable {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]

/-- Power basis of an `S`-algebra `A` obtained by transporting `AdjoinRoot.powerBasis' hp` along
an `S`-algebra equivalence `e : A ≃ₐ[S] AdjoinRoot p`. -/
noncomputable def powerBasisOfAlgEquivAdjoinRoot {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : PowerBasis S A :=
  (AdjoinRoot.powerBasis' hp).map e.symm

@[simp]
theorem powerBasisOfAlgEquivAdjoinRoot_gen {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) :
    (powerBasisOfAlgEquivAdjoinRoot hp e).gen = e.symm (AdjoinRoot.root p) := by
  rfl

@[simp]
theorem powerBasisOfAlgEquivAdjoinRoot_dim {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) :
    (powerBasisOfAlgEquivAdjoinRoot hp e).dim = p.natDegree := by
  rfl

/-- An `S`-algebra equivalent to `AdjoinRoot p` for monic `p : S[X]` is free over `S`. -/
theorem module_free_of_algEquiv_adjoinRoot {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : Module.Free S A :=
  Module.Free.of_basis (powerBasisOfAlgEquivAdjoinRoot hp e).basis

/-- An `S`-algebra equivalent to `AdjoinRoot p` for monic `p : S[X]` is finite over `S`. -/
theorem module_finite_of_algEquiv_adjoinRoot {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : Module.Finite S A :=
  (powerBasisOfAlgEquivAdjoinRoot hp e).finite

/-- An `S`-algebra equivalent to `AdjoinRoot p` for monic `p : S[X]` is flat over `S`. -/
theorem module_flat_of_algEquiv_adjoinRoot {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : Module.Flat S A :=
  have : Module.Free S A := module_free_of_algEquiv_adjoinRoot hp e
  Module.Flat.of_free

/-- If `S` is flat over `R` and `A ≃ₐ[S] AdjoinRoot p` for monic `p : S[X]`, then `A` is flat
over `R`. -/
theorem module_flat_base_of_algEquiv_adjoinRoot {R : Type*} [CommRing R] [Algebra R S]
    [Algebra R A] [IsScalarTower R S A] [Module.Flat R S] {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : Module.Flat R A :=
  have : Module.Flat S A := module_flat_of_algEquiv_adjoinRoot hp e
  Module.Flat.trans R S A

/-- Over a nontrivial commutative ring `S`, an `S`-algebra equivalent to `AdjoinRoot p` for monic
`p : S[X]` has `Module.finrank S A = p.natDegree`. -/
theorem finrank_of_algEquiv_adjoinRoot [Nontrivial S] {p : S[X]} (hp : p.Monic)
    (e : A ≃ₐ[S] AdjoinRoot p) : Module.finrank S A = p.natDegree := by
  simpa using (powerBasisOfAlgEquivAdjoinRoot hp e).finrank

end AdjoinRootTransport

/-! ### Hyperbola smoothing and Laurent polynomial equivalence -/

section HyperbolaLaurent

private noncomputable def hyperbolaToLaurentHom {R : Type*} [CommRing R] (c : Rˣ) :
    (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (c : R)}) →ₐ[R]
      LaurentPolynomial R :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval
      ![LaurentPolynomial.T 1, LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1)])
    (fun a ha ↦ by
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨g, rfl⟩ := ha
      simp only [map_mul, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, MvPolynomial.aeval_C]
      have hT : LaurentPolynomial.T (1 : ℤ) *
          (LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1)) =
          LaurentPolynomial.C (c : R) := by
        rw [mul_left_comm, ← LaurentPolynomial.T_add]
        simp
      rw [hT, ← LaurentPolynomial.C_eq_algebraMap, sub_self, zero_mul])

private lemma hyperbolaToLaurentHom_mk_X_zero {R : Type*} [CommRing R] (c : Rˣ) :
    hyperbolaToLaurentHom c (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      LaurentPolynomial.T 1 := by
  change MvPolynomial.aeval
    ![LaurentPolynomial.T 1, LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1)]
    (MvPolynomial.X 0) = LaurentPolynomial.T 1
  simp

private lemma hyperbolaToLaurentHom_mk_X_one {R : Type*} [CommRing R] (c : Rˣ) :
    hyperbolaToLaurentHom c (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1) := by
  change MvPolynomial.aeval
    ![LaurentPolynomial.T 1, LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1)]
    (MvPolynomial.X 1) = LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1)
  simp

private lemma hyperbolaQuot_X_zero_mul_inv {R : Type*} [CommRing R] (c : Rˣ) :
    Ideal.Quotient.mk
        (Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (c : R)})
        (MvPolynomial.X 0) *
      Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1) = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _)]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨MvPolynomial.C ((c⁻¹ : Rˣ) : R), ?_⟩
  have hc : (MvPolynomial.C ((c⁻¹ : Rˣ) : R) : MvPolynomial (Fin 2) R) *
      MvPolynomial.C (c : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc
    MvPolynomial.X (0 : Fin 2) * (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1) - 1
        = MvPolynomial.C ((c⁻¹ : Rˣ) : R) *
            (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) -
          MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.C (c : R) := by
            rw [hc]; ring
    _ = (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C (c : R)) *
          MvPolynomial.C ((c⁻¹ : Rˣ) : R) := by ring

private noncomputable def hyperbolaQuotUnit {R : Type*} [CommRing R] (c : Rˣ) :
    (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (c : R)})ˣ where
  val := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  inv := Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1)
  val_inv := hyperbolaQuot_X_zero_mul_inv c
  inv_val := by
    rw [mul_comm (Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1))]
    exact hyperbolaQuot_X_zero_mul_inv c

private noncomputable def laurentToHyperbolaHom {R : Type*} [CommRing R] (c : Rˣ) :
    LaurentPolynomial R →ₐ[R]
      (MvPolynomial (Fin 2) R ⧸
        Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (c : R)}) :=
  AddMonoidAlgebra.lift R _ _
    { toFun := fun n ↦ ((hyperbolaQuotUnit c ^ (Multiplicative.toAdd n) : _ˣ) : _)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }

private lemma laurentToHyperbolaHom_T {R : Type*} [CommRing R] (c : Rˣ) (k : ℤ) :
    laurentToHyperbolaHom c (LaurentPolynomial.T k) = ((hyperbolaQuotUnit c ^ k : _ˣ) : _) := by
  unfold laurentToHyperbolaHom LaurentPolynomial.T
  rw [AddMonoidAlgebra.lift_single]
  simp

private noncomputable def laurentTUnit {R : Type*} [CommRing R] : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private lemma laurentTUnit_zpow {R : Type*} [CommRing R] (k : ℤ) :
    ((laurentTUnit (R := R) ^ k : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
      LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, Units.val_mul, ih, zpow_one]
    change LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T 1 = _
    rw [← LaurentPolynomial.T_add]
  | pred n ih =>
    rw [zpow_sub, Units.val_mul, ih, zpow_one]
    change LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (-1) = _
    rw [← LaurentPolynomial.T_add]
    congr 1

/-- Canonical `R`-algebra equivalence between the hyperbola smoothing
`MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C c}` and `LaurentPolynomial R` for a unit
`c : Rˣ`, sending `[X 0] ↦ T 1` and `[X 1] ↦ C c * T (-1)`. -/
noncomputable def hyperbolaQuotEquivLaurent {R : Type*} [CommRing R] (c : Rˣ) :
    (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (c : R)}) ≃ₐ[R]
      LaurentPolynomial R :=
  AlgEquiv.ofAlgHom (hyperbolaToLaurentHom c) (laurentToHyperbolaHom c)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro k
        have hunit :
            Units.map (hyperbolaToLaurentHom c).toRingHom.toMonoidHom (hyperbolaQuotUnit c) =
              laurentTUnit := by
          apply Units.ext
          exact hyperbolaToLaurentHom_mk_X_zero c
        change hyperbolaToLaurentHom c (laurentToHyperbolaHom c (LaurentPolynomial.T k)) =
          LaurentPolynomial.T k
        rw [laurentToHyperbolaHom_T]
        have hval :
            hyperbolaToLaurentHom c ((hyperbolaQuotUnit c ^ k : _ˣ) : _) =
              ((Units.map (hyperbolaToLaurentHom c).toRingHom.toMonoidHom
                (hyperbolaQuotUnit c ^ k) : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) := rfl
        rw [hval, map_zpow, hunit, laurentTUnit_zpow]
      · exact Subsingleton.elim _ _)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, Fin.zero_eta,
          Fin.isValue]
        rw [hyperbolaToLaurentHom_mk_X_zero, laurentToHyperbolaHom_T, zpow_one]
        rfl
      · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, Fin.mk_one,
          Fin.isValue]
        rw [hyperbolaToLaurentHom_mk_X_one, map_mul, LaurentPolynomial.C_eq_algebraMap,
          AlgHom.commutes, laurentToHyperbolaHom_T, zpow_neg_one]
        change Ideal.Quotient.mk _ (MvPolynomial.C (c : R)) *
            Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1) =
          Ideal.Quotient.mk _ (MvPolynomial.X 1)
        rw [← map_mul, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul])

@[simp, grind =]
theorem hyperbolaQuotEquivLaurent_mk_X_zero {R : Type*} [CommRing R] (c : Rˣ) :
    hyperbolaQuotEquivLaurent c (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      LaurentPolynomial.T 1 :=
  hyperbolaToLaurentHom_mk_X_zero c

@[simp, grind =]
theorem hyperbolaQuotEquivLaurent_mk_X_one {R : Type*} [CommRing R] (c : Rˣ) :
    hyperbolaQuotEquivLaurent c (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      LaurentPolynomial.C (c : R) * LaurentPolynomial.T (-1) :=
  hyperbolaToLaurentHom_mk_X_one c

@[simp, grind =]
theorem hyperbolaQuotEquivLaurent_symm_T_one {R : Type*} [CommRing R] (c : Rˣ) :
    (hyperbolaQuotEquivLaurent c).symm (LaurentPolynomial.T 1) =
      Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
  rw [← hyperbolaQuotEquivLaurent_mk_X_zero c, AlgEquiv.symm_apply_apply]

@[simp, grind =]
theorem hyperbolaQuotEquivLaurent_symm_T_neg_one {R : Type*} [CommRing R] (c : Rˣ) :
    (hyperbolaQuotEquivLaurent c).symm (LaurentPolynomial.T (-1)) =
      Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1) := by
  change laurentToHyperbolaHom c (LaurentPolynomial.T (-1)) = _
  rw [laurentToHyperbolaHom_T, zpow_neg_one]
  rfl

/-- Evaluation of `(hyperbolaQuotEquivLaurent c).symm` on an arbitrary Laurent monomial `T n`. -/
@[grind =]
theorem hyperbolaQuotEquivLaurent_symm_T {R : Type*} [CommRing R] (c : Rˣ) (n : ℤ) :
    (hyperbolaQuotEquivLaurent c).symm (LaurentPolynomial.T n) =
      if 0 ≤ n then
        Ideal.Quotient.mk _ (MvPolynomial.X 0) ^ n.toNat
      else
        Ideal.Quotient.mk _ (MvPolynomial.C ((c⁻¹ : Rˣ) : R) * MvPolynomial.X 1) ^ (-n).toNat := by
  change laurentToHyperbolaHom c (LaurentPolynomial.T n) = _
  rw [laurentToHyperbolaHom_T]
  split_ifs with hn
  · lift n to ℕ using hn
    simp [hyperbolaQuotUnit]
  · have hneg : 0 ≤ -n := by omega
    lift -n to ℕ using hneg with k hk
    have hn' : n = -(k : ℤ) := by omega
    rw [hn', zpow_neg, zpow_natCast, ← inv_pow]
    simp [hyperbolaQuotUnit]

/-- Over an integral domain `R`, the hyperbola quotient `R[X₀, X₁] / (X₀ X₁ - c)` is an integral
domain whenever `c` is a unit. -/
theorem isDomain_hyperbolaQuot_of_isUnit {R : Type*} [CommRing R] [IsDomain R] {c : R}
    (hc : IsUnit c) :
    IsDomain (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C c}) := by
  obtain ⟨u, rfl⟩ := hc
  let e := (hyperbolaQuotEquivLaurent u).toRingEquiv
  have : Nontrivial (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u : R)}) :=
    e.toEquiv.nontrivial
  have : NoZeroDivisors (MvPolynomial (Fin 2) R ⧸
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (u : R)}) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  exact NoZeroDivisors.to_isDomain _

/-- Over any nontrivial commutative ring `R`, the degenerate hyperbola quotient
`R[X₀, X₁] / (X₀ X₁)` is not an integral domain. -/
theorem not_isDomain_hyperbolaQuot_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsDomain (MvPolynomial (Fin 2) R ⧸
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R)}) := by
  intro hdom
  let I : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1}
  have hmul :
      Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rcases mul_eq_zero.mp hmul with h0 | h1
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    obtain ⟨g, hg⟩ := h0
    have hev := congrArg (MvPolynomial.eval ![(1 : R), 0]) hg
    simp at hev
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨g, hg⟩ := h1
    have hev := congrArg (MvPolynomial.eval ![(0 : R), 1]) hg
    simp at hev

end HyperbolaLaurent

end PaperLib.RingTheory.MvPolynomial
