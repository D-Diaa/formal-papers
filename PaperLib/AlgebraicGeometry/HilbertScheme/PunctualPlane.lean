module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Punctual Hilbert Scheme of the Affine Plane

This module develops the algebraic foundation for the punctual Hilbert scheme of the affine
plane `Hilb^n(K^2)` and its zero-fiber `Hilb^n_0(K^2)` over an arbitrary field `K` (and over
commutative rings `R` wherever possible), using only standard Lean axioms.

## Main definitions

- `AlgebraicGeometry.PlanePoly`: the bivariate polynomial ring `R[x, y]`.
- `AlgebraicGeometry.planeX`, `AlgebraicGeometry.planeY`, `AlgebraicGeometry.maxIdealOrigin`:
  the coordinate generators `x`, `y` and the maximal ideal `(x, y)` of the origin.
- `AlgebraicGeometry.IsPunctualPlaneIdeal`, `AlgebraicGeometry.PunctualHilbertPlane`:
  colength-`n` ideals in `K[x, y]` and the set of `K`-points of `Hilb^n(K^2)`.
- `AlgebraicGeometry.IsSupportedAtOrigin`, `AlgebraicGeometry.PunctualHilbertPlaneZeroFiber`:
  ideals supported at the origin and the zero-fiber `Hilb^n_0(K^2)`.
- `AlgebraicGeometry.mulOpX`, `AlgebraicGeometry.mulOpY`:
  commuting multiplication operators by `x` and `y` on `K[x, y] / I`.
- `AlgebraicGeometry.evalPairHom`, `AlgebraicGeometry.annihilatorIdeal`,
  `AlgebraicGeometry.HasCyclicVector`: the commuting matrix-pair description of `Hilb^n(K^2)`.
- `AlgebraicGeometry.IsReducedCommutingPair`, `AlgebraicGeometry.genericPlaneIdeal`,
  `AlgebraicGeometry.genericZeroFiberIdeal`, `AlgebraicGeometry.genericCompanionMatrix`:
  traceless commuting pairs, generic companion ideals, and companion matrices.
- `AlgebraicGeometry.apolarPairing`: the Macaulay apolar differential pairing on `R[x, y]`.
-/

public section


open PaperLib
namespace AlgebraicGeometry

open scoped BigOperators

/-! ### Bivariate polynomial ring and origin ideal -/

/-- The bivariate polynomial ring `R[x, y]` represented as `MvPolynomial (Fin 2) R`. -/
public abbrev PlanePoly (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

/-- The first coordinate indeterminate `x` in `R[x, y]`. -/
noncomputable def planeX (R : Type*) [CommSemiring R] : PlanePoly R := MvPolynomial.X 0

/-- Unfolding lemma for `planeX`. -/
theorem planeX_def (R : Type*) [CommSemiring R] : planeX R = MvPolynomial.X 0 := by
  unfold planeX; rfl

/-- The second coordinate indeterminate `y` in `R[x, y]`. -/
noncomputable def planeY (R : Type*) [CommSemiring R] : PlanePoly R := MvPolynomial.X 1

/-- Unfolding lemma for `planeY`. -/
theorem planeY_def (R : Type*) [CommSemiring R] : planeY R = MvPolynomial.X 1 := by
  unfold planeY; rfl

/-- The maximal ideal `(x, y)` of the origin in `R[x, y]`. -/
noncomputable def maxIdealOrigin (R : Type*) [CommRing R] : Ideal (PlanePoly R) :=
  Ideal.span {planeX R, planeY R}

/-- Unfolding lemma for `maxIdealOrigin`. -/
theorem maxIdealOrigin_def (R : Type*) [CommRing R] :
    maxIdealOrigin R = Ideal.span {planeX R, planeY R} := by
  unfold maxIdealOrigin; rfl

/-- The coordinate `x` lies in the maximal ideal of the origin. -/
theorem planeX_mem_maxIdealOrigin (R : Type*) [CommRing R] : planeX R ∈ maxIdealOrigin R :=
  Ideal.subset_span (by simp)

/-- The coordinate `y` lies in the maximal ideal of the origin. -/
theorem planeY_mem_maxIdealOrigin (R : Type*) [CommRing R] : planeY R ∈ maxIdealOrigin R :=
  Ideal.subset_span (by simp)

/-- A bivariate polynomial lies in `(x, y)` if and only if its constant term vanishes. -/
theorem mem_maxIdealOrigin_iff (R : Type*) [CommRing R] (P : PlanePoly R) :
    P ∈ maxIdealOrigin R ↔ MvPolynomial.constantCoeff P = 0 := by
  constructor
  · intro hP
    have hle : maxIdealOrigin R ≤ RingHom.ker (MvPolynomial.constantCoeff (R := R) (σ := Fin 2)) :=
      Ideal.span_le.mpr (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · simp [planeX_def]
        · simp [planeY_def])
    exact hle hP
  · intro h0
    rw [MvPolynomial.as_sum P]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m = 0
    · subst hm
      have hc : P.coeff 0 = 0 := by
        simpa [MvPolynomial.constantCoeff_eq] using h0
      simp [hc]
    · have hex : ∃ i : Fin 2, 0 < m i := by
        by_contra h
        push Not at h
        apply hm
        ext i
        exact Nat.eq_zero_of_le_zero (h i)
      rcases hex with ⟨i, hi⟩
      have hsub : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := by
        ext j
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      have hdecomp : MvPolynomial.monomial m (P.coeff m) =
          MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1)
            (P.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hsub]
      rw [hdecomp]
      refine Ideal.mul_mem_right _ _ ?_
      fin_cases i
      · exact planeX_mem_maxIdealOrigin R
      · exact planeY_mem_maxIdealOrigin R

/-! ### Punctual Hilbert scheme of the plane and its zero-fiber -/

/-- Predicate characterizing ideals `I ⊆ K[x, y]` of finite colength `n`. -/
def IsPunctualPlaneIdeal (K : Type*) [Field K] (n : ℕ) (I : Ideal (PlanePoly K)) : Prop :=
  Module.Finite K (PlanePoly K ⧸ I) ∧ Module.finrank K (PlanePoly K ⧸ I) = n

/-- Unfolding lemma for `IsPunctualPlaneIdeal`. -/
theorem isPunctualPlaneIdeal_def (K : Type*) [Field K] (n : ℕ) (I : Ideal (PlanePoly K)) :
    IsPunctualPlaneIdeal K n I ↔
      (Module.Finite K (PlanePoly K ⧸ I) ∧ Module.finrank K (PlanePoly K ⧸ I) = n) :=
  Iff.rfl

/-- Characterization of `IsPunctualPlaneIdeal`. -/
@[simp]
theorem isPunctualPlaneIdeal_iff (K : Type*) [Field K] (n : ℕ) (I : Ideal (PlanePoly K)) :
    IsPunctualPlaneIdeal K n I ↔
      (Module.Finite K (PlanePoly K ⧸ I) ∧ Module.finrank K (PlanePoly K ⧸ I) = n) :=
  Iff.rfl

/-- The `K`-points of the punctual Hilbert scheme `Hilb^n(K^2)` of length `n`. -/
public abbrev PunctualHilbertPlane (K : Type*) [Field K] (n : ℕ) :=
  {I : Ideal (PlanePoly K) // IsPunctualPlaneIdeal K n I}

/-- Predicate expressing that an ideal `I ⊆ R[x, y]` is supported at the origin, i.e.,
contains some power of `(x, y)`. -/
def IsSupportedAtOrigin (R : Type*) [CommRing R] (I : Ideal (PlanePoly R)) : Prop :=
  ∃ m : ℕ, (maxIdealOrigin R) ^ m ≤ I

/-- Unfolding lemma for `IsSupportedAtOrigin`. -/
theorem isSupportedAtOrigin_def (R : Type*) [CommRing R] (I : Ideal (PlanePoly R)) :
    IsSupportedAtOrigin R I ↔ ∃ m : ℕ, (maxIdealOrigin R) ^ m ≤ I := Iff.rfl

/-- Characterization of `IsSupportedAtOrigin`. -/
@[simp]
theorem isSupportedAtOrigin_iff (R : Type*) [CommRing R] (I : Ideal (PlanePoly R)) :
    IsSupportedAtOrigin R I ↔ ∃ m : ℕ, (maxIdealOrigin R) ^ m ≤ I := Iff.rfl

/-- The zero-fiber `Hilb^n_0(K^2)` consisting of colength-`n` ideals supported at the origin. -/
public abbrev PunctualHilbertPlaneZeroFiber (K : Type*) [Field K] (n : ℕ) :=
  {I : PunctualHilbertPlane K n // IsSupportedAtOrigin K I.1}

/-! ### Multiplication operators on `K[x, y] / I` -/

/-- Multiplication by `x` as a `K`-linear endomorphism of `K[x, y] / I`. -/
noncomputable def mulOpX (K : Type*) [Field K] (I : Ideal (PlanePoly K)) :
    Module.End K (PlanePoly K ⧸ I) :=
  LinearMap.mulLeft K (Ideal.Quotient.mk I (planeX K))

/-- Unfolding lemma for `mulOpX`. -/
theorem mulOpX_def (K : Type*) [Field K] (I : Ideal (PlanePoly K)) :
    mulOpX K I = LinearMap.mulLeft K (Ideal.Quotient.mk I (planeX K)) := by
  unfold mulOpX; rfl

/-- Evaluation of `mulOpX` on a quotient class. -/
@[simp]
theorem mulOpX_apply (K : Type*) [Field K] (I : Ideal (PlanePoly K)) (q : PlanePoly K ⧸ I) :
    mulOpX K I q = Ideal.Quotient.mk I (planeX K) * q := by
  unfold mulOpX; rfl

/-- Multiplication by `y` as a `K`-linear endomorphism of `K[x, y] / I`. -/
noncomputable def mulOpY (K : Type*) [Field K] (I : Ideal (PlanePoly K)) :
    Module.End K (PlanePoly K ⧸ I) :=
  LinearMap.mulLeft K (Ideal.Quotient.mk I (planeY K))

/-- Unfolding lemma for `mulOpY`. -/
theorem mulOpY_def (K : Type*) [Field K] (I : Ideal (PlanePoly K)) :
    mulOpY K I = LinearMap.mulLeft K (Ideal.Quotient.mk I (planeY K)) := by
  unfold mulOpY; rfl

/-- Evaluation of `mulOpY` on a quotient class. -/
@[simp]
theorem mulOpY_apply (K : Type*) [Field K] (I : Ideal (PlanePoly K)) (q : PlanePoly K ⧸ I) :
    mulOpY K I q = Ideal.Quotient.mk I (planeY K) * q := by
  unfold mulOpY; rfl

/-- The multiplication operators by `x` and `y` on `K[x, y] / I` commute. -/
theorem commute_mulOpX_mulOpY (K : Type*) [Field K] (I : Ideal (PlanePoly K)) :
    Commute (mulOpX K I) (mulOpY K I) := by
  ext q
  simp only [mul_apply_eq_comp, mulOpX_apply, mulOpY_apply]
  ring

/-! ### Matrix viewpoint: commuting pairs and cyclic vectors -/

private noncomputable def evalPairFun {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (P : PlanePoly R) : Matrix (Fin n) (Fin n) R :=
  P.coeff.sum fun f r ↦ r • (A ^ f 0 * B ^ f 1)

private theorem evalPairFun_zero {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : evalPairFun A B 0 = 0 := by
  unfold evalPairFun
  simp

private theorem evalPairFun_add {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (P Q : PlanePoly R) :
    evalPairFun A B (P + Q) = evalPairFun A B P + evalPairFun A B Q := by
  unfold evalPairFun
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem evalPairFun_monomial {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (f : Fin 2 →₀ ℕ) (r : R) :
    evalPairFun A B (MvPolynomial.monomial f r) = r • (A ^ f 0 * B ^ f 1) := by
  unfold evalPairFun
  have hcoeff : (MvPolynomial.monomial f r).coeff = Finsupp.single f r := by
    ext g
    simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  rw [hcoeff]
  exact Finsupp.sum_single_index (zero_smul R _)

private theorem evalPairFun_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (P Q : PlanePoly R) :
    evalPairFun A B (P * Q) = evalPairFun A B P * evalPairFun A B Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial f r =>
    induction Q using MvPolynomial.induction_on' with
    | monomial g s =>
      rw [MvPolynomial.monomial_mul_monomial, evalPairFun_monomial, evalPairFun_monomial,
        evalPairFun_monomial]
      simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, mul_comm s r]
      congr 1
      have hAB : A ^ g 0 * B ^ f 1 = B ^ f 1 * A ^ g 0 := (hcomm.pow_left (g 0)).pow_right (f 1)
      calc
        A ^ f 0 * A ^ g 0 * (B ^ f 1 * B ^ g 1)
            = A ^ f 0 * (A ^ g 0 * B ^ f 1) * B ^ g 1 := by simp [Matrix.mul_assoc]
        _ = A ^ f 0 * (B ^ f 1 * A ^ g 0) * B ^ g 1 := by rw [hAB]
        _ = A ^ f 0 * B ^ f 1 * (A ^ g 0 * B ^ g 1) := by simp [Matrix.mul_assoc]
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, evalPairFun_add, evalPairFun_add, mul_add, ih₁, ih₂]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, evalPairFun_add, evalPairFun_add, add_mul, ih₁, ih₂]

/-- The `R`-algebra homomorphism `R[x, y] → M_n(R)` sending `x ↦ A` and `y ↦ B` for a
commuting pair of `n × n` matrices `A` and `B`. -/
noncomputable def evalPairHom {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) :
    PlanePoly R →ₐ[R] Matrix (Fin n) (Fin n) R where
  toFun := evalPairFun A B
  map_one' := by
    change evalPairFun A B (MvPolynomial.monomial 0 1) = 1
    rw [evalPairFun_monomial]
    simp
  map_mul' := evalPairFun_mul A B hcomm
  map_zero' := evalPairFun_zero A B
  map_add' := evalPairFun_add A B
  commutes' r := by
    change evalPairFun A B (MvPolynomial.monomial 0 r) = algebraMap R _ r
    rw [evalPairFun_monomial]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Unfolding formula for `evalPairHom` as a finite sum over monomials. -/
theorem evalPairHom_apply {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (P : PlanePoly R) :
    evalPairHom A B hcomm P = P.coeff.sum fun f r ↦ r • (A ^ f 0 * B ^ f 1) := by
  unfold evalPairHom evalPairFun; rfl

/-- Evaluation of `evalPairHom` on a monomial. -/
@[simp]
theorem evalPairHom_monomial {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (f : Fin 2 →₀ ℕ) (r : R) :
    evalPairHom A B hcomm (MvPolynomial.monomial f r) = r • (A ^ f 0 * B ^ f 1) := by
  unfold evalPairHom
  exact evalPairFun_monomial A B f r

/-- Evaluation of `evalPairHom` on the first coordinate `x`. -/
@[simp]
theorem evalPairHom_planeX {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) :
    evalPairHom A B hcomm (planeX R) = A := by
  rw [planeX_def, MvPolynomial.X, evalPairHom_monomial]
  simp

/-- Evaluation of `evalPairHom` on the second coordinate `y`. -/
@[simp]
theorem evalPairHom_planeY {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) :
    evalPairHom A B hcomm (planeY R) = B := by
  rw [planeY_def, MvPolynomial.X, evalPairHom_monomial]
  simp

/-- Evaluation of `evalPairHom` on a constant polynomial `C r`. -/
theorem evalPairHom_C {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (r : R) :
    evalPairHom A B hcomm (MvPolynomial.C r) = algebraMap R (Matrix (Fin n) (Fin n) R) r :=
  (evalPairHom A B hcomm).commutes r

/-- The annihilator ideal `ker(evalPairHom A B) ⊆ R[x, y]` of a commuting matrix pair. -/
noncomputable def annihilatorIdeal {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) : Ideal (PlanePoly R) :=
  RingHom.ker (evalPairHom A B hcomm).toRingHom

/-- Unfolding lemma for `annihilatorIdeal`. -/
theorem annihilatorIdeal_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) :
    annihilatorIdeal A B hcomm = RingHom.ker (evalPairHom A B hcomm).toRingHom := by
  unfold annihilatorIdeal; rfl

/-- Membership characterization for `annihilatorIdeal`. -/
@[simp]
theorem mem_annihilatorIdeal_iff {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (P : PlanePoly R) :
    P ∈ annihilatorIdeal A B hcomm ↔ evalPairHom A B hcomm P = 0 := by
  unfold annihilatorIdeal; exact Iff.rfl

/-- Conjugation by an invertible matrix preserves commutativity of a matrix pair. -/
theorem commute_conj {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R)
    {A B : Matrix (Fin n) (Fin n) R} (hcomm : Commute A B) :
    Commute ((g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
      ((g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R)) := by
  have hg1 : (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast g.inv_mul
  calc
    (g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
        ((g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
        = (g : Matrix (Fin n) (Fin n) R) * A *
            ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) * B *
            (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by simp [Matrix.mul_assoc]
    _ = (g : Matrix (Fin n) (Fin n) R) * (A * B) * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by
          rw [hg1]; simp [Matrix.mul_assoc]
    _ = (g : Matrix (Fin n) (Fin n) R) * (B * A) * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by
          rw [hcomm.eq]
    _ = (g : Matrix (Fin n) (Fin n) R) * B *
          ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) * A *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by rw [hg1]; simp [Matrix.mul_assoc]
    _ = (g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
          ((g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R)) := by
          simp [Matrix.mul_assoc]

/-- Conjugation by `g ∈ GL_n(R)` commutes with bivariate polynomial evaluation. -/
theorem evalPairHom_conj {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R)
    {A B : Matrix (Fin n) (Fin n) R} (hcomm : Commute A B) (P : PlanePoly R) :
    evalPairHom ((g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
        ((g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
        (commute_conj g hcomm) P =
      (g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have hinv_mul : (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast g.inv_mul
  have hmul_inv : (g : Matrix (Fin n) (Fin n) R) * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast g.mul_inv
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [evalPairHom_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hmul_inv]
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ, Matrix.mul_add, Matrix.add_mul]
  | mul_X P i ih =>
    rw [map_mul, map_mul, ih]
    fin_cases i
    · change _ * evalPairHom _ _ _ (planeX R) = _ * (_ * evalPairHom _ _ _ (planeX R)) * _
      simp only [evalPairHom_planeX]
      calc
        (g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
            (↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
            ((g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
            = (g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
                ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) * A *
                (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin n) (Fin n) R) * (evalPairHom A B hcomm P * A) *
              (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by rw [hinv_mul]; simp [Matrix.mul_assoc]
    · change _ * evalPairHom _ _ _ (planeY R) = _ * (_ * evalPairHom _ _ _ (planeY R)) * _
      simp only [evalPairHom_planeY]
      calc
        (g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
            (↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
            ((g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
            = (g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
                ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) * B *
                (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin n) (Fin n) R) * (evalPairHom A B hcomm P * B) *
              (↑g⁻¹ : Matrix (Fin n) (Fin n) R) := by rw [hinv_mul]; simp [Matrix.mul_assoc]

/-- Conjugating a commuting pair `(A, B)` by `g ∈ GL_n(R)` preserves its annihilator ideal. -/
theorem annihilatorIdeal_conj {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R)
    {A B : Matrix (Fin n) (Fin n) R} (hcomm : Commute A B) :
    annihilatorIdeal ((g : Matrix (Fin n) (Fin n) R) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
        ((g : Matrix (Fin n) (Fin n) R) * B * (↑g⁻¹ : Matrix (Fin n) (Fin n) R))
        (commute_conj g hcomm) =
      annihilatorIdeal A B hcomm := by
  have hinv_mul : (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast g.inv_mul
  have hmul_inv : (g : Matrix (Fin n) (Fin n) R) * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast g.mul_inv
  ext P
  rw [mem_annihilatorIdeal_iff, mem_annihilatorIdeal_iff, evalPairHom_conj g hcomm P]
  constructor
  · intro h
    have h' := congrArg
      (fun M ↦ (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * M * (g : Matrix (Fin n) (Fin n) R)) h
    calc
      evalPairHom A B hcomm P
          = ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) *
              evalPairHom A B hcomm P *
              ((↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R)) := by
            rw [hinv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (↑g⁻¹ : Matrix (Fin n) (Fin n) R) *
            ((g : Matrix (Fin n) (Fin n) R) * evalPairHom A B hcomm P *
              (↑g⁻¹ : Matrix (Fin n) (Fin n) R)) *
            (g : Matrix (Fin n) (Fin n) R) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by simpa [Matrix.mul_zero, Matrix.zero_mul] using h'
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Predicate expressing that a commuting matrix pair `(A, B)` over `K` admits a cyclic vector
`v ∈ K^n`, meaning `{P(A, B) v : P ∈ K[x, y]} = K^n`. -/
def HasCyclicVector {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hcomm : Commute A B) : Prop :=
  ∃ v : Fin n → K, Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v)

/-- Unfolding lemma for `HasCyclicVector`. -/
theorem hasCyclicVector_def {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hcomm : Commute A B) :
    HasCyclicVector A B hcomm ↔
      ∃ v : Fin n → K,
        Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v) :=
  Iff.rfl

/-- Characterization of `HasCyclicVector`. -/
@[simp]
theorem hasCyclicVector_iff {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hcomm : Commute A B) :
    HasCyclicVector A B hcomm ↔
      ∃ v : Fin n → K,
        Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v) :=
  Iff.rfl

private noncomputable def orbitLinearMap {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hcomm : Commute A B) (v : Fin n → K) :
    PlanePoly K →ₗ[K] (Fin n → K) where
  toFun P := (evalPairHom A B hcomm P).mulVec v
  map_add' P Q := by rw [map_add, Matrix.add_mulVec]
  map_smul' c P := by simp [Matrix.smul_mulVec]

private theorem ker_orbitLinearMap_eq_annihilatorIdeal {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} {hcomm : Commute A B} {v : Fin n → K}
    (hv : Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v)) :
    LinearMap.ker (orbitLinearMap A B hcomm v) =
      (annihilatorIdeal A B hcomm).restrictScalars K := by
  ext P
  change (evalPairHom A B hcomm P).mulVec v = 0 ↔ P ∈ annihilatorIdeal A B hcomm
  rw [mem_annihilatorIdeal_iff]
  constructor
  · intro hPv
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨Q, hQ⟩ := hv (Pi.single j 1)
    rw [← hQ, Matrix.mulVec_mulVec, ← map_mul, mul_comm P Q, map_mul, ← Matrix.mulVec_mulVec,
      hPv, Matrix.mulVec_zero, Matrix.zero_mulVec]
  · intro hP
    simp [hP]

/-- Given a cyclic vector `v` for a commuting pair `(A, B)`, the evaluation map induces a
`K`-linear isomorphism `K[x, y] / annihilatorIdeal A B ≃ₗ[K] K^n`. -/
noncomputable def quotientAnnihilatorLinearEquiv {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} {hcomm : Commute A B} (v : Fin n → K)
    (hv : Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v)) :
    (PlanePoly K ⧸ annihilatorIdeal A B hcomm) ≃ₗ[K] (Fin n → K) :=
  (Submodule.quotEquivOfEq ((annihilatorIdeal A B hcomm).restrictScalars K)
      (LinearMap.ker (orbitLinearMap A B hcomm v))
      (ker_orbitLinearMap_eq_annihilatorIdeal hv).symm).trans
    ((orbitLinearMap A B hcomm v).quotKerEquivOfSurjective hv)

/-- Evaluation of `quotientAnnihilatorLinearEquiv` on a polynomial class. -/
@[simp]
theorem quotientAnnihilatorLinearEquiv_mk {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} {hcomm : Commute A B} (v : Fin n → K)
    (hv : Function.Surjective (fun P : PlanePoly K ↦ (evalPairHom A B hcomm P).mulVec v))
    (P : PlanePoly K) :
    quotientAnnihilatorLinearEquiv v hv (Ideal.Quotient.mk (annihilatorIdeal A B hcomm) P) =
      (evalPairHom A B hcomm P).mulVec v := by
  unfold quotientAnnihilatorLinearEquiv orbitLinearMap; rfl

/-- If a commuting `n × n` matrix pair `(A, B)` over `K` admits a cyclic vector, then its
annihilator ideal lies in `Hilb^n(K^2)`. -/
theorem isPunctualPlaneIdeal_annihilatorIdeal_of_hasCyclicVector {K : Type*} [Field K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} {hcomm : Commute A B}
    (hcyc : HasCyclicVector A B hcomm) :
    IsPunctualPlaneIdeal K n (annihilatorIdeal A B hcomm) := by
  obtain ⟨v, hv⟩ := hcyc
  let e := quotientAnnihilatorLinearEquiv v hv
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-! ### Reduced commuting pairs, generic ideals, and companion matrices -/

/-- A commuting pair `(A, B)` is reduced if both matrices are traceless. -/
def IsReducedCommutingPair {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  Commute A B ∧ A.trace = 0 ∧ B.trace = 0

/-- Unfolding lemma for `IsReducedCommutingPair`. -/
theorem isReducedCommutingPair_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    IsReducedCommutingPair A B ↔ (Commute A B ∧ A.trace = 0 ∧ B.trace = 0) := Iff.rfl

/-- Characterization of `IsReducedCommutingPair`. -/
@[simp]
theorem isReducedCommutingPair_iff {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    IsReducedCommutingPair A B ↔ (Commute A B ∧ A.trace = 0 ∧ B.trace = 0) := Iff.rfl

/-- The generic (curvilinear) plane ideal parameterized by `(t, μ) ∈ R^n × R^n`:
`(x^n - ∑ t_i x^{n - 1 - i}, -y + ∑ μ_i x^i)`. -/
noncomputable def genericPlaneIdeal (R : Type*) [CommRing R] (n : ℕ) (t μ : Fin n → R) :
    Ideal (PlanePoly R) :=
  Ideal.span
    {planeX R ^ n - ∑ i : Fin n, MvPolynomial.C (t i) * planeX R ^ (n - 1 - i.1),
     -planeY R + ∑ i : Fin n, MvPolynomial.C (μ i) * planeX R ^ i.1}

/-- Unfolding lemma for `genericPlaneIdeal`. -/
theorem genericPlaneIdeal_def (R : Type*) [CommRing R] (n : ℕ) (t μ : Fin n → R) :
    genericPlaneIdeal R n t μ =
      Ideal.span
        {planeX R ^ n - ∑ i : Fin n, MvPolynomial.C (t i) * planeX R ^ (n - 1 - i.1),
         -planeY R + ∑ i : Fin n, MvPolynomial.C (μ i) * planeX R ^ i.1} := by
  unfold genericPlaneIdeal; rfl

/-- The generic zero-fiber ideal `(x^n, -y + ∑_{i > 0} μ_i x^i)` in `Hilb^n_0(K^2)`. -/
noncomputable def genericZeroFiberIdeal (R : Type*) [CommRing R] (n : ℕ) (μ : Fin n → R) :
    Ideal (PlanePoly R) :=
  Ideal.span
    {planeX R ^ n,
     -planeY R + ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0}

/-- Unfolding lemma for `genericZeroFiberIdeal`. -/
theorem genericZeroFiberIdeal_def (R : Type*) [CommRing R] (n : ℕ) (μ : Fin n → R) :
    genericZeroFiberIdeal R n μ =
      Ideal.span
        {planeX R ^ n,
         -planeY R +
           ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0} := by
  unfold genericZeroFiberIdeal; rfl

/-- `genericZeroFiberIdeal` is the specialization of `genericPlaneIdeal` to `t = 0` and
`μ_0 = 0`. -/
theorem genericZeroFiberIdeal_eq_genericPlaneIdeal (R : Type*) [CommRing R] (n : ℕ)
    (μ : Fin n → R) :
    genericZeroFiberIdeal R n μ =
      genericPlaneIdeal R n 0 (fun i ↦ if 0 < i.1 then μ i else 0) := by
  rw [genericZeroFiberIdeal_def, genericPlaneIdeal_def]
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  have hsum :
      (∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0) =
        ∑ i : Fin n, MvPolynomial.C (if 0 < i.1 then μ i else 0) * planeX R ^ i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]

private theorem sup_pow_le_pow_sup {R : Type*} [CommRing R] (J I : Ideal R) (n : ℕ) :
    (J ⊔ I) ^ n ≤ J ^ n ⊔ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (J ⊔ I) ^ n * (J ⊔ I) ≤ (J ^ n ⊔ I) * (J ⊔ I) := Ideal.mul_mono_left ih
      _ = (J ^ n * J ⊔ J ^ n * I) ⊔ (I * J ⊔ I * I) := by
            rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      _ ≤ J ^ n * J ⊔ I := by
            refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ ?_)
            · exact Ideal.mul_le_right.trans le_sup_right
            · exact Ideal.mul_le_left.trans le_sup_right
            · exact Ideal.mul_le_left.trans le_sup_right

/-- Every generic zero-fiber ideal is supported at the origin. -/
theorem isSupportedAtOrigin_genericZeroFiberIdeal (R : Type*) [CommRing R] (n : ℕ)
    (μ : Fin n → R) :
    IsSupportedAtOrigin R (genericZeroFiberIdeal R n μ) := by
  refine ⟨n, ?_⟩
  set I := genericZeroFiberIdeal R n μ
  have hx_pow : planeX R ^ n ∈ I := Ideal.subset_span (by simp)
  have hy_gen :
      -planeY R +
          ∑ i : Fin n, (if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0) ∈ I :=
    Ideal.subset_span (by simp)
  have hsum_mem :
      (∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0) ∈
        Ideal.span {planeX R} := by
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    split_ifs with hi
    · rw [← Nat.sub_add_cancel hi, pow_succ, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.zero_mem _
  have hle_sup : maxIdealOrigin R ≤ Ideal.span {planeX R} ⊔ I := by
    rw [maxIdealOrigin_def, Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · have hy_eq :
          planeY R =
            (∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0) -
              (-planeY R +
                ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX R ^ i.1 else 0) := by
        ring
      rw [hy_eq]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left hsum_mem) (Ideal.mem_sup_right hy_gen)
  calc
    (maxIdealOrigin R) ^ n ≤ (Ideal.span {planeX R} ⊔ I) ^ n := Ideal.pow_right_mono hle_sup n
    _ ≤ (Ideal.span {planeX R}) ^ n ⊔ I := sup_pow_le_pow_sup _ _ n
    _ ≤ I := by
          refine sup_le ?_ le_rfl
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
          exact hx_pow

/-- The companion matrix associated with the generic parameter vector `t : Fin n → R`, namely
the companion matrix of `X^n - ∑ t_i X^{n - 1 - i}`. -/
noncomputable def genericCompanionMatrix (R : Type*) [CommRing R] (n : ℕ) (t : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.companion n
    (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (t i) * Polynomial.X ^ (n - 1 - i.1))

/-- Unfolding lemma for `genericCompanionMatrix`. -/
theorem genericCompanionMatrix_def (R : Type*) [CommRing R] (n : ℕ) (t : Fin n → R) :
    genericCompanionMatrix R n t =
      Matrix.companion n
        (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (t i) * Polynomial.X ^ (n - 1 - i.1)) := by
  unfold genericCompanionMatrix; rfl

/-- For `n > 0`, the trace of `genericCompanionMatrix R n t` equals the leading coefficient
parameter `t 0`. -/
theorem trace_genericCompanionMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (t : Fin n → R) :
    (genericCompanionMatrix R n t).trace = t ⟨0, hn⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [genericCompanionMatrix_def, Matrix.trace_companion]
  have hsum_coeff :
      (∑ i : Fin (d + 1), Polynomial.C (t i) * Polynomial.X ^ (d + 1 - 1 - i.1)).coeff d =
        ∑ i : Fin (d + 1), (Polynomial.C (t i) * Polynomial.X ^ (d - i.1)).coeff d := by
    simpa only [Polynomial.lcoeff_apply, Nat.add_sub_cancel] using
      map_sum (Polynomial.lcoeff R d)
        (fun i : Fin (d + 1) ↦ Polynomial.C (t i) * Polynomial.X ^ (d + 1 - 1 - i.1)) Finset.univ
  have hne : d ≠ d.succ := Nat.ne_of_lt (Nat.lt_succ_self d)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub, neg_neg, hsum_coeff]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hlt : d - i.1 ≠ d := by omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlt)]
  · intro h
    exact absurd (Finset.mem_univ _) h

private noncomputable def genericPoly (R : Type*) [CommRing R] (n : ℕ) (t : Fin n → R) :
    Polynomial R :=
  Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (t i) * Polynomial.X ^ (n - 1 - i.1)

private theorem genericPoly_monic_and_degree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (t : Fin n → R) :
    (genericPoly R n t).Monic ∧ (genericPoly R n t).degree = (n : WithBot ℕ) := by
  have hsum_deg :
      (∑ i : Fin n, Polynomial.C (t i) * Polynomial.X ^ (n - 1 - i.1)).degree <
        (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_
    have h1 : (Polynomial.C (t i) * Polynomial.X ^ (n - 1 - i.1)).degree ≤
        ((n - 1 - i.1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_pow_le (n - 1 - i.1) (t i)
    have hin : i.1 < n := i.2
    have hlt : n - 1 - i.1 < n := by omega
    exact h1.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hX_deg : (Polynomial.X ^ n : Polynomial R).degree = (n : WithBot ℕ) :=
    Polynomial.degree_X_pow n
  have hdeg : (genericPoly R n t).degree = (n : WithBot ℕ) := by
    unfold genericPoly
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simpa [hX_deg] using hsum_deg), hX_deg]
  have hmonic : (genericPoly R n t).Monic := by
    unfold genericPoly
    exact (Polynomial.monic_X_pow n).sub_of_left (by simpa [hX_deg] using hsum_deg)
  exact ⟨hmonic, hdeg⟩

private theorem evalPairHom_univariate {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (hcomm : Commute A B) (q : Polynomial R) :
    evalPairHom A B hcomm (Polynomial.aeval (planeX R) q) = Polynomial.aeval A q := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k a =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]

/-- Every generic plane ideal `genericPlaneIdeal K n t μ` is the annihilator ideal of the
companion matrix `A = genericCompanionMatrix K n t` and `B = ∑ μ_i A^i`, and therefore defines
a point of `Hilb^n(K^2)`. -/
theorem isPunctualPlaneIdeal_genericPlaneIdeal (K : Type*) [Field K] (n : ℕ)
    (t μ : Fin n → K) :
    IsPunctualPlaneIdeal K n (genericPlaneIdeal K n t μ) := by
  rcases n with _ | d
  · have htop : genericPlaneIdeal K 0 t μ = ⊤ := by
      rw [Ideal.eq_top_iff_one, genericPlaneIdeal_def]
      refine Ideal.subset_span ?_
      simp
    rw [htop]
    have : Subsingleton (PlanePoly K ⧸ (⊤ : Ideal (PlanePoly K))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  · set A : Matrix (Fin (d + 1)) (Fin (d + 1)) K := genericCompanionMatrix K (d + 1) t
    set B : Matrix (Fin (d + 1)) (Fin (d + 1)) K := ∑ i : Fin (d + 1), μ i • A ^ i.1
    have hcomm : Commute A B := by
      refine Commute.sum_right _ _ _ fun i _ ↦ ?_
      exact (Commute.pow_right (Commute.refl A) i.1).smul_right (μ i)
    have hcyc : HasCyclicVector A B hcomm := by
      refine ⟨Pi.single 0 1, fun w ↦ ?_⟩
      obtain ⟨q, hq⟩ := Matrix.surjective_aeval_companion_mulVec_single_zero d
        (genericPoly K (d + 1) t) w
      refine ⟨Polynomial.aeval (planeX K) q, ?_⟩
      dsimp only
      rw [evalPairHom_univariate A B hcomm q]
      simpa [A, genericCompanionMatrix_def, genericPoly] using hq
    have ⟨hmon, hdeg⟩ := genericPoly_monic_and_degree (d + 1) t
    have hle_ann : genericPlaneIdeal K (d + 1) t μ ≤ annihilatorIdeal A B hcomm := by
      rw [genericPlaneIdeal_def, Ideal.span_le]
      intro P hP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl
      · rw [SetLike.mem_coe, mem_annihilatorIdeal_iff]
        have hgen :
            planeX K ^ (d + 1) -
                ∑ i : Fin (d + 1), MvPolynomial.C (t i) * planeX K ^ (d + 1 - 1 - i.1) =
              Polynomial.aeval (planeX K) (genericPoly K (d + 1) t) := by
          simp [genericPoly, map_sum]
        rw [hgen, evalPairHom_univariate]
        have hchar : A.charpoly = genericPoly K (d + 1) t :=
          Matrix.charpoly_companion hmon hdeg
        rw [← hchar]
        exact Matrix.aeval_self_charpoly A
      · rw [SetLike.mem_coe, mem_annihilatorIdeal_iff]
        simp [B, Algebra.algebraMap_eq_smul_one]
    have heq : genericPlaneIdeal K (d + 1) t μ = annihilatorIdeal A B hcomm := by
      apply le_antisymm hle_ann
      intro P hP
      set I := genericPlaneIdeal K (d + 1) t μ
      set gY : PlanePoly K := ∑ i : Fin (d + 1), MvPolynomial.C (μ i) * planeX K ^ i.1
      have hY_sub : planeY K - gY ∈ I := by
        have hgen : -planeY K + gY ∈ I := by
          change -planeY K + gY ∈ genericPlaneIdeal K (d + 1) t μ
          rw [genericPlaneIdeal_def]
          exact Ideal.subset_span (by simp [gY])
        simpa [sub_eq_add_neg, add_comm] using I.neg_mem hgen
      have hP_sub : ∀ Q : PlanePoly K, ∃ q : Polynomial K, Q - Polynomial.aeval (planeX K) q ∈ I :=
        fun Q ↦ by
          induction Q using MvPolynomial.induction_on with
          | C r =>
            refine ⟨Polynomial.C r, ?_⟩
            simp [I.zero_mem]
          | add P₁ P₂ ih₁ ih₂ =>
            obtain ⟨q₁, hq₁⟩ := ih₁
            obtain ⟨q₂, hq₂⟩ := ih₂
            refine ⟨q₁ + q₂, ?_⟩
            have : P₁ + P₂ - Polynomial.aeval (planeX K) (q₁ + q₂) =
                (P₁ - Polynomial.aeval (planeX K) q₁) +
                  (P₂ - Polynomial.aeval (planeX K) q₂) := by
              rw [map_add]; ring
            rw [this]
            exact I.add_mem hq₁ hq₂
          | mul_X P₁ j ih =>
            obtain ⟨q₁, hq₁⟩ := ih
            fin_cases j
            · refine ⟨q₁ * Polynomial.X, ?_⟩
              dsimp only
              have hX : MvPolynomial.X (⟨0, by decide⟩ : Fin 2) = planeX K := (planeX_def K).symm
              rw [hX, map_mul, Polynomial.aeval_X]
              have : P₁ * planeX K - Polynomial.aeval (planeX K) q₁ * planeX K =
                  (P₁ - Polynomial.aeval (planeX K) q₁) * planeX K := by ring
              rw [this]
              exact I.mul_mem_right _ hq₁
            · set qY : Polynomial K := ∑ i : Fin (d + 1), Polynomial.C (μ i) * Polynomial.X ^ i.1
              have hqY : Polynomial.aeval (planeX K) qY = gY := by
                simp [qY, gY, map_sum]
              refine ⟨q₁ * qY, ?_⟩
              dsimp only
              have hY : MvPolynomial.X (⟨1, by decide⟩ : Fin 2) = planeY K := (planeY_def K).symm
              rw [hY, map_mul, hqY]
              have : P₁ * planeY K - Polynomial.aeval (planeX K) q₁ * gY =
                  P₁ * (planeY K - gY) + (P₁ - Polynomial.aeval (planeX K) q₁) * gY := by ring
              rw [this]
              exact I.add_mem (I.mul_mem_left _ hY_sub) (I.mul_mem_right _ hq₁)
      obtain ⟨q, hq⟩ := hP_sub P
      set r := q %ₘ genericPoly K (d + 1) t
      have hr_deg : r.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
        rw [← hdeg]
        exact Polynomial.degree_modByMonic_lt q hmon
      have hqr : Polynomial.aeval (planeX K) q - Polynomial.aeval (planeX K) r ∈ I := by
        have hdiv := Polynomial.modByMonic_add_div q (genericPoly K (d + 1) t)
        have hdiff : q - r = genericPoly K (d + 1) t * (q /ₘ genericPoly K (d + 1) t) := by
          have := eq_sub_of_add_eq' hdiv
          exact this.symm
        rw [← map_sub, hdiff, map_mul]
        have hgp_mem : Polynomial.aeval (planeX K) (genericPoly K (d + 1) t) ∈ I := by
          have hgen :
              planeX K ^ (d + 1) -
                  ∑ i : Fin (d + 1), MvPolynomial.C (t i) * planeX K ^ (d + 1 - 1 - i.1) =
                Polynomial.aeval (planeX K) (genericPoly K (d + 1) t) := by
            simp [genericPoly, map_sum]
          rw [← hgen]
          change _ ∈ genericPlaneIdeal K (d + 1) t μ
          rw [genericPlaneIdeal_def]
          exact Ideal.subset_span (by simp)
        exact I.mul_mem_right _ hgp_mem
      have hPr : P - Polynomial.aeval (planeX K) r ∈ I := by
        have : P - Polynomial.aeval (planeX K) r =
            (P - Polynomial.aeval (planeX K) q) +
              (Polynomial.aeval (planeX K) q - Polynomial.aeval (planeX K) r) := by ring
        rw [this]
        exact I.add_mem hq hqr
      have heval_r : Polynomial.aeval A r = 0 := by
        rw [← evalPairHom_univariate A B hcomm r]
        have hsub0 : evalPairHom A B hcomm (P - Polynomial.aeval (planeX K) r) = 0 :=
          (mem_annihilatorIdeal_iff A B hcomm _).mp (hle_ann hPr)
        rw [map_sub, (mem_annihilatorIdeal_iff A B hcomm P).mp hP, zero_sub, neg_eq_zero] at hsub0
        exact hsub0
      have hr0 : r = 0 := by
        ext k
        by_cases hk : k < d + 1
        · have hv := Matrix.aeval_companion_mulVec_single_zero_of_degree_lt
            (genericPoly K (d + 1) t) hr_deg ⟨k, hk⟩
          have hv' : ((Polynomial.aeval A r).mulVec (Pi.single 0 1)) ⟨k, hk⟩ = r.coeff k := by
            simpa [A, genericCompanionMatrix_def, genericPoly] using hv
          rw [heval_r, Matrix.zero_mulVec] at hv'
          simpa using hv'.symm
        · rw [Polynomial.coeff_zero]
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (hr_deg.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)))
      simpa [hr0] using hPr
    rw [heq]
    exact isPunctualPlaneIdeal_annihilatorIdeal_of_hasCyclicVector hcyc

/-- Every generic zero-fiber ideal `genericZeroFiberIdeal K n μ` has colength `n`. -/
theorem isPunctualPlaneIdeal_genericZeroFiberIdeal (K : Type*) [Field K] (n : ℕ)
    (μ : Fin n → K) :
    IsPunctualPlaneIdeal K n (genericZeroFiberIdeal K n μ) := by
  rw [genericZeroFiberIdeal_eq_genericPlaneIdeal]
  exact isPunctualPlaneIdeal_genericPlaneIdeal K n 0 _

/-! ### Apolar differential pairing on `R[x, y]` -/

private noncomputable def apolarPairingFun (R : Type*) [CommRing R] (P Q : PlanePoly R) : R :=
  P.coeff.sum fun m a ↦ ((m 0).factorial : R) * ((m 1).factorial : R) * a * Q.coeff m

private theorem apolarPairingFun_add_left (R : Type*) [CommRing R] (P₁ P₂ Q : PlanePoly R) :
    apolarPairingFun R (P₁ + P₂) Q = apolarPairingFun R P₁ Q + apolarPairingFun R P₂ Q := by
  unfold apolarPairingFun
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

private theorem apolarPairingFun_smul_left (R : Type*) [CommRing R] (c : R) (P Q : PlanePoly R) :
    apolarPairingFun R (c • P) Q = c * apolarPairingFun R P Q := by
  unfold apolarPairingFun
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by ring), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private theorem apolarPairingFun_add_right (R : Type*) [CommRing R] (P Q₁ Q₂ : PlanePoly R) :
    apolarPairingFun R P (Q₁ + Q₂) = apolarPairingFun R P Q₁ + apolarPairingFun R P Q₂ := by
  unfold apolarPairingFun
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_add_distrib]

private theorem apolarPairingFun_smul_right (R : Type*) [CommRing R] (c : R) (P Q : PlanePoly R) :
    apolarPairingFun R P (c • Q) = c * apolarPairingFun R P Q := by
  unfold apolarPairingFun
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The Macaulay apolar differential pairing on `R[x, y]`, given on monomials by
`⟨x^a y^b, x^c y^d⟩ = a! b! δ_{a, c} δ_{b, d}`. -/
noncomputable def apolarPairing (R : Type*) [CommRing R] :
    PlanePoly R →ₗ[R] PlanePoly R →ₗ[R] R where
  toFun P :=
    { toFun := apolarPairingFun R P
      map_add' := apolarPairingFun_add_right R P
      map_smul' := fun c Q ↦ by simpa using apolarPairingFun_smul_right R c P Q }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ apolarPairingFun_add_left R P₁ P₂ Q
  map_smul' c P := LinearMap.ext fun Q ↦ by simpa using apolarPairingFun_smul_left R c P Q

/-- Explicit finite-sum formula for `apolarPairing`. -/
theorem apolarPairing_apply (R : Type*) [CommRing R] (P Q : PlanePoly R) :
    apolarPairing R P Q =
      P.coeff.sum fun m a ↦ ((m 0).factorial : R) * ((m 1).factorial : R) * a * Q.coeff m := by
  unfold apolarPairing apolarPairingFun; rfl

/-- Evaluation of the apolar pairing on two monomials. -/
@[simp]
theorem apolarPairing_monomial_monomial (R : Type*) [CommRing R]
    (m k : Fin 2 →₀ ℕ) (a b : R) :
    apolarPairing R (MvPolynomial.monomial m a) (MvPolynomial.monomial k b) =
      if m = k then ((m 0).factorial : R) * ((m 1).factorial : R) * a * b else 0 := by
  rw [apolarPairing_apply]
  have hcoeff : (MvPolynomial.monomial m a).coeff = Finsupp.single m a := by
    ext g
    simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
  rw [hcoeff, Finsupp.sum_single_index (by ring), MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The apolar differential pairing is symmetric. -/
theorem apolarPairing_symm (R : Type*) [CommRing R] (P Q : PlanePoly R) :
    apolarPairing R P Q = apolarPairing R Q P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial k b =>
      simp only [apolarPairing_monomial_monomial]
      split_ifs with h1 h2 h2
      · subst h1; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂]
  | add P₁ P₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]

/-- Multiplication by `x` on the left is adjoint to `∂/∂x` under the apolar pairing. -/
theorem apolarPairing_planeX_mul_left (R : Type*) [CommRing R] (P Q : PlanePoly R) :
    apolarPairing R (planeX R * P) Q = apolarPairing R P (MvPolynomial.pderiv 0 Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial k b =>
      rw [planeX_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm (Finsupp.single (0 : Fin 2) 1) m, MvPolynomial.pderiv_monomial]
      simp only [apolarPairing_monomial_monomial]
      by_cases hk : k 0 = 0
      · have hne : m + Finsupp.single (0 : Fin 2) 1 ≠ k := by
          intro h
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          simp [hk] at h0
        simp [hne, hk]
      · have hiff :
            m + Finsupp.single (0 : Fin 2) 1 = k ↔ m = k - Finsupp.single (0 : Fin 2) 1 := by
          constructor
          · intro h
            subst h
            ext j
            by_cases hj : j = 0 <;> simp [hj]
          · intro h
            subst h
            ext j
            by_cases hj : j = 0
            · subst hj
              simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
            · simp [Ne.symm hj]
        split_ifs with h1 h2 h2
        · have hk0 : k 0 = m 0 + 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
            simpa using this.symm
          have hk1 : k 1 = m 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
            simpa using this.symm
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk0]
          ring
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂]
  | add P₁ P₂ ih₁ ih₂ =>
    simp [mul_add, map_add, ih₁, ih₂]

/-- Multiplication by `y` on the left is adjoint to `∂/∂y` under the apolar pairing. -/
theorem apolarPairing_planeY_mul_left (R : Type*) [CommRing R] (P Q : PlanePoly R) :
    apolarPairing R (planeY R * P) Q = apolarPairing R P (MvPolynomial.pderiv 1 Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial k b =>
      rw [planeY_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm (Finsupp.single (1 : Fin 2) 1) m, MvPolynomial.pderiv_monomial]
      simp only [apolarPairing_monomial_monomial]
      by_cases hk : k 1 = 0
      · have hne : m + Finsupp.single (1 : Fin 2) 1 ≠ k := by
          intro h
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
          simp [hk] at h1
        simp [hne, hk]
      · have hiff :
            m + Finsupp.single (1 : Fin 2) 1 = k ↔ m = k - Finsupp.single (1 : Fin 2) 1 := by
          constructor
          · intro h
            subst h
            ext j
            by_cases hj : j = 1 <;> simp [hj]
          · intro h
            subst h
            ext j
            by_cases hj : j = 1
            · subst hj
              simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
            · simp [Ne.symm hj]
        split_ifs with h1 h2 h2
        · have hk1 : k 1 = m 1 + 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
            simpa using this.symm
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk1]
          ring
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂]
  | add P₁ P₂ ih₁ ih₂ =>
    simp [mul_add, map_add, ih₁, ih₂]

/-! ### Non-vacuity witnesses for `Hilb^n_0(K^2)` -/

/-- The maximal ideal `(x, y)` is supported at the origin. -/
theorem isSupportedAtOrigin_maxIdealOrigin (R : Type*) [CommRing R] :
    IsSupportedAtOrigin R (maxIdealOrigin R) :=
  ⟨1, by simp⟩

/-- For `n = 1`, the maximal ideal `(x, y)` of the origin has colength `1`, giving a point
of `Hilb^1_0(K^2)`. -/
theorem isPunctualPlaneIdeal_maxIdealOrigin_one (K : Type*) [Field K] :
    IsPunctualPlaneIdeal K 1 (maxIdealOrigin K) := by
  have hEq : maxIdealOrigin K = genericZeroFiberIdeal K 1 0 := by
    rw [maxIdealOrigin_def, genericZeroFiberIdeal_def]
    simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, add_zero]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · have hneg : -planeY K ∈ Ideal.span {planeX K, -planeY K} :=
          Ideal.subset_span (by simp)
        simpa using (Ideal.span {planeX K, -planeY K}).neg_mem hneg
    · rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact (Ideal.span {planeX K, planeY K}).neg_mem (Ideal.subset_span (by simp))
  rw [hEq]
  exact isPunctualPlaneIdeal_genericZeroFiberIdeal K 1 0

/-- Canonical point of `Hilb^1_0(K^2)` given by the maximal ideal `(x, y)`. -/
noncomputable def originPointZeroFiber (K : Type*) [Field K] :
    PunctualHilbertPlaneZeroFiber K 1 :=
  ⟨⟨maxIdealOrigin K, isPunctualPlaneIdeal_maxIdealOrigin_one K⟩,
    isSupportedAtOrigin_maxIdealOrigin K⟩

/-- Underlying ideal of `originPointZeroFiber`. -/
@[simp]
theorem originPointZeroFiber_val (K : Type*) [Field K] :
    (originPointZeroFiber K).1.1 = maxIdealOrigin K := by
  unfold originPointZeroFiber; rfl

/-- Any parameter vector `μ : Fin n → K` yields a point of `Hilb^n_0(K^2)`. -/
noncomputable def genericZeroFiberPoint (K : Type*) [Field K] (n : ℕ) (μ : Fin n → K) :
    PunctualHilbertPlaneZeroFiber K n :=
  ⟨⟨genericZeroFiberIdeal K n μ, isPunctualPlaneIdeal_genericZeroFiberIdeal K n μ⟩,
    isSupportedAtOrigin_genericZeroFiberIdeal K n μ⟩

/-- Underlying ideal of `genericZeroFiberPoint`. -/
@[simp]
theorem genericZeroFiberPoint_val (K : Type*) [Field K] (n : ℕ) (μ : Fin n → K) :
    (genericZeroFiberPoint K n μ).1.1 = genericZeroFiberIdeal K n μ := by
  unfold genericZeroFiberPoint; rfl

/-- Concrete non-vacuity witness for `n = 2`: for any `c : K`, the ideal
`genericZeroFiberIdeal K 2 ![0, c]` lies in `Hilb^2_0(K^2)`. -/
theorem isPunctualPlaneIdeal_genericZeroFiberIdeal_two (K : Type*) [Field K] (c : K) :
    IsPunctualPlaneIdeal K 2 (genericZeroFiberIdeal K 2 ![0, c]) :=
  isPunctualPlaneIdeal_genericZeroFiberIdeal K 2 ![0, c]

/-- Concrete point of `Hilb^2_0(K^2)` parameterized by `c : K`. -/
noncomputable def genericZeroFiberPointTwo (K : Type*) [Field K] (c : K) :
    PunctualHilbertPlaneZeroFiber K 2 :=
  genericZeroFiberPoint K 2 ![0, c]

/-- Unfolding lemma for `genericZeroFiberPointTwo`. -/
theorem genericZeroFiberPointTwo_def (K : Type*) [Field K] (c : K) :
    genericZeroFiberPointTwo K c = genericZeroFiberPoint K 2 ![0, c] := by
  unfold genericZeroFiberPointTwo; rfl

/-- Underlying ideal of `genericZeroFiberPointTwo`. -/
@[simp]
theorem genericZeroFiberPointTwo_val (K : Type*) [Field K] (c : K) :
    (genericZeroFiberPointTwo K c).1.1 = genericZeroFiberIdeal K 2 ![0, c] := by
  unfold genericZeroFiberPointTwo genericZeroFiberPoint; rfl

end AlgebraicGeometry

end
