/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import PaperLib.AlgebraicGeometry.Rigid.Space
public import TauCeti.RingTheory.Huber.UnitGroup

import Mathlib.RingTheory.Norm.Basic

/-!
# Kummer Covering Algebras, Lagrange Idempotents, and Nonarchimedean Principal Units

Algebraic and nonarchimedean foundations for cyclic Kummer coverings over arbitrary commutative
rings, algebras over fields containing roots of unity, topological rings with power-bounded units,
and locally $G$-ringed spaces.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerPoly`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.KummerAlgebra`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerGen`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerGenUnit`: the Kummer polynomial $X^N - u$,
  the quotient algebra $A[X]/(X^N - u)$, and its canonical generator $t = \overline{X}$.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerPowerBasis`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerLift`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerMap`: the power basis $\{1, t, \dots, t^{N - 1}\}$,
  universal property, and functorial base change of Kummer algebras.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerAut`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerAutHom`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerNorm`: the Galois action of $\mu_N(A)$ and the
  Galois-invariant algebraic norm $N_{K_N(A, u)/A}$.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.KummerClassGroup`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerClass`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerAlgebraEquivOfPow`: the Kummer class group
  $A^\times / (A^\times)^N$ and isomorphisms between Kummer algebras differing by an $N$-th power.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.splitElement`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.lagrangePoly`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.lagrangeIdempotent`: the split Kummer element
  $t_0 = t^m u^{-1}$ in degree $d \cdot m$ and its orthogonal Lagrange idempotents.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerCoverGlobalSections`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerCoverGlobalSectionsMap`: global-section Kummer
  algebras on locally $G$-ringed spaces.

## Main results

* `PaperLib.AlgebraicGeometry.Rigid.Kummer.minpoly_kummerGen`: over a nontrivial ring, the minimal
  polynomial of `kummerGen u N` is `kummerPoly u N`.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerNorm_algebraMap`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerNorm_kummerGen`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerNorm_aut`: base-ring, generator, and
  Galois-invariance formulas for `kummerNorm`.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.kummerClass_eq_iff`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.exists_kummerAlgebraEquiv_of_kummerClass_eq`: units in
  the same Kummer class define isomorphic Kummer algebras.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.sum_lagrangeIdempotent_eq_one`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.lagrangeIdempotent_mul_of_ne`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.lagrangeIdempotent_mul_self`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.splitElement_mul_lagrangeIdempotent`,
  `PaperLib.AlgebraicGeometry.Rigid.Kummer.lagrangeIdempotent_ne_zero`: complete orthogonal
  idempotent decomposition of a split Kummer algebra.
* `PaperLib.AlgebraicGeometry.Rigid.Kummer.isTopologicallyNilpotent_inv_sub_one_of_isPowerBounded`:
  inversion preserves topological nilpotence of $u - 1$ when $u^{-1}$ is power-bounded.

## References

* Serge Lang, *Algebra*, Springer, 2002. doi:10.1007/978-1-4613-0041-0
* Jürgen Neukirch, *Algebraic Number Theory*, Springer, 1999. doi:10.1007/978-3-662-03983-0
* Jean-Pierre Serre, *Local Fields*, Springer, 1979. doi:10.1007/978-1-4757-5673-9
* John Tate, *Rigid analytic spaces*, Inventiones Mathematicae, 1971. doi:10.1007/bf01403307

## Tags

Kummer cover, Kummer algebra, Lagrange idempotent, Huber ring, principal units, rigid analytic space
-/

open Polynomial

namespace PaperLib.AlgebraicGeometry.Rigid.Kummer

/-! ### Section 1: Kummer Polynomial and Kummer Algebra -/

section KummerAlgebra

variable {A : Type*} [CommRing A]

/-- The Kummer polynomial $X^N - u \in A[X]$. -/
public noncomputable abbrev kummerPoly (u : A) (N : ℕ) : Polynomial A :=
  Polynomial.X ^ N - Polynomial.C u

/-- For $N > 0$, `kummerPoly u N` is monic. -/
public theorem kummerPoly_monic (u : A) {N : ℕ} (hN : 0 < N) : (kummerPoly u N).Monic :=
  Polynomial.monic_X_pow_sub_C u (Nat.ne_of_gt hN)

/-- Over a nontrivial ring, `kummerPoly u N` has natural degree $N$. -/
public theorem kummerPoly_natDegree [Nontrivial A] (u : A) (N : ℕ) :
    (kummerPoly u N).natDegree = N :=
  Polynomial.natDegree_X_pow_sub_C u

/-- For $N > 0$, the constant term of `kummerPoly u N` is $-u$. -/
public theorem kummerPoly_coeff_zero (u : A) {N : ℕ} (hN : 0 < N) :
    (kummerPoly u N).coeff 0 = -u := by
  simp only [kummerPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hN.ne, ↓reduceIte,
    Polynomial.coeff_C_zero, zero_sub]

/-- Ring homomorphisms commute with forming Kummer polynomials. -/
public theorem kummerPoly_map {B : Type*} [CommRing B] (φ : A →+* B) (u : A) (N : ℕ) :
    (kummerPoly u N).map φ = kummerPoly (φ u) N := by
  simp only [kummerPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

variable (A) in
/-- The Kummer algebra $A[X]/(X^N - u)$ over a commutative ring $A$. -/
public abbrev KummerAlgebra (u : A) (N : ℕ) : Type _ := AdjoinRoot (kummerPoly u N)

/-- The canonical generator $t = \overline{X} \in A[X]/(X^N - u)$ satisfying $t^N = u$. -/
@[expose] public noncomputable def kummerGen (u : A) (N : ℕ) : KummerAlgebra A u N :=
  AdjoinRoot.root (kummerPoly u N)

/-- Definitional unfolding of `kummerGen`. -/
public theorem kummerGen_def (u : A) (N : ℕ) :
    kummerGen u N = AdjoinRoot.root (kummerPoly u N) := rfl

/-- The canonical generator $t$ of `KummerAlgebra A u N` satisfies $t^N = u$. -/
@[simp]
public theorem kummerGen_pow (u : A) (N : ℕ) :
    (kummerGen u N) ^ N = algebraMap A (KummerAlgebra A u N) u := by
  have h := AdjoinRoot.eval₂_root (kummerPoly u N)
  simp only [kummerPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at h
  rw [kummerGen_def, AdjoinRoot.algebraMap_eq]
  exact h

/-- If $u \in A$ is a unit and $N > 0$, then `kummerGen u N` is a unit. -/
public theorem isUnit_kummerGen {u : A} {N : ℕ} (hu : IsUnit u) (hN : 0 < N) :
    IsUnit (kummerGen u N) := by
  rw [← isUnit_pow_iff (Nat.ne_of_gt hN), kummerGen_pow]
  exact hu.map (algebraMap A (KummerAlgebra A u N))

private lemma nontrivial_kummerAlgebra [Nontrivial A] (u : A) {N : ℕ} (hN : 0 < N) :
    Nontrivial (KummerAlgebra A u N) := by
  rw [AdjoinRoot.nontrivial_iff_of_monic (kummerPoly_monic u hN),
    Polynomial.degree_eq_natDegree (kummerPoly_monic u hN).ne_zero,
    kummerPoly_natDegree u N]
  exact_mod_cast hN

/-- Over a nontrivial ring, `kummerGen 0 N` is not a unit for $N > 0$. -/
public theorem not_isUnit_kummerGen_zero [Nontrivial A] {N : ℕ} (hN : 0 < N) :
    ¬ IsUnit (kummerGen (0 : A) N) := by
  intro hu
  have hpow : IsUnit ((kummerGen (0 : A) N) ^ N) := hu.pow N
  rw [kummerGen_pow, map_zero] at hpow
  have _ : Nontrivial (KummerAlgebra A (0 : A) N) := nontrivial_kummerAlgebra (0 : A) hN
  exact not_isUnit_zero hpow

/-- The canonical generator of `KummerAlgebra A u N` as a unit when $u$ is a unit and $N > 0$. -/
@[expose] public noncomputable def kummerGenUnit {u : A} {N : ℕ} (hu : IsUnit u) (hN : 0 < N) :
    (KummerAlgebra A u N)ˣ := (isUnit_kummerGen hu hN).unit

/-- Definitional unfolding of `kummerGenUnit`. -/
public theorem kummerGenUnit_def {u : A} {N : ℕ} (hu : IsUnit u) (hN : 0 < N) :
    kummerGenUnit hu hN = (isUnit_kummerGen hu hN).unit := rfl

/-- The underlying element of `kummerGenUnit` is `kummerGen`. -/
@[simp]
public theorem coe_kummerGenUnit {u : A} {N : ℕ} (hu : IsUnit u) (hN : 0 < N) :
    (kummerGenUnit hu hN : KummerAlgebra A u N) = kummerGen u N := by
  rw [kummerGenUnit_def]
  exact (isUnit_kummerGen hu hN).unit_spec

/-- Two $A$-algebra homomorphisms out of `KummerAlgebra A u N` agree if they agree on
`kummerGen u N`. -/
public theorem kummerAlgHom_ext {B : Type*} [Semiring B] [Algebra A B] {u : A} {N : ℕ}
    {f g : KummerAlgebra A u N →ₐ[A] B} (h : f (kummerGen u N) = g (kummerGen u N)) : f = g :=
  AdjoinRoot.algHom_ext h

/-- The canonical $A$-power basis $\{1, t, \dots, t^{N-1}\}$ of `KummerAlgebra A u N`. -/
@[expose] public noncomputable def kummerPowerBasis (u : A) {N : ℕ} (hN : 0 < N) :
    PowerBasis A (KummerAlgebra A u N) := AdjoinRoot.powerBasis' (kummerPoly_monic u hN)

/-- Definitional unfolding of `kummerPowerBasis`. -/
public theorem kummerPowerBasis_def (u : A) {N : ℕ} (hN : 0 < N) :
    kummerPowerBasis u hN = AdjoinRoot.powerBasis' (kummerPoly_monic u hN) := rfl

/-- The generator of `kummerPowerBasis` is `kummerGen`. -/
@[simp]
public theorem kummerPowerBasis_gen (u : A) {N : ℕ} (hN : 0 < N) :
    (kummerPowerBasis u hN).gen = kummerGen u N := rfl

/-- Over a nontrivial ring, `kummerPowerBasis u hN` has dimension $N$. -/
@[simp]
public theorem kummerPowerBasis_dim [Nontrivial A] (u : A) {N : ℕ} (hN : 0 < N) :
    (kummerPowerBasis u hN).dim = N := by
  rw [kummerPowerBasis_def, AdjoinRoot.powerBasis'_dim, kummerPoly_natDegree u N]

/-- For $N > 0$, `KummerAlgebra A u N` is a free $A$-module. -/
public theorem module_free_kummerAlgebra (u : A) {N : ℕ} (hN : 0 < N) :
    Module.Free A (KummerAlgebra A u N) := (kummerPoly_monic u hN).free_adjoinRoot

/-- For $N > 0$, `KummerAlgebra A u N` is a finite $A$-module. -/
public theorem module_finite_kummerAlgebra (u : A) {N : ℕ} (hN : 0 < N) :
    Module.Finite A (KummerAlgebra A u N) := (kummerPoly_monic u hN).finite_adjoinRoot

/-- Over a nontrivial ring, `minpoly A (kummerGen u N) = kummerPoly u N`. -/
public theorem minpoly_kummerGen [Nontrivial A] (u : A) {N : ℕ} (hN : 0 < N) :
    minpoly A (kummerGen u N) = kummerPoly u N := by
  have hmon : (kummerPoly u N).Monic := kummerPoly_monic u hN
  refine (minpoly.unique' A (kummerGen u N) hmon (by
    simp only [kummerPoly, map_sub, map_pow, Polynomial.aeval_X, kummerGen_pow,
      Polynomial.aeval_C, sub_self]) ?_).symm
  intro q hdeg
  by_contra h
  push Not at h
  have hle := (kummerPowerBasis u hN).dim_le_degree_of_root h.1 h.2
  rw [kummerPowerBasis_dim u hN] at hle
  rw [Polynomial.degree_eq_natDegree hmon.ne_zero, kummerPoly_natDegree u N] at hdeg
  exact not_lt_of_ge hle hdeg

/-- Universal property of `KummerAlgebra A u N`: any $b$ in a commutative $A$-algebra $B$ with
$b^N = \mathrm{algebraMap}\,u$ induces an $A$-algebra homomorphism sending `kummerGen u N` to
$b$. -/
@[expose] public noncomputable def kummerLift {B : Type*} [CommRing B] [Algebra A B] (u : A)
    (N : ℕ) (b : B) (hb : b ^ N = algebraMap A B u) : KummerAlgebra A u N →ₐ[A] B :=
  AdjoinRoot.liftAlgHom (kummerPoly u N) (Algebra.ofId A B) b (by
    simp only [kummerPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      RingHom.coe_coe, Algebra.ofId_apply, hb, sub_self])

/-- Definitional unfolding of `kummerLift`. -/
public theorem kummerLift_def {B : Type*} [CommRing B] [Algebra A B] (u : A) (N : ℕ) (b : B)
    (hb : b ^ N = algebraMap A B u) :
    kummerLift u N b hb =
      AdjoinRoot.liftAlgHom (kummerPoly u N) (Algebra.ofId A B) b (by
        simp only [kummerPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
          RingHom.coe_coe, Algebra.ofId_apply, hb, sub_self]) :=
  rfl

/-- `kummerLift` sends `kummerGen u N` to the chosen $N$-th root $b$. -/
@[simp]
public theorem kummerLift_kummerGen {B : Type*} [CommRing B] [Algebra A B] (u : A) (N : ℕ)
    (b : B) (hb : b ^ N = algebraMap A B u) : kummerLift u N b hb (kummerGen u N) = b := by
  rw [kummerLift_def, kummerGen_def]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Base change of Kummer algebras along a ring homomorphism $\varphi : A \to B$. -/
@[expose] public noncomputable def kummerMap {B : Type*} [CommRing B] (φ : A →+* B) (u : A)
    (N : ℕ) : KummerAlgebra A u N →+* KummerAlgebra B (φ u) N :=
  AdjoinRoot.map φ (kummerPoly u N) (kummerPoly (φ u) N) (by rw [kummerPoly_map])

/-- Definitional unfolding of `kummerMap`. -/
public theorem kummerMap_def {B : Type*} [CommRing B] (φ : A →+* B) (u : A) (N : ℕ) :
    kummerMap φ u N =
      AdjoinRoot.map φ (kummerPoly u N) (kummerPoly (φ u) N) (by rw [kummerPoly_map]) := rfl

/-- `kummerMap φ u N` agrees with `φ` on base ring elements. -/
public theorem kummerMap_algebraMap {B : Type*} [CommRing B] (φ : A →+* B) (u : A) (N : ℕ)
    (a : A) :
    kummerMap φ u N (algebraMap A (KummerAlgebra A u N) a) =
      algebraMap B (KummerAlgebra B (φ u) N) (φ a) := by
  simp only [kummerMap_def, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.map_of _ _ _ _ _

/-- `kummerMap φ u N` maps `kummerGen u N` to `kummerGen (φ u) N`. -/
@[simp]
public theorem kummerMap_kummerGen {B : Type*} [CommRing B] (φ : A →+* B) (u : A) (N : ℕ) :
    kummerMap φ u N (kummerGen u N) = kummerGen (φ u) N := by
  simp only [kummerMap_def, kummerGen_def]
  exact AdjoinRoot.map_root _ _ _ _

/-- Base change along the identity ring homomorphism is the identity. -/
public theorem kummerMap_id (u : A) (N : ℕ) :
    kummerMap (RingHom.id A) u N = RingHom.id (KummerAlgebra A u N) := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simpa only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.algebraMap_eq] using
      kummerMap_algebraMap (RingHom.id A) u N a
  · exact kummerMap_kummerGen (RingHom.id A) u N

/-- Base change of Kummer algebras is functorial under composition. -/
public theorem kummerMap_comp {B C : Type*} [CommRing B] [CommRing C] (ψ : B →+* C)
    (φ : A →+* B) (u : A) (N : ℕ) :
    (kummerMap ψ (φ u) N).comp (kummerMap φ u N) = kummerMap (ψ.comp φ) u N := by
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp only [RingHom.comp_apply, ← AdjoinRoot.algebraMap_eq, kummerMap_algebraMap]
  · simp only [RingHom.comp_apply, ← kummerGen_def, kummerMap_kummerGen]

end KummerAlgebra

/-! ### Section 2: Galois Action of Roots of Unity and Algebraic Norm -/

section GaloisAndNorm

variable {A : Type*} [CommRing A]

private lemma smul_kummerGen_pow (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    (((ζ : Aˣ) : A) • kummerGen u N) ^ N = algebraMap A (KummerAlgebra A u N) u := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, (mem_rootsOfUnity' N ζ.1).mp ζ.2, map_one, one_mul,
    kummerGen_pow]

/-- The $A$-algebra automorphism of `KummerAlgebra A u N` for $\zeta \in \mu_N(A)$,
sending $t \mapsto \zeta \cdot t$. -/
@[expose] public noncomputable def kummerAut (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    KummerAlgebra A u N ≃ₐ[A] KummerAlgebra A u N :=
  AlgEquiv.ofAlgHom
    (kummerLift u N (((ζ : Aˣ) : A) • kummerGen u N) (by
      rw [Algebra.smul_def, mul_pow, ← map_pow, (mem_rootsOfUnity' N ζ.1).mp ζ.2, map_one,
        one_mul, kummerGen_pow]))
    (kummerLift u N ((((ζ⁻¹ : rootsOfUnity N A) : Aˣ) : A) • kummerGen u N) (by
      rw [Algebra.smul_def, mul_pow, ← map_pow, (mem_rootsOfUnity' N ζ⁻¹.1).mp ζ⁻¹.2, map_one,
        one_mul, kummerGen_pow]))
    (kummerAlgHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, kummerLift_kummerGen, map_smul, smul_smul,
        ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel, Units.val_one, one_smul])
    (kummerAlgHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, kummerLift_kummerGen, map_smul, smul_smul,
        ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, one_smul])

/-- Definitional unfolding of `kummerAut` on the underlying `AlgHom`. -/
public theorem kummerAut_def (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    (kummerAut u N ζ).toAlgHom =
      kummerLift u N (((ζ : Aˣ) : A) • kummerGen u N) (by
        rw [Algebra.smul_def, mul_pow, ← map_pow, (mem_rootsOfUnity' N ζ.1).mp ζ.2, map_one,
          one_mul, kummerGen_pow]) := rfl

/-- `kummerAut u N ζ` scales `kummerGen u N` by `ζ`. -/
@[simp]
public theorem kummerAut_kummerGen (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    kummerAut u N ζ (kummerGen u N) = ((ζ : Aˣ) : A) • kummerGen u N := by
  change (kummerAut u N ζ).toAlgHom (kummerGen u N) = _
  rw [kummerAut_def, kummerLift_kummerGen]

/-- The trivial root of unity acts as the identity automorphism. -/
@[simp]
public theorem kummerAut_one (u : A) (N : ℕ) : kummerAut u N 1 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerAlgHom_ext
  simp only [AlgEquiv.coe_toAlgHom, kummerAut_kummerGen, OneMemClass.coe_one, Units.val_one,
    one_smul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply]

/-- The action of $\mu_N(A)$ by `kummerAut` is multiplicative. -/
@[simp]
public theorem kummerAut_mul (u : A) (N : ℕ) (ζ₁ ζ₂ : rootsOfUnity N A) :
    kummerAut u N (ζ₁ * ζ₂) = kummerAut u N ζ₁ * kummerAut u N ζ₂ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerAlgHom_ext
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, kummerAut_kummerGen, map_smul, smul_smul]
  congr 1
  rw [mul_comm]
  rfl

/-- The inverse of `kummerAut u N ζ` is `kummerAut u N ζ⁻¹`. -/
@[simp]
public theorem kummerAut_symm (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    (kummerAut u N ζ).symm = kummerAut u N ζ⁻¹ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply kummerAlgHom_ext
  simp only [AlgEquiv.coe_toAlgHom, kummerAut_kummerGen]
  exact kummerLift_kummerGen u N _ (smul_kummerGen_pow u N ζ⁻¹)

/-- Group homomorphism $\mu_N(A) \to \mathrm{Aut}_A(A[X]/(X^N - u))$. -/
@[expose] public noncomputable def kummerAutHom (u : A) (N : ℕ) :
    rootsOfUnity N A →* (KummerAlgebra A u N ≃ₐ[A] KummerAlgebra A u N) where
  toFun := kummerAut u N
  map_one' := kummerAut_one u N
  map_mul' := kummerAut_mul u N

/-- Definitional unfolding of `kummerAutHom`. -/
public theorem kummerAutHom_def (u : A) (N : ℕ) :
    (kummerAutHom u N : rootsOfUnity N A → (KummerAlgebra A u N ≃ₐ[A] KummerAlgebra A u N)) =
      kummerAut u N := rfl

/-- Evaluation of `kummerAutHom` at a root of unity `ζ`. -/
@[simp]
public theorem kummerAutHom_apply (u : A) (N : ℕ) (ζ : rootsOfUnity N A) :
    kummerAutHom u N ζ = kummerAut u N ζ := rfl

/-- The algebraic norm $N_{A[X]/(X^N - u)/A} : A[X]/(X^N - u) \to A$ for $N > 0$. -/
@[expose] public noncomputable def kummerNorm (u : A) (N : ℕ) (hN : 0 < N) :
    KummerAlgebra A u N →* A :=
  let _ := module_free_kummerAlgebra u hN
  Algebra.norm A

/-- Definitional unfolding of `kummerNorm`. -/
public theorem kummerNorm_def (u : A) (N : ℕ) (hN : 0 < N) :
    kummerNorm u N hN = Algebra.norm A := rfl

/-- Evaluation of `kummerNorm` at an element `f`. -/
@[simp]
public theorem kummerNorm_apply (u : A) (N : ℕ) (hN : 0 < N) (f : KummerAlgebra A u N) :
    kummerNorm u N hN f = Algebra.norm A f := rfl

/-- The norm of a base ring element $a \in A$ in `KummerAlgebra A u N` is $a^N$. -/
public theorem kummerNorm_algebraMap (u : A) (N : ℕ) (hN : 0 < N) (a : A) :
    kummerNorm u N hN (algebraMap A (KummerAlgebra A u N) a) = a ^ N := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    rw [kummerNorm_apply, Algebra.norm_algebraMap_of_basis (kummerPowerBasis u hN).basis,
      Fintype.card_fin, kummerPowerBasis_dim u hN]

/-- The norm of the canonical generator `kummerGen u N` is $(-1)^{N - 1} u$. -/
public theorem kummerNorm_kummerGen (u : A) (N : ℕ) (hN : 0 < N) :
    kummerNorm u N hN (kummerGen u N) = (-1 : A) ^ (N - 1) * u := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    rw [kummerNorm_apply, ← kummerPowerBasis_gen u hN,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (kummerPowerBasis u hN),
      kummerPowerBasis_gen u hN, kummerPowerBasis_dim u hN, minpoly_kummerGen u hN,
      kummerPoly_coeff_zero u hN]
    conv_lhs => rw [(Nat.sub_add_cancel hN).symm]
    rw [pow_succ]
    ring

/-- The algebraic norm on `KummerAlgebra A u N` is invariant under the $\mu_N(A)$-action. -/
public theorem kummerNorm_aut (u : A) (N : ℕ) (hN : 0 < N) (ζ : rootsOfUnity N A)
    (f : KummerAlgebra A u N) :
    kummerNorm u N hN (kummerAut u N ζ f) = kummerNorm u N hN f := by
  rw [kummerNorm_apply, kummerNorm_apply]
  exact Algebra.norm_eq_of_algEquiv (kummerAut u N ζ) f

end GaloisAndNorm

/-! ### Section 3: Kummer Class Group -/

section KummerClassGroup

variable {A : Type*} [CommRing A]

variable (A) in
/-- The Kummer class group $A^\times / (A^\times)^N$ of a commutative ring $A$. -/
public abbrev KummerClassGroup (N : ℕ) : Type _ :=
  Aˣ ⧸ (powMonoidHom N : Aˣ →* Aˣ).range

variable (A) in
/-- The canonical quotient homomorphism $A^\times \to A^\times / (A^\times)^N$. -/
@[expose] public def kummerClass (N : ℕ) : Aˣ →* KummerClassGroup A N :=
  QuotientGroup.mk' (powMonoidHom N : Aˣ →* Aˣ).range

variable (A) in
/-- Definitional unfolding of `kummerClass`. -/
public theorem kummerClass_def (N : ℕ) :
    kummerClass A N = QuotientGroup.mk' (powMonoidHom N : Aˣ →* Aˣ).range := rfl

/-- Evaluation of `kummerClass` as a coset in `KummerClassGroup A N`. -/
@[simp]
public theorem kummerClass_apply (N : ℕ) (u : Aˣ) :
    kummerClass A N u = QuotientGroup.mk u := rfl

/-- Two units have the same Kummer class modulo $N$-th powers iff they differ by an $N$-th
power of a unit. -/
public theorem kummerClass_eq_iff {N : ℕ} {u v : Aˣ} :
    kummerClass A N u = kummerClass A N v ↔ ∃ w : Aˣ, u = v * w ^ N := by
  rw [kummerClass_def, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hw⟩
    refine ⟨w⁻¹, ?_⟩
    rw [powMonoidHom_apply] at hw
    rw [← hw, inv_pow, mul_inv_cancel_right]
  · rintro ⟨w, rfl⟩
    exact ⟨w⁻¹ ^ N, ⟨w⁻¹, rfl⟩, by rw [inv_pow, mul_assoc, mul_inv_cancel, mul_one]⟩

private lemma kummerAlgebraEquiv_inv_pow {u v : A} {N : ℕ} (w : Aˣ) (h : u = v * (w : A) ^ N) :
    ((↑w⁻¹ : A) • kummerGen u N) ^ N = algebraMap A (KummerAlgebra A u N) v := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, kummerGen_pow, ← map_mul, h]
  congr 1
  rw [mul_left_comm, ← mul_pow, Units.inv_mul, one_pow, mul_one]

/-- If $u = v w^N$ with $w \in A^\times$, then `KummerAlgebra A u N ≃ₐ[A] KummerAlgebra A v N`. -/
@[expose] public noncomputable def kummerAlgebraEquivOfPow {u v : A} {N : ℕ} (w : Aˣ)
    (h : u = v * (w : A) ^ N) : KummerAlgebra A u N ≃ₐ[A] KummerAlgebra A v N :=
  AlgEquiv.ofAlgHom
    (kummerLift u N ((w : A) • kummerGen v N) (by
      rw [Algebra.smul_def, mul_pow, ← map_pow, kummerGen_pow, ← map_mul, mul_comm, ← h]))
    (kummerLift v N ((↑w⁻¹ : A) • kummerGen u N) (by
      rw [Algebra.smul_def, mul_pow, ← map_pow, kummerGen_pow, ← map_mul, h]
      congr 1
      rw [mul_left_comm, ← mul_pow, Units.inv_mul, one_pow, mul_one]))
    (kummerAlgHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, kummerLift_kummerGen, map_smul, smul_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (kummerAlgHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, kummerLift_kummerGen, map_smul, smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])

/-- Definitional unfolding of `kummerAlgebraEquivOfPow` on the underlying `AlgHom`. -/
public theorem kummerAlgebraEquivOfPow_def {u v : A} {N : ℕ} (w : Aˣ)
    (h : u = v * (w : A) ^ N) :
    (kummerAlgebraEquivOfPow w h).toAlgHom =
      kummerLift u N ((w : A) • kummerGen v N) (by
        rw [Algebra.smul_def, mul_pow, ← map_pow, kummerGen_pow, ← map_mul, mul_comm, ← h]) :=
  rfl

/-- `kummerAlgebraEquivOfPow` maps `kummerGen u N` to `w • kummerGen v N`. -/
@[simp]
public theorem kummerAlgebraEquivOfPow_kummerGen {u v : A} {N : ℕ} (w : Aˣ)
    (h : u = v * (w : A) ^ N) :
    kummerAlgebraEquivOfPow w h (kummerGen u N) = (w : A) • kummerGen v N := by
  change (kummerAlgebraEquivOfPow w h).toAlgHom (kummerGen u N) = _
  rw [kummerAlgebraEquivOfPow_def, kummerLift_kummerGen]

/-- The inverse of `kummerAlgebraEquivOfPow` maps `kummerGen v N` to `w⁻¹ • kummerGen u N`. -/
@[simp]
public theorem kummerAlgebraEquivOfPow_symm_kummerGen {u v : A} {N : ℕ} (w : Aˣ)
    (h : u = v * (w : A) ^ N) :
    (kummerAlgebraEquivOfPow w h).symm (kummerGen v N) = (↑w⁻¹ : A) • kummerGen u N :=
  kummerLift_kummerGen v N _ (kummerAlgebraEquiv_inv_pow w h)

/-- Units with equal Kummer classes define isomorphic Kummer algebras over $A$. -/
public theorem exists_kummerAlgebraEquiv_of_kummerClass_eq {N : ℕ} {u v : Aˣ}
    (h : kummerClass A N u = kummerClass A N v) :
    Nonempty (KummerAlgebra A (u : A) N ≃ₐ[A] KummerAlgebra A (v : A) N) := by
  obtain ⟨w, hw⟩ := kummerClass_eq_iff.mp h
  exact ⟨kummerAlgebraEquivOfPow w (by exact_mod_cast hw)⟩

end KummerClassGroup

/-! ### Section 4: Split Kummer Factor and Lagrange Idempotent Decomposition -/

section LagrangeIdempotents

variable {L : Type*} [Field L] {A : Type*} [CommRing A] [Algebra L A]

/-- The split Kummer element $t_0 = t^m u^{-1}$ in
`KummerAlgebra A ((u : A) ^ d) (d * m)`. -/
@[expose] public noncomputable def splitElement (u : Aˣ) (d m : ℕ) :
    KummerAlgebra A ((u : A) ^ d) (d * m) :=
  (kummerGen ((u : A) ^ d) (d * m)) ^ m * algebraMap A _ (↑u⁻¹ : A)

/-- Definitional unfolding of `splitElement`. -/
public theorem splitElement_def (u : Aˣ) (d m : ℕ) :
    splitElement u d m =
      (kummerGen ((u : A) ^ d) (d * m)) ^ m * algebraMap A _ (↑u⁻¹ : A) := rfl

/-- The split Kummer element satisfies $t_0^d = 1$. -/
@[simp]
public theorem splitElement_pow (u : Aˣ) (d m : ℕ) : (splitElement u d m) ^ d = 1 := by
  rw [splitElement_def, mul_pow, ← pow_mul, mul_comm m d, kummerGen_pow, ← map_pow,
    ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]

/-- If $S \subset L$ consists of $d$ distinct $d$-th roots of unity ($d > 0$), then
its nodal polynomial is $X^d - 1$. -/
public theorem nodal_eq_X_pow_sub_one {d : ℕ} (hd : 0 < d) {S : Finset L}
    (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d) :
    Lagrange.nodal S id = Polynomial.X ^ d - 1 := by
  have hmon : (Polynomial.X ^ d - (1 : Polynomial L)).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hd)
  apply Polynomial.eq_of_degree_le_of_eval_finset_eq (s := S)
  · rw [Lagrange.degree_nodal]
  · rw [Lagrange.degree_nodal, Polynomial.degree_eq_natDegree hmon.ne_zero, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C, hS_card]
  · rw [Lagrange.nodal_monic.leadingCoeff, hmon.leadingCoeff]
  · intro x hx
    have hnod : (Lagrange.nodal S id).eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    rw [hnod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      hS_roots x hx, sub_self]

private lemma nodal_dvd_of_forall_eval_eq_zero {S : Finset L} {p : Polynomial L}
    (hp : ∀ c ∈ S, p.eval c = 0) : Lagrange.nodal S id ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Lagrange.nodal_empty, one_dvd]
  | insert x s hxs ih =>
    rw [Lagrange.nodal_insert_eq_nodal hxs]
    have hdiv_x : Polynomial.X - Polynomial.C x ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (hp x (Finset.mem_insert_self x s))
    have hdiv_s : Lagrange.nodal s id ∣ p := ih fun c hc ↦ hp c (Finset.mem_insert_of_mem hc)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C x) (Lagrange.nodal s id) := by
      rw [Lagrange.nodal_eq]
      refine IsCoprime.prod_right fun y hy ↦ ?_
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hxs (h ▸ hy)))
    exact hcop.mul_dvd hdiv_x hdiv_s

private lemma aeval_splitElement_eq_zero_of_forall_eval_eq_zero (u : Aˣ) {d m : ℕ}
    (hd : 0 < d) {S : Finset L} (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d)
    {p : Polynomial L} (hp : ∀ c ∈ S, p.eval c = 0) :
    Polynomial.aeval (splitElement u d m) p = 0 := by
  obtain ⟨r, rfl⟩ := nodal_dvd_of_forall_eval_eq_zero hp
  rw [map_mul, nodal_eq_X_pow_sub_one hd hS_roots hS_card, map_sub, map_pow, map_one,
    Polynomial.aeval_X, splitElement_pow, sub_self, zero_mul]

section DecidableLagrange

variable [DecidableEq L]

/-- The Lagrange interpolation basis polynomial for node $a$ with respect to $S \subset L$. -/
public noncomputable abbrev lagrangePoly (S : Finset L) (a : L) : Polynomial L :=
  Lagrange.basis S id a

/-- `lagrangePoly S a` evaluates to $1$ at $a \in S$. -/
@[simp]
public theorem eval_lagrangePoly_self {S : Finset L} {a : L} (ha : a ∈ S) :
    (lagrangePoly S a).eval a = 1 :=
  Lagrange.eval_basis_self (v := id) (Set.injOn_id _) ha

/-- `lagrangePoly S a` evaluates to $0$ at any node $c \in S$ distinct from $a$. -/
@[simp]
public theorem eval_lagrangePoly_of_ne {S : Finset L} {a c : L} (hac : a ≠ c) (hc : c ∈ S) :
    (lagrangePoly S a).eval c = 0 :=
  Lagrange.eval_basis_of_ne (v := id) hac hc

/-- The Lagrange idempotent $e_a = L_{S, a}(t_0)$ in
`KummerAlgebra A ((u : A) ^ d) (d * m)`. -/
@[expose] public noncomputable def lagrangeIdempotent (u : Aˣ) (d m : ℕ) (S : Finset L)
    (a : L) : KummerAlgebra A ((u : A) ^ d) (d * m) :=
  Polynomial.aeval (splitElement u d m) (lagrangePoly S a)

/-- Definitional unfolding of `lagrangeIdempotent`. -/
public theorem lagrangeIdempotent_def (u : Aˣ) (d m : ℕ) (S : Finset L) (a : L) :
    lagrangeIdempotent u d m S a =
      Polynomial.aeval (splitElement u d m) (lagrangePoly S a) := rfl

/-- The Lagrange idempotents sum to $1$. -/
public theorem sum_lagrangeIdempotent_eq_one (u : Aˣ) {d m : ℕ} (hd : 0 < d) {S : Finset L}
    (hS_card : S.card = d) : ∑ a ∈ S, lagrangeIdempotent u d m S a = 1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hd)
  simp only [lagrangeIdempotent_def, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hne, map_one]

/-- Distinct Lagrange idempotents are orthogonal: $e_a e_b = 0$ for $a \ne b$. -/
public theorem lagrangeIdempotent_mul_of_ne (u : Aˣ) {d m : ℕ} (hd : 0 < d) {S : Finset L}
    (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d) {a b : L} (hab : a ≠ b) :
    lagrangeIdempotent u d m S a * lagrangeIdempotent u d m S b = 0 := by
  rw [lagrangeIdempotent_def, lagrangeIdempotent_def, ← map_mul]
  refine aeval_splitElement_eq_zero_of_forall_eval_eq_zero u hd hS_roots hS_card fun c hc ↦ ?_
  rw [Polynomial.eval_mul]
  by_cases hca : a = c
  · subst hca
    rw [eval_lagrangePoly_of_ne hab.symm hc, mul_zero]
  · rw [eval_lagrangePoly_of_ne hca hc, zero_mul]

/-- Each Lagrange element $e_a$ ($a \in S$) is idempotent: $e_a^2 = e_a$. -/
public theorem lagrangeIdempotent_mul_self (u : Aˣ) {d m : ℕ} (hd : 0 < d) {S : Finset L}
    (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d) {a : L} (ha : a ∈ S) :
    lagrangeIdempotent u d m S a * lagrangeIdempotent u d m S a =
      lagrangeIdempotent u d m S a := by
  apply sub_eq_zero.mp
  rw [lagrangeIdempotent_def, ← map_mul, ← map_sub]
  refine aeval_splitElement_eq_zero_of_forall_eval_eq_zero u hd hS_roots hS_card fun c hc ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_mul]
  by_cases hac : a = c
  · subst hac
    rw [eval_lagrangePoly_self ha, mul_one, sub_self]
  · rw [eval_lagrangePoly_of_ne hac hc, mul_zero, sub_self]

/-- Each `lagrangeIdempotent u d m S a` ($a \in S$) satisfies `IsIdempotentElem`. -/
public theorem isIdempotentElem_lagrangeIdempotent (u : Aˣ) {d m : ℕ} (hd : 0 < d)
    {S : Finset L} (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d) {a : L}
    (ha : a ∈ S) : IsIdempotentElem (lagrangeIdempotent u d m S a) :=
  lagrangeIdempotent_mul_self u hd hS_roots hS_card ha

/-- Multiplication by `splitElement u d m` acts on the $e_a$-component as $a \in L$. -/
public theorem splitElement_mul_lagrangeIdempotent (u : Aˣ) {d m : ℕ} (hd : 0 < d)
    {S : Finset L} (hS_roots : ∀ a ∈ S, a ^ d = 1) (hS_card : S.card = d) {a : L} :
    splitElement u d m * lagrangeIdempotent u d m S a =
      algebraMap L _ a * lagrangeIdempotent u d m S a := by
  apply sub_eq_zero.mp
  rw [← sub_mul, lagrangeIdempotent_def]
  have hsub : splitElement u d m - algebraMap L _ a =
      Polynomial.aeval (splitElement u d m) (Polynomial.X - Polynomial.C a) := by
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hsub, ← map_mul]
  refine aeval_splitElement_eq_zero_of_forall_eval_eq_zero u hd hS_roots hS_card fun c hc ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hac : a = c
  · subst hac
    rw [sub_self, zero_mul]
  · rw [eval_lagrangePoly_of_ne hac hc, mul_zero]

/-- For a nontrivial $L$-algebra $A$ and $m > 0$, every Lagrange idempotent $e_a$
($a \in S$) is nonzero. -/
public theorem lagrangeIdempotent_ne_zero [Nontrivial A] (u : Aˣ) {d m : ℕ}
    (hm : 0 < m) {S : Finset L} (hS_roots : ∀ c ∈ S, c ^ d = 1)
    {a : L} (ha : a ∈ S) : lagrangeIdempotent u d m S a ≠ 0 := by
  let B := KummerAlgebra A (algebraMap L A a * (u : A)) m
  let b : B := kummerGen (algebraMap L A a * (u : A)) m
  have hb : b ^ (d * m) = algebraMap A B ((u : A) ^ d) := by
    rw [pow_mul', kummerGen_pow, ← map_pow, mul_pow, ← map_pow, hS_roots a ha, map_one, one_mul]
  let φ : KummerAlgebra A ((u : A) ^ d) (d * m) →ₐ[A] B :=
    kummerLift ((u : A) ^ d) (d * m) b hb
  have hφ_split : φ (splitElement u d m) = algebraMap L B a := by
    rw [splitElement_def, map_mul, map_pow, kummerLift_kummerGen, kummerGen_pow, AlgHom.commutes,
      ← map_mul, mul_assoc, Units.mul_inv, mul_one, ← IsScalarTower.algebraMap_apply L A B]
  have hφ_idem : φ (lagrangeIdempotent u d m S a) = 1 := by
    have h1 := Polynomial.aeval_algHom_apply (φ.restrictScalars L)
      (splitElement u d m) (lagrangePoly S a)
    change (φ.restrictScalars L) (lagrangeIdempotent u d m S a) = 1
    rw [lagrangeIdempotent_def, ← h1]
    change Polynomial.aeval (φ (splitElement u d m)) (lagrangePoly S a) = 1
    rw [hφ_split, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
      eval_lagrangePoly_self ha, map_one]
  have _ : Nontrivial B := nontrivial_kummerAlgebra _ hm
  intro hzero
  rw [hzero, map_zero] at hφ_idem
  exact zero_ne_one hφ_idem

end DecidableLagrange

end LagrangeIdempotents

/-! ### Section 5: Nonarchimedean Principal Units and Rigid Global Sections -/

section NonarchimedeanAndRigid

/-- If $u - 1$ is topologically nilpotent and $u^{-1}$ is power-bounded, then $u^{-1} - 1$ is
topologically nilpotent. -/
public theorem isTopologicallyNilpotent_inv_sub_one_of_isPowerBounded {A : Type*} [CommRing A]
    [TopologicalSpace A] [ContinuousNeg A] {u : Aˣ}
    (hu : IsTopologicallyNilpotent ((u : A) - 1))
    (hinv : TauCeti.Huber.IsPowerBounded (↑u⁻¹ : A)) :
    IsTopologicallyNilpotent ((↑u⁻¹ : A) - 1) := by
  have h : (↑u⁻¹ : A) - 1 = (-(↑u⁻¹ : A)) * ((u : A) - 1) := by
    calc (↑u⁻¹ : A) - 1 = (↑u⁻¹ : A) - (↑u⁻¹ : A) * (u : A) := by rw [Units.inv_mul]
      _ = (-(↑u⁻¹ : A)) * ((u : A) - 1) := by ring
  rw [h]
  exact hinv.neg.isTopologicallyNilpotent_mul hu

section RigidGlobalSections

universe u v
variable {K : Type v} [CommRing K]

/-- Global-section Kummer algebra $\mathcal{O}_X(X)[X]/(X^N - s)$ of a locally $G$-ringed space
$X$ over $K$. -/
public abbrev kummerCoverGlobalSections (X : TauCeti.LocallyGRingedSpace.{u, v} K)
    (s : X.toGRingedSpace.globalSections) (N : ℕ) : Type u :=
  KummerAlgebra X.toGRingedSpace.globalSections s N

/-- Pullback of global-section Kummer algebras along a morphism of locally $G$-ringed spaces. -/
@[expose] public noncomputable def kummerCoverGlobalSectionsMap
    {X Y : TauCeti.LocallyGRingedSpace.{u, v} K} (f : Y ⟶ X)
    (s : X.toGRingedSpace.globalSections) (N : ℕ) :
    kummerCoverGlobalSections X s N →+*
      kummerCoverGlobalSections Y (f.globalSectionsAlgHom s) N :=
  kummerMap f.globalSectionsAlgHom.toRingHom s N

/-- Definitional unfolding of `kummerCoverGlobalSectionsMap`. -/
public theorem kummerCoverGlobalSectionsMap_def
    {X Y : TauCeti.LocallyGRingedSpace.{u, v} K} (f : Y ⟶ X)
    (s : X.toGRingedSpace.globalSections) (N : ℕ) :
    kummerCoverGlobalSectionsMap f s N = kummerMap f.globalSectionsAlgHom.toRingHom s N := rfl

/-- `kummerCoverGlobalSectionsMap` maps the canonical generator over `X` to the one over `Y`. -/
@[simp]
public theorem kummerCoverGlobalSectionsMap_kummerGen
    {X Y : TauCeti.LocallyGRingedSpace.{u, v} K} (f : Y ⟶ X)
    (s : X.toGRingedSpace.globalSections) (N : ℕ) :
    kummerCoverGlobalSectionsMap f s N (kummerGen s N) =
      kummerGen (f.globalSectionsAlgHom s) N :=
  kummerMap_kummerGen f.globalSectionsAlgHom.toRingHom s N

end RigidGlobalSections

end NonarchimedeanAndRigid

/-! ### Section 6: Non-vacuity and Separation Examples -/

section Examples

example :
    IsUnit (kummerGen (2 : ℚ) 2) ∧
      (kummerPowerBasis (2 : ℚ) (by decide : 0 < 2)).dim = 2 ∧
      kummerNorm (2 : ℚ) 2 (by decide) (kummerGen (2 : ℚ) 2) = -2 := by
  refine ⟨isUnit_kummerGen (by norm_num) (by decide), kummerPowerBasis_dim (2 : ℚ) (by decide), ?_⟩
  rw [kummerNorm_kummerGen]
  norm_num

example :
    let S : Finset ℚ := {1, -1}
    let e : ℚ → KummerAlgebra ℚ (((1 : ℚˣ) : ℚ) ^ 2) (2 * 2) :=
      lagrangeIdempotent (1 : ℚˣ) 2 2 S
    e 1 + e (-1) = 1 ∧ e 1 * e (-1) = 0 ∧ e 1 * e 1 = e 1 ∧ e 1 ≠ 0 ∧ e (-1) ≠ 0 := by
  intro S e
  have hne : (1 : ℚ) ≠ -1 := by norm_num
  have hroots : ∀ a ∈ S, a ^ 2 = 1 := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num
  have hcard : S.card = 2 := Finset.card_pair hne
  have hsum : e 1 + e (-1) = 1 := by
    simpa [S, e, Finset.sum_pair hne] using
      sum_lagrangeIdempotent_eq_one (L := ℚ) (1 : ℚˣ) (d := 2) (m := 2) (by decide) hcard
  have hmem1 : (1 : ℚ) ∈ S := by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hmemNeg1 : (-1 : ℚ) ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, or_true]
  exact ⟨hsum,
    lagrangeIdempotent_mul_of_ne (L := ℚ) (1 : ℚˣ) (d := 2) (m := 2) (by decide) hroots hcard
      hne,
    lagrangeIdempotent_mul_self (L := ℚ) (1 : ℚˣ) (d := 2) (m := 2) (by decide) hroots hcard
      hmem1,
    lagrangeIdempotent_ne_zero (L := ℚ) (1 : ℚˣ) (d := 2) (m := 2) (by decide) hroots hmem1,
    lagrangeIdempotent_ne_zero (L := ℚ) (1 : ℚˣ) (d := 2) (m := 2) (by decide) hroots
      hmemNeg1⟩

example : ¬ IsUnit (kummerGen (0 : ℚ) 2) :=
  not_isUnit_kummerGen_zero (A := ℚ) (N := 2) (by decide)

end Examples

end PaperLib.AlgebraicGeometry.Rigid.Kummer
