/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Conjugacy, Saito–Shintani Split Trace, and Unramified Base-Change Satake Transfer

This module develops the algebraic and Satake-theoretic foundations of twisted base change between
unitary groups and general linear groups $\mathrm{GL}_n(E) \rtimes \theta_J$:

1. **Twisted automorphism $\theta_J$, Kottwitz norm map $\mathcal{N}_J$, and characteristic
   polynomial invariance**: for any commutative ring $R$ with ring automorphism
   $\sigma : R \simeq+* R$ and invertible matrix $J \in \mathrm{GL}_n(R)$, defines
   $\theta_J(g) = J (\sigma(g^{-1}))^{\mathsf{T}} J^{-1}$, identifies its fixed subgroup with the
   unitary subgroup $\{g \mid g J (\sigma(g))^{\mathsf{T}} = J\}$, establishes
   $\theta_J(\theta_J(g)) = g$ when $\sigma^2 = \mathrm{id}$ and $(\sigma(J))^{\mathsf{T}} = J$,
   defines $\mathrm{twistedConj}_J(h, g) = h g \theta_J(h)^{-1}$ and Kottwitz norm
   $\mathcal{N}_J(g) = g \theta_J(g)$, and proves $\mathcal{N}_J(\mathrm{twistedConj}_J(h, g)) =
   h \mathcal{N}_J(g) h^{-1}$, twisted-conjugacy invariance of `Matrix.charpoly`, and
   $\sigma$-conjugate-self-duality of $\mathcal{N}_J(g)$.
2. **Saito–Shintani tensor-swap trace, split-place contragredient conjugation, and CM norm
   invariance**: proves the finite-free, finite-dimensional complex, and spherical Saito–Shintani
   trace formulas $\mathrm{tr}((A \otimes B) \circ S) = \mathrm{tr}(A \circ B) =
   \mathrm{tr}(B \circ A)$ on $V \otimes V$, connects split-factor swapping on
   `UnitarySimilitude.SwapProd R` to `uHermSwapProdMulEquiv` and contragredient
   conjugation $g \mapsto J_1 g^{-\mathsf{T}} J_1^{-1}$ sending Satake tuples $\alpha$ to
   $\alpha^{-1}$, proves `Ideal.absNorm (conjPrime E w).asIdeal =
   Ideal.absNorm w.asIdeal` for every CM field $E$, and deduces conjugate split-place compatibility
   for shifted isobaric Euler factors $N(w)^{-\sigma_i} \alpha_{E, i, w, k}$.
3. **Unramified split, inert, and elliptic endoscopic Satake transfer with sharpness**: constructs
   split (`(\alpha, \alpha^{-1})`) and unramified inert (`(\eta z_k, \eta z_k^{-1})`, plus $\eta$
   for odd $n$) spherical Satake base-change tuples, proves explicit inverse Satake polynomial
   factorizations, self-duality under $\eta^2 = 1$, hyperoctahedral Weyl invariance, $r$-fold
   partition multiplication $\prod_i \mathrm{unramifiedSatakeInvPoly}(\beta_i) =
   \mathrm{unramifiedSatakeInvPoly}(\mathrm{flatten}\,\beta)$, binary elliptic endoscopic inert
   transfer, and concrete sharpness counterexamples when hypotheses are dropped.

## Main definitions

* `twistedAut`, `twistedFixedSubgroup`, `hermitianUnitarySubgroup`, `twistedConj`,
  `kottwitzNorm`, `normMatrix` (in `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange`).
* `tensorSwapLinearEquiv`, `transposeGL`, `swapProdStarRingEquiv`, `swapProdUnitaryMulEquiv`,
  `uHermSwapProdSwapAut`, `splitHermUnitaryMulEquiv`, `matrixInvDetPoly`, `quotConjPrimeRingEquiv`.
* `splitSatakeBaseChange`, `IsSplitSatakeSelfDualPair`, `inertTwistedSatakeTuple`,
  `inertSatakeTuple`, `sigmaFinEquiv`, `flattenPartitionTuple`, `endoscopicInertSatakeTuple`.

## Main results

* `twistedAut_involutive`, `twistedFixedSubgroup_eq_hermitianUnitarySubgroup`,
  `kottwitzNorm_twistedConj`, `charpoly_normMatrix_twistedConj`, `twistedAut_kottwitzNorm`,
  `charpoly_inv_kottwitzNorm_map`, `det_normMatrix_mul_sigma`.
* `trace_tensorSwap`, `trace_tensorSwap_complex`, `trace_tensorSwap_sphericalProj`,
  `uHermSwapProdSwapAut_symm_apply`, `splitHermUnitaryMulEquiv_swap`,
  `matrixInvDetPoly_twistedAut_diagonalGL`, `absNorm_asIdeal_conjPrime`,
  `prod_shiftedSatakeInvPoly_conjPrime_eq`.
* `exists_splitSatakeBaseChange_invPoly_eq_iff`, `unramifiedSatakeInvPoly_inertSatakeTuple`,
  `unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple`, `prod_unramifiedSatakeInvPoly_eq_flatten`,
  `prod_shiftedSatakeInvPoly_conjPrime_eq_split_inv`,
  `unramifiedSatakeInvPoly_endoscopicInertSatakeTuple`,
  `exists_gl_not_involutive_and_charpoly_twistedConj_ne`,
  `exists_unit_not_selfDual_inertTwistedSatakeTuple`,
  `exists_exponent_not_splitConjugateShiftedDual`,
  `exists_vanishing_tuple_natDegree_unramifiedSatakeInvPoly_lt`.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. **49** (1982),
  no. 4, 785–806.
* L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and $L$-functions*, Vol. I, Perspect. Math. **10**,
  Academic Press, Boston (1990), 77–159.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Soc. Math.
  France, Paris (1999).
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Soc. Math. France, Paris (2011).
* B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. Inst. Hautes Études Sci.
  **111** (2010), 1–169.
* J.-L. Waldspurger, *Endoscopie et changement de caractéristique*, J. Inst. Math. Jussieu **5**
  (2006), no. 3, 423–525.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Twisted Automorphism, Kottwitz Norm Map, and Characteristic Polynomials -/

section TwistedConjugacyAndNorm

private def sigmaTransposeInvGLAux {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) :
    GL (Fin n) R ≃* GL (Fin n) R where
  toFun g :=
    { val := (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ
      inv := ((g.val).map σ)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
          Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one] }
  invFun g :=
    { val := (((g⁻¹ : GL (Fin n) R).val).map σ.symm)ᵀ
      inv := ((g.val).map σ.symm)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero σ.symm) (map_one σ.symm), Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
          Matrix.map_one _ (map_zero σ.symm) (map_one σ.symm), Matrix.transpose_one] }
  left_inv g := Units.ext <| Matrix.ext fun i j ↦ σ.symm_apply_apply (g.val i j)
  right_inv g := Units.ext <| Matrix.ext fun i j ↦ σ.apply_symm_apply (g.val i j)
  map_mul' g₁ g₂ := by
    apply Units.ext
    change ((((g₁ * g₂)⁻¹ : GL (Fin n) R).val).map σ)ᵀ =
      (((g₁⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (((g₂⁻¹ : GL (Fin n) R).val).map σ)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]

/-- Twisted group automorphism $\theta_J : \mathrm{GL}_n(R) \simeq_* \mathrm{GL}_n(R)$ attached to a
ring automorphism $\sigma : R \simeq+* R$ and unit matrix $J \in \mathrm{GL}_n(R)$, sending
$g \mapsto J \cdot (\sigma(g^{-1}))^{\mathsf{T}} \cdot J^{-1}$. -/
def twistedAut {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J : GL (Fin n) R) :
    GL (Fin n) R ≃* GL (Fin n) R :=
  (sigmaTransposeInvGLAux σ).trans (MulAut.conj J)

/-- Underlying matrix formula for `twistedAut σ J g`. -/
theorem coe_twistedAut {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (twistedAut σ J g : Matrix (Fin n) (Fin n) R) =
      J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val := by rfl

/-- Underlying matrix formula for `(twistedAut σ J g)⁻¹`. -/
theorem coe_inv_twistedAut {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (((twistedAut σ J g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      J.val * ((g.val).map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val := by
  rw [← map_inv, coe_twistedAut, inv_inv]

private lemma inv_val_map_transpose_eq_of_herm {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J : GL (Fin n) R} (hJ : (J.val.map σ)ᵀ = J.val) :
    (((J⁻¹ : GL (Fin n) R).val).map σ)ᵀ = (J⁻¹ : GL (Fin n) R).val := by
  have hmul : (((J⁻¹ : GL (Fin n) R).val).map σ)ᵀ * J.val = 1 := by
    rw [← hJ, ← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
  simpa [Matrix.mul_assoc] using congrArg (· * (J⁻¹ : GL (Fin n) R).val) hmul

/-- When $\sigma$ is involutive and $J$ is $\sigma$-Hermitian (`(J.val.map σ)ᵀ = J.val`),
`twistedAut σ J` is involutive: $\theta_J(\theta_J(g)) = g$. -/
theorem twistedAut_involutive {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) :
    Function.Involutive (twistedAut σ J) := by
  intro g
  apply Units.ext
  rw [coe_twistedAut, coe_inv_twistedAut]
  have hg_map : (((g.val).map σ)ᵀ).map σ = g.valᵀ := Matrix.ext fun i j ↦ hσ (g.val j i)
  rw [Matrix.map_mul, Matrix.map_mul, hg_map, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hJ, inv_val_map_transpose_eq_of_herm hJ]
  simp [Matrix.mul_assoc]

/-- Under involutive $\sigma$ and $\sigma$-Hermitian $J$,
`(twistedAut σ J).symm = twistedAut σ J`. -/
theorem twistedAut_symm_eq {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) :
    (twistedAut σ J).symm = twistedAut σ J :=
  MulEquiv.ext fun g ↦
    (twistedAut σ J).injective (by rw [MulEquiv.apply_symm_apply, twistedAut_involutive hσ hJ])

/-- Fixed-point subgroup $\{g \in \mathrm{GL}_n(R) \mid \theta_J(g) = g\}$. -/
def twistedFixedSubgroup {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J : GL (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {g | twistedAut σ J g = g}
  one_mem' := map_one (twistedAut σ J)
  mul_mem' {a b} ha hb := by change twistedAut σ J (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change twistedAut σ J a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- Membership characterization for `twistedFixedSubgroup`. -/
theorem mem_twistedFixedSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J g : GL (Fin n) R} :
    g ∈ twistedFixedSubgroup σ J ↔ twistedAut σ J g = g := by rfl

/-- Unitary subgroup $\{g \in \mathrm{GL}_n(R) \mid g J (\sigma(g))^{\mathsf{T}} = J\}$ preserving
the sesquilinear form $J$ with respect to $\sigma$. -/
def hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J : GL (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {g | g.val * J.val * (g.val.map σ)ᵀ = J.val}
  one_mem' := by simp [Matrix.map_one _ (map_zero σ) (map_one σ)]
  mul_mem' {a b} ha hb := by
    change (a.val * b.val) * J.val * ((a.val * b.val).map σ)ᵀ = J.val
    rw [Matrix.map_mul, Matrix.transpose_mul]
    calc (a.val * b.val) * J.val * ((b.val.map σ)ᵀ * (a.val.map σ)ᵀ)
        = a.val * (b.val * J.val * (b.val.map σ)ᵀ) * (a.val.map σ)ᵀ := by simp [Matrix.mul_assoc]
      _ = J.val := by rw [hb, ha]
  inv_mem' {g} hg := by
    change (g⁻¹ : GL (Fin n) R).val * J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ = J.val
    have hright : (g.val.map σ)ᵀ * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    calc (g⁻¹ : GL (Fin n) R).val * J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ
        = (g⁻¹ : GL (Fin n) R).val * (g.val * J.val * (g.val.map σ)ᵀ) *
            (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ := by rw [hg]
      _ = ((g⁻¹ : GL (Fin n) R).val * g.val) * J.val *
            ((g.val.map σ)ᵀ * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ) := by simp [Matrix.mul_assoc]
      _ = J.val := by rw [Units.inv_mul, hright, Matrix.one_mul, Matrix.mul_one]

/-- Membership characterization for `hermitianUnitarySubgroup`. -/
theorem mem_hermitianUnitarySubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J g : GL (Fin n) R} :
    g ∈ hermitianUnitarySubgroup σ J ↔ g.val * J.val * (g.val.map σ)ᵀ = J.val := by rfl

/-- An element $g \in \mathrm{GL}_n(R)$ is fixed by $\theta_J$ if and only if
$g J (\sigma(g))^{\mathsf{T}} = J$. -/
theorem twistedAut_eq_self_iff {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J g : GL (Fin n) R} :
    twistedAut σ J g = g ↔ g.val * J.val * (g.val.map σ)ᵀ = J.val := by
  constructor
  · intro h
    have hval := congrArg Units.val h
    have hmul : (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (g.val.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    calc g.val * J.val * (g.val.map σ)ᵀ
        = (J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val) *
            J.val * (g.val.map σ)ᵀ := by rw [← hval, coe_twistedAut]
      _ = J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ *
            ((J⁻¹ : GL (Fin n) R).val * J.val) * (g.val.map σ)ᵀ := by simp [Matrix.mul_assoc]
      _ = J.val := by rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc, hmul, Matrix.mul_one]
  · intro hform
    apply Units.ext
    rw [coe_twistedAut]
    have hmul : (g.val.map σ)ᵀ * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    calc J.val * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val
        = (g.val * J.val * (g.val.map σ)ᵀ) *
            (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val := by rw [hform]
      _ = g.val * J.val * ((g.val.map σ)ᵀ * (((g⁻¹ : GL (Fin n) R).val).map σ)ᵀ) *
            (J⁻¹ : GL (Fin n) R).val := by simp [Matrix.mul_assoc]
      _ = g.val := by rw [hmul, Matrix.mul_one, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Exact identification of the $\theta_J$-fixed subgroup with `hermitianUnitarySubgroup σ J`. -/
theorem twistedFixedSubgroup_eq_hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J : GL (Fin n) R) :
    twistedFixedSubgroup σ J = hermitianUnitarySubgroup σ J :=
  Subgroup.ext fun _ ↦ twistedAut_eq_self_iff

/-- Compatibility with `UnitarySimilitude.U`: when `star` on a `StarRing R` agrees with $\sigma$,
`hermitianUnitarySubgroup σ J` coincides with `UnitarySimilitude.U J.val`. -/
theorem hermitianUnitarySubgroup_eq_unitarySimilitude_U {n : ℕ} {R : Type*}
    [CommRing R] [StarRing R] (σ : R ≃+* R) (hstar : ∀ r : R, star r = σ r)
    (J : GL (Fin n) R) :
    hermitianUnitarySubgroup σ J = UnitarySimilitude.U J.val := by
  ext g
  rw [mem_hermitianUnitarySubgroup_iff, UnitarySimilitude.mem_U_iff]
  have hct : (g.val.map σ)ᵀ = (g.val)ᴴ := Matrix.ext fun i j ↦ by
    simp [Matrix.conjTranspose_apply, hstar]
  rw [hct]

/-- Left twisted conjugacy action $\mathrm{twistedConj}_J(h, g) = h \cdot g \cdot \theta_J(h)^{-1}$
on $\mathrm{GL}_n(R)$. -/
def twistedConj {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J h g : GL (Fin n) R) : GL (Fin n) R :=
  h * g * (twistedAut σ J h)⁻¹

/-- Explicit formula for `twistedConj σ J h g`. -/
theorem twistedConj_eq {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J h g : GL (Fin n) R) :
    twistedConj σ J h g = h * g * (twistedAut σ J h)⁻¹ := by rfl

/-- Identity law $\mathrm{twistedConj}_J(1, g) = g$ for twisted conjugation. -/
@[simp] theorem twistedConj_one_left {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J g : GL (Fin n) R) :
    twistedConj σ J 1 g = g := by simp [twistedConj]

/-- Associativity law $\mathrm{twistedConj}_J(h_1 h_2, g) =
\mathrm{twistedConj}_J(h_1, \mathrm{twistedConj}_J(h_2, g))$ for twisted conjugation. -/
theorem twistedConj_mul_left {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J h₁ h₂ g : GL (Fin n) R) :
    twistedConj σ J (h₁ * h₂) g = twistedConj σ J h₁ (twistedConj σ J h₂ g) := by
  simp only [twistedConj, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- The twisted-conjugacy stabilizer of $1 \in \mathrm{GL}_n(R)$ is the unitary subgroup. -/
theorem twistedConj_one_right_eq_one_iff {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J h : GL (Fin n) R} :
    twistedConj σ J h 1 = 1 ↔ h ∈ hermitianUnitarySubgroup σ J := by
  rw [twistedConj, mul_one, mul_inv_eq_one, eq_comm, ← mem_twistedFixedSubgroup_iff,
    twistedFixedSubgroup_eq_hermitianUnitarySubgroup]

/-- Kottwitz base-change norm map $\mathcal{N}_J(g) = g \cdot \theta_J(g) \in \mathrm{GL}_n(R)$. -/
def kottwitzNorm {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J g : GL (Fin n) R) : GL (Fin n) R :=
  g * twistedAut σ J g

/-- Explicit formula for `kottwitzNorm σ J g`. -/
theorem kottwitzNorm_eq {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J g : GL (Fin n) R) :
    kottwitzNorm σ J g = g * twistedAut σ J g := by rfl

/-- Underlying $n \times n$ matrix `(kottwitzNorm σ J g).val` of the Kottwitz norm. -/
def normMatrix {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (kottwitzNorm σ J g).val

/-- Explicit relation `normMatrix σ J g = (kottwitzNorm σ J g).val`. -/
theorem normMatrix_eq {n : ℕ} {R : Type*} [CommRing R] (σ : R ≃+* R) (J g : GL (Fin n) R) :
    normMatrix σ J g = (kottwitzNorm σ J g).val := by rfl

/-- On unitary elements $u \in \mathrm{U}(J)$, the Kottwitz norm satisfies
$\mathcal{N}_J(u) = u^2$. -/
theorem kottwitzNorm_of_mem_hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J u : GL (Fin n) R} (hu : u ∈ hermitianUnitarySubgroup σ J) :
    kottwitzNorm σ J u = u ^ 2 := by
  rw [kottwitzNorm, twistedAut_eq_self_iff.mpr hu, sq]

/-- **Kottwitz Norm Equivariance**: under involutive $\sigma$ and $\sigma$-Hermitian $J$,
twisted conjugation intertwines with ordinary $\mathrm{GL}_n(R)$-conjugation of the norm:
$\mathcal{N}_J(h g \theta_J(h)^{-1}) = h \mathcal{N}_J(g) h^{-1}$. -/
theorem kottwitzNorm_twistedConj {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (h g : GL (Fin n) R) :
    kottwitzNorm σ J (twistedConj σ J h g) = h * kottwitzNorm σ J g * h⁻¹ := by
  simp only [kottwitzNorm, twistedConj, map_mul, map_inv, twistedAut_involutive hσ hJ h, mul_assoc]
  rw [← mul_assoc (twistedAut σ J h)⁻¹ (twistedAut σ J h), inv_mul_cancel, one_mul]

/-- **Characteristic-Polynomial Invariance of the Kottwitz Norm**: under involutive $\sigma$ and
$\sigma$-Hermitian $J$, `normMatrix σ J` has invariant characteristic polynomial along every
twisted conjugacy orbit. -/
theorem charpoly_normMatrix_twistedConj {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (h g : GL (Fin n) R) :
    (normMatrix σ J (twistedConj σ J h g)).charpoly = (normMatrix σ J g).charpoly := by
  change ((kottwitzNorm σ J (twistedConj σ J h g)).val).charpoly =
    ((kottwitzNorm σ J g).val).charpoly
  rw [kottwitzNorm_twistedConj hσ hJ h g, Units.val_mul, Units.val_mul,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Characteristic polynomial of $\theta_J(g)$ equals $\sigma(\mathrm{charpoly}(g^{-1}))$. -/
theorem charpoly_twistedAut {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J g : GL (Fin n) R) :
    ((twistedAut σ J g).val).charpoly =
      (((g⁻¹ : GL (Fin n) R).val).charpoly).map σ.toRingHom := by
  rw [coe_twistedAut, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, Matrix.charpoly_transpose]
  exact Matrix.charpoly_map ((g⁻¹ : GL (Fin n) R).val) σ.toRingHom

/-- **Conjugate-Self-Dual Intertwining of the Kottwitz Norm**: under involutive $\sigma$ and
$\sigma$-Hermitian $J$, $\theta_J(\mathcal{N}_J(g)) = g^{-1} \mathcal{N}_J(g) g$. -/
theorem twistedAut_kottwitzNorm {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (g : GL (Fin n) R) :
    twistedAut σ J (kottwitzNorm σ J g) = g⁻¹ * kottwitzNorm σ J g * g := by
  rw [kottwitzNorm, map_mul, twistedAut_involutive hσ hJ g]
  group

/-- **$\sigma$-Conjugate-Self-Duality of the Kottwitz Norm Characteristic Polynomial**:
under involutive $\sigma$ and $\sigma$-Hermitian $J$,
$\mathrm{charpoly}(\mathcal{N}_J(g)^{-1})^\sigma = \mathrm{charpoly}(\mathcal{N}_J(g))$. -/
theorem charpoly_inv_kottwitzNorm_map {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (g : GL (Fin n) R) :
    (((kottwitzNorm σ J g)⁻¹ : GL (Fin n) R).val).charpoly.map σ.toRingHom =
      (normMatrix σ J g).charpoly := by
  rw [← charpoly_twistedAut σ J (kottwitzNorm σ J g), twistedAut_kottwitzNorm hσ hJ g,
    Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, normMatrix_eq]

/-- Every unitary element $u \in \mathrm{U}(J)$ has $\sigma$-conjugate-self-dual characteristic
polynomial: $\mathrm{charpoly}(u^{-1})^\sigma = \mathrm{charpoly}(u)$. -/
theorem charpoly_inv_map_of_mem_hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} {J u : GL (Fin n) R} (hu : u ∈ hermitianUnitarySubgroup σ J) :
    (((u⁻¹ : GL (Fin n) R).val).charpoly).map σ.toRingHom = (u.val).charpoly := by
  rw [← charpoly_twistedAut σ J u, twistedAut_eq_self_iff.mpr hu]

/-- Determinant norm-one law for the Kottwitz norm: $\det(\mathcal{N}_J(g)) \cdot
\sigma(\det(\mathcal{N}_J(g))) = 1$ whenever $\sigma$ is involutive. -/
theorem det_normMatrix_mul_sigma {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) (J g : GL (Fin n) R) :
    (normMatrix σ J g).det * σ ((normMatrix σ J g).det) = 1 := by
  have hmap_det : (((g⁻¹ : GL (Fin n) R).val).map σ).det = σ (((g⁻¹ : GL (Fin n) R).val).det) := by
    change (σ.toRingHom.mapMatrix ((g⁻¹ : GL (Fin n) R).val)).det =
      σ.toRingHom (((g⁻¹ : GL (Fin n) R).val).det)
    exact (RingHom.map_det σ.toRingHom ((g⁻¹ : GL (Fin n) R).val)).symm
  have hdet_tw : ((twistedAut σ J g).val).det = σ (((g⁻¹ : GL (Fin n) R).val).det) := by
    rw [coe_twistedAut, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap_det]
    have hJJ : J.val.det * (J⁻¹ : GL (Fin n) R).val.det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    calc
      J.val.det * σ (((g⁻¹ : GL (Fin n) R).val).det) * (J⁻¹ : GL (Fin n) R).val.det
          = (J.val.det * (J⁻¹ : GL (Fin n) R).val.det) *
              σ (((g⁻¹ : GL (Fin n) R).val).det) := by ring
      _ = σ (((g⁻¹ : GL (Fin n) R).val).det) := by rw [hJJ, one_mul]
  have hdet_norm : (normMatrix σ J g).det = g.val.det * σ (((g⁻¹ : GL (Fin n) R).val).det) := by
    change (g.val * (twistedAut σ J g).val).det = _
    rw [Matrix.det_mul, hdet_tw]
  have hgg : g.val.det * ((g⁻¹ : GL (Fin n) R).val).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [hdet_norm, map_mul, hσ (((g⁻¹ : GL (Fin n) R).val).det)]
  calc
    g.val.det * σ (((g⁻¹ : GL (Fin n) R).val).det) *
        (σ (g.val.det) * ((g⁻¹ : GL (Fin n) R).val).det)
        = (g.val.det * ((g⁻¹ : GL (Fin n) R).val).det) *
            σ (g.val.det * ((g⁻¹ : GL (Fin n) R).val).det) := by
              rw [map_mul]
              ring
    _ = 1 := by rw [hgg, map_one, mul_one]

end TwistedConjugacyAndNorm

/-! ### 2. Saito–Shintani Split-Place Trace, Split Swap Duality, and CM Norm Invariance -/

section SaitoShintaniAndSplitDuality

/-- Canonical tensor-swap linear equivalence $S : V \otimes_R V \simeq_R V \otimes_R V$ sending
$v_1 \otimes v_2 \mapsto v_2 \otimes v_1$. -/
def tensorSwapLinearEquiv (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] :
    (V ⊗[R] V) ≃ₗ[R] (V ⊗[R] V) :=
  TensorProduct.comm R V V

/-- Evaluation of `tensorSwapLinearEquiv` on pure tensors $v_1 \otimes v_2$. -/
@[simp] theorem tensorSwapLinearEquiv_tmul {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (v₁ v₂ : V) :
    tensorSwapLinearEquiv R V (v₁ ⊗ₜ[R] v₂) = v₂ ⊗ₜ[R] v₁ := by rfl

/-- **Saito–Shintani Tensor-Swap Trace Identity (Finite Free Modules)**: on any finite free module
$V$ over a commutative ring $R$, $\mathrm{tr}_{V \otimes_R V}((A \otimes B) \circ S) =
\mathrm{tr}_V(A \circ B)$. -/
theorem trace_tensorSwap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (A B : V →ₗ[R] V) :
    LinearMap.trace R (V ⊗[R] V)
        ((TensorProduct.map A B).comp (tensorSwapLinearEquiv R V).toLinearMap) =
      LinearMap.trace R V (A.comp B) := by
  classical
  let b := Module.Free.chooseBasis R V
  let b₂ := b.tensorProduct b
  rw [LinearMap.trace_eq_matrix_trace R b₂, LinearMap.trace_eq_matrix_trace R b,
    LinearMap.toMatrix_comp b b b, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    Module.Basis.tensorProduct_apply, LinearEquiv.coe_toLinearMap, tensorSwapLinearEquiv_tmul,
    TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, mul_comm]

/-- Symmetric form $\mathrm{tr}_{V \otimes_R V}((A \otimes B) \circ S) = \mathrm{tr}_V(B \circ A)$
of the Saito–Shintani tensor-swap trace formula. -/
theorem trace_tensorSwap_comm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (A B : V →ₗ[R] V) :
    LinearMap.trace R (V ⊗[R] V)
        ((TensorProduct.map A B).comp (tensorSwapLinearEquiv R V).toLinearMap) =
      LinearMap.trace R V (B.comp A) := by
  rw [trace_tensorSwap, LinearMap.trace_comp_comm' B A]

/-- **Finite-Dimensional Complex Saito–Shintani Tensor-Swap Trace Formula**: for any
finite-dimensional complex vector space $V$ and linear operators $A, B : V \to_{\mathbb{C}} V$,
$\mathrm{tr}((A \otimes B) \circ S) = \mathrm{tr}(A \circ B) \wedge
\mathrm{tr}(A \circ B) = \mathrm{tr}(B \circ A)$. -/
theorem trace_tensorSwap_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A B : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        ((TensorProduct.map A B).comp (tensorSwapLinearEquiv ℂ V).toLinearMap) =
      LinearMap.trace ℂ V (A.comp B) ∧
    LinearMap.trace ℂ V (A.comp B) = LinearMap.trace ℂ V (B.comp A) :=
  ⟨trace_tensorSwap A B, LinearMap.trace_comp_comm' B A⟩

/-- **Spherical Saito–Shintani Tensor-Swap Trace Formula**: if $v_0 \in V$ and $\varphi \in V^*$
satisfy $\varphi(v_0) = 1$, then the rank-one spherical projector $P(x) = \varphi(x) v_0$ satisfies
$\mathrm{tr}_{V \otimes_R V}(((P A P) \otimes (P B P)) \circ S) = \varphi(A v_0) \varphi(B v_0) =
\mathrm{tr}_V(P A P) \cdot \mathrm{tr}_V(P B P)$ for all $A, B \in \mathrm{End}_R(V)$. -/
theorem trace_tensorSwap_sphericalProj {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (φ : Module.Dual R V) (v₀ : V) (hφ : φ v₀ = 1)
    (A B : V →ₗ[R] V) :
    let P : V →ₗ[R] V := φ.smulRight v₀
    LinearMap.trace R (V ⊗[R] V)
        ((TensorProduct.map (P.comp (A.comp P)) (P.comp (B.comp P))).comp
          (tensorSwapLinearEquiv R V).toLinearMap) =
      φ (A v₀) * φ (B v₀) ∧
    φ (A v₀) * φ (B v₀) =
      LinearMap.trace R V (P.comp (A.comp P)) * LinearMap.trace R V (P.comp (B.comp P)) := by
  intro P
  have hPAP : ∀ T : V →ₗ[R] V, P.comp (T.comp P) = φ (T v₀) • P := fun T ↦ LinearMap.ext fun x ↦ by
    simp only [P, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply,
      smul_smul, mul_comm (φ x) (φ (T v₀))]
  have hPP : P.comp P = P := LinearMap.ext fun x ↦ by simp [P, hφ]
  have htrP : LinearMap.trace R V P = 1 := by
    dsimp only [P]
    rw [LinearMap.trace_smulRight, hφ]
  exact ⟨by
    rw [trace_tensorSwap, hPAP A, hPAP B, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      hPP, map_smul, htrP, smul_eq_mul, mul_one], by
    rw [hPAP A, hPAP B, map_smul, map_smul, htrP, smul_eq_mul, smul_eq_mul, mul_one, mul_one]⟩

/-- Transpose of an invertible matrix as an element of $\mathrm{GL}_n(R)$. -/
def transposeGL {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) : GL (Fin n) R where
  val := J₁.valᵀ
  inv := (J₁⁻¹ : GL (Fin n) R).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Underlying matrix of `transposeGL J₁`. -/
theorem coe_transposeGL {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    (transposeGL J₁ : Matrix (Fin n) (Fin n) R) = J₁.valᵀ := by rfl

/-- `transposeGL` is involutive on $\mathrm{GL}_n(R)$. -/
@[simp] theorem transposeGL_transposeGL {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    transposeGL (transposeGL J₁) = J₁ :=
  Units.ext (Matrix.transpose_transpose J₁.val)

/-- Coordinate-swapping ring equivalence $(a, b) \mapsto (b, a)$ on `UnitarySimilitude.SwapProd R`,
corresponding to interchanging the two split places $(w, \bar{w})$. -/
def swapProdStarRingEquiv (R : Type*) [CommRing R] :
    UnitarySimilitude.SwapProd R ≃+* UnitarySimilitude.SwapProd R where
  toFun := star
  invFun := star
  left_inv := star_involutive
  right_inv := star_involutive
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add

private lemma coe_swapProdStarRingEquiv {R : Type*} [CommRing R]
    (x : UnitarySimilitude.SwapProd R) : swapProdStarRingEquiv R x = star x := rfl

/-- `swapProdStarRingEquiv R` swaps `pairMatrix A B` to `pairMatrix B A`. -/
theorem map_swapProdStarRingEquiv_pairMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (UnitarySimilitude.SwapProd.pairMatrix A B).map (swapProdStarRingEquiv R).toRingHom =
      UnitarySimilitude.SwapProd.pairMatrix B A := by
  ext i j <;> simp [Matrix.map_apply, coe_swapProdStarRingEquiv]

private lemma map_swapProdStar_mem_U {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R}
    (u : UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix A B)) :
    Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom u.1 ∈
      UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix B A) := by
  rw [UnitarySimilitude.mem_U_iff]
  have hu := UnitarySimilitude.mem_U_iff.mp u.2
  have hct : ((Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom u.1).val)ᴴ =
      (u.1.val)ᴴ.map (swapProdStarRingEquiv R).toRingHom := by
    ext i j <;> simp [Matrix.conjTranspose_apply, Matrix.map_apply, coe_swapProdStarRingEquiv]
  rw [hct, ← map_swapProdStarRingEquiv_pairMatrix A B]
  change (u.1.val).map (swapProdStarRingEquiv R).toRingHom *
      (UnitarySimilitude.SwapProd.pairMatrix A B).map (swapProdStarRingEquiv R).toRingHom *
      (u.1.val)ᴴ.map (swapProdStarRingEquiv R).toRingHom = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, hu]

/-- Unitary group isomorphism $\mathrm{U}(J_1, J_1^{\mathsf{T}}) \simeq_*
\mathrm{U}(J_1^{\mathsf{T}}, J_1)$ induced by swapping the two split coordinates of
`UnitarySimilitude.SwapProd R`. -/
def swapProdUnitaryMulEquiv {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ) ≃*
      UnitarySimilitude.U
        (UnitarySimilitude.SwapProd.pairMatrix (transposeGL J₁).val (transposeGL J₁).valᵀ) where
  toFun u :=
    ⟨Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom u.1, by
      simpa [coe_transposeGL] using map_swapProdStar_mem_U u⟩
  invFun v :=
    ⟨Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom v.1, by
      simpa [coe_transposeGL] using map_swapProdStar_mem_U v⟩
  left_inv u := Subtype.ext <| Units.ext <| by ext i j <;> simp [coe_swapProdStarRingEquiv]
  right_inv v := Subtype.ext <| Units.ext <| by ext i j <;> simp [coe_swapProdStarRingEquiv]
  map_mul' a b := Subtype.ext
    (map_mul (Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom) a.1 b.1)

/-- Induced split-factor swap automorphism on $\mathrm{GL}_n(R)$ obtained by conjugating
`swapProdUnitaryMulEquiv` with `uHermSwapProdMulEquiv`. -/
def uHermSwapProdSwapAut {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    GL (Fin n) R ≃* GL (Fin n) R :=
  ((uHermSwapProdMulEquiv (transposeGL J₁)).symm.trans
    (swapProdUnitaryMulEquiv J₁).symm).trans (uHermSwapProdMulEquiv J₁)

/-- Explicit inverse formula for `uHermSwapProdSwapAut J₁` via
`uHermSwapProdMulEquiv`. -/
theorem uHermSwapProdSwapAut_symm_apply {n : ℕ} {R : Type*} [CommRing R] (J₁ g : GL (Fin n) R) :
    (uHermSwapProdSwapAut J₁).symm g =
      uHermSwapProdMulEquiv (transposeGL J₁)
        (swapProdUnitaryMulEquiv J₁ ((uHermSwapProdMulEquiv J₁).symm g)) := by rfl

/-- Second-coordinate contragredient law on `UnitarySimilitude.U (pairMatrix J₁.valᵀ J₁.val)`:
every split unitary element $u \in \mathrm{U}(J_1^{\mathsf{T}}, J_1)$ has second coordinate
$J_1 g_1^{-\mathsf{T}} J_1^{-1}$ (`twistedAut (RingEquiv.refl R) J₁ g₁`). -/
theorem snd_eq_twistedAut_fst_of_mem_swapProdU {n : ℕ} {R : Type*} [CommRing R]
    (J₁ : GL (Fin n) R)
    (u : UnitarySimilitude.U
      (UnitarySimilitude.SwapProd.pairMatrix (transposeGL J₁).val (transposeGL J₁).valᵀ)) :
    Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.sndRingHom (R := R)) u.1 =
      twistedAut (RingEquiv.refl R) J₁
        (Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) u.1) := by
  set g₁ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) u.1
  set g₂ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.sndRingHom (R := R)) u.1
  have hu_pair : u.1.val = UnitarySimilitude.SwapProd.pairMatrix g₁.val g₂.val := by
    ext i j <;> simp [g₁, g₂]
  have hu_eq := UnitarySimilitude.mem_U_iff.mp u.2
  rw [hu_pair, UnitarySimilitude.SwapProd.conjTranspose_pairMatrix,
    UnitarySimilitude.SwapProd.pairMatrix_mul,
    UnitarySimilitude.SwapProd.pairMatrix_mul] at hu_eq
  have hfst : g₁.val * J₁.valᵀ * g₂.valᵀ = J₁.valᵀ := Matrix.ext fun i j ↦ by
    simpa [coe_transposeGL] using
      congrArg UnitarySimilitude.SwapProd.fst (congrFun (congrFun hu_eq i) j)
  have hJTinv : (J₁⁻¹ : GL (Fin n) R).valᵀ * J₁.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hg₂T : g₂.valᵀ = (J₁⁻¹ : GL (Fin n) R).valᵀ * (g₁⁻¹ : GL (Fin n) R).val * J₁.valᵀ := by
    calc g₂.valᵀ = ((J₁⁻¹ : GL (Fin n) R).valᵀ * J₁.valᵀ) * g₂.valᵀ := by
            rw [hJTinv, Matrix.one_mul]
      _ = (J₁⁻¹ : GL (Fin n) R).valᵀ * (((g₁⁻¹ : GL (Fin n) R).val * g₁.val) * J₁.valᵀ) *
            g₂.valᵀ := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (J₁⁻¹ : GL (Fin n) R).valᵀ * (g₁⁻¹ : GL (Fin n) R).val *
            (g₁.val * J₁.valᵀ * g₂.valᵀ) := by simp [Matrix.mul_assoc]
      _ = (J₁⁻¹ : GL (Fin n) R).valᵀ * (g₁⁻¹ : GL (Fin n) R).val * J₁.valᵀ := by rw [hfst]
  apply Units.ext
  rw [coe_twistedAut, ← Matrix.transpose_transpose g₂.val, hg₂T, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    ← Matrix.mul_assoc]
  rfl

/-- Explicit split-place unitary isomorphism $\mathrm{U}(J_1, J_1^{\mathsf{T}}) \simeq_*
\mathrm{GL}_n(R)$ projecting onto the first coordinate and reconstructing the second via
`twistedAut (RingEquiv.refl R) (transposeGL J₁)`. -/
def splitHermUnitaryMulEquiv {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ) ≃*
      GL (Fin n) R where
  toFun u := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) u.1
  invFun g₁ :=
    ⟨UnitarySimilitude.SwapProd.pairGL g₁
        (twistedAut (RingEquiv.refl R) (transposeGL J₁) g₁), by
      rw [UnitarySimilitude.mem_U_iff, UnitarySimilitude.SwapProd.coe_pairGL,
        UnitarySimilitude.SwapProd.conjTranspose_pairMatrix,
        UnitarySimilitude.SwapProd.pairMatrix_mul, UnitarySimilitude.SwapProd.pairMatrix_mul]
      have hval : (twistedAut (RingEquiv.refl R) (transposeGL J₁) g₁).val =
          J₁.valᵀ * ((g₁⁻¹ : GL (Fin n) R).val)ᵀ * (J₁⁻¹ : GL (Fin n) R).valᵀ := rfl
      have h1 : g₁.val * J₁.val *
          (twistedAut (RingEquiv.refl R) (transposeGL J₁) g₁).valᵀ = J₁.val := by
        rw [hval, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_transpose, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
      have hJJ : (J₁⁻¹ : GL (Fin n) R).valᵀ * J₁.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      have hgg : (g₁⁻¹ : GL (Fin n) R).valᵀ * g₁.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      have h2 : (twistedAut (RingEquiv.refl R) (transposeGL J₁) g₁).val * J₁.valᵀ * g₁.valᵀ =
          J₁.valᵀ := by
        rw [hval]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (J₁⁻¹ : GL (Fin n) R).valᵀ, hJJ, Matrix.one_mul, hgg, Matrix.mul_one]
      rw [h1, h2]⟩
  left_inv u := by
    apply Subtype.ext
    set g₁ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) u.1
    set g₂ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.sndRingHom (R := R)) u.1
    have hu_pair : u.1 = UnitarySimilitude.SwapProd.pairGL g₁ g₂ :=
      Units.ext <| by rw [UnitarySimilitude.SwapProd.coe_pairGL]; ext i j <;> simp [g₁, g₂]
    let hu_cast : UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix
        (transposeGL (transposeGL J₁)).val (transposeGL (transposeGL J₁)).valᵀ) :=
      ⟨u.1, by rw [transposeGL_transposeGL]; exact u.2⟩
    have hsnd : g₂ = twistedAut (RingEquiv.refl R) (transposeGL J₁) g₁ :=
      snd_eq_twistedAut_fst_of_mem_swapProdU (transposeGL J₁) hu_cast
    change UnitarySimilitude.SwapProd.pairGL g₁ _ = u.1
    rw [← hsnd, ← hu_pair]
  right_inv g₁ := UnitarySimilitude.SwapProd.map_fstRingHom_pairGL g₁ _
  map_mul' a b :=
    map_mul (Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R))) a.1 b.1

/-- **Split-Factor Swap & Contragredient Conjugation**: swapping the two split coordinates $(w,
\bar{w})$ of `UnitarySimilitude.SwapProd R` transforms `splitHermUnitaryMulEquiv` by contragredient
conjugation $g \mapsto J_1 g^{-\mathsf{T}} J_1^{-1}$ (`twistedAut (RingEquiv.refl R) J₁ g`). -/
theorem splitHermUnitaryMulEquiv_swap {n : ℕ} {R : Type*} [CommRing R] (J₁ g : GL (Fin n) R) :
    splitHermUnitaryMulEquiv J₁
        ((swapProdUnitaryMulEquiv J₁).symm
          ((splitHermUnitaryMulEquiv (transposeGL J₁)).symm g)) =
      twistedAut (RingEquiv.refl R) J₁ g := by
  change Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R))
    (Matrix.GeneralLinearGroup.map (swapProdStarRingEquiv R).toRingHom
      (UnitarySimilitude.SwapProd.pairGL g
        (twistedAut (RingEquiv.refl R) (transposeGL (transposeGL J₁)) g))) =
    twistedAut (RingEquiv.refl R) J₁ g
  rw [transposeGL_transposeGL]
  apply Units.ext; ext i j; simp [coe_swapProdStarRingEquiv]

/-- Contragredient conjugation $g \mapsto J_1 g^{-\mathsf{T}} J_1^{-1}$ maps the diagonal matrix
`AutomorphicForm.diagonalGL α` to the $J_1$-conjugate of `AutomorphicForm.diagonalGL (α⁻¹)`. -/
theorem twistedAut_refl_diagonalGL {n : ℕ} {R : Type*} [CommRing R]
    (J₁ : GL (Fin n) R) (α : Fin n → Rˣ) :
    twistedAut (RingEquiv.refl R) J₁ (AutomorphicForm.diagonalGL α) =
      J₁ * AutomorphicForm.diagonalGL (fun j ↦ (α j)⁻¹) * J₁⁻¹ := by
  apply Units.ext
  rw [coe_twistedAut, Units.val_mul, Units.val_mul, AutomorphicForm.coe_diagonalGL]
  congr 2
  have hinv : ((AutomorphicForm.diagonalGL α)⁻¹ : GL (Fin n) R) =
      AutomorphicForm.diagonalGL (fun j ↦ (α j)⁻¹) :=
    inv_eq_of_mul_eq_one_right <| Units.ext <| by
      rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
        Matrix.diagonal_mul_diagonal]; simp
  rw [hinv, AutomorphicForm.coe_diagonalGL]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Matrix inverse characteristic polynomial $\det(I_n - X M) \in R[X]$ of $M \in M_n(R)$. -/
def matrixInvDetPoly {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) : R[X] :=
  (1 - M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X).det

/-- Conjugacy invariance of `matrixInvDetPoly` under $\mathrm{GL}_n(R)$. -/
theorem matrixInvDetPoly_units_conj {n : ℕ} {R : Type*} [CommRing R]
    (P : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    matrixInvDetPoly (P.val * M * (P⁻¹ : GL (Fin n) R).val) = matrixInvDetPoly M := by
  unfold matrixInvDetPoly
  set PC : Matrix (Fin n) (Fin n) R[X] := P.val.map Polynomial.C
  set PinvC : Matrix (Fin n) (Fin n) R[X] := (P⁻¹ : GL (Fin n) R).val.map Polynomial.C
  have hmul : PC * PinvC = 1 := by
    dsimp only [PC, PinvC]
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one Polynomial.C Polynomial.C_0 Polynomial.C_1]
  have hcomm : PinvC * Matrix.scalar (Fin n) Polynomial.X =
      Matrix.scalar (Fin n) Polynomial.X * PinvC :=
    (Matrix.scalar_comm Polynomial.X (Commute.all Polynomial.X) PinvC).symm
  have hmat : 1 - (P.val * M * (P⁻¹ : GL (Fin n) R).val).map Polynomial.C *
        Matrix.scalar (Fin n) Polynomial.X =
      PC * (1 - M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X) * PinvC := by
    have hmap : (P.val * M * (P⁻¹ : GL (Fin n) R).val).map Polynomial.C =
        PC * M.map Polynomial.C * PinvC := by
      dsimp only [PC, PinvC]; rw [Matrix.map_mul, Matrix.map_mul]
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul]
    congr 1
    calc PC * M.map Polynomial.C * PinvC * Matrix.scalar (Fin n) Polynomial.X
        = PC * M.map Polynomial.C * (PinvC * Matrix.scalar (Fin n) Polynomial.X) := by
            simp [Matrix.mul_assoc]
      _ = PC * (M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X) * PinvC := by
            rw [hcomm]; simp [Matrix.mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  have hdet1 : PC.det * PinvC.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  calc PC.det * (1 - M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X).det * PinvC.det
      = (PC.det * PinvC.det) *
          (1 - M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X).det := by ring
    _ = (1 - M.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X).det := by rw [hdet1, one_mul]

/-- On diagonal complex matrices, `matrixInvDetPoly` coincides with
`AutomorphicForm.unramifiedSatakeInvPoly`. -/
@[simp] theorem matrixInvDetPoly_diagonal_eq_unramifiedSatakeInvPoly {n : ℕ} (d : Fin n → ℂ) :
    matrixInvDetPoly (Matrix.diagonal d) = AutomorphicForm.unramifiedSatakeInvPoly d := by
  unfold matrixInvDetPoly
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  have hdiag : 1 - (Matrix.diagonal d).map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X =
      Matrix.diagonal (fun j : Fin n ↦ 1 - Polynomial.C (d j) * Polynomial.X) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.det_diagonal]

/-- **Split Contragredient Satake Duality**: applying contragredient conjugation
`twistedAut (RingEquiv.refl ℂ) J₁` ($g \mapsto J_1 g^{-\mathsf{T}} J_1^{-1}$) to the Satake
diagonal matrix `AutomorphicForm.diagonalGL α` sends its inverse Satake polynomial to
`AutomorphicForm.unramifiedSatakeInvPoly (α⁻¹)`. -/
theorem matrixInvDetPoly_twistedAut_diagonalGL {n : ℕ} (J₁ : GL (Fin n) ℂ) (α : Fin n → ℂˣ) :
    matrixInvDetPoly ((twistedAut (RingEquiv.refl ℂ) J₁ (AutomorphicForm.diagonalGL α)).val) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α j)⁻¹ : ℂˣ) : ℂ)) := by
  rw [twistedAut_refl_diagonalGL, Units.val_mul, Units.val_mul, matrixInvDetPoly_units_conj,
    AutomorphicForm.coe_diagonalGL, matrixInvDetPoly_diagonal_eq_unramifiedSatakeInvPoly]

/-- Canonical residue-field ring isomorphism $\mathcal{O}_E / \bar{w} \simeq_{+\ast}
\mathcal{O}_E / w$ induced by `IsCMField.ringOfIntegersComplexConj E` for any CM field $E$. -/
def quotConjPrimeRingEquiv (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    (𝓞 E ⧸ (conjPrime E w).asIdeal) ≃+* (𝓞 E ⧸ w.asIdeal) := by
  let σO : 𝓞 E ≃+* 𝓞 E := IsCMField.ringOfIntegersComplexConj E
  let φ : (𝓞 E ⧸ (conjPrime E w).asIdeal) →+* (𝓞 E ⧸ w.asIdeal) :=
    Ideal.Quotient.lift (conjPrime E w).asIdeal
      ((Ideal.Quotient.mk w.asIdeal).comp σO.toRingHom)
      (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        ((mem_asIdeal_conjPrime_iff E w x).mp hx))
  let ψ : (𝓞 E ⧸ w.asIdeal) →+* (𝓞 E ⧸ (conjPrime E w).asIdeal) :=
    Ideal.Quotient.lift w.asIdeal
      ((Ideal.Quotient.mk (conjPrime E w).asIdeal).comp σO.symm.toRingHom)
      (fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        ((mem_asIdeal_conjPrime_iff E w (σO.symm y)).mpr (by simpa [σO] using hy)))
  exact
    { φ with
      invFun := ψ
      left_inv := fun q ↦ Quot.inductionOn q fun x ↦ by
        change ψ (φ (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x
        simp [φ, ψ]
      right_inv := fun q ↦ Quot.inductionOn q fun y ↦ by
        change φ (ψ (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk _ y
        simp [φ, ψ] }

/-- **CM Conjugate-Prime Absolute Norm Invariance**: for every CM number field $E$ and every
height-one prime $w$ of $\mathcal{O}_E$, the complex-conjugate prime $\bar{w} =
\mathrm{conjPrime}\,E\,w$ satisfies $N(\bar{w}) = N(w)$. -/
theorem absNorm_asIdeal_conjPrime (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot (conjPrime E w).ne_bot,
    Ideal.absNorm_of_ne_bot w.ne_bot, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (quotConjPrimeRingEquiv E w).toEquiv

/-- Scalar rescaling law for `AutomorphicForm.unramifiedSatakeInvPoly`: multiplying every entry of
$\alpha$ by $c \in \mathbb{C}$ composes the inverse Satake polynomial with $c X$. -/
theorem unramifiedSatakeInvPoly_mul_left {m : ℕ} (c : ℂ) (α : Fin m → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ c * α k) =
      (AutomorphicForm.unramifiedSatakeInvPoly α).comp (Polynomial.C c * Polynomial.X) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, mul_comm c (α k)]

/-- **Shifted Euler Factor Compatibility at Conjugate Split Primes (Single Summand)**:
under $\sigma(\tau(i)) = -\sigma(i)$ and contragredient Satake matching at $(w, \bar{w})$, the
shifted inverse Euler factor of $\tau(i)$ at $\bar{w}$ equals the inverse-parameter shifted Euler
factor of $i$ at $w$. -/
theorem shiftedSatakeInvPoly_conjPrime_eq {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {r : ℕ} {m : Fin r → ℕ} {σ : Fin r → ℝ} {τ_perm : Equiv.Perm (Fin r)}
    {α_E : ∀ i : Fin r, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ}
    (w : HeightOneSpectrum (𝓞 E)) (i : Fin r)
    (hσ : σ (τ_perm i) = -σ i)
    (hcsd :
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
      ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ (τ_perm i) : ℂ))) *
        (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
      (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))⁻¹) := by
  rw [absNorm_asIdeal_conjPrime E w, hσ, Complex.ofReal_neg, neg_neg,
    unramifiedSatakeInvPoly_mul_left, hcsd, ← unramifiedSatakeInvPoly_mul_left]
  refine congrArg AutomorphicForm.unramifiedSatakeInvPoly (funext fun k ↦ ?_)
  rw [mul_inv, Complex.cpow_neg, inv_inv, Units.val_inv_eq_inv_val]

/-- **Isobaric Product Compatibility of Shifted Euler Factors at $\bar{w}$**: summing over
$i \in \mathrm{Fin}\,r$, the product of shifted Euler factors at $\bar{w}$ equals the product of
contragredient shifted Euler factors at $w$. -/
theorem prod_shiftedSatakeInvPoly_conjPrime_eq {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {r : ℕ} {m : Fin r → ℕ} {σ : Fin r → ℝ} {τ_perm : Equiv.Perm (Fin r)}
    {α_E : ∀ i : Fin r, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ}
    (w : HeightOneSpectrum (𝓞 E))
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i)
    (hcsd : ∀ i : Fin r,
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) :
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
      ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) *
        (α_E i (conjPrime E w) k : ℂ))) =
    ∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
      (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))⁻¹) := by
  rw [← Equiv.prod_comp τ_perm]
  exact Finset.prod_congr rfl fun i _ ↦ shiftedSatakeInvPoly_conjPrime_eq w i (hσ i) (hcsd i)

end SaitoShintaniAndSplitDuality

/-! ### 3. Unramified Split, Inert, and Endoscopic Satake Transfer with Sharpness -/

section UnramifiedAndEndoscopicSatake

private lemma coeff_top_unramifiedSatakeInvPoly {n : ℕ} (γ : Fin n → ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly γ).coeff n =
      (-1 : ℂ) ^ n * ∏ i : Fin n, γ i := by
  rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly]
  have hps : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard_univ, Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simp [hs]),
      fun hs ↦ by simp [hs]⟩
  simp [MvPolynomial.esymm, hps]

/-- When all Satake parameters $\gamma_i \ne 0$, `unramifiedSatakeInvPoly γ` has degree $n$. -/
theorem natDegree_unramifiedSatakeInvPoly_of_ne_zero {n : ℕ} {γ : Fin n → ℂ}
    (hγ : ∀ i : Fin n, γ i ≠ 0) :
    (AutomorphicForm.unramifiedSatakeInvPoly γ).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly]
    have hemp : Finset.powersetCard d (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp; omega)
    simp [MvPolynomial.esymm, hemp]
  · rw [coeff_top_unramifiedSatakeInvPoly]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hγ i)

/-- Nonvanishing complex tuples having the same inverse Satake polynomial have equal length and
identical reciprocal inverse Satake polynomials. -/
theorem unramifiedSatakeInvPoly_inv_eq_of_eq {m n : ℕ} {γ : Fin m → ℂ} {δ : Fin n → ℂ}
    (hγ : ∀ i : Fin m, γ i ≠ 0) (hδ : ∀ j : Fin n, δ j ≠ 0)
    (hEq : AutomorphicForm.unramifiedSatakeInvPoly γ = AutomorphicForm.unramifiedSatakeInvPoly δ) :
    m = n ∧
    AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ (γ i)⁻¹) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (δ j)⁻¹) := by
  have hmn : m = n := by
    rw [← natDegree_unramifiedSatakeInvPoly_of_ne_zero hγ, hEq,
      natDegree_unramifiedSatakeInvPoly_of_ne_zero hδ]
  subst hmn
  refine ⟨rfl, Polynomial.funext fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have htop : ∏ i : Fin m, γ i = ∏ i : Fin m, δ i := by
      have hc := congrArg (fun q : ℂ[X] ↦ q.coeff m) hEq
      rw [coeff_top_unramifiedSatakeInvPoly, coeff_top_unramifiedSatakeInvPoly] at hc
      exact mul_left_cancel₀ (pow_ne_zero m (by norm_num)) hc
    have hfac : ∀ (u : Fin m → ℂ), (∀ i, u i ≠ 0) →
        (AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ (u i)⁻¹)).eval z =
          (-z) ^ m * (∏ i : Fin m, u i)⁻¹ *
            (AutomorphicForm.unramifiedSatakeInvPoly u).eval z⁻¹ := by
      intro u hu
      rw [AutomorphicForm.unramifiedSatakeInvPoly_def,
        AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.eval_prod, Polynomial.eval_prod,
        show (-z) ^ m = ∏ _i : Fin m, (-z) by simp, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      calc
        1 - (u i)⁻¹ * z
            = -((u i)⁻¹ * z) + (u i * (u i)⁻¹) * (z * z⁻¹) := by
                rw [mul_inv_cancel₀ (hu i), mul_inv_cancel₀ hz]
                ring
        _ = (-z) * (u i)⁻¹ * (1 - u i * z⁻¹) := by ring
    rw [hfac γ hγ, hfac δ hδ, htop, hEq]

/-- Unramified spherical Satake base-change map $\alpha \mapsto (\alpha, \alpha^{-1})$ at a split
place $v = w \bar{w}$. -/
@[expose]
def splitSatakeBaseChange {n : ℕ} (α : Fin n → ℂˣ) : (Fin n → ℂˣ) × (Fin n → ℂˣ) :=
  (α, fun j ↦ (α j)⁻¹)

/-- Polynomial-level conjugate-self-duality predicate for a split-place Satake pair
$(\beta_1, \beta_2) : (\mathrm{Fin}\,n \to \mathbb{C}^\times)^2$. -/
@[expose]
def IsSplitSatakeSelfDualPair {n : ℕ} (p : (Fin n → ℂˣ) × (Fin n → ℂˣ)) : Prop :=
  AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (p.2 j : ℂ)) =
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((p.1 j)⁻¹ : ℂˣ) : ℂ))

/-- Swapping the two factors of `splitSatakeBaseChange α` yields `splitSatakeBaseChange (α⁻¹)`. -/
theorem splitSatakeBaseChange_swap {n : ℕ} (α : Fin n → ℂˣ) :
    (splitSatakeBaseChange α).swap = splitSatakeBaseChange (fun j ↦ (α j)⁻¹) := by
  ext j <;> simp [splitSatakeBaseChange]

/-- Every `splitSatakeBaseChange α` satisfies `IsSplitSatakeSelfDualPair`. -/
@[simp] theorem isSplitSatakeSelfDualPair_splitSatakeBaseChange {n : ℕ} (α : Fin n → ℂˣ) :
    IsSplitSatakeSelfDualPair (splitSatakeBaseChange α) := by rfl

/-- Characterization of the Satake-polynomial image of `splitSatakeBaseChange`: a pair
$(\beta_1, \beta_2)$ matches `splitSatakeBaseChange α` on both inverse Satake polynomials for some
$\alpha$ if and only if `IsSplitSatakeSelfDualPair (β₁, β₂)` holds. -/
theorem exists_splitSatakeBaseChange_invPoly_eq_iff {n : ℕ}
    (p : (Fin n → ℂˣ) × (Fin n → ℂˣ)) :
    (∃ α : Fin n → ℂˣ,
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α).1 j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (p.1 j : ℂ)) ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α).2 j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (p.2 j : ℂ))) ↔
    IsSplitSatakeSelfDualPair p := by
  constructor
  · rintro ⟨α, h₁, h₂⟩
    have hinv := (unramifiedSatakeInvPoly_inv_eq_of_eq
      (fun j ↦ (α j).ne_zero) (fun j ↦ (p.1 j).ne_zero) h₁).2
    change AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (p.2 j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((p.1 j)⁻¹ : ℂˣ) : ℂ))
    have hlhs : (fun j ↦ ((splitSatakeBaseChange α).2 j : ℂ)) = fun j ↦ (α j : ℂ)⁻¹ :=
      funext fun j ↦ Units.val_inv_eq_inv_val (α j)
    have hrhs : (fun j ↦ (((p.1 j)⁻¹ : ℂˣ) : ℂ)) = fun j ↦ (p.1 j : ℂ)⁻¹ :=
      funext fun j ↦ Units.val_inv_eq_inv_val (p.1 j)
    rw [hrhs]
    rw [hlhs] at h₂
    exact h₂.symm.trans hinv
  · exact fun hcsd ↦ ⟨p.1, rfl, hcsd.symm⟩

/-- Combined local inverse $L$-polynomial at a split place $v = w \bar{w}$. -/
theorem splitSatakeBaseChange_prod_invPoly {n : ℕ} (α : Fin n → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α).1 j : ℂ)) *
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ ((splitSatakeBaseChange α).2 j : ℂ)) =
    ∏ j : Fin n,
      ((1 - Polynomial.C (α j : ℂ) * Polynomial.X) *
        (1 - Polynomial.C (((α j)⁻¹ : ℂˣ) : ℂ) * Polynomial.X)) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    ← Finset.prod_mul_distrib]
  rfl

/-- Unramified inert-place $\eta$-twisted spherical Satake base-change tuple on $\mathrm{GL}_n$. -/
@[expose]
def inertTwistedSatakeTuple {n : ℕ} (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) : ℂˣ :=
  if h₁ : i.1 < n / 2 then η * z ⟨i.1, h₁⟩
  else if h₂ : n - 1 - i.1 < n / 2 then η * (z ⟨n - 1 - i.1, h₂⟩)⁻¹
  else η

/-- Standard ($\eta = 1$) unramified inert-place spherical Satake base-change tuple. -/
def inertSatakeTuple {n : ℕ} (z : Fin (n / 2) → ℂˣ) : Fin n → ℂˣ :=
  inertTwistedSatakeTuple 1 z

/-- **Explicit Inverse Satake Polynomial Factorization at Unramified Inert Places**:
`inertTwistedSatakeTuple η z` factors into quadratic pairs $(1 - \eta z_k X)(1 - \eta z_k^{-1} X)$
for $k < \lfloor n / 2 \rfloor$, multiplied by $(1 - \eta X)$ when $n$ is odd. -/
theorem unramifiedSatakeInvPoly_inertTwistedSatakeTuple {n : ℕ} (η : ℂˣ)
    (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) =
      (∏ k : Fin (n / 2),
        (1 - Polynomial.C ((η * z k : ℂˣ) : ℂ) * Polynomial.X) *
          (1 - Polynomial.C ((η * (z k)⁻¹ : ℂˣ) : ℂ) * Polynomial.X)) *
      (if Odd n then (1 - Polynomial.C (η : ℂ) * Polynomial.X) else 1) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  let f : Fin n → ℂ[X] := fun i ↦
    1 - Polynomial.C (inertTwistedSatakeTuple η z i : ℂ) * Polynomial.X
  change ∏ i : Fin n, f i = _
  let S_lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < n / 2
  let S_hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - i.1 < n / 2
  let S_mid : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ¬ (i.1 < n / 2) ∧ ¬ (n - 1 - i.1 < n / 2)
  have hdisj_lh : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  have hdisj_lhm : Disjoint (S_lo ∪ S_hi) S_mid := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2; tauto
  have huniv : S_lo ∪ S_hi ∪ S_mid = Finset.univ := by
    ext i
    simp only [S_lo, S_hi, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; tauto
  rw [← huniv, Finset.prod_union hdisj_lhm, Finset.prod_union hdisj_lh]
  have hlo : ∏ i ∈ S_lo, f i =
      ∏ k : Fin (n / 2), (1 - Polynomial.C ((η * z k : ℂˣ) : ℂ) * Polynomial.X) := by
    refine Finset.prod_bij
      (fun (i : Fin n) (hi : i ∈ S_lo) ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := n / 2)) h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [S_lo, k.2], by ext; rfl⟩)
      fun i hi ↦ ?_
    have hi' : i.1 < n / 2 := (Finset.mem_filter.mp hi).2
    simp [f, inertTwistedSatakeTuple, hi']
  have hhi : ∏ i ∈ S_hi, f i =
      ∏ k : Fin (n / 2), (1 - Polynomial.C ((η * (z k)⁻¹ : ℂˣ) : ℂ) * Polynomial.X) := by
    refine Finset.prod_bij
      (fun (i : Fin n) (hi : i ∈ S_hi) ↦
        (⟨n - 1 - i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have _ := (Finset.mem_filter.mp hi₁).2
        have _ := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv; ext; omega)
      (fun k _ ↦ ⟨⟨n - 1 - k.1, by omega⟩, by
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by ext; dsimp only; omega⟩)
      fun i hi ↦ ?_
    have hi' : n - 1 - i.1 < n / 2 := (Finset.mem_filter.mp hi).2
    have hnot : ¬ (i.1 < n / 2) := by omega
    simp [f, inertTwistedSatakeTuple, hnot, hi']
  have hmid : ∏ i ∈ S_mid, f i =
      if Odd n then (1 - Polynomial.C (η : ℂ) * Polynomial.X) else 1 := by
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hodd
      let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
      have hSm : S_mid = {mid} := by
        ext i
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, mid]; omega
      rw [hSm, Finset.prod_singleton]
      have h1 : ¬ (mid.1 < (2 * m + 1) / 2) := by simp [mid]; omega
      have h2 : ¬ ((2 * m + 1) - 1 - mid.1 < (2 * m + 1) / 2) := by simp [mid]; omega
      dsimp only [f, inertTwistedSatakeTuple]
      rw [dite_eq_right h1, dite_eq_right h2]
    · simp only [hodd, ↓reduceIte]
      have hSm : S_mid = ∅ := by
        ext i
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ⟨h1, h2⟩
        obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
      rw [hSm, Finset.prod_empty]
  rw [hlo, hhi, hmid, ← Finset.prod_mul_distrib]

/-- Standard ($\eta = 1$) inert base-change inverse Satake polynomial factorization. -/
theorem unramifiedSatakeInvPoly_inertSatakeTuple {n : ℕ} (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦ (inertSatakeTuple z i : ℂ)) =
      (∏ k : Fin (n / 2),
        (1 - Polynomial.C (z k : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (((z k)⁻¹ : ℂˣ) : ℂ) * Polynomial.X)) *
      (if Odd n then (1 - Polynomial.X) else 1) := by
  simpa [inertSatakeTuple] using unramifiedSatakeInvPoly_inertTwistedSatakeTuple 1 z

/-- Pointwise order-reversal symmetry `inertTwistedSatakeTuple η z (Fin.rev i) =
(inertTwistedSatakeTuple η⁻¹ z i)⁻¹`. -/
theorem inertTwistedSatakeTuple_rev_eq_inv {n : ℕ} (η : ℂˣ) (z : Fin (n / 2) → ℂˣ) (i : Fin n) :
    inertTwistedSatakeTuple η z (Fin.rev i) = (inertTwistedSatakeTuple η⁻¹ z i)⁻¹ := by
  unfold inertTwistedSatakeTuple
  have hrev : (Fin.rev i).1 = n - 1 - i.1 := by have := Fin.val_rev i; omega
  by_cases h₁ : i.1 < n / 2
  · have hnot : ¬ ((Fin.rev i).1 < n / 2) := by omega
    have h₂ : n - 1 - (Fin.rev i).1 < n / 2 := by omega
    rw [dite_eq_right hnot, dite_eq_left h₂, dite_eq_left h₁, mul_inv, inv_inv]
    have hk : (⟨n - 1 - (Fin.rev i).1, h₂⟩ : Fin (n / 2)) = ⟨i.1, h₁⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hk]
  · by_cases h₂ : n - 1 - i.1 < n / 2
    · have hrev_lt : (Fin.rev i).1 < n / 2 := by omega
      rw [dite_eq_left hrev_lt, dite_eq_right h₁, dite_eq_left h₂, mul_inv, inv_inv, inv_inv]
      have hk : (⟨(Fin.rev i).1, hrev_lt⟩ : Fin (n / 2)) = ⟨n - 1 - i.1, h₂⟩ := Fin.ext hrev
      rw [hk]
    · have hnot1 : ¬ ((Fin.rev i).1 < n / 2) := by omega
      have hnot2 : ¬ (n - 1 - (Fin.rev i).1 < n / 2) := by omega
      rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right h₁, dite_eq_right h₂, inv_inv]

/-- **Inert Base-Change Self-Duality**: whenever $\eta^2 = 1$, `inertTwistedSatakeTuple η z` has
self-dual inverse Satake polynomial. -/
theorem unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple {n : ℕ} {η : ℂˣ} (hη : η ^ 2 = 1)
    (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (((inertTwistedSatakeTuple η z i)⁻¹ : ℂˣ) : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) := by
  have hη_inv : η⁻¹ = η := inv_eq_of_mul_eq_one_left (by simpa [sq] using hη)
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpt := inertTwistedSatakeTuple_rev_eq_inv η z i
  rw [hη_inv] at hpt
  change 1 - Polynomial.C (((inertTwistedSatakeTuple η z (Fin.rev i))⁻¹ : ℂˣ) : ℂ) * Polynomial.X =
    1 - Polynomial.C (inertTwistedSatakeTuple η z i : ℂ) * Polynomial.X
  rw [hpt, inv_inv]

/-- Unconditional self-duality of `inertSatakeTuple z` ($\eta = 1$). -/
theorem unramifiedSatakeInvPoly_inv_inertSatakeTuple {n : ℕ} (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (((inertSatakeTuple z i)⁻¹ : ℂˣ) : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (inertSatakeTuple z i : ℂ)) :=
  unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple (one_pow 2) z

/-- **Hyperoctahedral Weyl Invariance at Inert Places**: permuting $z$ by $\pi$ and inverting
coordinates selected by $\varepsilon$ leaves `unramifiedSatakeInvPoly (inertTwistedSatakeTuple η ·)`
invariant. -/
theorem unramifiedSatakeInvPoly_inertTwistedSatakeTuple_signedPerm {n : ℕ} (η : ℂˣ)
    (π : Equiv.Perm (Fin (n / 2))) (ε : Fin (n / 2) → Bool) (z : Fin (n / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (inertTwistedSatakeTuple η
          (fun k ↦ if ε k then (z (π k))⁻¹ else z (π k)) i : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun i ↦ (inertTwistedSatakeTuple η z i : ℂ)) := by
  rw [unramifiedSatakeInvPoly_inertTwistedSatakeTuple,
    unramifiedSatakeInvPoly_inertTwistedSatakeTuple]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp π]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases ε k
  · rfl
  · simp only [↓reduceIte, inv_inv]; exact mul_comm _ _

/-- Canonical order-preserving bijection $(\Sigma_{i : \mathrm{Fin}\,r} \mathrm{Fin}\,(m_i)) \simeq
\mathrm{Fin}\,(\sum_{i : \mathrm{Fin}\,r} m_i)$ flattening finite index blocks. -/
def sigmaFinEquiv : {r : ℕ} → (m : Fin r → ℕ) → (Σ i : Fin r, Fin (m i)) ≃ Fin (∑ i : Fin r, m i)
  | 0, m => by
    have : IsEmpty (Σ i : Fin 0, Fin (m i)) := ⟨fun s ↦ Fin.elim0 s.1⟩
    have : IsEmpty (Fin (∑ i : Fin 0, m i)) :=
      ⟨fun i ↦ Fin.elim0 (Fin.cast (Fin.sum_univ_zero m) i)⟩
    exact Equiv.equivOfIsEmpty _ _
  | r + 1, m =>
    let splitHead : (Σ i : Fin (r + 1), Fin (m i)) ≃ Fin (m 0) ⊕ Σ j : Fin r, Fin (m j.succ) :=
      { toFun := fun ⟨i, k⟩ ↦
          Fin.cases
            (motive := fun i ↦ Fin (m i) → Fin (m 0) ⊕ Σ j : Fin r, Fin (m j.succ))
            Sum.inl (fun j k ↦ Sum.inr ⟨j, k⟩) i k
        invFun := Sum.elim (fun k ↦ ⟨0, k⟩) (fun ⟨j, k⟩ ↦ ⟨j.succ, k⟩)
        left_inv := fun ⟨i, k⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i k
        right_inv := fun s ↦ by cases s <;> rfl }
    ((splitHead.trans (Equiv.sumCongr (Equiv.refl (Fin (m 0)))
      (sigmaFinEquiv (fun j : Fin r ↦ m j.succ)))).trans finSumFinEquiv).trans
      (finCongr (Fin.sum_univ_succ m).symm)

/-- Flattened Satake tuple on $\mathrm{Fin}\,(\sum_{i : \mathrm{Fin}\,r} m_i)$. -/
def flattenPartitionTuple {r : ℕ} {α : Type*} {m : Fin r → ℕ}
    (β : ∀ i : Fin r, Fin (m i) → α) : Fin (∑ i : Fin r, m i) → α :=
  fun idx ↦ let s := (sigmaFinEquiv m).symm idx; β s.1 s.2

/-- Flattened Satake tuple cast along $(\sum_{i : \mathrm{Fin}\,r} m_i) = n$. -/
def flattenPartitionTupleCast {r n : ℕ} {α : Type*} {m : Fin r → ℕ}
    (hm : (∑ i : Fin r, m i) = n) (β : ∀ i : Fin r, Fin (m i) → α) : Fin n → α :=
  fun j ↦ flattenPartitionTuple β (Fin.cast hm.symm j)

/-- **Isobaric & Endoscopic Partition Multiplication of Inverse Satake Polynomials**:
$\prod_{i : \mathrm{Fin}\,r} \mathrm{unramifiedSatakeInvPoly}(\beta_i) =
\mathrm{unramifiedSatakeInvPoly}(\mathrm{flattenPartitionTuple}\,\beta)$. -/
theorem prod_unramifiedSatakeInvPoly_eq_flatten {r : ℕ} {m : Fin r → ℕ}
    (β : ∀ i : Fin r, Fin (m i) → ℂ) :
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (β i)) =
      AutomorphicForm.unramifiedSatakeInvPoly (flattenPartitionTuple β) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, ← Equiv.prod_comp (sigmaFinEquiv m),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [flattenPartitionTuple]
  rw [(sigmaFinEquiv m).symm_apply_apply ⟨i, k⟩]

/-- Cast version of `prod_unramifiedSatakeInvPoly_eq_flatten` for $(\sum_i m_i) = n$. -/
theorem prod_unramifiedSatakeInvPoly_eq_flattenCast {r n : ℕ} {m : Fin r → ℕ}
    (hm : (∑ i : Fin r, m i) = n) (β : ∀ i : Fin r, Fin (m i) → ℂ) :
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (β i)) =
      AutomorphicForm.unramifiedSatakeInvPoly (flattenPartitionTupleCast hm β) := by
  rw [prod_unramifiedSatakeInvPoly_eq_flatten]; subst hm; rfl

/-- **Global Conjugate Split-Place Euler Factor Transfer**: if the isobaric product of shifted
Euler factors at $w$ matches `unramifiedSatakeInvPoly α_w`, then at $\bar{w}$ it matches
`unramifiedSatakeInvPoly (α_w⁻¹)`. -/
theorem prod_shiftedSatakeInvPoly_conjPrime_eq_split_inv
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n r : ℕ} {m : Fin r → ℕ} {σ : Fin r → ℝ} {τ_perm : Equiv.Perm (Fin r)}
    {α_E : ∀ i : Fin r, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ}
    (w : HeightOneSpectrum (𝓞 E)) (α_w : Fin n → ℂˣ)
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i)
    (hcsd : ∀ i : Fin r,
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ)))
    (hw_match :
      (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_w j : ℂ))) :
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
      ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) *
        (α_E i (conjPrime E w) k : ℂ))) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) := by
  rw [prod_shiftedSatakeInvPoly_conjPrime_eq w hσ hcsd]
  let β : ∀ i : Fin r, Fin (m i) → ℂ := fun i k ↦
    ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ)
  have hβ_ne : ∀ idx : Fin (∑ i : Fin r, m i), flattenPartitionTuple β idx ≠ 0 := fun idx ↦
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl w.natCast_absNorm_ne_zero))
      (α_E _ w _).ne_zero
  have hflat : AutomorphicForm.unramifiedSatakeInvPoly (flattenPartitionTuple β) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (α_w j : ℂ)) :=
    (prod_unramifiedSatakeInvPoly_eq_flatten β).symm.trans hw_match
  have hinv := (unramifiedSatakeInvPoly_inv_eq_of_eq hβ_ne (fun j ↦ (α_w j).ne_zero) hflat).2
  rw [prod_unramifiedSatakeInvPoly_eq_flatten]
  have hfn1 : (flattenPartitionTuple fun i k ↦
      (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))⁻¹) =
      fun idx ↦ (flattenPartitionTuple β idx)⁻¹ := rfl
  have hfn2 : (fun j ↦ (((α_w j)⁻¹ : ℂˣ) : ℂ)) = fun j ↦ (α_w j : ℂ)⁻¹ :=
    funext fun j ↦ Units.val_inv_eq_inv_val (α_w j)
  rw [hfn1, hfn2]
  exact hinv

/-- Binary elliptic endoscopic inert Satake transfer from $\mathrm{U}(n_1) \times \mathrm{U}(n_2)$
to $\mathrm{GL}_{n_1 + n_2}$ with factor parity twists $(-1)^{n_2}$ and $(-1)^{n_1}$. -/
def endoscopicInertSatakeTuple {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) : Fin (n₁ + n₂) → ℂˣ :=
  Fin.append (inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₂) z₁)
    (inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₁) z₂)

/-- Product factorization of the inverse Satake polynomial for `endoscopicInertSatakeTuple`. -/
theorem unramifiedSatakeInvPoly_endoscopicInertSatakeTuple {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (endoscopicInertSatakeTuple z₁ z₂ j : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₂) z₁ j : ℂ)) *
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₁) z₂ j : ℂ)) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> simp [endoscopicInertSatakeTuple]

/-- Self-duality of the binary elliptic endoscopic inert transfer `endoscopicInertSatakeTuple`. -/
theorem unramifiedSatakeInvPoly_inv_endoscopicInertSatakeTuple {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (((endoscopicInertSatakeTuple z₁ z₂ j)⁻¹ : ℂˣ) : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (endoscopicInertSatakeTuple z₁ z₂ j : ℂ)) := by
  have hsplit :
      AutomorphicForm.unramifiedSatakeInvPoly
          (fun j ↦ (((endoscopicInertSatakeTuple z₁ z₂ j)⁻¹ : ℂˣ) : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly
          (fun j ↦ (((inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₂) z₁ j)⁻¹ : ℂˣ) : ℂ)) *
        AutomorphicForm.unramifiedSatakeInvPoly
          (fun j ↦ (((inertTwistedSatakeTuple ((-1 : ℂˣ) ^ n₁) z₂ j)⁻¹ : ℂˣ) : ℂ)) := by
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_ <;> simp [endoscopicInertSatakeTuple]
  have hsq : ∀ k : ℕ, ((-1 : ℂˣ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hsplit, unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple (hsq n₂),
    unramifiedSatakeInvPoly_inv_inertTwistedSatakeTuple (hsq n₁),
    unramifiedSatakeInvPoly_endoscopicInertSatakeTuple]

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

private def mat2Int (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then if j = 0 then a else b else if j = 0 then c else d

/-- **Sharpness of the $\sigma$-Hermitian Hypothesis on $J$**: for $J = \begin{pmatrix} 1 & 1 \\
0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$ with $\sigma = \mathrm{id}$, `twistedAut` fails
to be involutive and `normMatrix` fails to have twisted-conjugacy invariant `charpoly`. -/
theorem exists_gl_not_involutive_and_charpoly_twistedConj_ne :
    ∃ J : GL (Fin 2) ℤ,
      (J.val.map (RingEquiv.refl ℤ))ᵀ ≠ J.val ∧
      twistedAut (RingEquiv.refl ℤ) J (twistedAut (RingEquiv.refl ℤ) J J) ≠ J ∧
      (normMatrix (RingEquiv.refl ℤ) J (twistedConj (RingEquiv.refl ℤ) J J 1)).charpoly ≠
        (normMatrix (RingEquiv.refl ℤ) J 1).charpoly := by
  let J : GL (Fin 2) ℤ :=
    { val := mat2Int 1 1 0 1
      inv := mat2Int 1 (-1) 0 1
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2Int, Matrix.mul_apply, Fin.sum_univ_two] }
  have hJ_inv : (J⁻¹ : GL (Fin 2) ℤ).val = mat2Int 1 (-1) 0 1 := rfl
  have hθJ : (twistedAut (RingEquiv.refl ℤ) J J).val = mat2Int 0 1 (-1) 2 := by
    rw [coe_twistedAut, hJ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
  have hθJ_inv : ((twistedAut (RingEquiv.refl ℤ) J J)⁻¹ : GL (Fin 2) ℤ).val =
      mat2Int 2 (-1) 1 0 := by
    rw [coe_inv_twistedAut, hJ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
  have hθθJ : (twistedAut (RingEquiv.refl ℤ) J (twistedAut (RingEquiv.refl ℤ) J J)).val =
      mat2Int 1 0 (-1) 1 := by
    rw [coe_twistedAut, hθJ_inv, hJ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨J, ?_, ?_, ?_⟩
  · intro hsymm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hsymm
    simp [J, mat2Int] at h01
  · intro hinv
    have hval := congrArg (fun u : GL (Fin 2) ℤ ↦ u.val 0 1) hinv
    change (twistedAut (RingEquiv.refl ℤ) J (twistedAut (RingEquiv.refl ℤ) J J)).val 0 1 =
      J.val 0 1 at hval
    rw [hθθJ] at hval; simp [J, mat2Int] at hval
  · have htc : twistedConj (RingEquiv.refl ℤ) J J 1 =
        J * (twistedAut (RingEquiv.refl ℤ) J J)⁻¹ := by simp [twistedConj]
    have hnorm_tc : normMatrix (RingEquiv.refl ℤ) J (twistedConj (RingEquiv.refl ℤ) J J 1) =
        mat2Int 2 1 1 1 := by
      rw [normMatrix_eq, kottwitzNorm_eq, htc, map_mul, map_inv, Units.val_mul, Units.val_mul,
        Units.val_mul]
      have hθθJ_inv :
          ((twistedAut (RingEquiv.refl ℤ) J (twistedAut (RingEquiv.refl ℤ) J J))⁻¹ :
            GL (Fin 2) ℤ).val = mat2Int 1 0 1 1 := by
        rw [coe_inv_twistedAut, hθJ, hJ_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hθJ_inv, hθJ, hθθJ_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, mat2Int, Matrix.mul_apply, Fin.sum_univ_two]
    have hnorm_one : normMatrix (RingEquiv.refl ℤ) J 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      simp [normMatrix, kottwitzNorm]
    intro hcp
    rw [hnorm_tc, hnorm_one] at hcp
    have heval1 := congrArg (fun p : ℤ[X] ↦ p.eval 1) hcp
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.det_fin_two,
      Matrix.det_fin_two] at heval1
    simp [mat2Int] at heval1

/-- **Sharpness of $\eta^2 = 1$ for Inert Base-Change Self-Duality**: when $\eta = 2 \in
\mathbb{C}^\times$, `inertTwistedSatakeTuple η` fails to be self-dual at ranks $n = 1$ and $2$. -/
theorem exists_unit_not_selfDual_inertTwistedSatakeTuple :
    ∃ η : ℂˣ, η ^ 2 ≠ 1 ∧
      (∀ z₁ : Fin (1 / 2) → ℂˣ,
        AutomorphicForm.unramifiedSatakeInvPoly
            (fun i ↦ (((inertTwistedSatakeTuple (n := 1) η z₁ i)⁻¹ : ℂˣ) : ℂ)) ≠
          AutomorphicForm.unramifiedSatakeInvPoly
            (fun i ↦ (inertTwistedSatakeTuple (n := 1) η z₁ i : ℂ))) ∧
      ∃ z₂ : Fin (2 / 2) → ℂˣ,
        AutomorphicForm.unramifiedSatakeInvPoly
            (fun i ↦ (((inertTwistedSatakeTuple (n := 2) η z₂ i)⁻¹ : ℂˣ) : ℂ)) ≠
          AutomorphicForm.unramifiedSatakeInvPoly
            (fun i ↦ (inertTwistedSatakeTuple (n := 2) η z₂ i : ℂ)) := by
  let η : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  refine ⟨η, ?_, ?_, ⟨fun _ ↦ 1, ?_⟩⟩
  · intro hsq; have hv := congrArg Units.val hsq; norm_num [η, sq] at hv
  · intro z₁ hEq
    have heval := congrArg (fun p : ℂ[X] ↦ p.eval 1) hEq
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      Fin.prod_univ_one, Fin.prod_univ_one] at heval
    have h0 : inertTwistedSatakeTuple (n := 1) η z₁ 0 = η := by simp [inertTwistedSatakeTuple]
    rw [h0] at heval; norm_num [η] at heval
  · intro hEq
    have heval := congrArg (fun p : ℂ[X] ↦ p.eval 1) hEq
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      Fin.prod_univ_two, Fin.prod_univ_two] at heval
    have h0 : inertTwistedSatakeTuple (n := 2) η (fun _ ↦ 1) 0 = η := by
      simp [inertTwistedSatakeTuple]
    have h1 : inertTwistedSatakeTuple (n := 2) η (fun _ ↦ 1) 1 = η := by
      simp [inertTwistedSatakeTuple]
    rw [h0, h1] at heval; norm_num [η] at heval

/-- **Sharpness of $\sigma(\tau(i)) = -\sigma(i)$ for Conjugate Split-Place Shifted Euler
Factors**: fails when $\sigma(\tau(0)) = \sigma(0) = 1 \ne -\sigma(0)$. -/
theorem exists_exponent_not_splitConjugateShiftedDual :
    ∃ (σ : Fin 1 → ℝ) (τ_perm : Equiv.Perm (Fin 1)),
      σ (τ_perm 0) ≠ -σ 0 ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
        ((2 : ℂ) ^ (-(σ (τ_perm 0) : ℂ))) * (1 : ℂ)) ≠
      AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
        (((2 : ℂ) ^ (-(σ 0 : ℂ))) * (1 : ℂ))⁻¹) := by
  refine ⟨fun _ ↦ (1 : ℝ), Equiv.refl (Fin 1), by norm_num, ?_⟩
  intro hEq
  have heval := congrArg (fun p : ℂ[X] ↦ p.eval 1) hEq
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    Fin.prod_univ_one, Fin.prod_univ_one] at heval
  simp only [Complex.ofReal_one, Complex.cpow_neg_one, mul_one, inv_inv,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at heval
  norm_num at heval

/-- **Sharpness of Nonvanishing Parameters for Satake Polynomial Degree**: a zero coordinate in
$\gamma : \mathrm{Fin}\,2 \to \mathbb{C}$ drops `natDegree` below $2$. -/
theorem exists_vanishing_tuple_natDegree_unramifiedSatakeInvPoly_lt :
    ∃ (γ : Fin 2 → ℂ) (δ : Fin 1 → ℂ),
      AutomorphicForm.unramifiedSatakeInvPoly γ = AutomorphicForm.unramifiedSatakeInvPoly δ ∧
      (AutomorphicForm.unramifiedSatakeInvPoly γ).natDegree < 2 := by
  have hEq : AutomorphicForm.unramifiedSatakeInvPoly (![2, 0] : Fin 2 → ℂ) =
      AutomorphicForm.unramifiedSatakeInvPoly (![2] : Fin 1 → ℂ) := by
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
      Fin.prod_univ_two, Fin.prod_univ_one]; simp
  refine ⟨![2, 0], ![2], hEq, ?_⟩
  rw [hEq, natDegree_unramifiedSatakeInvPoly_of_ne_zero (fun i ↦ by fin_cases i; norm_num)]
  omega

end UnramifiedAndEndoscopicSatake

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

end
