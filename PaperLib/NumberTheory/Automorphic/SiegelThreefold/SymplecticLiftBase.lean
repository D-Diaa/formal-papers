/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
public import PaperLib.NumberTheory.Automorphic.SpinorGl4Transfr
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
public import PaperLib.NumberTheory.GaloisRepresentations.PolarizedEigenvarietyLift
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Tensor.Semisimple
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Foundations for Regular-Weight Symplectic Spinor Galois Lifts

This module provides the algebraic, profinite-Chebotarev, Kottwitz power-sum, and Krasner--Baire
foundations for attaching $4$-dimensional semisimple $\overline{\mathbb{Q}}_\ell$-Galois
representations to regular-weight $(2m + 2, 3)$ cuspidal automorphic representations of
$\mathrm{GSp}_4 / \mathbb{Q}$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `spinorGL4Rep`: canonical $4$-dimensional linear representation on `Fin 4 → K` attached to a
  matrix group homomorphism `ρ : G →* GL (Fin 4) K`.
* `diagGL4`, `diagGL4Hom`: explicit diagonal `GL (Fin 4) R` matrices and diagonal group
  homomorphisms from $4$-tuples of characters.
* `regularSpinorHodgeWeights`: strictly descending symplectic Hodge--Tate tuple
  `(2m + 2, 2m + 1, 1, 0)` attached to regular cohomological Siegel weight `(2m + 2, 3)`.
* `ratHeightOnePrime`, `ratArithFrobSelector`, `unramifiedSiegelFrobSet`: height-one prime ideals
  of $\mathcal{O}_{\mathbb{Q}}$, profinite arithmetic Frobenius selector on $G_{\mathbb{Q}}$, and
  the unramified Siegel Frobenius locus at primes $q \nmid 2 L \ell$.

## Main results

* **Strong spinor transfer $\mathrm{GSp}_4 \to \mathrm{GL}_4$ and degree-$4$ Euler factors**:
  `regularSpinorHodgeWeights_properties`, `spinorPoly_eq_spinorInvLFactor`,
  `spinorInvLFactor_eq_reflect_spinorHeckePolySimilitude`,
  `charpolyRev_eq_spinorInvLFactor_of_symplectic`, `charpoly_and_charpolyRev_spinorDiag`,
  `symplectic_gsp4_induces_pseudorep_and_charPolyLaw`, and `regular_spinorLift_transfer_rigidity`.
* **Profinite Chebotarev density on $G_{\mathbb{Q}}$**:
  `ratHeightOnePrime_mem_iff`, `natCard_quot_ratHeightOnePrime`, `exists_ratHeightOnePrime_eq`,
  `exists_arithFrob_rat`, and `dense_unramifiedSiegelFrobSet`.
* **Krasner--Baire compact $\mathrm{GL}_4(L)$ descent and conjugacy**:
  `isSemisimple_spinorGL4Rep_map_iff`, `ker_eq_of_map_gl4_injective`,
  `exists_finiteDimensional_gl4_lift_of_compact`, and
  `nonempty_equiv_spinorGL4Rep_iff_exists_conj`.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke Math.
  J. **63** (1991), 281--332.
* R. Weissauer, *Four dimensional Galois representations*, Astérisque **302** (2005), 67--150.
* C. M. Sorensen, *Galois representations attached to Hilbert--Siegel modular forms*, Doc. Math.
  **15** (2010), 623--670.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Cambridge
  J. Math. **1** (2013), 53--73.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
open NumberTheory.Automorphic.SpinorGl4Transfr
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open scoped BigOperators MatrixGroups NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticLiftBase

/-! ### 1. Strong Spinor Transfer $\mathrm{GSp}_4 \to \mathrm{GL}_4$ at Weight $(2m + 2, 3)$ -/

section SpinorTransferBridge

/-- Canonical $4$-dimensional $K$-linear representation on `Fin 4 → K` attached to a matrix
representation `ρ : G →* GL (Fin 4) K`. -/
@[expose]
def spinorGL4Rep {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) : Representation K G (Fin 4 → K) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin 4) (Fin 4) K)
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_mul' g h := LinearMap.ext fun v ↦ funext fun i ↦ by simp [Matrix.toLin'_mul]

/-- Pointwise evaluation of `spinorGL4Rep ρ` via matrix-vector multiplication. -/
@[simp]
theorem spinorGL4Rep_apply {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) (v : Fin 4 → K) :
    spinorGL4Rep ρ g v = (ρ g : Matrix (Fin 4) (Fin 4) K).mulVec v :=
  rfl

/-- Matrix of `spinorGL4Rep ρ g` in the standard coordinate basis `Pi.basisFun K (Fin 4)`. -/
theorem toMatrix_spinorGL4Rep {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    LinearMap.toMatrix (Pi.basisFun K (Fin 4)) (Pi.basisFun K (Fin 4)) (spinorGL4Rep ρ g) =
      (ρ g : Matrix (Fin 4) (Fin 4) K) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, spinorGL4Rep_apply,
    Matrix.mulVec, dotProduct_single, mul_one]

/-- Module trace of `spinorGL4Rep ρ g` equals `Matrix.trace (ρ g)`. -/
@[simp]
theorem trace_spinorGL4Rep {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    LinearMap.trace K (Fin 4 → K) (spinorGL4Rep ρ g) =
      Matrix.trace (ρ g : Matrix (Fin 4) (Fin 4) K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin 4)), toMatrix_spinorGL4Rep]

/-- Over a field `K`, the character of `spinorGL4Rep ρ` equals the matrix trace. -/
@[simp]
theorem character_spinorGL4Rep {G K : Type*} [Group G] [Field K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    (spinorGL4Rep ρ).character g = Matrix.trace (ρ g : Matrix (Fin 4) (Fin 4) K) := by
  rw [Representation.character, trace_spinorGL4Rep]

/-- Characteristic polynomial of `spinorGL4Rep ρ g` equals `(ρ g).charpoly`. -/
@[simp]
theorem charpoly_spinorGL4Rep {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    (spinorGL4Rep ρ g).charpoly = (ρ g : Matrix (Fin 4) (Fin 4) K).charpoly := by
  rw [← LinearMap.charpoly_toMatrix (spinorGL4Rep ρ g) (Pi.basisFun K (Fin 4)),
    toMatrix_spinorGL4Rep]

/-- Reversed characteristic polynomial of `spinorGL4Rep ρ g` equals `(ρ g).charpolyRev`. -/
@[simp]
theorem projectiveCharpolyRev_spinorGL4Rep {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    (spinorGL4Rep ρ g).projectiveCharpolyRev = (ρ g : Matrix (Fin 4) (Fin 4) K).charpolyRev := by
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun K (Fin 4)),
    toMatrix_spinorGL4Rep]

/-- Conjugacy-class Euler polynomial of `spinorGL4Rep ρ` on `[g]` equals `(ρ g).charpolyRev`. -/
theorem conjEulerPoly_spinorGL4Rep_mk {G K : Type*} [Group G] [CommRing K]
    (ρ : G →* GL (Fin 4) K) (g : G) :
    (spinorGL4Rep ρ).conjEulerPoly (ConjClasses.mk g) =
      (ρ g : Matrix (Fin 4) (Fin 4) K).charpolyRev := by
  rw [Representation.conjEulerPoly_mk, projectiveCharpolyRev_spinorGL4Rep]

/-- Explicit `4 × 4` diagonal unit matrix `diag(u₀, u₁, u₂, u₃) ∈ GL (Fin 4) R`. -/
@[expose]
def diagGL4 {R : Type*} [CommRing R] (u : Fin 4 → Rˣ) : GL (Fin 4) R where
  val := Matrix.diagonal fun i ↦ (u i : R)
  inv := Matrix.diagonal fun i ↦ ((u i)⁻¹ : Rˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Underlying matrix of `diagGL4 u` is `Matrix.diagonal (fun i ↦ (u i : R))`. -/
@[simp]
theorem coe_diagGL4 {R : Type*} [CommRing R] (u : Fin 4 → Rˣ) :
    (diagGL4 u : Matrix (Fin 4) (Fin 4) R) = Matrix.diagonal fun i ↦ (u i : R) :=
  rfl

/-- Diagonal `GL (Fin 4) R` group representation assembled from four characters `χ : Fin 4 → G →*
Rˣ`. -/
@[expose]
def diagGL4Hom {G R : Type*} [Group G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) : G →* GL (Fin 4) R where
  toFun g := diagGL4 fun i ↦ χ i g
  map_one' := Units.ext <| Matrix.ext fun i j ↦ by
    change Matrix.diagonal (fun k : Fin 4 ↦ ((χ k 1 : Rˣ) : R)) i j = (1 : Matrix (Fin 4) _ R) i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' a b := Units.ext <| by
    change Matrix.diagonal (fun k : Fin 4 ↦ ((χ k (a * b) : Rˣ) : R)) =
      Matrix.diagonal (fun k : Fin 4 ↦ ((χ k a : Rˣ) : R)) *
        Matrix.diagonal (fun k : Fin 4 ↦ ((χ k b : Rˣ) : R))
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij]

/-- Underlying matrix of `diagGL4Hom χ g`. -/
@[simp]
theorem coe_diagGL4Hom {G R : Type*} [Group G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) (g : G) :
    (diagGL4Hom χ g : Matrix (Fin 4) (Fin 4) R) = Matrix.diagonal fun i ↦ (χ i g : R) :=
  rfl

/-- A diagonal `GL (Fin 4) R` matrix `diag(u₀, u₁, u₂, u₃)` is a symplectic similitude with
multiplier `ν` whenever `u₀ * u₃ = ν` and `u₁ * u₂ = ν`. -/
theorem isSymplecticSimilitude4_diagGL4 {R : Type*} [CommRing R] {u : Fin 4 → Rˣ} {ν : R}
    (h03 : (u 0 : R) * (u 3 : R) = ν) (h12 : (u 1 : R) * (u 2 : R) = ν) :
    IsSymplecticSimilitude4 (diagGL4 u : Matrix (Fin 4) (Fin 4) R) ν := by
  have hJ : symplecticJ4 R =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_diagGL4, hJ, Matrix.mul_apply, Fin.sum_univ_four, h03, h12,
      mul_comm (u 3 : R), mul_comm (u 2 : R)]

/-- Every diagonal representation `diagGL4Hom χ` over a field `F` is semisimple. -/
theorem isSemisimple_diagGL4Hom {G F : Type*} [Group G] [Field F]
    (χ : Fin 4 → (G →* Fˣ)) :
    (spinorGL4Rep (diagGL4Hom χ)).IsSemisimpleRepresentation := by
  let triv := Representation.trivial F G F
  have hss0 : triv.IsSemisimpleRepresentation := by
    let iso0 : Submodule F F ≃o Subrepresentation triv :=
      { toFun S := ⟨S, fun _ _ hv ↦ hv⟩
        invFun W := W.toSubmodule
        left_inv _ := rfl
        right_inv _ := Subrepresentation.ext rfl
        map_rel_iff' := Iff.rfl }
    exact (OrderIso.complementedLattice_iff iso0).mp inferInstance
  have htwist : ∀ μ : G →* Fˣ, (Representation.charTwist μ triv).IsSemisimpleRepresentation :=
    fun μ ↦ by
      let iso : Subrepresentation triv ≃o Subrepresentation (Representation.charTwist μ triv) :=
        { toFun W := ⟨W.toSubmodule, fun g v hv ↦ by
            rw [Representation.charTwist_apply_apply]
            exact W.toSubmodule.smul_mem (μ g : F) (W.apply_mem_toSubmodule g hv)⟩
          invFun W := ⟨W.toSubmodule, fun g v hv ↦ by
            have hmem := W.toSubmodule.smul_mem (((μ g)⁻¹ : Fˣ) : F)
              (W.apply_mem_toSubmodule g hv)
            rwa [Representation.charTwist_apply_apply, smul_smul, Units.inv_mul,
              one_smul] at hmem⟩
          left_inv _ := Subrepresentation.ext rfl
          right_inv _ := Subrepresentation.ext rfl
          map_rel_iff' := Iff.rfl }
      have _ := hss0
      exact (OrderIso.complementedLattice_iff iso).mp inferInstance
  let prodRep := (((Representation.charTwist (χ 0) triv).prod
      (Representation.charTwist (χ 1) triv)).prod
    ((Representation.charTwist (χ 2) triv).prod (Representation.charTwist (χ 3) triv)))
  have hss_prod : prodRep.IsSemisimpleRepresentation :=
    ((htwist (χ 0)).prod (htwist (χ 1))).prod ((htwist (χ 2)).prod (htwist (χ 3)))
  let linEq : ((F × F) × (F × F)) ≃ₗ[F] (Fin 4 → F) :=
    { toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
      map_add' p q := by ext k; fin_cases k <;> simp
      map_smul' r p := by ext k; fin_cases k <;> simp
      invFun v := ((v 0, v 1), (v 2, v 3))
      left_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
      right_inv v := by ext k; fin_cases k <;> rfl }
  let repEq : prodRep.Equiv (spinorGL4Rep (diagGL4Hom χ)) :=
    Representation.Equiv.mk linEq fun g ↦ LinearMap.ext fun p ↦ funext fun k ↦ by
      fin_cases k <;>
        simp [linEq, prodRep, triv, spinorGL4Rep_apply, coe_diagGL4Hom, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four]
  exact repEq.isSemisimpleRepresentation_iff.mp hss_prod

/-- Canonical $\mathrm{GL}_4$ Hodge--Tate weight tuple `(2m + 2, 2m + 1, 1, 0)` attached to the
regular cohomological Siegel weight `(2m + 2, 3)`. -/
@[expose]
def regularSpinorHodgeWeights (m : ℕ) : Fin 4 → ℤ :=
  siegelWeights (2 * (m : ℤ) + 2) 3

/-- Explicit coordinate evaluations of `regularSpinorHodgeWeights m`. -/
@[simp]
theorem regularSpinorHodgeWeights_apply (m : ℕ) :
    regularSpinorHodgeWeights m 0 = 2 * (m : ℤ) + 2 ∧
      regularSpinorHodgeWeights m 1 = 2 * (m : ℤ) + 1 ∧
      regularSpinorHodgeWeights m 2 = 1 ∧
      regularSpinorHodgeWeights m 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((2 * m + 2 : ℤ) + 3 - 3) = 2 * (m : ℤ) + 2; omega
  · change ((2 * m + 2 : ℤ) - 1) = 2 * (m : ℤ) + 1; omega
  · change (3 : ℤ) - 2 = 1; omega
  · rfl

/-- For every half-weight parameter `1 ≤ m`, `(2m + 2, 3)` is regular cohomological, induces
strictly descending symplectically self-dual Hodge--Tate weights `(2m + 2, 2m + 1, 1, 0)`, and has
motivic weight equal to `siegelMotivicWeight m = 2m + 2`. -/
theorem regularSpinorHodgeWeights_properties {m : ℕ} (hm : 1 ≤ m) :
    IsSiegelRegular (2 * (m : ℤ) + 2) 3 ∧
      IsStrictlyDesc (regularSpinorHodgeWeights m) ∧
      IsSymplecticWeight (regularSpinorHodgeWeights m) ∧
      regularSpinorHodgeWeights m 0 + regularSpinorHodgeWeights m 3 =
        (siegelMotivicWeight m : ℤ) := by
  have hreg : IsSiegelRegular (2 * (m : ℤ) + 2) 3 := ⟨le_rfl, by omega⟩
  refine ⟨hreg, isStrictlyDesc_of_siegelRegular hreg,
    isSymplecticWeight_siegelWeights (2 * (m : ℤ) + 2) 3, ?_⟩
  rcases regularSpinorHodgeWeights_apply m with ⟨h0, _, _, h3⟩
  rw [h0, h3, siegelMotivicWeight_eq]; omega

/-- Exact identity connecting `SpinorGl4Transfr.spinorPoly` and
`SpinorHeckeQuartic.spinorInvLFactor`. -/
theorem spinorPoly_eq_spinorInvLFactor {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorPoly a b c = spinorInvLFactor (spinorTrace a b c) (spinorQuad a b c) c.val := by
  rw [spinorPoly_hecke_expansion]; rfl

/-- Exact degree-$4$ reflection identity linking `spinorInvLFactor` and
`spinorHeckePolySimilitude`. -/
theorem spinorInvLFactor_eq_reflect_spinorHeckePolySimilitude {R : Type*} [CommRing R]
    (a b ν : R) :
    spinorInvLFactor a b ν = (spinorHeckePolySimilitude a b ν).reflect 4 := by
  have hdeg := natDegree_spinorHeckePolySimilitude_le a b ν
  ext k
  rcases le_or_gt k 4 with hk | hk
  · rw [coeff_reflect, Polynomial.revAt_le hk, coeff_spinorInvLFactor,
      coeff_spinorHeckePolySimilitude]
    interval_cases k <;> rfl
  · rw [coeff_spinorInvLFactor, Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_reflect_le.trans (max_le le_rfl hdeg)).trans_lt hk)]
    match k, hk with
    | _ + 5, _ => rfl

/-- Reflection identity in the reverse direction: reflecting `spinorInvLFactor` recovers
`spinorHeckePolySimilitude`. -/
theorem reflect_spinorInvLFactor_eq_spinorHeckePolySimilitude {R : Type*} [CommRing R]
    (a b ν : R) :
    (spinorInvLFactor a b ν).reflect 4 = spinorHeckePolySimilitude a b ν := by
  rw [spinorInvLFactor_eq_reflect_spinorHeckePolySimilitude, Polynomial.reflect_reflect]

/-- Functoriality of `spinorInvLFactor` under any ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_spinorInvLFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b ν : R) :
    (spinorInvLFactor a b ν).map f = spinorInvLFactor (f a) (f b) (f ν) := by
  change (1 - C a * X + C b * X ^ 2 - C (ν * a) * X ^ 3 + C (ν ^ 2) * X ^ 4).map f =
    1 - C (f a) * X + C (f b) * X ^ 2 - C (f ν * f a) * X ^ 3 + C (f ν ^ 2) * X ^ 4
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_mul, map_pow]

/-- Over any commutative ring `R`, the reversed characteristic polynomial `M.charpolyRev` of a
`4 × 4` matrix equals `M.charpoly.reflect 4`. -/
theorem charpolyRev_eq_reflect_charpoly_fin4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpolyRev = M.charpoly.reflect 4 := by
  have hrev := LinearMap.projectiveCharpolyRev_eq_reverse_charpoly (Matrix.toLin' M)
  have hmatRev : (Matrix.toLin' M).projectiveCharpolyRev = M.charpolyRev := by
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun R (Fin 4)),
      ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  have hmatChar : (Matrix.toLin' M).charpoly = M.charpoly := by
    rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun R (Fin 4)),
      ← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  rw [hmatRev, hmatChar] at hrev
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [hrev, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **Universal reversed spinor polynomial for `GSp_4(R)`**: every `4 × 4` symplectic similitude
matrix `M` with multiplier `ν` over any commutative ring `R` satisfies
`M.charpolyRev = spinorInvLFactor M.trace (exteriorTrace2 M) ν`. -/
theorem charpolyRev_eq_spinorInvLFactor_of_symplectic {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : R} (hM : IsSymplecticSimilitude4 M ν) :
    M.charpolyRev = spinorInvLFactor M.trace (exteriorTrace2 M) ν := by
  rw [charpolyRev_eq_reflect_charpoly_fin4, charpoly_of_isSymplecticSimilitude4 hM,
    ← spinorInvLFactor_eq_reflect_spinorHeckePolySimilitude]

/-- Every dual spinor torus parameter `p : SpinorParam R` has diagonal matrix `p.toMatrix`
satisfying `IsSymplecticSimilitude4`, whose `charpolyRev` equals `p.eulerPoly` and whose `charpoly`
equals `spinorHeckePolySimilitude`. -/
theorem charpoly_and_charpolyRev_spinorDiag {R : Type*} [CommRing R] (p : SpinorParam R) :
    IsSymplecticSimilitude4 p.toMatrix p.similitude.val ∧
      p.toMatrix.charpolyRev = p.eulerPoly ∧
      p.toMatrix.charpoly =
        spinorHeckePolySimilitude (spinorTrace p.alpha p.beta p.similitude)
          (spinorQuad p.alpha p.beta p.similitude) p.similitude.val := by
  have hform : symplecticForm4 R = symplecticJ4 R := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsymp : IsSymplecticSimilitude4 p.toMatrix p.similitude.val := by
    change p.toMatrix.transpose * symplecticJ4 R * p.toMatrix = p.similitude.val • symplecticJ4 R
    rw [← hform]
    exact isSymplecticSimilitude_spinorDiag p.alpha p.beta p.similitude
  have hrev : p.toMatrix.charpolyRev = p.eulerPoly := by
    change ((1 : Matrix (Fin 4) (Fin 4) R[X]) -
      (X : R[X]) • p.toMatrix.map (C : R →+* R[X])).det = p.eulerPoly
    exact det_char_spinorDiag p.alpha p.beta p.similitude
  have hchar : p.toMatrix.charpoly =
      spinorHeckePolySimilitude (spinorTrace p.alpha p.beta p.similitude)
        (spinorQuad p.alpha p.beta p.similitude) p.similitude.val := by
    have h1 := charpoly_of_isSymplecticSimilitude4 hsymp
    have h2 := charpolyRev_eq_spinorInvLFactor_of_symplectic hsymp
    have heul : p.eulerPoly = spinorPoly p.alpha p.beta p.similitude := rfl
    have hinv : spinorInvLFactor p.toMatrix.trace (exteriorTrace2 p.toMatrix) p.similitude.val =
        spinorInvLFactor (spinorTrace p.alpha p.beta p.similitude)
          (spinorQuad p.alpha p.beta p.similitude) p.similitude.val := by
      rw [← h2, hrev, heul, spinorPoly_eq_spinorInvLFactor]
    have href := congrArg (Polynomial.reflect 4) hinv
    rw [reflect_spinorInvLFactor_eq_spinorHeckePolySimilitude,
      reflect_spinorInvLFactor_eq_spinorHeckePolySimilitude] at href
    exact h1.trans href
  exact ⟨hsymp, hrev, hchar⟩

/-- Every `GSp_4(R)` group representation `(ρ, ν)` induces simultaneously an
`EichlerShimuraQuartic.SymplecticPseudoRep4` and a `ChenevierCharPoly.CharPolyPreLaw 4` whose
polynomials agree pointwise with `spinorHeckePolySimilitude` and `spinorInvLFactor`. -/
theorem symplectic_gsp4_induces_pseudorep_and_charPolyLaw {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* GL (Fin 4) R) (ν : G →* Rˣ)
    (hsymp : ∀ g : G, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) R) (ν g : R)) :
    let P4 := SymplecticPseudoRep4.ofGSp4Rep ρ ν hsymp
    let D := ofMatrixRep ((Units.coeHom (Matrix (Fin 4) (Fin 4) R)).comp ρ)
    (∀ g : G, D.charPoly g = P4.charpoly g) ∧
      (∀ g : G, (ρ g : Matrix (Fin 4) (Fin 4) R).charpolyRev =
        spinorInvLFactor (P4.trace1 g) (P4.trace2 g) (ν g : R)) ∧
      (∀ g : G, D.traceOf g = P4.trace1 g) ∧
      (∀ g : G, D.detOf g = (ν g : R) ^ 2) := by
  dsimp only
  let ρm : G →* Matrix (Fin 4) (Fin 4) R := (Units.coeHom (Matrix (Fin 4) (Fin 4) R)).comp ρ
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · change (ρ g : Matrix (Fin 4) (Fin 4) R).charpoly = _
    rw [SymplecticPseudoRep4.charpoly_ofGSp4Rep]
  · exact charpolyRev_eq_spinorInvLFactor_of_symplectic (hsymp g)
  · exact traceOf_ofMatrixRep ρm g
  · rw [detOf_ofMatrixRep ρm g]
    exact det_of_isSymplecticSimilitude4 (hsymp g)

/-- **Strong Spinor Transfer Rigidity at Regular Weight `(2m + 2, 3)`**: for `1 ≤ m`, any
`SpinorLift` of weight `(2m + 2, 3)` is cohomologically regular with strictly descending symplectic
Hodge--Tate weights `(2m + 2, 2m + 1, 1, 0)`, motivic weight `2m + 2`, exterior-square trivial
factor `(1 - X)`, and global-to-local `W(GSp_4)`-orbit rigidity at every place with nonzero spinor
trace. -/
theorem regular_spinorLift_transfer_rigidity {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 1 ≤ m) {L₁ L₂ : SpinorLift R}
    (hw₁ : L₁.firstWeight = 2 * (m : ℤ) + 2 ∧ L₁.secondWeight = 3)
    (heq : TransferEquiv L₁ L₂) {v : ℕ}
    (htr : spinorTrace (L₁.localParam v).alpha (L₁.localParam v).beta
      (L₁.localParam v).similitude ≠ 0) :
    IsRegularLift L₁ ∧
      L₁.hodge = regularSpinorHodgeWeights m ∧
      L₁.motivicWeight = (siegelMotivicWeight m : ℤ) ∧
      (1 - X) ∣ L₁.localExtPoly v ∧
      L₂.firstWeight = 2 * (m : ℤ) + 2 ∧ L₂.secondWeight = 3 ∧
      SpinorWeylOrbit (L₁.localParam v) (L₂.localParam v) := by
  have hreg : IsRegularLift L₁ := by
    change IsSiegelRegular L₁.firstWeight L₁.secondWeight
    rw [hw₁.1, hw₁.2]
    exact (regularSpinorHodgeWeights_properties hm).1
  have hhodge : L₁.hodge = regularSpinorHodgeWeights m := by
    change siegelWeights L₁.firstWeight L₁.secondWeight = siegelWeights (2 * (m : ℤ) + 2) 3
    rw [hw₁.1, hw₁.2]
  have hmw : L₁.motivicWeight = (siegelMotivicWeight m : ℤ) := by
    change L₁.firstWeight + L₁.secondWeight - 3 = (siegelMotivicWeight m : ℤ)
    rw [hw₁.1, hw₁.2, siegelMotivicWeight_eq]; omega
  obtain ⟨hf, hs, _, horb⟩ := transferEquiv_rigidity heq htr
  exact ⟨hreg, hhodge, hmw, (hreg.structural_properties v).2.2.1,
    hf.symm.trans hw₁.1, hs.symm.trans hw₁.2, horb⟩

end SpinorTransferBridge

/-! ### 2. Profinite Chebotarev Density on $G_{\mathbb{Q}}$ at Unramified Siegel Primes -/

section ProfiniteChebotarevRat

private lemma ratRingOfIntegersEquiv_natCast (n : ℕ) :
    Rat.ringOfIntegersEquiv (n : 𝓞 ℚ) = (n : ℤ) :=
  map_natCast Rat.ringOfIntegersEquiv n

private lemma mem_span_ratInt_iff (q : ℕ) (x : 𝓞 ℚ) :
    x ∈ Ideal.span {(q : 𝓞 ℚ)} ↔ (q : ℤ) ∣ Rat.ringOfIntegersEquiv x := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Rat.ringOfIntegersEquiv y, ?_⟩
    have h := congrArg Rat.ringOfIntegersEquiv hy
    rwa [map_mul, ratRingOfIntegersEquiv_natCast] at h
  · rintro ⟨z, hz⟩
    refine ⟨Rat.ringOfIntegersEquiv.symm z, ?_⟩
    apply Rat.ringOfIntegersEquiv.injective
    rw [map_mul, ratRingOfIntegersEquiv_natCast, RingEquiv.apply_symm_apply]
    exact hz

/-- Canonical height-one prime ideal `⟨q⟩` of `𝓞 ℚ` attached to a rational prime `q : ℕ`. -/
@[expose]
def ratHeightOnePrime (q : ℕ) (hq : q.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(q : 𝓞 ℚ)}
  isPrime := by
    have hpZ : (Ideal.span {(q : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hq)
    have hmap : Ideal.span {(q : 𝓞 ℚ)} =
        (Ideal.span {(q : ℤ)}).comap Rat.ringOfIntegersEquiv.toRingHom := by
      ext x
      rw [Ideal.mem_comap, mem_span_ratInt_iff, Ideal.mem_span_singleton]
      rfl
    rw [hmap]
    exact hpZ.comap _
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hq.ne_zero

/-- Divisibility characterization of membership in `ratHeightOnePrime q hq`. -/
theorem ratHeightOnePrime_mem_iff {q : ℕ} (hq : q.Prime) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ (ratHeightOnePrime q hq).asIdeal ↔ q ∣ n := by
  change (n : 𝓞 ℚ) ∈ Ideal.span {(q : 𝓞 ℚ)} ↔ q ∣ n
  rw [mem_span_ratInt_iff, ratRingOfIntegersEquiv_natCast, Int.natCast_dvd_natCast]

/-- Residue cardinality `Nat.card (𝓞 ℚ ⧸ (ratHeightOnePrime q hq).asIdeal) = q`. -/
@[simp]
theorem natCard_quot_ratHeightOnePrime {q : ℕ} (hq : q.Prime) :
    Nat.card (𝓞 ℚ ⧸ (ratHeightOnePrime q hq).asIdeal) = q := by
  have hker : RingHom.ker ((Int.castRingHom (ZMod q)).comp Rat.ringOfIntegersEquiv.toRingHom) =
      (ratHeightOnePrime q hq).asIdeal := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_span_ratInt_iff q x).symm
  have hsurj : Function.Surjective
      ((Int.castRingHom (ZMod q)).comp Rat.ringOfIntegersEquiv.toRingHom) :=
    (ZMod.intCast_surjective (n := q)).comp Rat.ringOfIntegersEquiv.surjective
  let e : (𝓞 ℚ ⧸ (ratHeightOnePrime q hq).asIdeal) ≃+* ZMod q :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have _ : NeZero q := ⟨hq.ne_zero⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- Every height-one prime `w : HeightOneSpectrum (𝓞 ℚ)` equals `ratHeightOnePrime q hq` for a
unique rational prime `q`. -/
theorem exists_ratHeightOnePrime_eq (w : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ (q : ℕ) (hq : q.Prime), w = ratHeightOnePrime q hq := by
  let I : Ideal ℤ := Ideal.map Rat.ringOfIntegersEquiv.toRingHom w.asIdeal
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  have hI_ne : I ≠ ⊥ := fun h0 ↦ w.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
    have hxI : Rat.ringOfIntegersEquiv x ∈ I := Ideal.mem_map_of_mem _ hx
    rw [h0, Ideal.mem_bot] at hxI
    exact Ideal.mem_bot.mpr (Rat.ringOfIntegersEquiv.injective (hxI.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
  have ha0 : a ≠ 0 := fun h0 ↦ hI_ne (by rw [ha, h0, Ideal.span_singleton_eq_bot])
  have hspan : Ideal.span {a} = I := ha.symm
  have ha_prime : Prime a := (Ideal.span_singleton_prime ha0).mp (hspan ▸ hI_prime)
  have hq : a.natAbs.Prime := Int.prime_iff_natAbs_prime.mp ha_prime
  refine ⟨a.natAbs, hq, HeightOneSpectrum.ext ?_⟩
  ext x
  have hiff : x ∈ w.asIdeal ↔ Rat.ringOfIntegersEquiv x ∈ I :=
    ⟨fun hx ↦ Ideal.mem_map_of_mem _ hx, fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _
        Rat.ringOfIntegersEquiv.surjective).mp hx
      exact Rat.ringOfIntegersEquiv.injective hyx ▸ hy⟩
  rw [hiff, ha, Ideal.mem_span_singleton]
  change a ∣ Rat.ringOfIntegersEquiv x ↔ x ∈ Ideal.span {(a.natAbs : 𝓞 ℚ)}
  rw [mem_span_ratInt_iff, Int.natAbs_dvd]

/-- Uniqueness of the rational prime generating `ratHeightOnePrime`. -/
theorem ratHeightOnePrime_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : ratHeightOnePrime p hp = ratHeightOnePrime q hq) : p = q := by
  have hcard := congrArg (fun w : HeightOneSpectrum (𝓞 ℚ) ↦ Nat.card (𝓞 ℚ ⧸ w.asIdeal)) heq
  simpa only [natCard_quot_ratHeightOnePrime] using hcard

private lemma nonempty_iInter_of_fip {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : ι → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hfip : ∀ t : Finset ι, (⋂ i ∈ t, C i).Nonempty) :
    (⋂ i, C i).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : (Set.univ : Set X) ⊆ ⋃ i, (C i)ᶜ := by
    rw [← Set.compl_iInter, hemp, Set.compl_empty]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (C i)ᶜ)
    (fun i ↦ (hclosed i).isOpen_compl) hcov
  obtain ⟨x, hx⟩ := hfip t
  obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact hxi (Set.mem_iInter₂.mp hx i hit)

private lemma isClosed_of_right_inv_open_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (S : Set G)
    (hS : ∀ (g h : G), h ∈ H → (g * h ∈ S ↔ g ∈ S)) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(g * ·) '' (H : Set G), ?_, (Homeomorph.mulLeft g).isOpenMap _ hH,
    ⟨1, H.one_mem, mul_one g⟩⟩
  rintro _ ⟨h, hh, rfl⟩ hgS
  exact hg ((hS g h hh).mp hgS)

private def intMapRat (M : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    𝓞 M →+* 𝓞 (AlgebraicClosure ℚ) where
  toFun x := ⟨(x : M), IsIntegral.map M.val x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma mem_ringOfIntegers_of_mem_rat (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    {z : AlgebraicClosure ℚ} (hz : IsIntegral ℤ z) (hzM : z ∈ M) :
    (⟨z, hzM⟩ : M) ∈ integralClosure ℤ M := by
  rw [mem_integralClosure_iff]
  obtain ⟨p, hp_mon, hp_eval⟩ := hz
  refine ⟨p, hp_mon, Subtype.ext ?_⟩
  have hhom := Polynomial.hom_eval₂ p (algebraMap ℤ M) M.val.toRingHom ⟨z, hzM⟩
  change M.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ M) ⟨z, hzM⟩ p) = 0
  have halg : M.val.toRingHom.comp (algebraMap ℤ M) = algebraMap ℤ (AlgebraicClosure ℚ) :=
    RingHom.ext fun n ↦ map_intCast M.val.toRingHom n
  rw [hhom, halg]
  exact hp_eval

private lemma intMapRat_comp_algebraMap (M : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (intMapRat M).comp (algebraMap (𝓞 ℚ) (𝓞 M)) = algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) := by
  ext x; exact M.val.commutes (x : ℚ)

private lemma smul_intMapRat (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [Normal ℚ M] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : 𝓞 M) :
    σ • intMapRat M x = intMapRat M ((σ.restrictNormal M) • x) :=
  Subtype.ext (AlgEquiv.restrictNormal_commutes σ M (x : M)).symm

private lemma isIntegral_intMapRat (M : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    let _ : Algebra (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) := (intMapRat M).toAlgebra
    Algebra.IsIntegral (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) := by
  let _ : Algebra (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) := (intMapRat M).toAlgebra
  have _ : IsScalarTower ℤ (𝓞 M) (𝓞 (AlgebraicClosure ℚ)) :=
    IsScalarTower.of_algebraMap_eq fun z ↦ Subtype.ext (by simp)
  exact ⟨fun y ↦ IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral y)⟩

private lemma comap_intMapRat_liesOver_and_ne_bot (M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ M] (w : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [hQw : Q.LiesOver w.asIdeal] :
    (Q.comap (intMapRat M)).LiesOver w.asIdeal ∧ Q.comap (intMapRat M) ≠ ⊥ := by
  have hQM_lies : (Q.comap (intMapRat M)).LiesOver w.asIdeal := by
    refine ⟨?_⟩
    rw [hQw.over]; ext x
    change intMapRat M (algebraMap (𝓞 ℚ) (𝓞 M) x) ∈ Q ↔
      algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) x ∈ Q
    rw [← RingHom.comp_apply, intMapRat_comp_algebraMap]
  refine ⟨hQM_lies, fun hbot ↦ ?_⟩
  let _ : NumberField M :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨u, huw, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hmem : algebraMap (𝓞 ℚ) (𝓞 M) u ∈ Q.comap (intMapRat M) := by
    rw [hQM_lies.over] at huw; exact huw
  rw [hbot, Ideal.mem_bot] at hmem
  exact hu0 ((FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 M)) (hmem.trans (map_zero _).symm))

private lemma algEquiv_eq_of_ringOfIntegers_eq_rat {L : Type*} [Field L] [NumberField L]
    [Algebra ℚ L] {σ₁ σ₂ : L ≃ₐ[ℚ] L} (h : ∀ x : 𝓞 L, σ₁ • x = σ₂ • x) : σ₁ = σ₂ := by
  ext y
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) y
  dsimp only at hab
  have hb0 : algebraMap (𝓞 L) L b.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have h_coe : ∀ x : 𝓞 L, σ₁ (algebraMap (𝓞 L) L x) = σ₂ (algebraMap (𝓞 L) L x) :=
    fun x ↦ congrArg (algebraMap (𝓞 L) L) (h x)
  have hmul : σ₁ y * σ₂ (algebraMap (𝓞 L) L b.1) = σ₂ y * σ₂ (algebraMap (𝓞 L) L b.1) := by
    rw [← h_coe b.1, ← map_mul, hab, h_coe a, ← hab, map_mul, h_coe b.1]
  exact mul_right_cancel₀ ((map_ne_zero_iff σ₂ σ₂.injective).mpr hb0) hmul

private lemma exists_lift_isArithFrobAt_rat (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] [Normal ℚ L] (w : HeightOneSpectrum (𝓞 ℚ))
    (hur : let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional :=
        inferInstance }
      ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver w.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) P)
    (Q_L : Ideal (𝓞 L)) [Q_L.IsPrime] [Q_L.LiesOver w.asIdeal]
    (τ₀ : L ≃ₐ[ℚ] L) (hτ₀ : IsArithFrobAt (𝓞 ℚ) τ₀ Q_L) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (_ : Q.IsPrime) (_ : Q.LiesOver w.asIdeal)
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q ∧
      σ.restrictNormal L = τ₀ := by
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _ : Algebra (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) := (intMapRat L).toAlgebra
  have _ : Algebra.IsIntegral (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) := isIntegral_intMapRat L
  have hbot_le : Ideal.under (𝓞 L) (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ))) ≤ Q_L := fun z hz ↦ by
    change intMapRat L z = 0 at hz
    have hz0 : z = 0 := Subtype.ext (Subtype.ext (congrArg
      (fun u : 𝓞 (AlgebraicClosure ℚ) ↦ (u : AlgebraicClosure ℚ)) hz))
    exact hz0 ▸ Q_L.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under_L⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q_L (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ))) hbot_le
  have hQ_lies_w : Q.LiesOver w.asIdeal := by
    refine ⟨?_⟩
    have hwL : w.asIdeal = Ideal.under (𝓞 ℚ) Q_L := Ideal.LiesOver.over (P := Q_L) (p := w.asIdeal)
    rw [hwL, ← hQ_under_L]; ext x
    change intMapRat L (algebraMap (𝓞 ℚ) (𝓞 L) x) ∈ Q ↔
      algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) x ∈ Q
    rw [← RingHom.comp_apply, intMapRat_comp_algebraMap]
  let q := Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q)
  let C : 𝓞 (AlgebraicClosure ℚ) → Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    fun x ↦ { σ | σ.restrictNormal L = τ₀ ∧ σ • x - x ^ q ∈ Q }
  have hC_closed : ∀ x, IsClosed (C x) := fun x ↦ by
    have hx_int : IsIntegral ℚ (x : AlgebraicClosure ℚ) :=
      (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure ℚ)).isIntegral
    let Ax := IntermediateField.adjoin ℚ ({(x : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ))
    have _ : Finite ({(x : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)) :=
      Set.finite_singleton _
    have _ : FiniteDimensional ℚ Ax :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ hx_int
    let Ex : IntermediateField ℚ (AlgebraicClosure ℚ) := L ⊔ Ax
    have _ : FiniteDimensional ℚ Ex := IntermediateField.finiteDimensional_sup L Ax
    let _ : TopologicalSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
      krullTopology ℚ (AlgebraicClosure ℚ)
    refine isClosed_of_right_inv_open_subgroup Ex.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen Ex) (C x) fun g h hh ↦ ?_
    have hhL : AlgEquiv.restrictNormalHom L h = 1 := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes h L y).trans (hh ⟨y.1, (le_sup_left : L ≤ Ex) y.2⟩)
    have hhx : h • x = x := Subtype.ext (hh ⟨(x : AlgebraicClosure ℚ),
      (le_sup_right : Ax ≤ Ex) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))⟩)
    have hmul_L : (g * h).restrictNormal L = g.restrictNormal L := by
      change (AlgEquiv.restrictNormalHom L) (g * h) = (AlgEquiv.restrictNormalHom L) g
      rw [map_mul, hhL, mul_one]
    change ((g * h).restrictNormal L = τ₀ ∧ (g * h) • x - x ^ q ∈ Q) ↔
      (g.restrictNormal L = τ₀ ∧ g • x - x ^ q ∈ Q)
    rw [hmul_L, mul_smul, hhx]
  have hC_fip : ∀ t : Finset (𝓞 (AlgebraicClosure ℚ)), (⋂ x ∈ t, C x).Nonempty := fun t ↦ by
    let St : Set (AlgebraicClosure ℚ) :=
      (fun x : 𝓞 (AlgebraicClosure ℚ) ↦ (x : AlgebraicClosure ℚ)) '' (t : Set _)
    have _ : Finite St := Set.Finite.to_subtype (t.finite_toSet.image _)
    have _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ St) :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let Et : IntermediateField ℚ (AlgebraicClosure ℚ) := L ⊔ IntermediateField.adjoin ℚ St
    have _ : FiniteDimensional ℚ Et := IntermediateField.finiteDimensional_sup L _
    let M := IntermediateField.normalClosure ℚ Et (AlgebraicClosure ℚ)
    have _ : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ Et (AlgebraicClosure ℚ)
    have _ : Normal ℚ M := normalClosure.normal ℚ Et (AlgebraicClosure ℚ)
    let _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    have _ : IsGalois ℚ M := IsGalois.mk
    have hLM : L ≤ M := (le_sup_left : L ≤ Et).trans (IntermediateField.le_normalClosure Et)
    let Q_M : Ideal (𝓞 M) := Q.comap (intMapRat M)
    have _ : Q_M.IsPrime := hQ_prime.comap (intMapRat M)
    obtain ⟨hQM_lies_w, hQM_ne_bot⟩ := comap_intMapRat_liesOver_and_ne_bot M w Q
    obtain ⟨σ_M, hσ_M⟩ := NumberField.exists_isArithFrobAt ℚ Q_M hQM_ne_bot
    let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
      AlgEquiv.liftNormal σ_M (AlgebraicClosure ℚ)
    have hσ_restrict_M : σ.restrictNormal M = σ_M := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes σ M y).trans
        (AlgEquiv.liftNormal_commutes σ_M (AlgebraicClosure ℚ) y)
    have hσ_frob_M : ∀ x : 𝓞 M, σ_M • x - x ^ q ∈ Q_M := fun x ↦ by
      have hcard_eq : Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q_M) = q := by
        dsimp only [q]; rw [← hQM_lies_w.over, ← hQ_lies_w.over]
      rw [← hcard_eq]; exact hσ_M x
    have hσ_restrict_L : σ.restrictNormal L = τ₀ := by
      have hfrob_L : IsArithFrobAt (𝓞 ℚ) (σ.restrictNormal L) Q_L := fun x ↦ by
        let xM : 𝓞 M := ⟨⟨(x : L), hLM (x : L).2⟩,
          mem_ringOfIntegers_of_mem_rat M (IsIntegral.map L.val x.2) (hLM (x : L).2)⟩
        have hmemM : intMapRat M (σ_M • xM - xM ^ q) ∈ Q := hσ_frob_M xM
        have hcardL : Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q_L) = q := by
          dsimp only [q]; rw [← Ideal.LiesOver.over (P := Q_L) (p := w.asIdeal), ← hQ_lies_w.over]
        have hint : intMapRat L ((σ.restrictNormal L) • x -
            x ^ Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q_L)) = intMapRat M (σ_M • xM - xM ^ q) := by
          have hxLM : intMapRat L x = intMapRat M xM := rfl
          rw [hcardL, map_sub, map_pow, map_sub, map_pow, ← hσ_restrict_M, ← smul_intMapRat L,
            ← smul_intMapRat M, hxLM]
        have hmemQL : ((σ.restrictNormal L) • x -
            x ^ Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q_L)) ∈ Ideal.under (𝓞 L) Q := by
          change intMapRat L _ ∈ Q; rw [hint]; exact hmemM
        rwa [hQ_under_L] at hmemQL
      have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q_L := hur Q_L
      have h_alg := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hfrob_L hτ₀
        (fun z hz ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hz (h0 ▸ Q_L.zero_mem))
      exact algEquiv_eq_of_ringOfIntegers_eq_rat fun x ↦ DFunLike.congr_fun h_alg x
    refine ⟨σ, Set.mem_iInter₂.mpr fun x hxt ↦ ⟨hσ_restrict_L, ?_⟩⟩
    have hxM : (x : AlgebraicClosure ℚ) ∈ M := IntermediateField.le_normalClosure Et
      ((le_sup_right : IntermediateField.adjoin ℚ St ≤ Et)
        (IntermediateField.subset_adjoin ℚ St ⟨x, hxt, rfl⟩))
    let xM : 𝓞 M := ⟨⟨(x : AlgebraicClosure ℚ), hxM⟩, mem_ringOfIntegers_of_mem_rat M x.2 hxM⟩
    have hmemM : intMapRat M (σ_M • xM - xM ^ q) ∈ Q := hσ_frob_M xM
    have hx_eq : intMapRat M xM = x := rfl
    rw [map_sub, map_pow, ← hσ_restrict_M, ← smul_intMapRat M, hx_eq] at hmemM
    exact hmemM
  let _ : TopologicalSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    krullTopology ℚ (AlgebraicClosure ℚ)
  have _ : IsGalois ℚ (AlgebraicClosure ℚ) := ⟨⟩
  obtain ⟨σ, hσ⟩ := nonempty_iInter_of_fip C hC_closed hC_fip
  exact ⟨Q, hQ_prime, hQ_lies_w, σ, fun x ↦ (Set.mem_iInter.mp hσ x).2,
    (Set.mem_iInter.mp hσ 0).1⟩

/-- **Existence of Arithmetic Frobenius in $G_{\mathbb{Q}}$**: for every height-one prime $w$ of
$\mathcal{O}_{\mathbb{Q}}$, there exist a prime ideal $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$
lying over $w$ and an arithmetic Frobenius automorphism $\sigma \in G_{\mathbb{Q}}$ at $Q$. -/
theorem exists_arithFrob_rat (w : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (_ : Q.IsPrime) (_ : Q.LiesOver w.asIdeal)
      (σ : Field.absoluteGaloisGroup ℚ),
      IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q := by
  have _ : Algebra.IsIntegral (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) := by
    have _ : IsScalarTower ℤ (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) :=
      IsScalarTower.of_algebraMap_eq fun z ↦ Subtype.ext (by simp)
    exact ⟨fun y ↦ IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral y)⟩
  have hbot_le : Ideal.under (𝓞 ℚ) (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ))) ≤ w.asIdeal :=
    fun z hz ↦ by
      have hz0 := (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)))
        ((Ideal.mem_bot.mp hz).trans (map_zero _).symm)
      exact hz0 ▸ w.asIdeal.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
      (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ))) hbot_le
  have hQ_lies : Q.LiesOver w.asIdeal := ⟨hQ_under.symm⟩
  let q := Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q)
  let C : 𝓞 (AlgebraicClosure ℚ) → Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    fun x ↦ { σ | σ • x - x ^ q ∈ Q }
  let _ : TopologicalSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    krullTopology ℚ (AlgebraicClosure ℚ)
  have _ : IsGalois ℚ (AlgebraicClosure ℚ) := ⟨⟩
  have hC_closed : ∀ x, IsClosed (C x) := fun x ↦ by
    let Ax := IntermediateField.adjoin ℚ ({(x : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ))
    have _ : Finite ({(x : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)) :=
      Set.finite_singleton _
    have _ : FiniteDimensional ℚ Ax := IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    refine isClosed_of_right_inv_open_subgroup Ax.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen Ax) (C x) fun g h hh ↦ ?_
    have hhx : h • x = x := Subtype.ext (hh ⟨(x : AlgebraicClosure ℚ),
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩)
    change ((g * h) • x - x ^ q ∈ Q) ↔ (g • x - x ^ q ∈ Q); rw [mul_smul, hhx]
  have hC_fip : ∀ t : Finset (𝓞 (AlgebraicClosure ℚ)), (⋂ x ∈ t, C x).Nonempty := fun t ↦ by
    let St : Set (AlgebraicClosure ℚ) :=
      (fun x : 𝓞 (AlgebraicClosure ℚ) ↦ (x : AlgebraicClosure ℚ)) '' (t : Set _)
    have _ : Finite St := Set.Finite.to_subtype (t.finite_toSet.image _)
    have _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ St) :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let M := IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ St) (AlgebraicClosure ℚ)
    have _ : FiniteDimensional ℚ M :=
      normalClosure.is_finiteDimensional ℚ (IntermediateField.adjoin ℚ St) (AlgebraicClosure ℚ)
    have _ : Normal ℚ M :=
      normalClosure.normal ℚ (IntermediateField.adjoin ℚ St) (AlgebraicClosure ℚ)
    let _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    have _ : IsGalois ℚ M := IsGalois.mk
    let Q_M : Ideal (𝓞 M) := Q.comap (intMapRat M)
    have _ : Q_M.IsPrime := hQ_prime.comap (intMapRat M)
    obtain ⟨hQM_lies_w, hQM_ne_bot⟩ := comap_intMapRat_liesOver_and_ne_bot M w Q
    obtain ⟨σ_M, hσ_M⟩ := NumberField.exists_isArithFrobAt ℚ Q_M hQM_ne_bot
    let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
      AlgEquiv.liftNormal σ_M (AlgebraicClosure ℚ)
    have hσ_restrict_M : σ.restrictNormal M = σ_M := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes σ M y).trans
        (AlgEquiv.liftNormal_commutes σ_M (AlgebraicClosure ℚ) y)
    refine ⟨σ, Set.mem_iInter₂.mpr fun x hxt ↦ ?_⟩
    have hxM : (x : AlgebraicClosure ℚ) ∈ M :=
      IntermediateField.le_normalClosure (IntermediateField.adjoin ℚ St)
        (IntermediateField.subset_adjoin ℚ St ⟨x, hxt, rfl⟩)
    let xM : 𝓞 M := ⟨⟨(x : AlgebraicClosure ℚ), hxM⟩, mem_ringOfIntegers_of_mem_rat M x.2 hxM⟩
    have hcard_eq : Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q_M) = q := by
      dsimp only [q]; rw [← hQM_lies_w.over, ← hQ_lies.over]
    have hmemM : intMapRat M (σ_M • xM - xM ^ q) ∈ Q := hcard_eq ▸ hσ_M xM
    rw [map_sub, map_pow, ← hσ_restrict_M, ← smul_intMapRat M] at hmemM
    exact hmemM
  obtain ⟨σ, hσ⟩ := nonempty_iInter_of_fip C hC_closed hC_fip
  exact ⟨Q, hQ_prime, hQ_lies, σ, fun x ↦ Set.mem_iInter.mp hσ x⟩

/-- Canonical selector picking a prime `Q` above `w` and an arithmetic Frobenius `σ ∈ G_ℚ` at `Q`.
-/
@[expose]
def ratArithFrobSelector (w : HeightOneSpectrum (𝓞 ℚ)) :
    { p : Ideal (𝓞 (AlgebraicClosure ℚ)) × Field.absoluteGaloisGroup ℚ //
      p.1.IsPrime ∧ p.1.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) p.2 p.1 } :=
  let h := exists_arithFrob_rat w
  let h1 := h.choose_spec
  let h2 := h1.choose_spec
  ⟨(h.choose, h2.choose_spec.choose), h1.choose, h2.choose, h2.choose_spec.choose_spec⟩

/-- Set of arithmetic Frobenius elements in $G_{\mathbb{Q}}$ above all unramified Siegel primes
$q \nmid 2 L \ell$. -/
@[expose]
def unramifiedSiegelFrobSet (L ℓ : ℕ) : Set (Field.absoluteGaloisGroup ℚ) :=
  { σ : Field.absoluteGaloisGroup ℚ |
    ∃ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * L * ℓ ∧
      ∃ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (_ : Q.IsPrime)
        (_ : Q.LiesOver (ratHeightOnePrime q hq).asIdeal),
        IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q }

/-- **Profinite Chebotarev Density for Unramified Siegel Primes**: for every level `1 ≤ L` and
rational prime `ℓ`, the set `unramifiedSiegelFrobSet L ℓ` of arithmetic Frobenius elements above
primes `q ∤ 2 * L * ℓ` is dense in `Field.absoluteGaloisGroup ℚ`. -/
theorem dense_unramifiedSiegelFrobSet {L ℓ : ℕ} (hL : 1 ≤ L) (hℓ : ℓ.Prime) :
    Dense (unramifiedSiegelFrobSet L ℓ) := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) := { w | ((2 * L * ℓ : ℕ) : 𝓞 ℚ) ∈ w.asIdeal }
  have hS_fin : S.Finite := by
    let I : Ideal (𝓞 ℚ) := Ideal.span {((2 * L * ℓ : ℕ) : 𝓞 ℚ)}
    have hne : (2 * L * ℓ : ℕ) ≠ 0 := (Nat.mul_pos (Nat.mul_pos two_pos hL) hℓ.pos).ne'
    have hI0 : I ≠ 0 := by
      rw [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hne
    exact (Ideal.finite_factors hI0).subset fun _ hw ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
  rw [dense_iff_inter_open]
  intro U hU ⟨g₀, hg₀⟩
  have h1 : (g₀ * ·) ⁻¹' U ∈ nhds (1 : Field.absoluteGaloisGroup ℚ) := by
    refine IsOpen.mem_nhds (hU.preimage (continuous_const.mul continuous_id)) ?_
    change g₀ * 1 ∈ U; simpa using hg₀
  obtain ⟨M, hM_fin, hM_norm, hM_sub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ (AlgebraicClosure ℚ) _).mp h1
  let _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM_fin }
  have _ : IsGalois ℚ M := IsGalois.mk
  let g₀_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g₀
  let τ₀ : M ≃ₐ[ℚ] M := g₀_alg.restrictNormal M
  have hinf : (NumberField.Chebotarev.frobeniusPrimeSet ℚ M (ConjClasses.mk τ₀)).Infinite :=
    NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M (ConjClasses.mk τ₀)
  obtain ⟨w, hw_frob, hw_not_S⟩ := (hinf.sdiff hS_fin).nonempty
  obtain ⟨hur, _⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hw_frob
  obtain ⟨⟨Q_M, hQM_prime, hQM_lies⟩, hτ₀_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  obtain ⟨Q, hQ_prime, hQ_lies, σ_alg, hσ_frob, hσ_rest⟩ :=
    exists_lift_isArithFrobAt_rat M w hur Q_M τ₀ hτ₀_frob
  let σ : Field.absoluteGaloisGroup ℚ := σ_alg
  have hdiff : g₀⁻¹ * σ ∈ M.fixingSubgroup := fun y ↦ by
    let δ_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g₀_alg⁻¹ * σ_alg
    have hhom : AlgEquiv.restrictNormalHom M δ_alg = 1 := by
      rw [map_mul, map_inv]
      change τ₀⁻¹ * σ_alg.restrictNormal M = 1
      rw [hσ_rest, inv_mul_cancel]
    have h1y : δ_alg.restrictNormal M y = y := by
      change (AlgEquiv.restrictNormalHom M δ_alg) y = y; rw [hhom]; rfl
    exact (AlgEquiv.restrictNormal_commutes δ_alg M y).symm.trans (congrArg Subtype.val h1y)
  have hσU : σ ∈ U := by
    have hmem := hM_sub hdiff
    change g₀ * (g₀⁻¹ * σ) ∈ U at hmem
    simpa using hmem
  obtain ⟨q, hq, rfl⟩ := exists_ratHeightOnePrime_eq w
  have hndvd : ¬ q ∣ 2 * L * ℓ := fun hdvd ↦
    hw_not_S ((ratHeightOnePrime_mem_iff hq (2 * L * ℓ)).mpr hdvd)
  exact ⟨σ, hσU, q, hq, hndvd, Q, hQ_prime, hQ_lies, hσ_frob⟩

end ProfiniteChebotarevRat

/-! ### 3. Krasner--Baire Compact $\mathrm{GL}_4(L)$ Descent and Conjugacy -/

section BaireDescentAndConjugacy

private lemma norm_finset_sum_le_of_nonarch {α ι : Type*} [SeminormedAddCommGroup α]
    (hna : IsNonarchimedean (norm : α → ℝ)) (s : Finset ι) (f : ι → α) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_multiset_prod_eq {F : Type*} [NormedField F] (m : Multiset F) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma pow_card_le_multiset_prod_of_le (m : Multiset ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ m, c ≤ x) : c ^ m.card ≤ m.prod := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    have ha : c ≤ a := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
      (pow_nonneg hc s.card) (hc.trans ha)

private lemma countable_algebraicClosure_rat : Countable (AlgebraicClosure ℚ) := by
  classical
  have hrat : Countable ℚ[X] := by
    let B : ℕ → Set ℚ[X] := fun n ↦ {P : ℚ[X] | P.natDegree ≤ n}
    have hB : ∀ n : ℕ, (B n).Countable := fun n ↦ by
      rw [← Set.countable_coe_iff]
      refine Function.Injective.countable (f := fun (P : B n) (i : Fin (n + 1)) ↦ P.1.coeff i.1)
        fun P₁ P₂ h ↦ Subtype.ext ?_
      ext k
      by_cases hk : k ≤ n
      · exact congrFun h ⟨k, Nat.lt_succ_of_le hk⟩
      · have hk' : n < k := Nat.lt_of_not_ge hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (P₁.2.trans_lt hk'),
          Polynomial.coeff_eq_zero_of_natDegree_lt (P₂.2.trans_lt hk')]
    have hcov : (Set.univ : Set ℚ[X]) = ⋃ n : ℕ, B n := by
      ext P
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨P.natDegree, show P.natDegree ≤ P.natDegree from le_rfl⟩,
        fun _ ↦ Set.mem_univ P⟩
    rw [← Set.countable_univ_iff, hcov]
    exact Set.countable_iUnion hB
  let S : {P : ℚ[X] // P ≠ 0} → Set (AlgebraicClosure ℚ) := fun P ↦
    ((P.1.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset : Set (AlgebraicClosure ℚ))
  have hcov : (Set.univ : Set (AlgebraicClosure ℚ)) = ⋃ P : {P : ℚ[X] // P ≠ 0}, S P := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    have hne : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
    refine ⟨⟨minpoly ℚ x, hne⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hne),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  rw [← Set.countable_univ_iff, hcov]
  exact Set.countable_iUnion fun _ ↦ Finset.countable_toSet _

private lemma exists_algebraic_rat_mem_adjoin_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) (α : PadicAlgCl ℓ) :
    ∃ r : AlgebraicClosure ℚ,
      α ∈ IntermediateField.adjoin ℚ_[ℓ] ({i_ℓ r} : Set (PadicAlgCl ℓ)) := by
  classical
  have hkras : ∀ β : PadicAlgCl ℓ,
      (∀ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ, σ α ≠ α → ‖β - α‖ < ‖σ α - α‖) →
      α ∈ IntermediateField.adjoin ℚ_[ℓ] ({β} : Set (PadicAlgCl ℓ)) := fun β hβ ↦ by
    let K := IntermediateField.adjoin ℚ_[ℓ] ({β} : Set (PadicAlgCl ℓ))
    change α ∈ K
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro σ hσ; by_contra hne
    have hβ_fix : σ β = β := hσ ⟨β, IntermediateField.subset_adjoin ℚ_[ℓ] _ rfl⟩
    have hle : ‖σ α - α‖ ≤ ‖β - α‖ := by
      have hsplit : σ α - α = -(σ (β - α)) + (β - α) := by rw [map_sub, hβ_fix]; abel
      rw [hsplit]
      refine (PadicAlgCl.isNonarchimedean ℓ _ _).trans ?_
      rw [norm_neg, AlgEquiv.norm_apply]
      exact (max_self ‖β - α‖).le
    exact not_lt_of_ge hle (hβ σ hne)
  let f : ℚ_[ℓ][X] := minpoly ℚ_[ℓ] α
  have hf_mon : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  set d := f.natDegree
  let f_bar : (PadicAlgCl ℓ)[X] := f.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  have hf_bar_ne : f_bar ≠ 0 := (hf_mon.map _).ne_zero
  let S_other : Finset (PadicAlgCl ℓ) := f_bar.roots.toFinset.erase α
  let Δ : ℝ := if hne : S_other.Nonempty then S_other.inf' hne (fun z ↦ ‖z - α‖) else 1
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun z hz ↦
        norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hz)
    · exact zero_lt_one
  have hΔ_le : ∀ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ, σ α ≠ α → Δ ≤ ‖σ α - α‖ := fun σ hσ ↦ by
    have haev : Polynomial.aeval (σ α) f = 0 := by
      have hcomm := Polynomial.aeval_algHom_apply σ.toAlgHom α f
      rwa [AlgEquiv.coe_toAlgHom, minpoly.aeval, map_zero] at hcomm
    have hmem_other : σ α ∈ S_other := Finset.mem_erase.mpr ⟨hσ, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_bar_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def, haev]⟩
    have _ : S_other.Nonempty := ⟨σ α, hmem_other⟩
    dsimp only [Δ]; split_ifs
    exact Finset.inf'_le (fun z ↦ ‖z - α‖) hmem_other
  let M : ℝ := max 1 ‖α‖
  have hM_one : 1 ≤ M := le_max_left 1 ‖α‖
  have hM_pos : 0 < M ^ d := pow_pos (zero_lt_one.trans_le hM_one) d
  let δ : ℝ := (Δ ^ d / 2) / (M ^ d)
  have hδ_pos : 0 < δ := div_pos (half_pos (pow_pos hΔ_pos d)) hM_pos
  choose q hq using fun k : ℕ ↦ Padic.rat_dense ℓ (f.coeff k) hδ_pos
  let P : ℚ[X] := X ^ d + ∑ k ∈ Finset.range d, C (q k) * X ^ k
  have hsum_coeff : ∀ m : ℕ, d ≤ m → (∑ k ∈ Finset.range d, C (q k) * X ^ k).coeff m = 0 :=
    fun m hm ↦ by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkd : k < d := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hmk
      · omega
      · simp
  have hP_deg : P.natDegree = d := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · dsimp only [P]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff m (le_of_lt hm), add_zero]
      split_ifs with hmd
      · omega
      · rfl
    · dsimp only [P]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff d le_rfl, add_zero]; simp
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff d le_rfl, add_zero]; simp
  have hdiff : Polynomial.aeval α P = ∑ k ∈ Finset.range d,
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ((q k : ℚ_[ℓ]) - f.coeff k)) * α ^ k := by
    have hf_sum : Polynomial.aeval α f =
        α ^ d + ∑ k ∈ Finset.range d, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (f.coeff k) * α ^ k := by
      conv_lhs => rw [f.as_sum_range' (d + 1) (Nat.lt_succ_self d)]
      rw [map_sum, Finset.sum_range_succ, hf_mon.coeff_natDegree, Polynomial.aeval_monomial,
        map_one, one_mul, add_comm]
      exact congrArg (α ^ d + ·) (Finset.sum_congr rfl fun k _ ↦ Polynomial.aeval_monomial α)
    have hP_sum : Polynomial.aeval α P =
        α ^ d + ∑ k ∈ Finset.range d, algebraMap ℚ (PadicAlgCl ℓ) (q k) * α ^ k := by
      dsimp only [P]; rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
      exact congrArg (α ^ d + ·) (Finset.sum_congr rfl fun k _ ↦ by simp)
    have hf0 : Polynomial.aeval α f = 0 := minpoly.aeval ℚ_[ℓ] α
    calc Polynomial.aeval α P = Polynomial.aeval α P - Polynomial.aeval α f := by
          rw [hf0, sub_zero]
      _ = ∑ k ∈ Finset.range d,
            (algebraMap ℚ (PadicAlgCl ℓ) (q k) * α ^ k -
              algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (f.coeff k) * α ^ k) := by
          rw [hP_sum, hf_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by
          rw [IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] (PadicAlgCl ℓ) (q k), eq_ratCast,
            ← sub_mul, ← map_sub]
  have hnorm_P : ‖Polynomial.aeval α P‖ < Δ ^ d := by
    rw [hdiff]
    have hle : ‖∑ k ∈ Finset.range d,
        (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ((q k : ℚ_[ℓ]) - f.coeff k)) * α ^ k‖ ≤ δ * M ^ d := by
      refine norm_finset_sum_le_of_nonarch (PadicAlgCl.isNonarchimedean ℓ) _ _
        (mul_nonneg hδ_pos.le hM_pos.le) fun k hk ↦ ?_
      rw [norm_mul, PadicAlgCl.norm_extends, norm_sub_rev, norm_pow]
      have hpow : ‖α‖ ^ k ≤ M ^ d :=
        (pow_le_pow_left₀ (norm_nonneg α) (le_max_right 1 ‖α‖) k).trans
          (pow_le_pow_right₀ hM_one (le_of_lt (Finset.mem_range.mp hk)))
      exact mul_le_mul (hq k).le hpow (pow_nonneg (norm_nonneg α) k) hδ_pos.le
    have hstrict : δ * M ^ d < Δ ^ d := by
      dsimp only [δ]; rw [div_mul_cancel₀ _ hM_pos.ne']; linarith [pow_pos hΔ_pos d]
    exact hle.trans_lt hstrict
  let P_bar : (AlgebraicClosure ℚ)[X] := P.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hPbar_mon : P_bar.Monic := hP_mon.map _
  have hPbar_prod : P_bar = (P_bar.roots.map (X - C ·)).prod := by
    have hsp := (IsAlgClosed.splits P_bar).eq_prod_roots
    rwa [hPbar_mon.leadingCoeff, C_1, one_mul] at hsp
  have hcard : P_bar.roots.card = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hP_mon.natDegree_map, hP_deg]
  have hmap_i : P_bar.map i_ℓ = P.map (algebraMap ℚ (PadicAlgCl ℓ)) := by
    ext k; simp [P_bar, Polynomial.coeff_map]
  have heval_prod : Polynomial.aeval α P = (P_bar.roots.map fun r ↦ α - i_ℓ r).prod := by
    conv_lhs =>
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hmap_i, hPbar_prod,
        Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod,
        Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  have hex_root : ∃ r ∈ P_bar.roots, ‖i_ℓ r - α‖ < Δ := by
    by_contra! hge
    have hprod_ge : Δ ^ d ≤ ‖Polynomial.aeval α P‖ := by
      rw [heval_prod, norm_multiset_prod_eq, ← hcard]
      have hcard_map : P_bar.roots.card = (P_bar.roots.map fun r ↦ ‖α - i_ℓ r‖).card := by simp
      rw [Multiset.map_map, hcard_map]
      refine pow_card_le_multiset_prod_of_le _ hΔ_pos.le fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      rw [norm_sub_rev]; exact hge r hr
    exact not_lt_of_ge hprod_ge hnorm_P
  obtain ⟨r, _, hrΔ⟩ := hex_root
  exact ⟨r, hkras (i_ℓ r) fun σ hσ ↦ hrΔ.trans_le (hΔ_le σ hσ)⟩

/-- Subgroup of `G` whose matrix entries under `ρ : G →* GL (Fin 4) (PadicAlgCl ℓ)` lie in an
intermediate field `L / ℚ_[ℓ]`. -/
@[expose]
def matrixEntrySubgroup4 {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ : G →* GL (Fin 4) (PadicAlgCl ℓ)) : Subgroup G where
  carrier := {g : G | ∀ i j : Fin 4, (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) i j ∈ L}
  one_mem' i j := by
    rw [map_one, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  mul_mem' {g h} hg hh i j := by
    rw [map_mul, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ L.mul_mem (hg i k) (hh k j)
  inv_mem' {g} hg i j := by
    let A : Matrix (Fin 4) (Fin 4) L := fun r s ↦
      ⟨(ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) r s, hg r s⟩
    have hmapA : L.val.toRingHom.mapMatrix A =
        (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) := by ext r s; rfl
    have hdet_ne : A.det ≠ 0 := fun h0 ↦ by
      have hdet_map : L.val.toRingHom A.det =
          (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).det := by
        rw [RingHom.map_det L.val.toRingHom A, hmapA]
      rw [h0, map_zero] at hdet_map
      exact (Matrix.isUnit_iff_isUnit_det _).mp (ρ g).isUnit |>.ne_zero hdet_map.symm
    have hmul_one : (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) *
        L.val.toRingHom.mapMatrix A⁻¹ = 1 := by
      rw [← hmapA, ← map_mul, Matrix.mul_nonsing_inv A (Ne.isUnit hdet_ne), map_one]
    have hinv_eq : L.val.toRingHom.mapMatrix A⁻¹ =
        (ρ g⁻¹ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) := by
      calc L.val.toRingHom.mapMatrix A⁻¹
          = (ρ g⁻¹ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) *
              ((ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) *
                L.val.toRingHom.mapMatrix A⁻¹) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
              Units.val_one, Matrix.one_mul]
        _ = (ρ g⁻¹ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) := by rw [hmul_one, Matrix.mul_one]
    rw [← hinv_eq]; exact (A⁻¹ i j).2

/-- Descended homomorphism `G →* GL (Fin 4) L` when every `ρ g` has matrix entries in `L`. -/
@[expose]
def descendGL4Hom {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ : G →* GL (Fin 4) (PadicAlgCl ℓ))
    (hfull : ∀ g : G, g ∈ matrixEntrySubgroup4 L ρ) : G →* GL (Fin 4) L :=
  let mat : G → Matrix (Fin 4) (Fin 4) L := fun g i j ↦
    ⟨(ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) i j, hfull g i j⟩
  have hmat_one : mat 1 = 1 := by
    ext i j
    change (ρ 1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) i j =
      ((1 : Matrix (Fin 4) (Fin 4) L) i j : PadicAlgCl ℓ)
    rw [map_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hmat_mul : ∀ g h : G, mat (g * h) = mat g * mat h := fun g h ↦ by
    ext i j
    change (ρ (g * h) : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) i j = L.val ((mat g * mat h) i j)
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]; rfl
  { toFun g := ⟨mat g, mat g⁻¹, by rw [← hmat_mul, mul_inv_cancel, hmat_one],
      by rw [← hmat_mul, inv_mul_cancel, hmat_one]⟩
    map_one' := Units.ext hmat_one
    map_mul' g h := Units.ext (hmat_mul g h) }

private def baseChangeSpinorGL4Equiv {k G : Type*} (K : Type*) [CommRing k] [CommRing K]
    [Algebra k K] [Group G] (ρ : G →* GL (Fin 4) k) :
    ((spinorGL4Rep ρ).baseChange K).Equiv
      (spinorGL4Rep ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp ρ)) :=
  let fwd : (K ⊗[k] (Fin 4 → k)) →ₗ[K] (Fin 4 → K) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun c :=
          { toFun v i := c * algebraMap k K (v i)
            map_add' v w := by ext i; simp [mul_add]
            map_smul' a v := by
              ext i
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
              ring }
        map_add' c₁ c₂ := by ext v i; simp [add_mul]
        map_smul' c₁ c₂ := by ext v i; simp [mul_assoc] }
  let bwd : (Fin 4 → K) →ₗ[K] (K ⊗[k] (Fin 4 → k)) :=
    { toFun w := ∑ i : Fin 4, w i ⊗ₜ[k] Pi.single i 1
      map_add' w₁ w₂ := by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' c w := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [TensorProduct.smul_tmul', smul_eq_mul] }
  let linEq : (K ⊗[k] (Fin 4 → k)) ≃ₗ[K] (Fin 4 → K) :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          change ∑ i : Fin 4, (c * algebraMap k K (v i)) ⊗ₜ[k] Pi.single i (1 : k) = c ⊗ₜ[k] v
          have hterm : ∀ i : Fin 4,
              (c * algebraMap k K (v i)) ⊗ₜ[k] Pi.single i (1 : k) =
                c ⊗ₜ[k] (v i • Pi.single i (1 : k)) := fun i ↦ by
            rw [show c * algebraMap k K (v i) = v i • c by rw [Algebra.smul_def, mul_comm],
              TensorProduct.smul_tmul]
          simp_rw [hterm, ← TensorProduct.tmul_sum]
          congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
        | add x y hx hy =>
          change bwd (fwd (x + y)) = x + y
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hx hy
      right_inv := fun w ↦ by
        ext j
        change (fwd (∑ i : Fin 4, w i ⊗ₜ[k] Pi.single i (1 : k))) j = w j
        rw [map_sum, Finset.sum_apply]
        have hterm : ∀ i : Fin 4,
            (fwd (w i ⊗ₜ[k] Pi.single i (1 : k))) j = if j = i then w i else 0 := fun i ↦ by
          change w i * algebraMap k K ((Pi.single i (1 : k) : Fin 4 → k) j) = _
          rw [Pi.single_apply]; split_ifs <;> simp
        simp_rw [hterm]; simp }
  Representation.Equiv.mk linEq fun g ↦ LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      ext i
      have hlhs : (linEq.toLinearMap (((spinorGL4Rep ρ).baseChange K g) (c ⊗ₜ[k] v))) i =
          c * algebraMap k K ((spinorGL4Rep ρ g v) i) := by
        rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]; rfl
      change (linEq.toLinearMap (((spinorGL4Rep ρ).baseChange K g) (c ⊗ₜ[k] v))) i =
        (spinorGL4Rep ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp ρ) g
          (fun j ↦ c * algebraMap k K (v j))) i
      rw [hlhs]
      simp only [spinorGL4Rep_apply, Matrix.mulVec, dotProduct, MonoidHom.comp_apply, map_sum,
        map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change c * (algebraMap k K ((ρ g : Matrix (Fin 4) (Fin 4) k) i j) *
            algebraMap k K (v j)) =
          algebraMap k K ((ρ g : Matrix (Fin 4) (Fin 4) k) i j) * (c * algebraMap k K (v j))
        ring
    | add x y hx hy => simp only [map_add, hx, hy]

/-- **Characteristic-zero scalar-extension semisimplicity equivalence** for `spinorGL4Rep`. -/
theorem isSemisimple_spinorGL4Rep_map_iff {k G : Type*} (K : Type*) [Field k] [CharZero k]
    [Field K] [Algebra k K] [Group G] (ρ : G →* GL (Fin 4) k) :
    (spinorGL4Rep ρ).IsSemisimpleRepresentation ↔
      (spinorGL4Rep ((Matrix.GeneralLinearGroup.map (algebraMap k K)).comp
        ρ)).IsSemisimpleRepresentation := by
  let e := baseChangeSpinorGL4Equiv K ρ
  exact ⟨fun h ↦ e.isSemisimpleRepresentation_iff.mp (h.baseChange (K := K)),
    fun h ↦ Representation.isSemisimpleRepresentation_of_baseChange (K := K) (spinorGL4Rep ρ)
      (e.isSemisimpleRepresentation_iff.mpr h)⟩

/-- Along an injective ring homomorphism `f : L →+* S`, a descended `GL_4(L)` model has the exact
same kernel as its `GL_4(S)` pushforward. -/
theorem ker_eq_of_map_gl4_injective {L S G : Type*} [CommRing L] [CommRing S] [Group G]
    {f : L →+* S} (hf : Function.Injective f)
    (ρ_L : G →* GL (Fin 4) L) (ρ : G →* GL (Fin 4) S)
    (hmap : ∀ g : G, Matrix.GeneralLinearGroup.map f (ρ_L g) = ρ g) :
    ρ_L.ker = ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hg ↦ by rw [← hmap g, hg, map_one], fun hg ↦ Units.ext <| Matrix.ext fun i j ↦ hf ?_⟩
  have hij := congrArg (fun u : GL (Fin 4) S ↦ u.val i j) ((hmap g).trans hg)
  change f ((ρ_L g : Matrix (Fin 4) (Fin 4) L) i j) = (1 : GL (Fin 4) S).val i j at hij
  simpa only [Units.val_one, Matrix.one_apply, apply_ite f, map_one, map_zero] using hij

/-- **Baire Compact $\mathrm{GL}_4(L)$ Descent Theorem**: every entrywise continuous representation
`ρ : G →* GL (Fin 4) (PadicAlgCl ℓ)` of a compact topological group `G` factors continuously
through `GL (Fin 4) L` for a finite-dimensional intermediate field `L / ℚ_[ℓ]`, preserving
semisimplicity, kernels, and reversed characteristic polynomials. -/
theorem exists_finiteDimensional_gl4_lift_of_compact {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* GL (Fin 4) (PadicAlgCl ℓ))
    (hcont : Continuous fun g : G ↦ (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ))) :
    ∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] L)
      (ρ_L : G →* GL (Fin 4) L),
      Continuous (fun g : G ↦ (ρ_L g : Matrix (Fin 4) (Fin 4) L)) ∧
      ((spinorGL4Rep ρ_L).IsSemisimpleRepresentation ↔
        (spinorGL4Rep ρ).IsSemisimpleRepresentation) ∧
      ρ_L.ker = ρ.ker ∧
      (∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L g) = ρ g) ∧
      (∀ g : G, ((ρ_L g : Matrix (Fin 4) (Fin 4) L).charpolyRev).map L.val.toRingHom =
        (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev) := by
  classical
  have _ : Countable (AlgebraicClosure ℚ) := countable_algebraicClosure_rat
  let i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl ℓ)).toRingHom
  let L_fin : Finset (AlgebraicClosure ℚ) → IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    fun s ↦ IntermediateField.adjoin ℚ_[ℓ] (i_ℓ '' (s : Set (AlgebraicClosure ℚ)))
  have hfd_fin : ∀ s : Finset (AlgebraicClosure ℚ), FiniteDimensional ℚ_[ℓ] (L_fin s) := fun s ↦ by
    have _ : Finite (i_ℓ '' (s : Set (AlgebraicClosure ℚ))) :=
      (s.finite_toSet.image i_ℓ).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have hclosed_fin : ∀ s : Finset (AlgebraicClosure ℚ),
      IsClosed (matrixEntrySubgroup4 (L_fin s) ρ : Set G) := fun s ↦ by
    have _ : FiniteDimensional ℚ_[ℓ] (L_fin s) := hfd_fin s
    have hclL : IsClosed (L_fin s : Set (PadicAlgCl ℓ)) :=
      (completeSpace_coe_iff_isComplete.mp (FiniteDimensional.completeSpace ℚ_[ℓ] _)).isClosed
    have heq : (matrixEntrySubgroup4 (L_fin s) ρ : Set G) =
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          (fun g : G ↦ (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) i j) ⁻¹'
            (L_fin s : Set (PadicAlgCl ℓ)) := by ext g; simp [matrixEntrySubgroup4]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      hclL.preimage ((continuous_apply j).comp ((continuous_apply i).comp hcont))
  have hcov : (Set.univ : Set G) ⊆
      ⋃ s : Finset (AlgebraicClosure ℚ), (matrixEntrySubgroup4 (L_fin s) ρ : Set G) := fun g _ ↦ by
    choose r_of hr_of using fun p : Fin 4 × Fin 4 ↦
      exists_algebraic_rat_mem_adjoin_padicAlgCl ℓ i_ℓ
        ((ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) p.1 p.2)
    let s : Finset (AlgebraicClosure ℚ) := Finset.univ.image r_of
    refine Set.mem_iUnion.mpr ⟨s, fun i j ↦ ?_⟩
    have hsub : ({i_ℓ (r_of (i, j))} : Set (PadicAlgCl ℓ)) ⊆
        i_ℓ '' (s : Set (AlgebraicClosure ℚ)) := by
      rintro _ rfl
      exact ⟨r_of (i, j), Finset.mem_coe.mpr (Finset.mem_image_of_mem r_of (Finset.mem_univ _)),
        rfl⟩
    exact (IntermediateField.adjoin_le_iff.mpr
      (hsub.trans (IntermediateField.subset_adjoin ℚ_[ℓ] _))) (hr_of (i, j))
  have hd_int : Dense (⋃ s : Finset (AlgebraicClosure ℚ),
      interior (matrixEntrySubgroup4 (L_fin s) ρ : Set G)) :=
    IsGδ.univ.dense_iUnion_interior_of_closed dense_univ hclosed_fin hcov
  obtain ⟨s₀, ⟨u₀, hu₀⟩⟩ := Set.nonempty_iUnion.mp hd_int.nonempty
  have hopen₀ : IsOpen (matrixEntrySubgroup4 (L_fin s₀) ρ : Set G) := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hmap : IsOpen ((fun x : G ↦ u * u₀⁻¹ * x) ''
        interior (matrixEntrySubgroup4 (L_fin s₀) ρ : Set G)) :=
      (Homeomorph.mulLeft (u * u₀⁻¹)).isOpenMap _ isOpen_interior
    refine Filter.mem_of_superset (hmap.mem_nhds ⟨u₀, hu₀, by group⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (matrixEntrySubgroup4 (L_fin s₀) ρ).mul_mem
      ((matrixEntrySubgroup4 (L_fin s₀) ρ).mul_mem hu
        ((matrixEntrySubgroup4 (L_fin s₀) ρ).inv_mem (interior_subset hu₀))) (interior_subset hx)
  have hcov_coset : (Set.univ : Set G) ⊆
      ⋃ r : G, (fun x : G ↦ r * x) '' (matrixEntrySubgroup4 (L_fin s₀) ρ : Set G) := fun g _ ↦
    Set.mem_iUnion.mpr ⟨g, ⟨1, (matrixEntrySubgroup4 (L_fin s₀) ρ).one_mem, mul_one g⟩⟩
  obtain ⟨R, hR⟩ := isCompact_univ.elim_finite_subcover _
    (fun r ↦ (Homeomorph.mulLeft r).isOpenMap _ hopen₀) hcov_coset
  let S_coset : Finset (PadicAlgCl ℓ) := Finset.biUnion R fun r ↦
    Finset.univ.image fun p : Fin 4 × Fin 4 ↦
      (ρ r : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) p.1 p.2
  let S_all : Set (PadicAlgCl ℓ) :=
    (i_ℓ '' (s₀ : Set (AlgebraicClosure ℚ))) ∪ (S_coset : Set (PadicAlgCl ℓ))
  have _ : Finite S_all := ((s₀.finite_toSet.image i_ℓ).union S_coset.finite_toSet).to_subtype
  let L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := IntermediateField.adjoin ℚ_[ℓ] S_all
  have hfd_L : FiniteDimensional ℚ_[ℓ] L :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have hle₀ : L_fin s₀ ≤ L := IntermediateField.adjoin_le_iff.mpr
    (Set.subset_union_left.trans (IntermediateField.subset_adjoin ℚ_[ℓ] S_all))
  have hfull : ∀ g : G, g ∈ matrixEntrySubgroup4 L ρ := fun g ↦ by
    obtain ⟨r, hr, u, hu, rfl⟩ := Set.mem_iUnion₂.mp (hR (Set.mem_univ g))
    refine (matrixEntrySubgroup4 L ρ).mul_mem (fun i j ↦ ?_) (fun i j ↦ hle₀ (hu i j))
    refine IntermediateField.subset_adjoin ℚ_[ℓ] S_all (Or.inr ?_)
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨r, hr, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  let ρ_L := descendGL4Hom L ρ hfull
  have hmap : ∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L g) = ρ g := fun _ ↦
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  have hcont_L : Continuous fun g : G ↦ (ρ_L g : Matrix (Fin 4) (Fin 4) L) :=
    continuous_matrix fun i j ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_apply j).comp ((continuous_apply i).comp hcont))
  have hss_iff : (spinorGL4Rep ρ_L).IsSemisimpleRepresentation ↔
      (spinorGL4Rep ρ).IsSemisimpleRepresentation := by
    have hcomp : (Matrix.GeneralLinearGroup.map (algebraMap L (PadicAlgCl ℓ))).comp ρ_L = ρ :=
      MonoidHom.ext hmap
    rw [isSemisimple_spinorGL4Rep_map_iff (PadicAlgCl ℓ) ρ_L, hcomp]
  have hker : ρ_L.ker = ρ.ker := ker_eq_of_map_gl4_injective L.val.injective ρ_L ρ hmap
  have hrev : ∀ g : G, ((ρ_L g : Matrix (Fin 4) (Fin 4) L).charpolyRev).map L.val.toRingHom =
      (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev := fun g ↦ by
    have hmat : (ρ_L g : Matrix (Fin 4) (Fin 4) L).map L.val.toRingHom =
        (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) := by ext i j; rfl
    rw [← Matrix.charpolyRev_map, hmat]
  exact ⟨L, hfd_L, ρ_L, hcont_L, hss_iff, hker, hmap, hrev⟩

/-- Equivalence of `spinorGL4Rep ρ₁` and `spinorGL4Rep ρ₂` is equivalent to conjugacy in
`GL (Fin 4) k`. -/
theorem nonempty_equiv_spinorGL4Rep_iff_exists_conj {G k : Type*} [Group G] [CommRing k]
    (ρ₁ ρ₂ : G →* GL (Fin 4) k) :
    Nonempty ((spinorGL4Rep ρ₁).Equiv (spinorGL4Rep ρ₂)) ↔
      ∃ P : GL (Fin 4) k, ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g := by
  let b := Pi.basisFun k (Fin 4)
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    let M : Matrix (Fin 4) (Fin 4) k := LinearMap.toMatrix b b e.toLinearEquiv.toLinearMap
    let Minv : Matrix (Fin 4) (Fin 4) k := LinearMap.toMatrix b b e.toLinearEquiv.symm.toLinearMap
    have hMMinv : M * Minv = 1 := by
      rw [← LinearMap.toMatrix_comp b b b,
        show e.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ e.toLinearEquiv.apply_symm_apply x, LinearMap.toMatrix_id]
    have hMinvM : Minv * M = 1 := by
      rw [← LinearMap.toMatrix_comp b b b,
        show e.toLinearEquiv.symm.toLinearMap.comp e.toLinearEquiv.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ e.toLinearEquiv.symm_apply_apply x, LinearMap.toMatrix_id]
    refine ⟨⟨M, Minv, hMMinv, hMinvM⟩, fun g ↦ ?_⟩
    have hint : e.toLinearEquiv.toLinearMap.comp (spinorGL4Rep ρ₁ g) =
        (spinorGL4Rep ρ₂ g).comp e.toLinearEquiv.toLinearMap :=
      LinearMap.ext (e.toIntertwiningMap.isIntertwining _ _ g)
    have hmat := congrArg (LinearMap.toMatrix b b) hint
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      toMatrix_spinorGL4Rep, toMatrix_spinorGL4Rep] at hmat
    have hmul : (⟨M, Minv, hMMinv, hMinvM⟩ : GL (Fin 4) k) * ρ₁ g =
        ρ₂ g * ⟨M, Minv, hMMinv, hMinvM⟩ := Units.ext hmat
    rw [hmul, mul_inv_cancel_right]
  · rintro ⟨P, hP⟩
    let eLin : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' (P : Matrix (Fin 4) (Fin 4) k))
        (Matrix.toLin' ((P⁻¹ : GL (Fin 4) k) : Matrix (Fin 4) (Fin 4) k))
        (LinearMap.ext fun v ↦ by
          simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, LinearMap.id_apply])
        (LinearMap.ext fun v ↦ by
          simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, LinearMap.id_apply])
    refine ⟨Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    have hmul : (P : Matrix (Fin 4) (Fin 4) k) * (ρ₁ g : Matrix (Fin 4) (Fin 4) k) =
        (ρ₂ g : Matrix (Fin 4) (Fin 4) k) * (P : Matrix (Fin 4) (Fin 4) k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← hP g, inv_mul_cancel_right]
    change (P : Matrix (Fin 4) (Fin 4) k).mulVec ((ρ₁ g : Matrix (Fin 4) (Fin 4) k).mulVec v) =
      (ρ₂ g : Matrix (Fin 4) (Fin 4) k).mulVec ((P : Matrix (Fin 4) (Fin 4) k).mulVec v)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.mulVec_mulVec]

end BaireDescentAndConjugacy

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticLiftBase

end
