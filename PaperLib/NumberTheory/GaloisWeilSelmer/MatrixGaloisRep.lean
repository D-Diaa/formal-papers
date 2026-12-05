/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisWeilSelmer.AbsoluteGaloisFrobenius
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Continuous Matrix Galois Representations, Kummer Duals, and Integral Lattices

Foundations under standard Lean axioms for continuous matrix and module-level Galois
representations, $p$-adic cyclotomic characters, unramified Frobenius Euler polynomials, Kummer
duals, dual $\mathbb{Z}_p$-lattices, and discrete torsion quotients:

1. **Continuous homomorphisms on `GL (Fin n) R`**: ring pushforward
   `Matrix.GeneralLinearGroup.mapContinuousHom` and inner conjugation
   `Matrix.GeneralLinearGroup.conjContinuousHom`.
2. **Continuous matrix Galois representations and cyclotomic characters**:
   `NumberTheory.GaloisRep.MatrixGaloisRep`, functorial maps (`mapRingHom`, `conj`,
   `reduceModIdeal`), unramifiedness `IsUnramifiedAtPlace`, embedding- and lift-independent
   Frobenius invariants (`geomFrobEulerPoly`, `geomFrobTrace`, `geomFrobDet`), stable valuation
   lattices (`exists_galoisStableLattice`), the continuous $p$-adic cyclotomic character
   `padicCyclotomicChar` (unramified away from $p$, geometric Frobenius evaluation, surjectivity
   over $\mathbb{Q}$), and the diagonal cyclotomic representation `cyclotomicDiagMatrixRep`.
3. **Module-level unramified Frobenius Euler polynomials**: `IsUnramifiedModuleAtPlace`,
   `moduleGeomFrobEnd`, and basis-, embedding-, and lift-independent `moduleGeomFrobEulerPoly`.
4. **Canonical Kummer dual, dual $\mathbb{Z}_p$-lattice, and discrete torsion quotient**:
   `KummerDual` ($V^*(1) = \mathrm{Hom}_{\mathbb{Q}_p}(V, \mathbb{Q}_p(1))$) with pointwise and
   module topology, continuous $G_K$-action, unramifiedness preservation, and vanishing of
   $G_{\mathbb{Q}}$-invariants on trivial modules; `dualLattice` with stability and full-lattice
   preservation; openness of full $\mathbb{Z}_p$-lattices (`isOpen_of_isLattice_padicInt`); and
   `LatticeQuotient` with discrete topology, continuous $G_K$-action, $p$-divisibility, $p$-primary
   torsion, and $G_{\mathbb{Q}}$-invariant bounds on Kummer duals.

## Main declarations

* `Matrix.GeneralLinearGroup.mapContinuousHom`, `Matrix.GeneralLinearGroup.conjContinuousHom`.
* `NumberTheory.GaloisRep.charpolyRev_conj_gl`, `NumberTheory.GaloisRep.MatrixGaloisRep`,
  `NumberTheory.GaloisRep.MatrixGaloisRep.IsUnramifiedAtPlace`,
  `NumberTheory.GaloisRep.MatrixGaloisRep.geomFrobEulerPoly`,
  `NumberTheory.GaloisRep.MatrixGaloisRep.geomFrobTrace`,
  `NumberTheory.GaloisRep.MatrixGaloisRep.geomFrobDet`,
  `NumberTheory.GaloisRep.exists_galoisStableLattice`,
  `NumberTheory.GaloisRep.diagTwoUnitsContinuousHom`,
  `NumberTheory.GaloisRep.padicCyclotomicChar`,
  `NumberTheory.GaloisRep.surjective_padicCyclotomicChar_rat`,
  `NumberTheory.GaloisRep.cyclotomicDiagMatrixRep`.
* `NumberTheory.GaloisRep.IsUnramifiedModuleAtPlace`,
  `NumberTheory.GaloisRep.moduleGeomFrobEnd`,
  `NumberTheory.GaloisRep.moduleGeomFrobEulerPoly`.
* `NumberTheory.GaloisRep.KummerDual`, `NumberTheory.GaloisRep.dualLattice`,
  `NumberTheory.GaloisRep.isLattice_dualLattice`,
  `NumberTheory.GaloisRep.isOpen_of_isLattice_padicInt`,
  `NumberTheory.GaloisRep.LatticeQuotient`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField ValuativeRel
open scoped NumberField MatrixGroups

/-! ### 1. Continuous homomorphisms on general linear groups -/

namespace Matrix.GeneralLinearGroup

private theorem continuous_iff_val_and_inv {X R : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] {n : ℕ} {f : X → GL (Fin n) R} :
    Continuous f ↔ Continuous (fun x ↦ (f x : Matrix (Fin n) (Fin n) R)) ∧
      Continuous (fun x ↦ (((f x)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) :=
  Units.continuous_iff

private lemma coe_map_eq {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : GL (Fin n) R) :
    ((Matrix.GeneralLinearGroup.map φ u : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
      (u : Matrix (Fin n) (Fin n) R).map φ := rfl

/-- Continuous group homomorphism `GL (Fin n) R →ₜ* GL (Fin n) S` induced by a continuous ring
homomorphism `φ : R →+* S`. -/
def mapContinuousHom (n : ℕ) {R S : Type*} [CommRing R] [TopologicalSpace R]
    [CommRing S] [TopologicalSpace S] (φ : R →+* S) (hφ : Continuous φ) :
    GL (Fin n) R →ₜ* GL (Fin n) S where
  toMonoidHom := Matrix.GeneralLinearGroup.map φ
  continuous_toFun := continuous_iff_val_and_inv.mpr ⟨Units.continuous_val.matrix_map hφ, by
    have hinv : (fun x : GL (Fin n) R ↦
        (((Matrix.GeneralLinearGroup.map φ x)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) =
        fun x : GL (Fin n) R ↦ (((x⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map φ) :=
      funext fun x ↦ by rw [← map_inv]; rfl
    exact hinv ▸ Units.continuous_coe_inv.matrix_map hφ⟩

@[simp, grind =] theorem mapContinuousHom_apply (n : ℕ) {R S : Type*} [CommRing R]
    [TopologicalSpace R] [CommRing S] [TopologicalSpace S] (φ : R →+* S) (hφ : Continuous φ)
    (u : GL (Fin n) R) : mapContinuousHom n φ hφ u = Matrix.GeneralLinearGroup.map φ u := (rfl)

/-- Inner conjugation `u ↦ P * u * P⁻¹` on `GL (Fin n) R` as a continuous homomorphism. -/
def conjContinuousHom {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (P : GL (Fin n) R) : GL (Fin n) R →ₜ* GL (Fin n) R where
  toMonoidHom := MulAut.conj P
  continuous_toFun := continuous_iff_val_and_inv.mpr ⟨by
    have hval : (fun x : GL (Fin n) R ↦ ((MulAut.conj P x : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) = fun x : GL (Fin n) R ↦ (P : Matrix (Fin n) (Fin n) R) *
          (x : Matrix (Fin n) (Fin n) R) * ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) :=
      funext fun x ↦ by
        change ((P * x * P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = _
        rw [Units.val_mul, Units.val_mul]
    exact hval ▸ (continuous_const.mul Units.continuous_val).mul continuous_const, by
    have hinv : (fun x : GL (Fin n) R ↦ (((MulAut.conj P x)⁻¹ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R)) = fun x : GL (Fin n) R ↦ (P : Matrix (Fin n) (Fin n) R) *
          ((x⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) :=
      funext fun x ↦ by
        rw [← map_inv]
        change ((P * x⁻¹ * P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = _
        rw [Units.val_mul, Units.val_mul]
    exact hinv ▸ (continuous_const.mul Units.continuous_coe_inv).mul continuous_const⟩

@[simp, grind =] theorem conjContinuousHom_apply {n : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] (P u : GL (Fin n) R) :
    conjContinuousHom P u = P * u * P⁻¹ := (rfl)

end Matrix.GeneralLinearGroup

/-! ### 2. Continuous matrix Galois representations and cyclotomic characters -/

namespace NumberTheory.GaloisRep

open TauCeti NumberTheory.Galois

/-- Conjugating `A : Matrix (Fin n) (Fin n) R` by `u : GL (Fin n) R` preserves `charpolyRev`. -/
theorem charpolyRev_conj_gl {n : ℕ} {R : Type*} [CommRing R]
    (u : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    ((u * A * ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))).charpolyRev = A.charpolyRev := by
  have hcomm := Matrix.charpolyRev_mul_comm ((u : Matrix (Fin n) (Fin n) R) * A)
    ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hcomm
  exact hcomm

private lemma trace_conj_gl {n : ℕ} {R : Type*} [CommRing R] (u A : GL (Fin n) R) :
    ((u * A * u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).trace =
      (A : Matrix (Fin n) (Fin n) R).trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

/-- A continuous `n`-dimensional matrix Galois representation `G_K →ₜ* GL (Fin n) R`. -/
abbrev MatrixGaloisRep (K : Type*) [Field K] (n : ℕ)
    (R : Type*) [CommRing R] [TopologicalSpace R] : Type _ :=
  AbsoluteGaloisGroup K →ₜ* GL (Fin n) R

namespace MatrixGaloisRep

section Functoriality
variable {K : Type*} [Field K] {n : ℕ} {R S : Type*} [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S]

/-- Pushforward of `ρ : MatrixGaloisRep K n R` along a continuous `φ : R →+* S`. -/
def mapRingHom (ρ : MatrixGaloisRep K n R) (φ : R →+* S) (hφ : Continuous φ) :
    MatrixGaloisRep K n S := (Matrix.GeneralLinearGroup.mapContinuousHom n φ hφ).comp ρ

/-- Definitional expansion of `MatrixGaloisRep.mapRingHom`. -/
theorem mapRingHom_def (ρ : MatrixGaloisRep K n R) (φ : R →+* S) (hφ : Continuous φ) :
    ρ.mapRingHom φ hφ = (Matrix.GeneralLinearGroup.mapContinuousHom n φ hφ).comp ρ := (rfl)

@[simp, grind =] theorem mapRingHom_apply (ρ : MatrixGaloisRep K n R) (φ : R →+* S)
    (hφ : Continuous φ) (g : AbsoluteGaloisGroup K) :
    ρ.mapRingHom φ hφ g = Matrix.GeneralLinearGroup.map φ (ρ g) := (rfl)

/-- Conjugate `g ↦ P * ρ g * P⁻¹` of `ρ : MatrixGaloisRep K n R` by `P : GL (Fin n) R`. -/
def conj [IsTopologicalSemiring R] (P : GL (Fin n) R) (ρ : MatrixGaloisRep K n R) :
    MatrixGaloisRep K n R := (Matrix.GeneralLinearGroup.conjContinuousHom P).comp ρ

/-- Definitional expansion of `MatrixGaloisRep.conj`. -/
theorem conj_def [IsTopologicalSemiring R] (P : GL (Fin n) R) (ρ : MatrixGaloisRep K n R) :
    ρ.conj P = (Matrix.GeneralLinearGroup.conjContinuousHom P).comp ρ := (rfl)

@[simp, grind =] theorem conj_apply [IsTopologicalSemiring R] (P : GL (Fin n) R)
    (ρ : MatrixGaloisRep K n R) (g : AbsoluteGaloisGroup K) :
    ρ.conj P g = P * ρ g * P⁻¹ := (rfl)

/-- Reduction of `ρ : MatrixGaloisRep K n R` modulo an open ideal `I` of `R` (with discrete
quotient topology on `R ⧸ I`). -/
def reduceModIdeal [IsTopologicalRing R] (ρ : MatrixGaloisRep K n R) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [DiscreteTopology (R ⧸ I)] (hI : IsOpen (I : Set R)) :
    MatrixGaloisRep K n (R ⧸ I) :=
  ρ.mapRingHom (Ideal.Quotient.mk I) <| by
    rw [continuous_discrete_rng]; intro q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hpre : Ideal.Quotient.mk I ⁻¹' {Ideal.Quotient.mk I r} =
        (fun x ↦ x - r) ⁻¹' (I : Set R) := Set.ext fun x ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Ideal.Quotient.eq, SetLike.mem_coe]
    exact hpre ▸ hI.preimage (continuous_id.sub continuous_const)

@[simp, grind =] theorem reduceModIdeal_apply [IsTopologicalRing R] (ρ : MatrixGaloisRep K n R)
    (I : Ideal R) [TopologicalSpace (R ⧸ I)] [DiscreteTopology (R ⧸ I)] (hI : IsOpen (I : Set R))
    (g : AbsoluteGaloisGroup K) :
    ρ.reduceModIdeal I hI g = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) (ρ g) := (rfl)

end Functoriality

section UnramifiedFrobenius
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]

/-- `ρ : MatrixGaloisRep K n R` is **unramified at a finite place `v`** if every local inertia
subgroup `localInertiaSubgroup v τ` lies in `ker ρ`. -/
def IsUnramifiedAtPlace (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
    localInertiaSubgroup v τ ≤ ρ.toMonoidHom.ker

/-- Definitional expansion of `MatrixGaloisRep.IsUnramifiedAtPlace`. -/
theorem isUnramifiedAtPlace_def (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K)) :
    ρ.IsUnramifiedAtPlace v =
      (∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        localInertiaSubgroup v τ ≤ ρ.toMonoidHom.ker) := (rfl)

@[simp, grind =] theorem isUnramifiedAtPlace_iff {ρ : MatrixGaloisRep K n R}
    {v : HeightOneSpectrum (𝓞 K)} :
    ρ.IsUnramifiedAtPlace v ↔
      ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ ⦃g : AbsoluteGaloisGroup K⦄, g ∈ localInertiaSubgroup v τ → ρ g = 1 := Iff.rfl

/-- Unramifiedness at `v` can be checked along a single local embedding `τ`. -/
theorem isUnramifiedAtPlace_iff_exists (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K)) :
    ρ.IsUnramifiedAtPlace v ↔
      ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        localInertiaSubgroup v τ ≤ ρ.toMonoidHom.ker :=
  (exists_localInertiaSubgroup_le_normal_iff_forall v ρ.toMonoidHom.ker).symm

/-- Conjugating `ρ` by `P : GL (Fin n) R` preserves unramifiedness at `v`. -/
theorem isUnramifiedAtPlace_conj_iff [IsTopologicalSemiring R] (P : GL (Fin n) R)
    (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K)) :
    (ρ.conj P).IsUnramifiedAtPlace v ↔ ρ.IsUnramifiedAtPlace v := by
  have hker : (ρ.conj P).toMonoidHom.ker = ρ.toMonoidHom.ker := by
    ext g; simp [MonoidHom.mem_ker, conj_apply, mul_inv_eq_iff_eq_mul]
  simp only [IsUnramifiedAtPlace, hker]

/-- Pushing forward an unramified matrix Galois representation preserves unramifiedness at `v`. -/
theorem IsUnramifiedAtPlace.mapRingHom {ρ : MatrixGaloisRep K n R} {v : HeightOneSpectrum (𝓞 K)}
    (hur : ρ.IsUnramifiedAtPlace v) (φ : R →+* S) (hφ : Continuous φ) :
    (ρ.mapRingHom φ hφ).IsUnramifiedAtPlace v := fun τ g hg ↦ by
  rw [MonoidHom.mem_ker]; change Matrix.GeneralLinearGroup.map φ (ρ g) = 1
  rw [isUnramifiedAtPlace_iff.mp hur τ hg, map_one]

/-- Reducing an unramified matrix Galois representation modulo an open ideal preserves
unramifiedness at `v`. -/
theorem IsUnramifiedAtPlace.reduceModIdeal [IsTopologicalRing R] {ρ : MatrixGaloisRep K n R}
    {v : HeightOneSpectrum (𝓞 K)} (hur : ρ.IsUnramifiedAtPlace v) (I : Ideal R)
    [TopologicalSpace (R ⧸ I)] [DiscreteTopology (R ⧸ I)] (hI : IsOpen (I : Set R)) :
    (ρ.reduceModIdeal I hI).IsUnramifiedAtPlace v := hur.mapRingHom _ _

/-- For fixed `τ`, any two geometric Frobenius lifts at `v` have equal image under an unramified
representation `ρ`. -/
theorem apply_eq_of_isSepGeomFrobeniusLift {ρ : MatrixGaloisRep K n R}
    {v : HeightOneSpectrum (𝓞 K)} (hur : ρ.IsUnramifiedAtPlace v)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ₁ Φ₂ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ₁ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₁)
    (hΦ₂ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₂) :
    ρ (absoluteGaloisGroupMap τ Φ₁) = ρ (absoluteGaloisGroupMap τ Φ₂) := by
  have hker := isUnramifiedAtPlace_iff.mp hur τ
    (inv_mul_absoluteGaloisGroupMap_mem_localInertiaSubgroup τ hΦ₁ hΦ₂)
  rwa [map_mul, map_inv, inv_mul_eq_one] at hker

/-- For any two embeddings `τ₁, τ₂` and geometric Frobenius lifts `Φ₁, Φ₂`, their images under an
unramified `ρ` are conjugate in `GL (Fin n) R`. -/
theorem exists_conj_of_isSepGeomFrobeniusLift {ρ : MatrixGaloisRep K n R}
    {v : HeightOneSpectrum (𝓞 K)} (hur : ρ.IsUnramifiedAtPlace v)
    (τ₁ τ₂ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ₁ Φ₂ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ₁ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₁)
    (hΦ₂ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₂) :
    ∃ u : GL (Fin n) R,
      u * ρ (absoluteGaloisGroupMap τ₁ Φ₁) * u⁻¹ = ρ (absoluteGaloisGroupMap τ₂ Φ₂) := by
  obtain ⟨g, rfl⟩ := τ₁.exists_comp_eq_of_normal τ₂
  refine ⟨(ρ g)⁻¹, ?_⟩
  rw [apply_eq_of_isSepGeomFrobeniusLift hur τ₁ hΦ₁ hΦ₂,
    ← apply_eq_of_isSepGeomFrobeniusLift hur (τ₁.comp g) hΦ₂ hΦ₂,
    absoluteGaloisGroupMap_comp, map_mul, map_mul, map_inv, inv_inv]

private lemma exists_geomFrobInvariants (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) :
    (∃ P : Polynomial R, ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
      (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
      IsSepGeomFrobeniusLift (v.adicCompletion K) Φ →
        P = (ρ (absoluteGaloisGroupMap τ Φ) : Matrix (Fin n) (Fin n) R).charpolyRev) ∧
    (∃ a : R, ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
      (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
      IsSepGeomFrobeniusLift (v.adicCompletion K) Φ →
        a = (ρ (absoluteGaloisGroupMap τ Φ) : Matrix (Fin n) (Fin n) R).trace) ∧
    (∃ d : Rˣ, ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
      (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
      IsSepGeomFrobeniusLift (v.adicCompletion K) Φ →
        d = Matrix.GeneralLinearGroup.det (ρ (absoluteGaloisGroupMap τ Φ))) := by
  obtain ⟨τ₀⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  refine ⟨⟨(ρ (absoluteGaloisGroupMap τ₀ Φ₀) : Matrix (Fin n) (Fin n) R).charpolyRev,
      fun τ Φ hΦ ↦ ?_⟩,
    ⟨(ρ (absoluteGaloisGroupMap τ₀ Φ₀) : Matrix (Fin n) (Fin n) R).trace, fun τ Φ hΦ ↦ ?_⟩,
    ⟨Matrix.GeneralLinearGroup.det (ρ (absoluteGaloisGroupMap τ₀ Φ₀)), fun τ Φ hΦ ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := exists_conj_of_isSepGeomFrobeniusLift hur τ₀ τ hΦ₀ hΦ
    rw [← hu, Units.val_mul, Units.val_mul, charpolyRev_conj_gl]
  · obtain ⟨u, hu⟩ := exists_conj_of_isSepGeomFrobeniusLift hur τ₀ τ hΦ₀ hΦ
    rw [← hu, trace_conj_gl]
  · obtain ⟨u, hu⟩ := exists_conj_of_isSepGeomFrobeniusLift hur τ₀ τ hΦ₀ hΦ
    rw [← hu, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

/-- Geometric Frobenius Euler polynomial `P_{v, ρ}(T) = det(I_n - T ρ(τ*(Φ_v))) ∈ R[T]`. -/
def geomFrobEulerPoly (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) : Polynomial R := (exists_geomFrobInvariants ρ v hur).1.choose

/-- Geometric Frobenius trace `tr(ρ(τ*(Φ_v))) ∈ R`. -/
def geomFrobTrace (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) : R := (exists_geomFrobInvariants ρ v hur).2.1.choose

/-- Geometric Frobenius determinant `det(ρ(τ*(Φ_v))) ∈ Rˣ`. -/
def geomFrobDet (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) : Rˣ := (exists_geomFrobInvariants ρ v hur).2.2.choose

/-- Evaluation of `geomFrobEulerPoly` along any embedding `τ` and geometric Frobenius lift `Φ`. -/
theorem geomFrobEulerPoly_eq (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ) :
    ρ.geomFrobEulerPoly v hur =
      (ρ (absoluteGaloisGroupMap τ Φ) : Matrix (Fin n) (Fin n) R).charpolyRev :=
  (exists_geomFrobInvariants ρ v hur).1.choose_spec τ Φ hΦ

/-- Evaluation of `geomFrobTrace` along any embedding `τ` and geometric Frobenius lift `Φ`. -/
theorem geomFrobTrace_eq (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ) :
    ρ.geomFrobTrace v hur = (ρ (absoluteGaloisGroupMap τ Φ) : Matrix (Fin n) (Fin n) R).trace :=
  (exists_geomFrobInvariants ρ v hur).2.1.choose_spec τ Φ hΦ

/-- Evaluation of `geomFrobDet` along any embedding `τ` and geometric Frobenius lift `Φ`. -/
theorem geomFrobDet_eq (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ) :
    ρ.geomFrobDet v hur = Matrix.GeneralLinearGroup.det (ρ (absoluteGaloisGroupMap τ Φ)) :=
  (exists_geomFrobInvariants ρ v hur).2.2.choose_spec τ Φ hΦ

@[simp] theorem coeff_geomFrobEulerPoly_zero (ρ : MatrixGaloisRep K n R)
    (v : HeightOneSpectrum (𝓞 K)) (hur : ρ.IsUnramifiedAtPlace v) :
    (ρ.geomFrobEulerPoly v hur).coeff 0 = 1 := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [ρ.geomFrobEulerPoly_eq v hur τ hΦ, Matrix.coeff_charpolyRev_zero]

@[simp] theorem geomFrobEulerPoly_conj [IsTopologicalSemiring R] (P : GL (Fin n) R)
    (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : (ρ.conj P).IsUnramifiedAtPlace v) :
    (ρ.conj P).geomFrobEulerPoly v hur =
      ρ.geomFrobEulerPoly v ((isUnramifiedAtPlace_conj_iff P ρ v).mp hur) := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [geomFrobEulerPoly_eq _ v _ τ hΦ, geomFrobEulerPoly_eq _ v _ τ hΦ, conj_apply,
    Units.val_mul, Units.val_mul, charpolyRev_conj_gl]

@[simp] theorem geomFrobTrace_conj [IsTopologicalSemiring R] (P : GL (Fin n) R)
    (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : (ρ.conj P).IsUnramifiedAtPlace v) :
    (ρ.conj P).geomFrobTrace v hur =
      ρ.geomFrobTrace v ((isUnramifiedAtPlace_conj_iff P ρ v).mp hur) := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [geomFrobTrace_eq _ v _ τ hΦ, geomFrobTrace_eq _ v _ τ hΦ, conj_apply, trace_conj_gl]

@[simp] theorem geomFrobDet_conj [IsTopologicalSemiring R] (P : GL (Fin n) R)
    (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : (ρ.conj P).IsUnramifiedAtPlace v) :
    (ρ.conj P).geomFrobDet v hur =
      ρ.geomFrobDet v ((isUnramifiedAtPlace_conj_iff P ρ v).mp hur) := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [geomFrobDet_eq _ v _ τ hΦ, geomFrobDet_eq _ v _ τ hΦ, conj_apply, map_mul, map_mul,
    map_inv, mul_right_comm, mul_inv_cancel, one_mul]

/-- Compatibility of `geomFrobEulerPoly` with continuous ring homomorphisms `φ : R →+* S`. -/
theorem geomFrobEulerPoly_mapRingHom (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) (φ : R →+* S) (hφ : Continuous φ) :
    (ρ.mapRingHom φ hφ).geomFrobEulerPoly v (hur.mapRingHom φ hφ) =
      (ρ.geomFrobEulerPoly v hur).map φ := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [geomFrobEulerPoly_eq _ v _ τ hΦ, geomFrobEulerPoly_eq _ v _ τ hΦ, mapRingHom_apply,
    Matrix.GeneralLinearGroup.coe_map_eq, Matrix.charpolyRev_map]

/-- Compatibility of `geomFrobTrace` with continuous ring homomorphisms `φ : R →+* S`. -/
theorem geomFrobTrace_mapRingHom (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) (φ : R →+* S) (hφ : Continuous φ) :
    (ρ.mapRingHom φ hφ).geomFrobTrace v (hur.mapRingHom φ hφ) = φ (ρ.geomFrobTrace v hur) := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [geomFrobTrace_eq _ v _ τ hΦ, geomFrobTrace_eq _ v _ τ hΦ, mapRingHom_apply,
    Matrix.GeneralLinearGroup.coe_map_eq, ← AddMonoidHom.map_trace]

/-- Compatibility of `geomFrobDet` with continuous ring homomorphisms `φ : R →+* S`. -/
theorem geomFrobDet_mapRingHom (ρ : MatrixGaloisRep K n R) (v : HeightOneSpectrum (𝓞 K))
    (hur : ρ.IsUnramifiedAtPlace v) (φ : R →+* S) (hφ : Continuous φ) :
    (ρ.mapRingHom φ hφ).geomFrobDet v (hur.mapRingHom φ hφ) =
      Units.map φ.toMonoidHom (ρ.geomFrobDet v hur) := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  ext
  rw [geomFrobDet_eq _ v _ τ hΦ, geomFrobDet_eq _ v _ τ hΦ, Units.coe_map,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    mapRingHom_apply, Matrix.GeneralLinearGroup.coe_map_eq]
  exact (φ.map_det _).symm

end UnramifiedFrobenius
end MatrixGaloisRep

/-- **Existence of a `G_K`-stable valuation lattice.** Every continuous representation of
`AbsoluteGaloisGroup K` on a finite-dimensional vector space `V` over a nonarchimedean local field
`E` admits a `G_K`-stable full `𝒪[E]`-lattice. -/
theorem exists_galoisStableLattice (K : Type*) [Field K]
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (V : Type*) [AddCommGroup V] [Module E V] [Module 𝒪[E] V] [IsScalarTower 𝒪[E] E V]
    [TopologicalSpace V] [IsModuleTopology E V] [FiniteDimensional E V]
    (ρ : ContinuousRep (AbsoluteGaloisGroup K) E V) :
    ∃ Λ : Submodule 𝒪[E] V,
      Λ.IsFullLattice E ∧ ∀ (g : AbsoluteGaloisGroup K), ∀ x ∈ Λ, ρ g x ∈ Λ := by
  obtain ⟨M⟩ : Nonempty (GaloisLattice.IntegralModel 𝒪[E] ρ) :=
    GaloisLattice.IntegralModel.nonempty ρ
  exact ⟨M.lattice, M.isFullLattice, M.stable⟩

/-- Diagonal embedding `Rˣ →ₜ* GL (Fin 2) R` sending `u ↦ diag(1, u)`. -/
def diagTwoUnitsContinuousHom (R : Type*) [CommRing R] [TopologicalSpace R] :
    Rˣ →ₜ* GL (Fin 2) R where
  toFun u :=
    { val := Matrix.diagonal ![1, (u : R)]
      inv := Matrix.diagonal ![1, ((u⁻¹ : Rˣ) : R)]
      val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  continuous_toFun := Matrix.GeneralLinearGroup.continuous_iff_val_and_inv.mpr
    ⟨continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact Units.continuous_val,
      continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact continuous_const | exact Units.continuous_coe_inv⟩

private lemma localCyclotomicCharacter_symm_eq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (g : AbsoluteGaloisGroup K) :
    localCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g) =
      cyclotomicCharacter (SeparableClosure K) p g.toRingEquiv := by
  have h1 : localCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g) =
      cyclotomicCharacter (SeparableClosure K) p
        (absoluteGaloisGroupRestrictEquiv K
          ((absoluteGaloisGroupRestrictEquiv K).symm g)).toRingEquiv := by
    rw [localCyclotomicCharacter_apply]
    exact cyclotomicCharacter_eq_of_injective p
      (FaithfulSMul.algebraMap_injective (SeparableClosure K) (AlgebraicClosure K))
      (fun _ x _ ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply K _ x).symm)
      fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K
  rwa [(absoluteGaloisGroupRestrictEquiv K).apply_symm_apply] at h1

private lemma prime_coprime_ringChar_residueField {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    p.Coprime (ringChar 𝓀[v.adicCompletion K]) := by
  have hpndvd : ¬ ringChar 𝓀[v.adicCompletion K] ∣ p :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hvp
  have hq_ne0 : ringChar 𝓀[v.adicCompletion K] ≠ 0 := fun h0 ↦ by
    have : CharP 𝓀[v.adicCompletion K] 0 := h0 ▸ ringChar.charP _
    have : CharZero 𝓀[v.adicCompletion K] := CharP.charP_to_charZero _
    exact not_finite 𝓀[v.adicCompletion K]
  have hq_prime : (ringChar 𝓀[v.adicCompletion K]).Prime :=
    (CharP.char_is_prime_or_zero 𝓀[v.adicCompletion K]
      (ringChar 𝓀[v.adicCompletion K])).resolve_right hq_ne0
  refine (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ hpndvd ?_
  have heq : p = ringChar 𝓀[v.adicCompletion K] :=
    ((hq_prime.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd).symm
  exact heq ▸ dvd_rfl

/-- The continuous $p$-adic cyclotomic character
`χ_{cyc, p} : AbsoluteGaloisGroup K →ₜ* ℤ_[p]ˣ` on the separable-closure absolute Galois group. -/
def padicCyclotomicChar (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    AbsoluteGaloisGroup K →ₜ* ℤ_[p]ˣ :=
  (continuousLocalCyclotomicCharacter p K).comp
    { toMonoidHom := (absoluteGaloisGroupRestrictEquiv K).symm.toMonoidHom
      continuous_toFun := (absoluteGaloisGroupRestrictEquiv K).symm.continuous }

/-- Definitional expansion of `padicCyclotomicChar`. -/
theorem padicCyclotomicChar_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    padicCyclotomicChar p K = (continuousLocalCyclotomicCharacter p K).comp
      { toMonoidHom := (absoluteGaloisGroupRestrictEquiv K).symm.toMonoidHom
        continuous_toFun := (absoluteGaloisGroupRestrictEquiv K).symm.continuous } := (rfl)

@[simp, grind =] theorem padicCyclotomicChar_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (g : AbsoluteGaloisGroup K) :
    padicCyclotomicChar p K g = cyclotomicCharacter (SeparableClosure K) p g.toRingEquiv := by
  change continuousLocalCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm g) = _
  rw [continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_symm_eq]

/-- Over a number field `K`, `padicCyclotomicChar p K` is trivial on every embedded local inertia
subgroup at a finite place `v` not dividing `p`. -/
theorem padicCyclotomicChar_eq_one_of_mem_localInertiaSubgroup (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : AbsoluteGaloisGroup K} (hg : g ∈ localInertiaSubgroup v τ) :
    padicCyclotomicChar p K g = 1 := by
  obtain ⟨h, hh, rfl⟩ := mem_localInertiaSubgroup_iff.mp hg
  rw [padicCyclotomicChar_apply, cyclotomicCharacter_absoluteGaloisGroupMap p τ h,
    ← localCyclotomicCharacter_symm_eq p (v.adicCompletion K)]
  exact localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p
    (prime_coprime_ringChar_residueField hvp)
    ((mem_sepClosureInertiaSubgroup_iff (v.adicCompletion K)).mp hh)

/-- On an embedded geometric Frobenius lift at a finite place `v` not dividing `p`, the $p$-adic
cyclotomic character evaluates to the inverse of the residue field cardinality `q_v`. -/
theorem padicCyclotomicChar_geomFrobLift_mul_card (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ) :
    ((padicCyclotomicChar p K (absoluteGaloisGroupMap τ Φ) : ℤ_[p]) : ℚ_[p]) *
      (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p]) = 1 := by
  have harith : IsArithFrobeniusLift (v.adicCompletion K)
      ((absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).symm Φ)⁻¹ :=
    (isGeomFrobeniusLift_iff (v.adicCompletion K)).mp
      ((isSepGeomFrobeniusLift_iff_symm (v.adicCompletion K)).mp hΦ)
  have hq := harith.coe_localCyclotomicCharacter p (prime_coprime_ringChar_residueField hvp)
  have hval : padicCyclotomicChar p K (absoluteGaloisGroupMap τ Φ) =
      localCyclotomicCharacter p (v.adicCompletion K)
        ((absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).symm Φ) := by
    rw [padicCyclotomicChar_apply, cyclotomicCharacter_absoluteGaloisGroupMap p τ Φ,
      localCyclotomicCharacter_symm_eq]
  have hmul : (padicCyclotomicChar p K (absoluteGaloisGroupMap τ Φ) : ℤ_[p]) *
      (Nat.card 𝓀[v.adicCompletion K] : ℤ_[p]) = 1 := by
    rw [hval, ← hq, map_inv, Units.mul_inv]
  simpa using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hmul

/-- The $p$-adic cyclotomic character `padicCyclotomicChar p ℚ : G_ℚ →ₜ* ℤ_[p]ˣ` is surjective for
every prime `p`. -/
theorem surjective_padicCyclotomicChar_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (padicCyclotomicChar p ℚ) := fun u ↦ by
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  refine ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, ?_⟩
  change continuousLocalCyclotomicCharacter p ℚ
    ((absoluteGaloisGroupRestrictEquiv ℚ).symm (absoluteGaloisGroupRestrictEquiv ℚ σ)) = u
  rw [ContinuousMulEquiv.symm_apply_apply, continuousLocalCyclotomicCharacter_apply, hσ]

/-- For every prime `p`, `padicCyclotomicChar p ℚ` is nontrivial. -/
theorem exists_padicCyclotomicChar_rat_ne_one (p : ℕ) [Fact p.Prime] :
    ∃ g : AbsoluteGaloisGroup ℚ, padicCyclotomicChar p ℚ g ≠ 1 := by
  obtain ⟨g, hg⟩ := surjective_padicCyclotomicChar_rat p (-1)
  refine ⟨g, fun h ↦ ?_⟩
  have h1 : ((-1 : ℤ_[p]) : ℚ_[p]) = 1 := by
    simpa [h] using congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p])) hg.symm
  norm_num at h1

/-- The $2$-dimensional $p$-adic cyclotomic diagonal matrix Galois representation
`g ↦ diag(1, χ_{cyc, p}(g))` of a field `K` valued in `GL (Fin 2) ℤ_[p]`. -/
def cyclotomicDiagMatrixRep (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    MatrixGaloisRep K 2 ℤ_[p] := (diagTwoUnitsContinuousHom ℤ_[p]).comp (padicCyclotomicChar p K)

@[simp, grind =] theorem cyclotomicDiagMatrixRep_val (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (g : AbsoluteGaloisGroup K) :
    (cyclotomicDiagMatrixRep p K g : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      Matrix.diagonal ![1, (cyclotomicCharacter (SeparableClosure K) p g.toRingEquiv : ℤ_[p])] := by
  change (diagTwoUnitsContinuousHom ℤ_[p] (padicCyclotomicChar p K g) :
      Matrix (Fin 2) (Fin 2) ℤ_[p]) = _
  rw [padicCyclotomicChar_apply]; rfl

/-- Over any number field `K`, `cyclotomicDiagMatrixRep p K` is unramified at every finite place
`v` not dividing `p`. -/
theorem isUnramifiedAtPlace_cyclotomicDiagMatrixRep (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    (cyclotomicDiagMatrixRep p K).IsUnramifiedAtPlace v := fun τ g hg ↦ by
  rw [MonoidHom.mem_ker]
  change (diagTwoUnitsContinuousHom ℤ_[p]) (padicCyclotomicChar p K g) = 1
  rw [padicCyclotomicChar_eq_one_of_mem_localInertiaSubgroup p hvp τ hg, map_one]

/-! ### 3. Module-level unramified Frobenius Euler polynomials -/

section ModuleFrobenius

/-- A `G_K`-module `V` is **unramified at a finite place `v`** if every embedded local inertia
subgroup `localInertiaSubgroup v τ` acts trivially on `V`. -/
def IsUnramifiedModuleAtPlace (K : Type*) [Field K] [NumberField K]
    (V : Type*) [AddMonoid V] [DistribMulAction (AbsoluteGaloisGroup K) V]
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
    ∀ g ∈ localInertiaSubgroup v τ, ∀ x : V, g • x = x

/-- Definitional expansion of `IsUnramifiedModuleAtPlace`. -/
theorem isUnramifiedModuleAtPlace_def (K : Type*) [Field K] [NumberField K]
    (V : Type*) [AddMonoid V] [DistribMulAction (AbsoluteGaloisGroup K) V]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsUnramifiedModuleAtPlace K V v =
      (∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ g ∈ localInertiaSubgroup v τ, ∀ x : V, g • x = x) := (rfl)

@[simp, grind =] theorem isUnramifiedModuleAtPlace_iff {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddMonoid V] [DistribMulAction (AbsoluteGaloisGroup K) V]
    {v : HeightOneSpectrum (𝓞 K)} :
    IsUnramifiedModuleAtPlace K V v ↔
      ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ g ∈ localInertiaSubgroup v τ, ∀ x : V, g • x = x := Iff.rfl

/-- Unramifiedness of a `G_K`-module `V` at `v` can be checked along a single embedding `τ`. -/
theorem isUnramifiedModuleAtPlace_iff_exists (K : Type*) [Field K] [NumberField K]
    (V : Type*) [AddMonoid V] [DistribMulAction (AbsoluteGaloisGroup K) V]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsUnramifiedModuleAtPlace K V v ↔
      ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ g ∈ localInertiaSubgroup v τ, ∀ x : V, g • x = x := by
  let N : Subgroup (AbsoluteGaloisGroup K) := (MulAction.toPermHom (AbsoluteGaloisGroup K) V).ker
  have hmem (g : AbsoluteGaloisGroup K) : g ∈ N ↔ ∀ x : V, g • x = x := by
    simp only [N, MonoidHom.mem_ker, Equiv.ext_iff, MulAction.toPermHom_apply,
      MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq]
  have hiff (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
      (∀ g ∈ localInertiaSubgroup v τ, ∀ x : V, g • x = x) ↔ localInertiaSubgroup v τ ≤ N :=
    ⟨fun h g hg ↦ (hmem g).mpr (h g hg), fun h g hg ↦ (hmem g).mp (h hg)⟩
  simp_rw [isUnramifiedModuleAtPlace_iff, hiff]
  exact (exists_localInertiaSubgroup_le_normal_iff_forall v N).symm

/-- A trivial `G_K`-module is unramified at every finite place `v`. -/
theorem isUnramifiedModuleAtPlace_of_trivial {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddMonoid V] [DistribMulAction (AbsoluteGaloisGroup K) V]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : V), g • x = x) (v : HeightOneSpectrum (𝓞 K)) :
    IsUnramifiedModuleAtPlace K V v := fun _ g _ x ↦ htriv g x

private lemma charpolyRev_toMatrix_conj {E V W ι κ : Type*} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Module.Basis ι E V) (b₂ : Module.Basis κ E W) (f : Module.End E V) (e : V ≃ₗ[E] W) :
    (LinearMap.toMatrix b₂ b₂ (e.toLinearMap.comp (f.comp e.symm.toLinearMap))).charpolyRev =
      (LinearMap.toMatrix b₁ b₁ f).charpolyRev := by
  let P : Matrix κ ι E := LinearMap.toMatrix b₁ b₂ e.toLinearMap
  let Q : Matrix ι κ E := LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp b₁ b₂ b₁,
      show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ e.symm_apply_apply x, LinearMap.toMatrix_id]
  have hmat : LinearMap.toMatrix b₂ b₂ (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) =
      P * LinearMap.toMatrix b₁ b₁ f * Q := by
    rw [LinearMap.toMatrix_comp b₂ b₁ b₂, LinearMap.toMatrix_comp b₂ b₁ b₁, Matrix.mul_assoc]
  rw [hmat, Matrix.charpolyRev_mul_comm (P * LinearMap.toMatrix b₁ b₁ f) Q,
    ← Matrix.mul_assoc, hQP, Matrix.one_mul]

section ModuleEnd
variable (E K V : Type*) [Field E] [Field K] [NumberField K]
  [AddCommGroup V] [Module E V] [DistribMulAction (AbsoluteGaloisGroup K) V]
  [SMulCommClass (AbsoluteGaloisGroup K) E V]

/-- The `E`-linear endomorphism of `V` given by the embedded local automorphism
`absoluteGaloisGroupMap τ Φ`. -/
def moduleGeomFrobEnd {v : HeightOneSpectrum (𝓞 K)}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (Φ : AbsoluteGaloisGroup (v.adicCompletion K)) : Module.End E V :=
  DistribSMul.toLinearMap E V (absoluteGaloisGroupMap τ Φ)

@[simp, grind =] theorem moduleGeomFrobEnd_apply {v : HeightOneSpectrum (𝓞 K)}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (Φ : AbsoluteGaloisGroup (v.adicCompletion K)) (x : V) :
    moduleGeomFrobEnd E K V τ Φ x = (absoluteGaloisGroupMap τ Φ) • x := (rfl)

variable {E K V} in
/-- For fixed `τ`, an unramified `G_K`-module `V` at `v` has the same Frobenius endomorphism for
all geometric Frobenius lifts at `v`. -/
theorem moduleGeomFrobEnd_eq_of_isSepGeomFrobeniusLift {v : HeightOneSpectrum (𝓞 K)}
    (hur : IsUnramifiedModuleAtPlace K V v)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ₁ Φ₂ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ₁ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₁)
    (hΦ₂ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ₂) :
    moduleGeomFrobEnd E K V τ Φ₁ = moduleGeomFrobEnd E K V τ Φ₂ := by
  ext x; simp only [moduleGeomFrobEnd_apply]
  have hinert := hur τ _ (inv_mul_absoluteGaloisGroupMap_mem_localInertiaSubgroup τ hΦ₁ hΦ₂) x
  rw [mul_smul, inv_smul_eq_iff] at hinert; exact hinert.symm

variable [FiniteDimensional E V]

private lemma exists_moduleGeomFrobEulerPoly (v : HeightOneSpectrum (𝓞 K))
    (hur : IsUnramifiedModuleAtPlace K V v) :
    ∃ P : Polynomial E,
      ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
        (Φ : AbsoluteGaloisGroup (v.adicCompletion K)),
        IsSepGeomFrobeniusLift (v.adicCompletion K) Φ →
          P = (LinearMap.toMatrix (Module.finBasis E V) (Module.finBasis E V)
            (moduleGeomFrobEnd E K V τ Φ)).charpolyRev := by
  obtain ⟨τ₀⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  refine ⟨(LinearMap.toMatrix (Module.finBasis E V) (Module.finBasis E V)
    (moduleGeomFrobEnd E K V τ₀ Φ₀)).charpolyRev, fun τ Φ hΦ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := τ₀.exists_comp_eq_of_normal τ
  let e : V ≃ₗ[E] V := DistribMulAction.toLinearEquiv E V g⁻¹
  have hconj : moduleGeomFrobEnd E K V (τ₀.comp g) Φ =
      e.toLinearMap.comp ((moduleGeomFrobEnd E K V τ₀ Φ₀).comp e.symm.toLinearMap) := by
    rw [moduleGeomFrobEnd_eq_of_isSepGeomFrobeniusLift hur (τ₀.comp g) hΦ hΦ₀]
    ext x; simp only [moduleGeomFrobEnd_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e, DistribMulAction.toLinearEquiv_apply, DistribMulAction.toLinearEquiv_symm_apply, inv_inv,
      absoluteGaloisGroupMap_comp, mul_smul]
  rw [hconj, charpolyRev_toMatrix_conj (Module.finBasis E V) (Module.finBasis E V) _ e]

/-- The **module-level geometric Frobenius Euler polynomial**
`P_{v, V}(T) = det(1 - T · Frob_v^{geom} | V) ∈ E[T]` for a finite-dimensional `E`-linear
representation `V` of `G_K` unramified at a finite place `v`. -/
def moduleGeomFrobEulerPoly (v : HeightOneSpectrum (𝓞 K))
    (hur : IsUnramifiedModuleAtPlace K V v) : Polynomial E :=
  (exists_moduleGeomFrobEulerPoly E K V v hur).choose

/-- Independence of `moduleGeomFrobEulerPoly` from the choice of `E`-basis `b`, local embedding
`τ`, and geometric Frobenius lift `Φ`. -/
theorem moduleGeomFrobEulerPoly_eq (v : HeightOneSpectrum (𝓞 K))
    (hur : IsUnramifiedModuleAtPlace K V v) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι E V)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : IsSepGeomFrobeniusLift (v.adicCompletion K) Φ) :
    moduleGeomFrobEulerPoly E K V v hur =
      (LinearMap.toMatrix b b (moduleGeomFrobEnd E K V τ Φ)).charpolyRev := by
  have h0 := (exists_moduleGeomFrobEulerPoly E K V v hur).choose_spec τ Φ hΦ
  change (exists_moduleGeomFrobEulerPoly E K V v hur).choose = _
  rw [h0]
  exact (charpolyRev_toMatrix_conj (Module.finBasis E V) b
    (moduleGeomFrobEnd E K V τ Φ) (LinearEquiv.refl E V)).symm

@[simp] theorem coeff_moduleGeomFrobEulerPoly_zero (v : HeightOneSpectrum (𝓞 K))
    (hur : IsUnramifiedModuleAtPlace K V v) :
    (moduleGeomFrobEulerPoly E K V v hur).coeff 0 = 1 := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [moduleGeomFrobEulerPoly_eq E K V v hur (Module.finBasis E V) τ hΦ,
    Matrix.coeff_charpolyRev_zero]

/-- On a trivial `G_K`-module `V`, `moduleGeomFrobEulerPoly` equals `(1 - X) ^ dim_E V`. -/
theorem moduleGeomFrobEulerPoly_of_trivial
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : V), g • x = x)
    (v : HeightOneSpectrum (𝓞 K)) (hur : IsUnramifiedModuleAtPlace K V v) :
    moduleGeomFrobEulerPoly E K V v hur = (1 - Polynomial.X) ^ Module.finrank E V := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [moduleGeomFrobEulerPoly_eq E K V v hur (Module.finBasis E V) τ hΦ]
  have hid : moduleGeomFrobEnd E K V τ Φ = LinearMap.id :=
    LinearMap.ext fun x ↦ htriv (absoluteGaloisGroupMap τ Φ) x
  rw [hid, LinearMap.toMatrix_id, show (1 : Matrix (Fin (Module.finrank E V))
      (Fin (Module.finrank E V)) E) = Matrix.diagonal (fun _ ↦ (1 : E)) from
      Matrix.diagonal_one.symm, Matrix.charpolyRev_diagonal]
  simp

/-- On a $1$-dimensional trivial `G_K`-module `V`, `moduleGeomFrobEulerPoly` equals `1 - X`. -/
theorem moduleGeomFrobEulerPoly_trivial
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : V), g • x = x)
    (hdim : Module.finrank E V = 1)
    (v : HeightOneSpectrum (𝓞 K)) (hur : IsUnramifiedModuleAtPlace K V v) :
    moduleGeomFrobEulerPoly E K V v hur = 1 - Polynomial.X := by
  rw [moduleGeomFrobEulerPoly_of_trivial E K V htriv v hur, hdim, pow_one]

end ModuleEnd

/-- An equivariant `E`-linear equivalence preserves `moduleGeomFrobEulerPoly`. -/
theorem moduleGeomFrobEulerPoly_eq_of_equiv {E K V W : Type*} [Field E] [Field K] [NumberField K]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [DistribMulAction (AbsoluteGaloisGroup K) V] [SMulCommClass (AbsoluteGaloisGroup K) E V]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    [DistribMulAction (AbsoluteGaloisGroup K) W] [SMulCommClass (AbsoluteGaloisGroup K) E W]
    (e : V ≃ₗ[E] W) (he : ∀ (g : AbsoluteGaloisGroup K) (x : V), e (g • x) = g • e x)
    (v : HeightOneSpectrum (𝓞 K)) (hurV : IsUnramifiedModuleAtPlace K V v)
    (hurW : IsUnramifiedModuleAtPlace K W v) :
    moduleGeomFrobEulerPoly E K W v hurW = moduleGeomFrobEulerPoly E K V v hurV := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [moduleGeomFrobEulerPoly_eq E K W v hurW (Module.finBasis E W) τ hΦ,
    moduleGeomFrobEulerPoly_eq E K V v hurV (Module.finBasis E V) τ hΦ]
  have hconj : moduleGeomFrobEnd E K W τ Φ =
      e.toLinearMap.comp ((moduleGeomFrobEnd E K V τ Φ).comp e.symm.toLinearMap) := by
    ext y; simp only [moduleGeomFrobEnd_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [he, e.apply_symm_apply]
  rw [hconj, charpolyRev_toMatrix_conj (Module.finBasis E V) (Module.finBasis E W) _ e]

end ModuleFrobenius

/-! ### 4. Canonical Kummer dual `V^*(1) = Hom_{ℚ_p}(V, ℚ_p(1))` -/

/-- The **Kummer dual** `V^*(1) = Hom_{ℚ_p}(V, ℚ_p(1))` of a `ℚ_[p]`-representation `V` of
`AbsoluteGaloisGroup K`, equipped with the contragredient cyclotomic-twisted Galois action
`(g • φ)(x) = χ_{cyc, p}(g) · φ(g⁻¹ • x)` and the pointwise (module) topology. -/
@[ext]
structure KummerDual (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] where
  /-- Construct a Kummer dual functional from a `ℚ_[p]`-linear functional `V →ₗ[ℚ_[p]] ℚ_[p]`. -/
  ofLinearMap ::
  /-- Underlying `ℚ_[p]`-linear functional `V →ₗ[ℚ_[p]] ℚ_[p]`. -/
  toLinearMap : V →ₗ[ℚ_[p]] ℚ_[p]

namespace KummerDual

private lemma continuous_sum_padic {X ι : Type*} [TopologicalSpace X] {p : ℕ} [Fact p.Prime]
    (s : Finset ι) {f : ι → X → ℚ_[p]} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- Additive commutative group structure on `KummerDual p K V`. -/
instance instAddCommGroupKummerDual : AddCommGroup (KummerDual p K V) where
  zero := ofLinearMap 0
  add φ ψ := ofLinearMap (φ.toLinearMap + ψ.toLinearMap)
  neg φ := ofLinearMap (-φ.toLinearMap)
  sub φ ψ := ofLinearMap (φ.toLinearMap - ψ.toLinearMap)
  nsmul n φ := ofLinearMap (n • φ.toLinearMap)
  zsmul z φ := ofLinearMap (z • φ.toLinearMap)
  add_assoc _ _ _ := KummerDual.ext (add_assoc _ _ _)
  zero_add _ := KummerDual.ext (zero_add _)
  add_zero _ := KummerDual.ext (add_zero _)
  neg_add_cancel _ := KummerDual.ext (neg_add_cancel _)
  add_comm _ _ := KummerDual.ext (add_comm _ _)
  sub_eq_add_neg _ _ := KummerDual.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := KummerDual.ext (zero_smul ℕ _)
  nsmul_succ n φ := KummerDual.ext (succ_nsmul φ.toLinearMap n)
  zsmul_zero' _ := KummerDual.ext (zero_smul ℤ _)
  zsmul_succ' n φ := KummerDual.ext (SubNegMonoid.zsmul_succ' n φ.toLinearMap)
  zsmul_neg' n φ := KummerDual.ext (SubNegMonoid.zsmul_neg' n φ.toLinearMap)

@[simp, grind =] theorem toLinearMap_zero : (0 : KummerDual p K V).toLinearMap = 0 := (rfl)

@[simp, grind =] theorem toLinearMap_add (φ ψ : KummerDual p K V) :
    (φ + ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := (rfl)

@[simp, grind =] theorem toLinearMap_neg (φ : KummerDual p K V) :
    (-φ).toLinearMap = -φ.toLinearMap := (rfl)

@[simp, grind =] theorem toLinearMap_sub (φ ψ : KummerDual p K V) :
    (φ - ψ).toLinearMap = φ.toLinearMap - ψ.toLinearMap := (rfl)

/-- `ℚ_[p]`-vector space structure on `KummerDual p K V`. -/
instance instModuleKummerDual : Module ℚ_[p] (KummerDual p K V) where
  smul c φ := ofLinearMap (c • φ.toLinearMap)
  one_smul _ := KummerDual.ext (one_smul ℚ_[p] _)
  mul_smul _ _ _ := KummerDual.ext (mul_smul _ _ _)
  smul_zero _ := KummerDual.ext (smul_zero _)
  smul_add _ _ _ := KummerDual.ext (smul_add _ _ _)
  add_smul _ _ _ := KummerDual.ext (add_smul _ _ _)
  zero_smul _ := KummerDual.ext (zero_smul ℚ_[p] _)

@[simp, grind =] theorem toLinearMap_smul (c : ℚ_[p]) (φ : KummerDual p K V) :
    (c • φ).toLinearMap = c • φ.toLinearMap := (rfl)

/-- `ℤ_[p]`-module structure on `KummerDual p K V` via scalar restriction from `ℚ_[p]`. -/
instance instModulePadicIntKummerDual : Module ℤ_[p] (KummerDual p K V) :=
  Module.compHom (KummerDual p K V) (algebraMap ℤ_[p] ℚ_[p])

@[simp, grind =] theorem toLinearMap_smul_padicInt (a : ℤ_[p]) (φ : KummerDual p K V) :
    (a • φ).toLinearMap = (a : ℚ_[p]) • φ.toLinearMap := (rfl)

/-- Compatibility tower `ℤ_[p] → ℚ_[p]` on `KummerDual p K V`. -/
instance instIsScalarTowerPadicIntKummerDual : IsScalarTower ℤ_[p] ℚ_[p] (KummerDual p K V) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable (p K V) in
/-- Canonical `ℚ_[p]`-linear equivalence `KummerDual p K V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] V`. -/
def linearEquivDual : KummerDual p K V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] V where
  toFun := toLinearMap
  invFun := ofLinearMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquivDual_apply (φ : KummerDual p K V) :
    linearEquivDual p K V φ = φ.toLinearMap := (rfl)

@[simp, grind =] theorem linearEquivDual_symm_apply (f : Module.Dual ℚ_[p] V) :
    (linearEquivDual p K V).symm f = ofLinearMap f := (rfl)

/-- Finite-dimensionality of `KummerDual p K V` when `V` is finite-dimensional over `ℚ_[p]`. -/
instance instFiniteDimensionalKummerDual [FiniteDimensional ℚ_[p] V] :
    FiniteDimensional ℚ_[p] (KummerDual p K V) :=
  Module.Finite.equiv (linearEquivDual p K V).symm

/-- `KummerDual p K V` has the same `ℚ_[p]`-dimension as `V`. -/
theorem finrank_eq :
    Module.finrank ℚ_[p] (KummerDual p K V) = Module.finrank ℚ_[p] V := by
  rw [(linearEquivDual p K V).finrank_eq, Subspace.dual_finrank_eq]

end Algebra

section Topology
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- Pointwise topology on `KummerDual p K V` induced from `V → ℚ_[p]`. -/
instance instTopologicalSpaceKummerDual : TopologicalSpace (KummerDual p K V) :=
  TopologicalSpace.induced (fun φ : KummerDual p K V ↦ (φ.toLinearMap : V → ℚ_[p]))
    Pi.topologicalSpace

private lemma continuous_eval (x : V) :
    Continuous (fun φ : KummerDual p K V ↦ φ.toLinearMap x) :=
  (continuous_apply x).comp continuous_induced_dom

/-- `KummerDual p K V` is a topological additive group for the pointwise topology. -/
instance instIsTopologicalAddGroupKummerDual : IsTopologicalAddGroup (KummerDual p K V) where
  continuous_add := continuous_induced_rng.mpr <| continuous_pi fun x ↦
    ((continuous_eval x).comp continuous_fst).add ((continuous_eval x).comp continuous_snd)
  continuous_neg := continuous_induced_rng.mpr <| continuous_pi fun x ↦ (continuous_eval x).neg

/-- `KummerDual p K V` is a `T1Space` for the pointwise topology. -/
instance instT1SpaceKummerDual : T1Space (KummerDual p K V) :=
  t1Space_of_injective_of_continuous
    (fun _ _ h ↦ KummerDual.ext (LinearMap.ext (congrFun h))) continuous_induced_dom

/-- Continuous `ℚ_[p]`-scalar multiplication on `KummerDual p K V`. -/
instance instContinuousSMulPadicKummerDual : ContinuousSMul ℚ_[p] (KummerDual p K V) :=
  ⟨continuous_induced_rng.mpr <| continuous_pi fun x ↦
    continuous_fst.mul ((continuous_eval x).comp continuous_snd)⟩

/-- On a finite-dimensional `ℚ_[p]`-vector space `V`, the pointwise topology on `KummerDual p K V`
agrees with the canonical `ℚ_[p]`-module topology. -/
instance instIsModuleTopologyKummerDual [FiniteDimensional ℚ_[p] V] :
    IsModuleTopology ℚ_[p] (KummerDual p K V) := by
  let b := Module.finBasis ℚ_[p] V
  let e : (Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) ≃L[ℚ_[p]] KummerDual p K V :=
    { toFun := fun c ↦ ofLinearMap (∑ i, c i • b.coord i)
      invFun := fun φ i ↦ φ.toLinearMap (b i)
      left_inv := fun c ↦ funext fun i ↦ by
        simp [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
      right_inv := fun φ ↦ KummerDual.ext (b.sum_dual_apply_smul_coord φ.toLinearMap)
      map_add' := fun c d ↦ KummerDual.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r c ↦ KummerDual.ext (by simp [Finset.smul_sum, smul_smul])
      continuous_toFun := continuous_induced_rng.mpr <| continuous_pi fun x ↦ by
        change Continuous (fun c : Fin (Module.finrank ℚ_[p] V) → ℚ_[p] ↦
          (∑ i, c i • b.coord i) x)
        have hfun : (fun c : Fin (Module.finrank ℚ_[p] V) → ℚ_[p] ↦ (∑ i, c i • b.coord i) x) =
            fun c ↦ ∑ i, c i * b.repr x i := funext fun c ↦ by
          simp [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply]
        rw [hfun]
        exact continuous_sum_padic _ fun i _ ↦ (continuous_apply i).mul continuous_const
      continuous_invFun := continuous_pi fun i ↦ continuous_eval (b i) }
  exact IsModuleTopology.iso e

end Topology

section GaloisAction
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [DistribMulAction (AbsoluteGaloisGroup K) V] [SMulCommClass (AbsoluteGaloisGroup K) ℚ_[p] V]

/-- The contragredient cyclotomic-twisted Galois action on `KummerDual p K V`:
`(g • φ)(x) = χ_{cyc, p}(g) · φ(g⁻¹ • x)`. -/
instance instDistribMulActionKummerDual :
    DistribMulAction (AbsoluteGaloisGroup K) (KummerDual p K V) where
  smul g φ := ofLinearMap
    { toFun := fun x ↦ ((padicCyclotomicChar p K g : ℤ_[p]) : ℚ_[p]) * φ.toLinearMap (g⁻¹ • x)
      map_add' := fun x y ↦ by rw [smul_add, map_add, mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [smul_comm g⁻¹ c x, map_smul, smul_eq_mul, mul_left_comm] }
  one_smul φ := KummerDual.ext <| LinearMap.ext fun x ↦ by
    change ((padicCyclotomicChar p K 1 : ℤ_[p]) : ℚ_[p]) * φ.toLinearMap ((1 : _)⁻¹ • x) = _
    rw [map_one, Units.val_one, PadicInt.coe_one, inv_one, one_smul, one_mul]
  mul_smul g h φ := KummerDual.ext <| LinearMap.ext fun x ↦ by
    change ((padicCyclotomicChar p K (g * h) : ℤ_[p]) : ℚ_[p]) *
        φ.toLinearMap ((g * h)⁻¹ • x) =
      ((padicCyclotomicChar p K g : ℤ_[p]) : ℚ_[p]) *
        (((padicCyclotomicChar p K h : ℤ_[p]) : ℚ_[p]) * φ.toLinearMap (h⁻¹ • (g⁻¹ • x)))
    rw [map_mul, Units.val_mul, PadicInt.coe_mul, mul_inv_rev, mul_smul, mul_assoc]
  smul_zero g := KummerDual.ext <| LinearMap.ext fun _ ↦ mul_zero _
  smul_add g φ ψ := KummerDual.ext <| LinearMap.ext fun _ ↦ mul_add _ _ _

@[simp, grind =] theorem smul_apply (g : AbsoluteGaloisGroup K) (φ : KummerDual p K V) (x : V) :
    (g • φ).toLinearMap x =
      ((padicCyclotomicChar p K g : ℤ_[p]) : ℚ_[p]) * φ.toLinearMap (g⁻¹ • x) := (rfl)

/-- The Galois action on `KummerDual p K V` is `ℚ_[p]`-linear. -/
instance instSMulCommClassKummerDual :
    SMulCommClass (AbsoluteGaloisGroup K) ℚ_[p] (KummerDual p K V) where
  smul_comm g c φ := KummerDual.ext <| LinearMap.ext fun x ↦ by
    simp only [smul_apply, toLinearMap_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]

/-- The Galois action on `KummerDual p K V` is `ℤ_[p]`-linear. -/
instance instSMulCommClassPadicIntKummerDual :
    SMulCommClass (AbsoluteGaloisGroup K) ℤ_[p] (KummerDual p K V) where
  smul_comm g a φ := KummerDual.ext <| LinearMap.ext fun x ↦ by
    simp only [smul_apply, toLinearMap_smul_padicInt, LinearMap.smul_apply, smul_eq_mul,
      mul_left_comm]

/-- Joint continuity of the `AbsoluteGaloisGroup K`-action on `KummerDual p K V` when `V` is a
finite-dimensional continuous `G_K`-representation carrying the `ℚ_[p]`-module topology. -/
instance instContinuousSMulGaloisKummerDual [TopologicalSpace V] [IsModuleTopology ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [ContinuousSMul (AbsoluteGaloisGroup K) V] :
    ContinuousSMul (AbsoluteGaloisGroup K) (KummerDual p K V) where
  continuous_smul := continuous_induced_rng.mpr <| continuous_pi fun x ↦ by
    have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℚ_[p] V
    let b := Module.finBasis ℚ_[p] V
    have hcoe : Continuous (fun z : ℤ_[p] ↦ (z : ℚ_[p])) := PadicInt.isOpenEmbedding_coe.continuous
    have hval : Continuous (fun u : ℤ_[p]ˣ ↦ (u : ℤ_[p])) := Units.continuous_val
    have hchi : Continuous (fun q : AbsoluteGaloisGroup K × KummerDual p K V ↦
        ((padicCyclotomicChar p K q.1 : ℤ_[p]) : ℚ_[p])) :=
      hcoe.comp (hval.comp ((padicCyclotomicChar p K).continuous.comp continuous_fst))
    change Continuous (fun q : AbsoluteGaloisGroup K × KummerDual p K V ↦
      (q.1 • q.2).toLinearMap x)
    have hfun : (fun q : AbsoluteGaloisGroup K × KummerDual p K V ↦
        (q.1 • q.2).toLinearMap x) = fun q ↦
          ((padicCyclotomicChar p K q.1 : ℤ_[p]) : ℚ_[p]) *
            ∑ i, b.coord i (q.1⁻¹ • x) * q.2.toLinearMap (b i) := funext fun q ↦ by
      rw [smul_apply]; congr 1
      conv_lhs => rw [← b.sum_repr (q.1⁻¹ • x)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]
    rw [hfun]
    refine hchi.mul (continuous_sum_padic _ fun i _ ↦ ?_)
    exact ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp
      ((continuous_inv.comp continuous_fst).smul continuous_const)).mul
      ((continuous_eval (b i)).comp continuous_snd)

/-- If `V` is unramified at a finite place `v` of a number field `K` not dividing `p`, then
`KummerDual p K V` is also unramified at `v`. -/
theorem isUnramifiedModuleAtPlace_kummerDual [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (hur : IsUnramifiedModuleAtPlace K V v) (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    IsUnramifiedModuleAtPlace K (KummerDual p K V) v := fun τ g hg φ ↦
  KummerDual.ext <| LinearMap.ext fun x ↦ by
    rw [smul_apply, padicCyclotomicChar_eq_one_of_mem_localInertiaSubgroup p hvp τ hg,
      Units.val_one, PadicInt.coe_one, one_mul, hur τ g⁻¹ (inv_mem hg) x]

/-- On a trivial `G_K`-module `V`, `moduleGeomFrobEulerPoly` of `KummerDual p K V` at a finite
place `v` not dividing `p` equals `(1 - q_v⁻¹ X) ^ dim_{ℚ_p} V`. -/
theorem moduleGeomFrobEulerPoly_kummerDual_of_trivial [NumberField K] [FiniteDimensional ℚ_[p] V]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (x : V), g • x = x)
    {v : HeightOneSpectrum (𝓞 K)} (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hur : IsUnramifiedModuleAtPlace K (KummerDual p K V) v) :
    moduleGeomFrobEulerPoly ℚ_[p] K (KummerDual p K V) v hur =
      (1 - Polynomial.C (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p])⁻¹ * Polynomial.X) ^
        Module.finrank ℚ_[p] V := by
  obtain ⟨τ⟩ := exists_localSeparableClosureEmbedding v
  obtain ⟨Φ, hΦ⟩ := exists_isSepGeomFrobeniusLift (v.adicCompletion K)
  rw [moduleGeomFrobEulerPoly_eq ℚ_[p] K (KummerDual p K V) v hur
    (Module.finBasis ℚ_[p] (KummerDual p K V)) τ hΦ]
  have hchi : ((padicCyclotomicChar p K (absoluteGaloisGroupMap τ Φ) : ℤ_[p]) : ℚ_[p]) =
      (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p])⁻¹ :=
    eq_inv_of_mul_eq_one_left (padicCyclotomicChar_geomFrobLift_mul_card p hvp τ hΦ)
  have hend : moduleGeomFrobEnd ℚ_[p] K (KummerDual p K V) τ Φ =
      (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p])⁻¹ • LinearMap.id := by
    ext φ x
    simp only [moduleGeomFrobEnd_apply, smul_apply, htriv, hchi, LinearMap.smul_apply,
      LinearMap.id_apply, toLinearMap_smul, smul_eq_mul]
  rw [hend, map_smul, LinearMap.toMatrix_id,
    show (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p])⁻¹ •
        (1 : Matrix (Fin (Module.finrank ℚ_[p] (KummerDual p K V)))
          (Fin (Module.finrank ℚ_[p] (KummerDual p K V))) ℚ_[p]) =
      Matrix.diagonal (fun _ ↦ (Nat.card 𝓀[v.adicCompletion K] : ℚ_[p])⁻¹) by
        ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.charpolyRev_diagonal]
  simp [KummerDual.finrank_eq]

end GaloisAction

/-- Over `ℚ`, any `G_ℚ`-fixed element of `KummerDual p ℚ V` vanishes whenever `G_ℚ` acts trivially
on `V`. -/
theorem eq_zero_of_forall_smul_eq_kummerDual_rat (p : ℕ) [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [DistribMulAction (AbsoluteGaloisGroup ℚ) V] [SMulCommClass (AbsoluteGaloisGroup ℚ) ℚ_[p] V]
    (htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (x : V), g • x = x)
    {φ : KummerDual p ℚ V} (hφ : ∀ g : AbsoluteGaloisGroup ℚ, g • φ = φ) : φ = 0 := by
  obtain ⟨g, hg⟩ := exists_padicCyclotomicChar_rat_ne_one p
  have hsub_ne : ((padicCyclotomicChar p ℚ g : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := fun h0 ↦
    hg (Units.ext (PadicInt.ext (sub_eq_zero.mp h0)))
  refine KummerDual.ext <| LinearMap.ext fun x ↦ ?_
  have hx := congrArg (fun ψ : KummerDual p ℚ V ↦ ψ.toLinearMap x) (hφ g)
  rw [smul_apply, htriv g⁻¹ x] at hx
  have hmul : (((padicCyclotomicChar p ℚ g : ℤ_[p]) : ℚ_[p]) - 1) * φ.toLinearMap x = 0 := by
    rw [sub_mul, one_mul, hx, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hsub_ne

end KummerDual

/-! ### 5. Dual `ℤ_[p]`-lattices, lattice openness, and discrete torsion quotients -/

section DualLattice
variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]

/-- The **dual `ℤ_[p]`-lattice** `T^*(1) = {φ ∈ V^*(1) | ∀ x ∈ T, ‖φ(x)‖ ≤ 1}` in
`KummerDual p K V` attached to a `ℤ_[p]`-submodule `T ≤ V`. -/
def dualLattice (T : Submodule ℤ_[p] V) : Submodule ℤ_[p] (KummerDual p K V) where
  carrier := {φ | ∀ x ∈ T, ‖φ.toLinearMap x‖ ≤ 1}
  add_mem' {φ ψ} hφ hψ x hx :=
    (Padic.nonarchimedean (φ.toLinearMap x) (ψ.toLinearMap x)).trans (max_le (hφ x hx) (hψ x hx))
  zero_mem' _ _ := by simp
  smul_mem' a {φ} hφ x hx := by
    change ‖(a : ℚ_[p]) * φ.toLinearMap x‖ ≤ 1
    rw [norm_mul, PadicInt.norm_coe]
    calc ‖a‖ * ‖φ.toLinearMap x‖ ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one a) (hφ x hx) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

@[simp, grind =] theorem mem_dualLattice_iff {T : Submodule ℤ_[p] V} {φ : KummerDual p K V} :
    φ ∈ dualLattice K T ↔ ∀ x ∈ T, ‖φ.toLinearMap x‖ ≤ 1 := Iff.rfl

/-- Membership in `dualLattice K T` is equivalent to taking `ℤ_[p]`-values on `T`. -/
theorem mem_dualLattice_iff_exists {T : Submodule ℤ_[p] V} {φ : KummerDual p K V} :
    φ ∈ dualLattice K T ↔ ∀ x ∈ T, ∃ a : ℤ_[p], (a : ℚ_[p]) = φ.toLinearMap x :=
  ⟨fun h x hx ↦ ⟨⟨φ.toLinearMap x, h x hx⟩, rfl⟩,
    fun h x hx ↦ let ⟨a, ha⟩ := h x hx; ha ▸ a.2⟩

/-- If `T ≤ V` is `G_K`-stable, then `dualLattice K T ≤ KummerDual p K V` is `G_K`-stable. -/
theorem smul_mem_dualLattice [DistribMulAction (AbsoluteGaloisGroup K) V]
    [SMulCommClass (AbsoluteGaloisGroup K) ℚ_[p] V] (T : Submodule ℤ_[p] V)
    (hT : ∀ (g : AbsoluteGaloisGroup K), ∀ x ∈ T, g • x ∈ T)
    (g : AbsoluteGaloisGroup K) {φ : KummerDual p K V} (hφ : φ ∈ dualLattice K T) :
    g • φ ∈ dualLattice K T := by
  rw [mem_dualLattice_iff] at hφ ⊢; intro x hx
  rw [KummerDual.smul_apply, norm_mul, PadicInt.norm_coe,
    PadicInt.isUnit_iff.mp (padicCyclotomicChar p K g).isUnit, one_mul]
  exact hφ (g⁻¹ • x) (hT g⁻¹ x hx)

variable [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- If `T` is a full `ℤ_[p]`-lattice in `V`, then `dualLattice K T` is a full `ℤ_[p]`-lattice in
`KummerDual p K V`. -/
theorem isLattice_dualLattice (T : Submodule ℤ_[p] V) (hT : T.IsFullLattice ℚ_[p]) :
    (dualLattice K T).IsFullLattice ℚ_[p] := by
  classical
  have : Module.Finite ℚ_[p] V := Module.Finite.of_isFullLattice (A := ℚ_[p]) T
  have : Module.Finite ℤ_[p] T := Submodule.IsLattice.finite ℚ_[p] T
  have : Module.Free ℤ_[p] T := Submodule.IsLattice.free ℚ_[p] T
  let bT := Module.Free.chooseBasis ℤ_[p] T
  let bV := bT.extendOfIsFullLattice ℚ_[p]
  let bDual : Module.Basis (Module.Free.ChooseBasisIndex ℤ_[p] T) ℚ_[p] (KummerDual p K V) :=
    bV.dualBasis.map (KummerDual.linearEquivDual p K V).symm
  have hdual_eq : dualLattice K T = Submodule.span ℤ_[p] (Set.range bDual) := by
    refine le_antisymm ?_ ?_
    · intro φ hφ
      let coeff (i : Module.Free.ChooseBasisIndex ℤ_[p] T) : ℤ_[p] :=
        ⟨φ.toLinearMap (bV i), (mem_dualLattice_iff K).mp hφ (bV i)
          (by rw [Module.Basis.extendOfIsFullLattice_apply]; exact (bT i).2)⟩
      have hrepr : φ = ∑ i, coeff i • bDual i := by
        refine KummerDual.ext ?_
        have hsum : (∑ i, coeff i • bDual i).toLinearMap =
            ∑ i, φ.toLinearMap (bV i) • bV.coord i := by
          change KummerDual.linearEquivDual p K V _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (coeff i : ℚ_[p]) • (bDual i).toLinearMap = _
          simp only [coeff, bDual, Module.Basis.map_apply, KummerDual.linearEquivDual_symm_apply,
            Module.Basis.coe_dualBasis]
        rw [hsum, bV.sum_dual_apply_smul_coord φ.toLinearMap]
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, mem_dualLattice_iff]
      intro x hx
      let y : T := ⟨x, hx⟩
      have hx_sum : x = ∑ j, (bT.repr y j : ℚ_[p]) • bV j := by
        have h := congrArg (Subtype.val : T → V) (bT.sum_repr y).symm
        change x = (∑ j, bT.repr y j • bT j : T).1 at h
        rw [h, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, ← algebraMap_smul ℚ_[p], PadicInt.algebraMap_apply,
          Module.Basis.extendOfIsFullLattice_apply]
      have heval : (bDual i).toLinearMap x = (bT.repr y i : ℚ_[p]) := by
        have h1 : (bDual i).toLinearMap = bV.coord i := by simp [bDual, Module.Basis.coe_dualBasis]
        rw [h1, hx_sum, map_sum]
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [heval, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
  rw [hdual_eq]
  exact Submodule.isFullLattice_span (Set.finite_range bDual) bDual.span_eq

/-- Typeclass instance witnessing that `dualLattice K T` is a full `ℤ_[p]`-lattice whenever `T` is
a full `ℤ_[p]`-lattice. -/
instance instIsLatticeDualLattice (T : Submodule ℤ_[p] V) [hT : T.IsFullLattice ℚ_[p]] :
    (dualLattice K T).IsFullLattice ℚ_[p] := isLattice_dualLattice K T hT

end DualLattice

/-- Every full `ℤ_[p]`-lattice `T` in a `ℚ_[p]`-vector space `V` with the `ℚ_[p]`-module topology
is open in `V`. -/
theorem isOpen_of_isLattice_padicInt {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[p] V]
    (T : Submodule ℤ_[p] V) [T.IsFullLattice ℚ_[p]] : IsOpen (T : Set V) := by
  have : Module.Finite ℚ_[p] V := Module.Finite.of_isFullLattice (A := ℚ_[p]) T
  have : Module.Finite ℤ_[p] T := Submodule.IsLattice.finite ℚ_[p] T
  have : Module.Free ℤ_[p] T := Submodule.IsLattice.free ℚ_[p] T
  let bT := Module.Free.chooseBasis ℤ_[p] T
  let bV := bT.extendOfIsFullLattice ℚ_[p]
  have hmem (x : V) : x ∈ T ↔ x ∈ Submodule.span ℤ_[p] (Set.range bV) := by
    rw [bT.span_range_extendOfIsFullLattice]
  have hT_eq : (T : Set V) = (TauCeti.ModuleTopology.equivFunHomeomorph bV) ⁻¹'
      Set.univ.pi (fun _ ↦ Set.range ((↑) : ℤ_[p] → ℚ_[p])) := by
    ext x
    rw [SetLike.mem_coe, hmem x, Module.Basis.mem_span_iff_repr_mem]
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_range,
      TauCeti.ModuleTopology.equivFunHomeomorph_apply, Module.Basis.equivFun_apply]
    exact forall_congr' fun _ ↦ Iff.rfl
  rw [hT_eq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ PadicInt.isOpenEmbedding_coe.isOpen_range).preimage
    (TauCeti.ModuleTopology.equivFunHomeomorph bV).continuous

/-- The **discrete torsion quotient** `V / T` attached to a `G_K`-stable `ℤ_[p]`-submodule `T ≤ V`,
packaged as a named structure carrying canonical `ℤ_[p]`-module, discrete-topology, and continuous
`AbsoluteGaloisGroup K`-action instances. -/
@[ext]
structure LatticeQuotient {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [DistribMulAction (AbsoluteGaloisGroup K) V]
    (T : Submodule ℤ_[p] V)
    (hT : ∀ (g : AbsoluteGaloisGroup K), ∀ x ∈ T, g • x ∈ T) where
  /-- Construct an element of `LatticeQuotient T hT` from a coset in `V ⧸ T`. -/
  ofQuotient ::
  /-- Underlying coset in `V ⧸ T`. -/
  toQuotient : V ⧸ T

namespace LatticeQuotient

section Basic
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
  [DistribMulAction (AbsoluteGaloisGroup K) V]
  (T : Submodule ℤ_[p] V)
  (hT : ∀ (g : AbsoluteGaloisGroup K), ∀ x ∈ T, g • x ∈ T)

/-- Canonical projection `V → LatticeQuotient T hT`. -/
def mk (x : V) : LatticeQuotient T hT := ofQuotient (Submodule.Quotient.mk x)

/-- Surjectivity of `LatticeQuotient.mk`. -/
theorem mk_surjective : Function.Surjective (mk T hT) := fun w ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective T w.toQuotient
  exact ⟨x, LatticeQuotient.ext hx⟩

/-- Additive commutative group structure on `LatticeQuotient T hT`. -/
instance instAddCommGroupLatticeQuotient : AddCommGroup (LatticeQuotient T hT) where
  zero := ofQuotient 0
  add a b := ofQuotient (a.toQuotient + b.toQuotient)
  neg a := ofQuotient (-a.toQuotient)
  sub a b := ofQuotient (a.toQuotient - b.toQuotient)
  nsmul n a := ofQuotient (n • a.toQuotient)
  zsmul z a := ofQuotient (z • a.toQuotient)
  add_assoc _ _ _ := LatticeQuotient.ext (add_assoc _ _ _)
  zero_add _ := LatticeQuotient.ext (zero_add _)
  add_zero _ := LatticeQuotient.ext (add_zero _)
  neg_add_cancel _ := LatticeQuotient.ext (neg_add_cancel _)
  add_comm _ _ := LatticeQuotient.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LatticeQuotient.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := LatticeQuotient.ext (zero_smul ℕ _)
  nsmul_succ n a := LatticeQuotient.ext (succ_nsmul a.toQuotient n)
  zsmul_zero' _ := LatticeQuotient.ext (zero_smul ℤ _)
  zsmul_succ' n a := LatticeQuotient.ext (SubNegMonoid.zsmul_succ' n a.toQuotient)
  zsmul_neg' n a := LatticeQuotient.ext (SubNegMonoid.zsmul_neg' n a.toQuotient)

/-- `ℤ_[p]`-module structure on `LatticeQuotient T hT`. -/
instance instModulePadicIntLatticeQuotient : Module ℤ_[p] (LatticeQuotient T hT) where
  smul a w := ofQuotient (a • w.toQuotient)
  one_smul _ := LatticeQuotient.ext (one_smul ℤ_[p] _)
  mul_smul _ _ _ := LatticeQuotient.ext (mul_smul _ _ _)
  smul_zero _ := LatticeQuotient.ext (smul_zero _)
  smul_add _ _ _ := LatticeQuotient.ext (smul_add _ _ _)
  add_smul _ _ _ := LatticeQuotient.ext (add_smul _ _ _)
  zero_smul _ := LatticeQuotient.ext (zero_smul ℤ_[p] _)

/-- Canonical `ℤ_[p]`-linear equivalence `LatticeQuotient T hT ≃ₗ[ℤ_[p]] (V ⧸ T)`. -/
def linearEquivQuotient : LatticeQuotient T hT ≃ₗ[ℤ_[p]] (V ⧸ T) where
  toFun := toQuotient
  invFun := ofQuotient
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquivQuotient_apply (w : LatticeQuotient T hT) :
    linearEquivQuotient T hT w = w.toQuotient := (rfl)

@[simp, grind =] theorem linearEquivQuotient_symm_apply (q : V ⧸ T) :
    (linearEquivQuotient T hT).symm q = ofQuotient q := (rfl)

@[simp, grind =] theorem mk_zero : mk T hT 0 = 0 := (rfl)

@[simp, grind =] theorem mk_add (x y : V) : mk T hT (x + y) = mk T hT x + mk T hT y := (rfl)

@[simp, grind =] theorem mk_neg (x : V) : mk T hT (-x) = -mk T hT x := (rfl)

@[simp, grind =] theorem mk_sub (x y : V) : mk T hT (x - y) = mk T hT x - mk T hT y := (rfl)

@[simp, grind =] theorem mk_smul_padicInt (a : ℤ_[p]) (x : V) :
    mk T hT (a • x) = a • mk T hT x := (rfl)

@[simp, grind =] theorem mk_eq_mk_iff {x y : V} : mk T hT x = mk T hT y ↔ x - y ∈ T := by
  simp only [mk, LatticeQuotient.ext_iff, Submodule.Quotient.eq]

@[simp, grind =] theorem mk_eq_zero_iff {x : V} : mk T hT x = 0 ↔ x ∈ T := by
  rw [← mk_zero, mk_eq_mk_iff, sub_zero]

/-- Discrete topology on `LatticeQuotient T hT`. -/
instance instTopologicalSpaceLatticeQuotient : TopologicalSpace (LatticeQuotient T hT) := ⊥

/-- `LatticeQuotient T hT` carries the discrete topology. -/
instance instDiscreteTopologyLatticeQuotient : DiscreteTopology (LatticeQuotient T hT) := ⟨rfl⟩

/-- `LatticeQuotient T hT` is a topological additive group. -/
instance instIsTopologicalAddGroupLatticeQuotient :
    IsTopologicalAddGroup (LatticeQuotient T hT) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- Induced `AbsoluteGaloisGroup K`-action on `LatticeQuotient T hT`. -/
instance instDistribMulActionLatticeQuotient :
    DistribMulAction (AbsoluteGaloisGroup K) (LatticeQuotient T hT) where
  smul g w := ofQuotient <| QuotientAddGroup.lift T.toAddSubgroup
    ((Submodule.mkQ T).toAddMonoidHom.comp
      { toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g })
    (fun x hx ↦ by
      change Submodule.Quotient.mk (g • x) = (0 : V ⧸ T)
      rw [Submodule.Quotient.mk_eq_zero]; exact hT g x hx) w.toQuotient
  one_smul w := by
    obtain ⟨x, rfl⟩ := mk_surjective T hT w
    exact LatticeQuotient.ext (congrArg Submodule.Quotient.mk (one_smul _ x))
  mul_smul g h w := by
    obtain ⟨x, rfl⟩ := mk_surjective T hT w
    exact LatticeQuotient.ext (congrArg Submodule.Quotient.mk (mul_smul g h x))
  smul_zero g := LatticeQuotient.ext (map_zero _)
  smul_add g a b := LatticeQuotient.ext (map_add _ a.toQuotient b.toQuotient)

@[simp, grind =] theorem mk_smul_galois (g : AbsoluteGaloisGroup K) (x : V) :
    g • mk T hT x = mk T hT (g • x) := (rfl)

/-- The `AbsoluteGaloisGroup K`-action on `LatticeQuotient T hT` is `ℤ_[p]`-linear. -/
instance instSMulCommClassLatticeQuotient [SMulCommClass (AbsoluteGaloisGroup K) ℤ_[p] V] :
    SMulCommClass (AbsoluteGaloisGroup K) ℤ_[p] (LatticeQuotient T hT) where
  smul_comm g a w := by
    obtain ⟨x, rfl⟩ := mk_surjective T hT w
    rw [← mk_smul_padicInt, mk_smul_galois, smul_comm, mk_smul_padicInt, mk_smul_galois]

/-- If `T` is open in `V`, then the induced `AbsoluteGaloisGroup K`-action on the discrete
quotient `LatticeQuotient T hT` is jointly continuous. -/
theorem continuousSMul_of_isOpen [TopologicalSpace V] [ContinuousSub V]
    [ContinuousSMul (AbsoluteGaloisGroup K) V] (hTopen : IsOpen (T : Set V)) :
    ContinuousSMul (AbsoluteGaloisGroup K) (LatticeQuotient T hT) := by
  refine ⟨continuous_discrete_rng.mpr fun w ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]; rintro ⟨g₀, w₀⟩ hgw
  obtain ⟨x₀, rfl⟩ := mk_surjective T hT w₀
  let U : Set (AbsoluteGaloisGroup K) := (fun g ↦ g • x₀ - g₀ • x₀) ⁻¹' (T : Set V)
  have hU_open : IsOpen U :=
    hTopen.preimage ((continuous_id.smul continuous_const).sub continuous_const)
  have hg₀U : g₀ ∈ U := by change g₀ • x₀ - g₀ • x₀ ∈ T; rw [sub_self]; exact T.zero_mem
  have hsub : U ×ˢ ({mk T hT x₀} : Set (LatticeQuotient T hT)) ⊆
      (fun q : AbsoluteGaloisGroup K × LatticeQuotient T hT ↦ q.1 • q.2) ⁻¹' {w} := by
    rintro ⟨g, w₁⟩ ⟨hgU, hw₁⟩; rw [Set.mem_singleton_iff] at hw₁; subst hw₁
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hgw ⊢
    rw [← hgw, mk_smul_galois, mk_smul_galois, mk_eq_mk_iff]; exact hgU
  exact Filter.mem_of_superset
    (IsOpen.mem_nhds (hU_open.prod (isOpen_discrete _)) ⟨hg₀U, Set.mem_singleton _⟩) hsub

/-- Joint continuity of the `AbsoluteGaloisGroup K`-action on `LatticeQuotient T hT` for any full
`ℤ_[p]`-lattice `T` in a `ℚ_[p]`-vector space `V` carrying the module topology. -/
instance instContinuousSMulGaloisLatticeQuotient [Module ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[p] V]
    [ContinuousSMul (AbsoluteGaloisGroup K) V] [T.IsFullLattice ℚ_[p]] :
    ContinuousSMul (AbsoluteGaloisGroup K) (LatticeQuotient T hT) :=
  let _ : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup ℚ_[p] V
  continuousSMul_of_isOpen T hT (isOpen_of_isLattice_padicInt T)

/-- Every `LatticeQuotient T hT` of a `ℚ_[p]`-vector space is `p`-divisible. -/
theorem exists_p_smul_eq [Module ℚ_[p] V]
    (w : LatticeQuotient T hT) : ∃ u : LatticeQuotient T hT, p • u = w := by
  obtain ⟨x, rfl⟩ := mk_surjective T hT w
  refine ⟨mk T hT ((p : ℚ_[p])⁻¹ • x), ?_⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : p • mk T hT ((p : ℚ_[p])⁻¹ • x) = mk T hT (p • ((p : ℚ_[p])⁻¹ • x)) := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p] p, ← mk_smul_padicInt, Nat.cast_smul_eq_nsmul ℤ_[p] p]
  rw [h1, ← Nat.cast_smul_eq_nsmul ℚ_[p] p, smul_smul, mul_inv_cancel₀ hp0, one_smul]

/-- For a full `ℤ_[p]`-lattice `T` in a `ℚ_[p]`-vector space `V`, every element of
`LatticeQuotient T hT` is killed by a power of `p`. -/
theorem exists_pow_p_smul_eq_zero [Module ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [T.IsFullLattice ℚ_[p]] (w : LatticeQuotient T hT) : ∃ n : ℕ, (p ^ n) • w = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective T hT w
  obtain ⟨a, ha0, hax⟩ :=
    Submodule.IsLattice.exists_ne_zero_smul_mem ℚ_[p] T Submodule.IsFullLattice.span_eq_top x
  let u : ℤ_[p]ˣ := a.unitCoeff ha0
  let n : ℕ := a.valuation
  have hunit : (u : ℤ_[p]) * (p : ℤ_[p]) ^ n = a := (PadicInt.unitCoeff_spec ha0).symm
  have hp_mem : ((p : ℤ_[p]) ^ n) • x ∈ T := by
    have hmul : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (a • x) ∈ T := T.smul_mem _ hax
    have hcoeff : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * a = (p : ℤ_[p]) ^ n := by
      rw [← hunit, ← mul_assoc, Units.inv_mul, one_mul]
    rwa [← mul_smul, hcoeff] at hmul
  refine ⟨n, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n), ← mk_smul_padicInt, mk_eq_zero_iff]
  simpa only [Nat.cast_pow] using hp_mem

end Basic

section KummerDualInvariants
variable (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [DistribMulAction (AbsoluteGaloisGroup ℚ) V] [SMulCommClass (AbsoluteGaloisGroup ℚ) ℚ_[p] V]

/-- Over `ℚ`, if `G_ℚ` acts trivially on `V`, then every `G_ℚ`-invariant element of the dual
torsion quotient `LatticeQuotient (dualLattice ℚ T)` is $2$-torsion. -/
theorem two_smul_eq_zero_of_forall_smul_eq_kummerDual_rat
    (htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (x : V), g • x = x)
    (T : Submodule ℤ_[p] V) (hT : ∀ (g : AbsoluteGaloisGroup ℚ), ∀ x ∈ T, g • x ∈ T)
    {w : LatticeQuotient (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT)}
    (hw : ∀ g : AbsoluteGaloisGroup ℚ, g • w = w) : 2 • w = 0 := by
  obtain ⟨g, hg⟩ := surjective_padicCyclotomicChar_rat p (-1)
  obtain ⟨φ, rfl⟩ := mk_surjective (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) w
  have hgφ : g • φ = -φ := KummerDual.ext <| LinearMap.ext fun x ↦ by
    rw [KummerDual.smul_apply, hg, htriv g⁻¹ x]
    change ((-1 : ℤ_[p]) : ℚ_[p]) * φ.toLinearMap x = -φ.toLinearMap x; simp
  have heq : -mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ =
      mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ := by
    have h1 := hw g; rwa [mk_smul_galois, hgφ, mk_neg] at h1
  rw [two_nsmul]
  calc mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ +
        mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ
      = -mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ +
        mk (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT) φ := by rw [heq]
    _ = 0 := neg_add_cancel _

/-- For an odd prime `p`, if `G_ℚ` acts trivially on `V`, then every `G_ℚ`-invariant element of
`LatticeQuotient (dualLattice ℚ T)` is zero. -/
theorem eq_zero_of_forall_smul_eq_kummerDual_rat (hp2 : p ≠ 2)
    (htriv : ∀ (g : AbsoluteGaloisGroup ℚ) (x : V), g • x = x)
    (T : Submodule ℤ_[p] V) (hT : ∀ (g : AbsoluteGaloisGroup ℚ), ∀ x ∈ T, g • x ∈ T)
    {w : LatticeQuotient (dualLattice ℚ T) (smul_mem_dualLattice ℚ T hT)}
    (hw : ∀ g : AbsoluteGaloisGroup ℚ, g • w = w) : w = 0 := by
  have h2w : (2 : ℤ_[p]) • w = 0 := by
    rw [show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) from rfl, Nat.cast_smul_eq_nsmul]
    exact two_smul_eq_zero_of_forall_smul_eq_kummerDual_rat p htriv T hT hw
  have hp_ndvd : ¬ p ∣ 2 := fun hdvd ↦
    hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one)
  have hnorm2 : ‖(2 : ℤ_[p])‖ = 1 :=
    PadicInt.norm_intCast_eq_one_iff.mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_ndvd).isCoprime.symm)
  obtain ⟨u₂, hu₂⟩ := PadicInt.isUnit_iff.mpr hnorm2
  have hmul := congrArg (fun z ↦ ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • z) h2w
  rw [smul_zero, ← mul_smul, ← hu₂, Units.inv_mul, one_smul] at hmul
  exact hmul

end KummerDualInvariants
end LatticeQuotient
end NumberTheory.GaloisRep
