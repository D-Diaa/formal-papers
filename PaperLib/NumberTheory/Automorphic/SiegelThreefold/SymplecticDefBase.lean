/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CrysSpinWeight4
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
public import PaperLib.NumberTheory.GaloisRepresentations.DisconnectedPolarizedGroup
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.MazurDeformationSynthesis
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.SchlessingerSynthesis

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Adjoint Lie Algebra, Conjugation Split, and Regular Crystalline Hodge Filtration

Foundational Lie-algebraic, Hodge-theoretic, and adjoint-module layer for fixed-similitude
$\mathrm{GSp}_4$-Galois deformation rings over complete discrete valuation rings, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic Lie Algebra, CHT Polarized Identification, and Complex Conjugation Split**:
   proves `symplecticJ4_transpose`, `symplecticJ4_mul_self`, and the exact identification
   `sp4LieSubmodule_eq_chtAdjointFixed` bridging `SiegelBorelContraction.sp4LieSubmodule` with
   `DisconnectedPolarizedGroup.ConjugateDualPairing.chtAdjointFixed (symplecticJ4GL R)`; defines
   the unfixed-similitude Lie algebra `gsp4LieSubmodule` ($\dim = 11$, $\dim^+ = 5$); and proves
   `sp4Adjoint_complexConj_plus_minus_finranks` ($\dim \mathfrak{sp}_4 = 10$,
   $\dim \mathfrak{sp}_4^+ = 4$, $\dim \mathfrak{sp}_4^- = 6$, and complementarity) for both
   canonical odd symplectic conjugations `sympConjMat` and `klingenConjMat`.
2. **Regular Fontaine--Laffaille / Crystalline Filtration and Local Smoothness**:
   defines `siegelRegularWeight m = (2m + 2, 3)` with spinor Hodge--Tate weights
   `(0, 1, 2m + 1, 2m + 2)`, constructs `sp4HodgeFil`, `gsp4HodgeFil`, `sp4SiegelParabolic`, and
   `sp4Cartan`, proves `sp4HodgeFil_regular_finranks` ($\dim \mathrm{Fil}^0 = 6$,
   $\dim \mathrm{Fil}^1 = 4$, $\dim(\mathfrak{sp}_4/\mathrm{Fil}^0) = 4 =
   \dim(\mathfrak{sp}_4/\mathfrak{p}_{\mathrm{Siegel}}) + 1 = \dim \mathfrak{sp}_4^+$, and
   $\dim(\mathfrak{sp}_4/\mathrm{Fil}^1) = 6 = \dim(\mathfrak{sp}_4/\mathfrak{p}_{\mathrm{Siegel}})
   + 1 + \dim \mathfrak{t}$), establishes Taylor--Wiles $\ell_0 = 0$ balance
   `sp4_taylorWiles_balance_of_regularWt`, and proves `localSymplecticSmooth_of_unobstructed` for
   smooth local crystalline, Steinberg, and unramified rings.
3. **Symplectic Adjoint Continuous $G$-Module and Framing Gap**:
   constructs the $10$-dimensional $G$-module `Sp4AdjointModule`, its $G$-equivariant inclusion
   `sp4AdjointIncl` and retraction `sp4AdjointProj` (for `2 ≠ 0`), discrete continuity
   `isDiscreteContGModule_sp4AdjointModule`, and the exact framing dimension identity
   `symplecticFramedTangentDim_add_invariants`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$
  Galois representations*, *Publ. Math. Inst. Hautes Études Sci.* **108** (2008), 1--181.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004, Lecture 16.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, *Astérisque*
  **302** (2005), 177--290.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  **16**, Springer, 1989, pp. 385--437.
* M. Schlessinger, *Functors of Artin rings*, *Trans. Amer. Math. Soc.* **130** (1968), 208--222.
-/

public section

noncomputable section

universe u

open CategoryTheory IsLocalRing Matrix
open TauCeti.ContCohomology TauCeti.Deformation
open GaloisRepresentations.DisconnectedPolarizedGroup
open GaloisRepresentations.DisconnectedPolarizedGroup.ConjugateDualPairing
open MazurDeformation SchlessingerHull
open NumberTheory.Automorphic.CrysSpinWeight4
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticDeformationRing

/-! ### 1. Symplectic Lie Algebra, CHT Polarized Identification, and Conjugation Split -/

section SymplecticLieAndConjugation

/-- Coordinate values of the anti-diagonal $4 \times 4$ symplectic form $J_4$. -/
theorem symplecticJ4_entries (R : Type*) [CommRing R] :
    (symplecticJ4 R 0 0 = 0 ∧ symplecticJ4 R 0 1 = 0 ∧
     symplecticJ4 R 0 2 = 0 ∧ symplecticJ4 R 0 3 = 1) ∧
    (symplecticJ4 R 1 0 = 0 ∧ symplecticJ4 R 1 1 = 0 ∧
     symplecticJ4 R 1 2 = 1 ∧ symplecticJ4 R 1 3 = 0) ∧
    (symplecticJ4 R 2 0 = 0 ∧ symplecticJ4 R 2 1 = -1 ∧
     symplecticJ4 R 2 2 = 0 ∧ symplecticJ4 R 2 3 = 0) ∧
    (symplecticJ4 R 3 0 = -1 ∧ symplecticJ4 R 3 1 = 0 ∧
     symplecticJ4 R 3 2 = 0 ∧ symplecticJ4 R 3 3 = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Row formulas for left multiplication by $J_4$. -/
theorem symplecticJ4_mul_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ j, (symplecticJ4 R * X) 0 j = X 3 j) ∧ (∀ j, (symplecticJ4 R * X) 1 j = X 2 j) ∧
    (∀ j, (symplecticJ4 R * X) 2 j = -X 1 j) ∧ (∀ j, (symplecticJ4 R * X) 3 j = -X 0 j) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33] <;> ring

/-- Column formulas for right multiplication by $J_4$. -/
theorem mul_symplecticJ4_apply {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    (∀ i, (X * symplecticJ4 R) i 0 = -X i 3) ∧ (∀ i, (X * symplecticJ4 R) i 1 = -X i 2) ∧
    (∀ i, (X * symplecticJ4 R) i 2 = X i 1) ∧ (∀ i, (X * symplecticJ4 R) i 3 = X i 0) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33] <;> ring

/-- The anti-diagonal symplectic form $J_4$ satisfies $J_4^{\mathsf{T}} = -J_4$. -/
@[simp]
theorem symplecticJ4_transpose (R : Type*) [CommRing R] :
    (symplecticJ4 R).transpose = -symplecticJ4 R := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, Matrix.neg_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

/-- The anti-diagonal symplectic form $J_4$ squares to $-I_4$. -/
@[simp]
theorem symplecticJ4_mul_self (R : Type*) [CommRing R] :
    symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  have hj := symplecticJ4_mul_apply (symplecticJ4 R)
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

/-- The anti-diagonal symplectic form $J_4$ as an element of $\mathrm{GL}_4(R)$ with inverse
$-J_4$. -/
@[expose]
def symplecticJ4GL (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 4) R where
  val := symplecticJ4 R
  inv := -symplecticJ4 R
  val_inv := by rw [Matrix.mul_neg, symplecticJ4_mul_self, neg_neg]
  inv_val := by rw [Matrix.neg_mul, symplecticJ4_mul_self, neg_neg]

@[simp]
theorem symplecticJ4GL_val (R : Type*) [CommRing R] :
    (symplecticJ4GL R : Matrix (Fin 4) (Fin 4) R) = symplecticJ4 R := rfl

@[simp]
theorem symplecticJ4GL_inv_val (R : Type*) [CommRing R] :
    (↑(symplecticJ4GL R)⁻¹ : Matrix (Fin 4) (Fin 4) R) = -symplecticJ4 R := rfl

/-- **Exact CHT Polarized Lie Identification**: `SiegelBorelContraction.sp4LieSubmodule R` equals
`DisconnectedPolarizedGroup.ConjugateDualPairing.chtAdjointFixed (symplecticJ4GL R)`. -/
theorem sp4LieSubmodule_eq_chtAdjointFixed (R : Type*) [CommRing R] :
    sp4LieSubmodule R = chtAdjointFixed (symplecticJ4GL R) := by
  ext X
  rw [mem_chtAdjointFixed_iff, chtAdjointOp_apply, symplecticJ4GL_val, symplecticJ4GL_inv_val,
    Matrix.mul_neg, neg_neg]
  change X.transpose * symplecticJ4 R + symplecticJ4 R * X = 0 ↔
    symplecticJ4 R * X.transpose * symplecticJ4 R = X
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ symplecticJ4 R * M) h
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (symplecticJ4 R) (symplecticJ4 R),
      symplecticJ4_mul_self, Matrix.neg_mul, Matrix.one_mul, ← Matrix.mul_assoc] at hmul
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hmul)
  · intro h
    have hmul := congrArg (fun M ↦ symplecticJ4 R * M) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symplecticJ4_mul_self, Matrix.neg_mul,
      Matrix.one_mul, Matrix.neg_mul] at hmul
    rw [← hmul, add_neg_cancel]

/-- Every ring homomorphism `f : R →+* S` carries `symplecticJ4 R` to `symplecticJ4 S`. -/
theorem map_symplecticJ4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (symplecticJ4 R) = symplecticJ4 S := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  rcases symplecticJ4_entries S with ⟨⟨f00, f01, f02, f03⟩, ⟨f10, f11, f12, f13⟩,
    ⟨f20, f21, f22, f23⟩, ⟨f30, f31, f32, f33⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33, f00, f01, f02, f03, f10, f11, f12, f13,
      f20, f21, f22, f23, f30, f31, f32, f33]

/-- The identity matrix is a symplectic similitude of multiplier $1$. -/
@[simp]
theorem isSymplecticSimilitude4_one (R : Type*) [CommRing R] :
    IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  change (1 : Matrix (Fin 4) (Fin 4) R).transpose * symplecticJ4 R * 1 = (1 : R) • symplecticJ4 R
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]

/-- Symplectic similitudes are closed under matrix multiplication with multiplied multipliers. -/
theorem isSymplecticSimilitude4_mul {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin 4) (Fin 4) R} {ν₁ ν₂ : R}
    (h₁ : IsSymplecticSimilitude4 M₁ ν₁) (h₂ : IsSymplecticSimilitude4 M₂ ν₂) :
    IsSymplecticSimilitude4 (M₁ * M₂) (ν₁ * ν₂) := by
  change (M₁ * M₂).transpose * symplecticJ4 R * (M₁ * M₂) = (ν₁ * ν₂) • symplecticJ4 R
  calc (M₁ * M₂).transpose * symplecticJ4 R * (M₁ * M₂)
      = M₂.transpose * (M₁.transpose * symplecticJ4 R * M₁) * M₂ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = ν₁ • (M₂.transpose * symplecticJ4 R * M₂) := by
          rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (ν₁ * ν₂) • symplecticJ4 R := by rw [h₂, smul_smul]

/-- The inverse of a unit-similitude matrix in $\mathrm{GL}_4(R)$ has inverse similitude. -/
theorem isSymplecticSimilitude4_inv {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin 4) R) (ν : Rˣ)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) R) (ν : R)) :
    IsSymplecticSimilitude4 (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R) (↑ν⁻¹ : R) := by
  change (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R).transpose * symplecticJ4 R *
      (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R) = (↑ν⁻¹ : R) • symplecticJ4 R
  have h1 : M.1.transpose * symplecticJ4 R * M.1 = (ν : R) • symplecticJ4 R := hM
  have h2 := congrArg (fun A ↦ (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R).transpose * A *
      (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R)) h1
  have hMM : M.1 * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R) = 1 := Units.mul_inv M
  have hleft : (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R).transpose *
      (M.1.transpose * symplecticJ4 R * M.1) * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R) =
      symplecticJ4 R := by
    calc _ = (M.1 * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R)).transpose * symplecticJ4 R *
              (M.1 * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) R)) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = symplecticJ4 R := by rw [hMM, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hleft, Matrix.mul_smul, Matrix.smul_mul] at h2
  have h3 := congrArg (fun A ↦ (↑ν⁻¹ : R) • A) h2.symm
  rwa [smul_smul, Units.inv_mul, one_smul] at h3

/-- Ring homomorphisms preserve `IsSymplecticSimilitude4`. -/
theorem isSymplecticSimilitude4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin 4) (Fin 4) R} {ν : R} (hM : IsSymplecticSimilitude4 M ν) :
    IsSymplecticSimilitude4 (f.mapMatrix M) (f ν) := by
  change (f.mapMatrix M).transpose * symplecticJ4 S * f.mapMatrix M = f ν • symplecticJ4 S
  have h1 := congrArg f.mapMatrix hM
  rw [map_mul, map_mul, map_symplecticJ4] at h1
  have htr : f.mapMatrix M.transpose = (f.mapMatrix M).transpose := by
    ext i j; simp [RingHom.mapMatrix_apply]
  rw [htr] at h1
  refine h1.trans ?_
  rw [← map_symplecticJ4 f]
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Unfixed-similitude symplectic Lie algebra $\mathfrak{gsp}_4(R) = \{X \in M_4(R) \mid
\exists c \in R,\, X^{\mathsf{T}} J_4 + J_4 X = c J_4\}$. -/
@[expose]
def gsp4LieSubmodule (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) where
  carrier := {X | ∃ c : R, X.transpose * symplecticJ4 R + symplecticJ4 R * X = c • symplecticJ4 R}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {X Y} hX hY := by
    rcases hX with ⟨c₁, hc₁⟩; rcases hY with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_smul]
    calc X.transpose * symplecticJ4 R + Y.transpose * symplecticJ4 R +
          (symplecticJ4 R * X + symplecticJ4 R * Y)
        = (X.transpose * symplecticJ4 R + symplecticJ4 R * X) +
          (Y.transpose * symplecticJ4 R + symplecticJ4 R * Y) := by abel
      _ = c₁ • symplecticJ4 R + c₂ • symplecticJ4 R := by rw [hc₁, hc₂]
  smul_mem' r {X} hX := by
    rcases hX with ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hc, smul_smul]

/-- Every scalar multiple of the identity lies in $\mathfrak{gsp}_4(R)$. -/
theorem scalar_mem_gsp4LieSubmodule {R : Type*} [CommRing R] (c : R) :
    c • (1 : Matrix (Fin 4) (Fin 4) R) ∈ gsp4LieSubmodule R :=
  ⟨2 * c, by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, two_mul, add_smul]⟩

/-- Inclusion $\mathfrak{sp}_4(R) \le \mathfrak{gsp}_4(R)$. -/
theorem sp4LieSubmodule_le_gsp4LieSubmodule (R : Type*) [CommRing R] :
    sp4LieSubmodule R ≤ gsp4LieSubmodule R :=
  fun _ hX ↦ ⟨0, by rw [zero_smul]; exact hX⟩

/-- Canonical Siegel odd symplectic complex conjugation $c_{\mathrm{Siegel}} =
\mathrm{diag}(1, 1, -1, -1)$ with $c^2 = 1$ and $\nu(c) = -1$. -/
@[expose]
def sympConjMat (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Canonical Klingen odd symplectic complex conjugation $c_{\mathrm{Kling}} =
\mathrm{diag}(1, -1, 1, -1)$ with $c^2 = 1$ and $\nu(c) = -1$. -/
@[expose]
def klingenConjMat (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![1, -1, 1, -1]

@[simp]
theorem sympConjMat_mul_self (R : Type*) [CommRing R] :
    sympConjMat R * sympConjMat R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sympConjMat, Matrix.mul_apply, Fin.sum_univ_four]

@[simp]
theorem klingenConjMat_mul_self (R : Type*) [CommRing R] :
    klingenConjMat R * klingenConjMat R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [klingenConjMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- `sympConjMat R` is an odd symplectic similitude with multiplier $-1$. -/
theorem isSymplecticSimilitude4_sympConjMat (R : Type*) [CommRing R] :
    IsSymplecticSimilitude4 (sympConjMat R) (-1 : R) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  change (sympConjMat R).transpose * symplecticJ4 R * sympConjMat R = (-1 : R) • symplecticJ4 R
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sympConjMat, Matrix.mul_apply, Fin.sum_univ_four,
      e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]

/-- `klingenConjMat R` is an odd symplectic similitude with multiplier $-1$. -/
theorem isSymplecticSimilitude4_klingenConjMat (R : Type*) [CommRing R] :
    IsSymplecticSimilitude4 (klingenConjMat R) (-1 : R) := by
  rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  change (klingenConjMat R).transpose * symplecticJ4 R * klingenConjMat R =
    (-1 : R) • symplecticJ4 R
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klingenConjMat, Matrix.mul_apply, Fin.sum_univ_four,
      e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]

/-- The $+1$-eigenspace $\mathfrak{sp}_4(R)^+ = \{X \in \mathfrak{sp}_4(R) \mid c X c = X\}$. -/
@[expose]
def sp4ComplexConjPlus (R : Type*) [CommRing R] (c : Matrix (Fin 4) (Fin 4) R) :
    Submodule R (sp4LieSubmodule R) where
  carrier := {X | c * X.1 * c = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change c * (X.1 + Y.1) * c = X.1 + Y.1; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' r {X} hX := by
    change c * (r • X.1) * c = r • X.1; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- The $-1$-eigenspace $\mathfrak{sp}_4(R)^- = \{X \in \mathfrak{sp}_4(R) \mid c X c = -X\}$. -/
@[expose]
def sp4ComplexConjMinus (R : Type*) [CommRing R] (c : Matrix (Fin 4) (Fin 4) R) :
    Submodule R (sp4LieSubmodule R) where
  carrier := {X | c * X.1 * c = -X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change c * (X.1 + Y.1) * c = -(X.1 + Y.1)
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY, neg_add]
  smul_mem' r {X} hX := by
    change c * (r • X.1) * c = -(r • X.1)
    rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

/-- The $+1$-eigenspace $\mathfrak{gsp}_4(R)^+ = \{X \in \mathfrak{gsp}_4(R) \mid c X c = X\}$. -/
@[expose]
def gsp4ComplexConjPlus (R : Type*) [CommRing R] (c : Matrix (Fin 4) (Fin 4) R) :
    Submodule R (gsp4LieSubmodule R) where
  carrier := {X | c * X.1 * c = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change c * (X.1 + Y.1) * c = X.1 + Y.1; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' r {X} hX := by
    change c * (r • X.1) * c = r • X.1; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

@[simp]
theorem mem_sp4ComplexConjPlus_iff {R : Type*} [CommRing R] {c : Matrix (Fin 4) (Fin 4) R}
    {X : sp4LieSubmodule R} : X ∈ sp4ComplexConjPlus R c ↔ c * X.1 * c = X.1 := Iff.rfl

@[simp]
theorem mem_sp4ComplexConjMinus_iff {R : Type*} [CommRing R] {c : Matrix (Fin 4) (Fin 4) R}
    {X : sp4LieSubmodule R} : X ∈ sp4ComplexConjMinus R c ↔ c * X.1 * c = -X.1 := Iff.rfl

/-- Explicit $R$-linear coordinate equivalence `(Fin 10 → R) ≃ₗ[R] sp4LieSubmodule R`. -/
@[expose]
def sp4CoordEquiv (R : Type*) [CommRing R] : (Fin 10 → R) ≃ₗ[R] sp4LieSubmodule R := by
  let matOf : (Fin 10 → R) → Matrix (Fin 4) (Fin 4) R := fun v ↦
    Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
                ![ v 1,  v 4,  v 5,  v 6], ![ v 0,  v 1,  v 2,  v 3]]
  let coordOf : Matrix (Fin 4) (Fin 4) R → (Fin 10 → R) := fun X ↦
    ![X 3 0, X 3 1, X 3 2, X 3 3, X 2 1, X 2 2, X 2 3, -X 1 2, -X 1 3, -X 0 3]
  have hmem : ∀ v : Fin 10 → R, matOf v ∈ sp4LieSubmodule R := fun v ↦ by
    rcases symplecticJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
      ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
    change (matOf v).transpose * symplecticJ4 R + symplecticJ4 R * matOf v = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matOf, Matrix.mul_apply, Fin.sum_univ_four,
        e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  have hleft : ∀ v : Fin 10 → R, coordOf (matOf v) = v := fun v ↦ by
    ext i; fin_cases i <;> simp [coordOf, matOf]
  have hright : ∀ X : sp4LieSubmodule R, (⟨matOf (coordOf X.1), hmem (coordOf X.1)⟩ :
      sp4LieSubmodule R) = X := fun X ↦ by
    have hL := mul_symplecticJ4_apply X.1.transpose
    have hR := symplecticJ4_mul_apply X.1
    have hE : ∀ i j : Fin 4, (X.1.transpose * symplecticJ4 R) i j +
        (symplecticJ4 R * X.1) i j = 0 := fun i j ↦ congrFun (congrFun X.2 i) j
    have h01 : -X.1 2 0 + X.1 3 1 = 0 := by simpa [hL.2.1, hR.1] using hE 0 1
    have h02 : X.1 1 0 + X.1 3 2 = 0 := by simpa [hL.2.2.1, hR.1] using hE 0 2
    have h03 : X.1 0 0 + X.1 3 3 = 0 := by simpa [hL.2.2.2, hR.1] using hE 0 3
    have h12 : X.1 1 1 + X.1 2 2 = 0 := by simpa [hL.2.2.1, hR.2.1] using hE 1 2
    have h13 : X.1 0 1 + X.1 2 3 = 0 := by simpa [hL.2.2.2, hR.2.1] using hE 1 3
    have h23 : X.1 0 2 + -X.1 1 3 = 0 := by simpa [hL.2.2.2, hR.2.2.1] using hE 2 3
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [matOf, coordOf, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, neg_neg]
    · exact (eq_neg_of_add_eq_zero_left h03).symm
    · exact (eq_neg_of_add_eq_zero_left h13).symm
    · exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h23)).symm
    · exact (eq_neg_of_add_eq_zero_left h02).symm
    · exact (eq_neg_of_add_eq_zero_left h12).symm
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h01)
  exact
    { toFun := fun v ↦ ⟨matOf v, hmem v⟩
      invFun := fun X ↦ coordOf X.1
      map_add' := fun u v ↦ Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matOf]; all_goals ring
      map_smul' := fun r v ↦ Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matOf]
      left_inv := hleft
      right_inv := hright }

/-- Matrix formula for `sp4CoordEquiv R v`. -/
@[simp]
theorem sp4CoordEquiv_apply_val (R : Type*) [CommRing R] (v : Fin 10 → R) :
    (sp4CoordEquiv R v : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
                  ![ v 1,  v 4,  v 5,  v 6], ![ v 0,  v 1,  v 2,  v 3]] := rfl

/-- Coordinate-mask finrank computation for any coordinate-aligned subspace of `sp4LieSubmodule K`.
-/
theorem finrank_sp4Submodule_of_coordMask {K : Type*} [Field K]
    (W : Submodule K (sp4LieSubmodule K)) (s : Finset (Fin 10))
    (hmask : ∀ v : Fin 10 → K, sp4CoordEquiv K v ∈ W ↔ ∀ i : Fin 10, i ∉ s → v i = 0) :
    Module.finrank K W = s.card := by
  let mkFun : (s → K) → (Fin 10 → K) := fun f i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0
  let e : (s → K) ≃ₗ[K] W :=
    { toFun := fun f ↦ ⟨sp4CoordEquiv K (mkFun f), (hmask _).mpr fun i hi ↦ dite_eq_right hi⟩
      invFun := fun X j ↦ (sp4CoordEquiv K).symm X.1 j.1
      map_add' := fun f g ↦ Subtype.ext <| by
        change sp4CoordEquiv K (mkFun (f + g)) = sp4CoordEquiv K (mkFun f) +
          sp4CoordEquiv K (mkFun g)
        rw [← map_add]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [mkFun, hi]
      map_smul' := fun c f ↦ Subtype.ext <| by
        change sp4CoordEquiv K (mkFun (c • f)) = c • sp4CoordEquiv K (mkFun f)
        rw [← map_smul]; congr 1; ext i; by_cases hi : i ∈ s <;> simp [mkFun, hi]
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [mkFun, hj]
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| by
        have hv : ∀ i, i ∉ s → (sp4CoordEquiv K).symm X i = 0 :=
          (hmask _).mp (by simpa using hX)
        change sp4CoordEquiv K (mkFun fun j ↦ (sp4CoordEquiv K).symm X j.1) = X
        have hfun : mkFun (fun j ↦ (sp4CoordEquiv K).symm X j.1) = (sp4CoordEquiv K).symm X :=
          funext fun i ↦ by by_cases hi : i ∈ s <;> simp [mkFun, hi, hv]
        rw [hfun, LinearEquiv.apply_symm_apply] }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private theorem finrank_sp4Conj_of_signs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (c : Matrix (Fin 4) (Fin 4) K) (s : Finset (Fin 10))
    (hact : ∀ v : Fin 10 → K, c * (sp4CoordEquiv K v : Matrix (Fin 4) (Fin 4) K) * c =
      (sp4CoordEquiv K (fun i ↦ if i ∈ s then v i else -v i) : Matrix (Fin 4) (Fin 4) K)) :
    Module.finrank K (sp4ComplexConjPlus K c) = s.card ∧
    Module.finrank K (sp4ComplexConjMinus K c) = 10 - s.card := by
  have hneg : ∀ x : K, -x = x ↔ x = 0 := fun x ↦
    ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination -h : (2 : K) * x = 0)).resolve_left h2,
      fun h ↦ by rw [h, neg_zero]⟩
  have hplus : Module.finrank K (sp4ComplexConjPlus K c) = s.card := by
    refine finrank_sp4Submodule_of_coordMask (sp4ComplexConjPlus K c) s fun v ↦ ?_
    rw [mem_sp4ComplexConjPlus_iff, hact]
    constructor
    · intro h i hi
      have hc := congrFun (congrArg (sp4CoordEquiv K).symm (Subtype.ext h)) i
      simp only [LinearEquiv.symm_apply_apply, hi, ↓reduceIte] at hc
      exact (hneg (v i)).mp hc
    · intro hv
      refine congrArg (fun X : sp4LieSubmodule K ↦ (X : Matrix (Fin 4) (Fin 4) K))
        (congrArg (sp4CoordEquiv K) ?_)
      ext i
      by_cases hi : i ∈ s
      · simp [hi]
      · simp [hi, hv i hi]
  have hminus : Module.finrank K (sp4ComplexConjMinus K c) = sᶜ.card := by
    refine finrank_sp4Submodule_of_coordMask (sp4ComplexConjMinus K c) sᶜ fun v ↦ ?_
    rw [mem_sp4ComplexConjMinus_iff, hact,
      show -(sp4CoordEquiv K v : Matrix (Fin 4) (Fin 4) K) =
        (sp4CoordEquiv K (-v) : Matrix (Fin 4) (Fin 4) K) by rw [map_neg, Submodule.coe_neg]]
    constructor
    · intro h i hi
      have his : i ∈ s := by simpa using hi
      have hc := congrFun (congrArg (sp4CoordEquiv K).symm (Subtype.ext h)) i
      simp only [LinearEquiv.symm_apply_apply, his, ↓reduceIte, Pi.neg_apply] at hc
      exact (hneg (v i)).mp hc.symm
    · intro hv
      refine congrArg (fun X : sp4LieSubmodule K ↦ (X : Matrix (Fin 4) (Fin 4) K))
        (congrArg (sp4CoordEquiv K) ?_)
      ext i
      by_cases hi : i ∈ s
      · have hv0 : v i = 0 := hv i (by simpa using hi)
        simp [hi, hv0]
      · simp [hi]
  have hcard : sᶜ.card = 10 - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  exact ⟨hplus, hminus.trans hcard⟩

private theorem isCompl_sp4ComplexConj_of_sq_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (c : Matrix (Fin 4) (Fin 4) K) (hc_sq : c * c = 1)
    (hc_symp : IsSymplecticSimilitude4 c (-1 : K)) :
    IsCompl (sp4ComplexConjPlus K c) (sp4ComplexConjMinus K c) := by
  have hct : c.transpose * symplecticJ4 K * c = (-1 : K) • symplecticJ4 K := hc_symp
  have hc_t_sq : c.transpose * c.transpose = 1 := by
    rw [← Matrix.transpose_mul, hc_sq, Matrix.transpose_one]
  have hc_stab : ∀ X ∈ sp4LieSubmodule K, c * X * c ∈ sp4LieSubmodule K := fun X hX ↦ by
    change (c * X * c).transpose * symplecticJ4 K + symplecticJ4 K * (c * X * c) = 0
    have htr : (c * X * c).transpose = c.transpose * X.transpose * c.transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have h1 : c.transpose * ((c * X * c).transpose * symplecticJ4 K) * c =
        (-1 : K) • (X.transpose * symplecticJ4 K) := by
      rw [htr]
      calc c.transpose * (c.transpose * X.transpose * c.transpose * symplecticJ4 K) * c
          = (c.transpose * c.transpose) * X.transpose * (c.transpose * symplecticJ4 K * c) := by
              simp only [Matrix.mul_assoc]
        _ = (-1 : K) • (X.transpose * symplecticJ4 K) := by
              rw [hc_t_sq, Matrix.one_mul, hct, Matrix.mul_smul]
    have h2' : c.transpose * (symplecticJ4 K * (c * X * c)) * c =
        (-1 : K) • (symplecticJ4 K * X) := by
      calc c.transpose * (symplecticJ4 K * (c * X * c)) * c
          = (c.transpose * symplecticJ4 K * c) * X * (c * c) := by simp only [Matrix.mul_assoc]
        _ = (-1 : K) • (symplecticJ4 K * X) := by
              rw [hct, hc_sq, Matrix.mul_one, Matrix.smul_mul]
    have hmul : c.transpose * ((c * X * c).transpose * symplecticJ4 K +
        symplecticJ4 K * (c * X * c)) * c = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul, h1, h2', ← smul_add, hX, smul_zero]
    have h3 := congrArg (fun M ↦ c.transpose * M * c) hmul
    rw [Matrix.mul_zero, Matrix.zero_mul] at h3
    calc (c * X * c).transpose * symplecticJ4 K + symplecticJ4 K * (c * X * c)
        = (c.transpose * c.transpose) * ((c * X * c).transpose * symplecticJ4 K +
            symplecticJ4 K * (c * X * c)) * (c * c) := by
            rw [hc_t_sq, hc_sq, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by simpa only [Matrix.mul_assoc] using h3
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro X ⟨hP, hM⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have h2X : (2 : K) • X.1 = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hP.symm.trans hM)
    exact (smul_eq_zero.mp h2X).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let Xc : sp4LieSubmodule K := ⟨c * X.1 * c, hc_stab X.1 X.2⟩
    have hcc : c * (c * X.1 * c) * c = X.1 := by
      calc c * (c * X.1 * c) * c = (c * c) * X.1 * (c * c) := by simp only [Matrix.mul_assoc]
        _ = X.1 := by rw [hc_sq, Matrix.one_mul, Matrix.mul_one]
    have hXp : (2 : K)⁻¹ • (X + Xc) ∈ sp4ComplexConjPlus K c := by
      change c * ((2 : K)⁻¹ • (X.1 + c * X.1 * c)) * c = (2 : K)⁻¹ • (X.1 + c * X.1 * c)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hcc, add_comm]
    have hXm : (2 : K)⁻¹ • (X - Xc) ∈ sp4ComplexConjMinus K c := by
      change c * ((2 : K)⁻¹ • (X.1 - c * X.1 * c)) * c = -((2 : K)⁻¹ • (X.1 - c * X.1 * c))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hcc, ← smul_neg,
        neg_sub]
    have hsum : (2 : K)⁻¹ • (X + Xc) + (2 : K)⁻¹ • (X - Xc) = X := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup hXp hXm

/-- **Symplectic Adjoint Complex Conjugation Split ($\dim \mathfrak{sp}_4 = 10$,
$\dim \mathfrak{sp}_4^+ = 4$, $\dim \mathfrak{sp}_4^- = 6$)**: over any field `K` with `2 ≠ 0`,
for both canonical odd symplectic conjugations `sympConjMat K` and `klingenConjMat K`, the adjoint
Lie algebra $\mathfrak{sp}_4(K)$ splits as $\mathfrak{sp}_4^+ \oplus \mathfrak{sp}_4^-$ with exact
dimensions $10 = 4 + 6$. -/
theorem sp4Adjoint_complexConj_plus_minus_finranks (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (sp4LieSubmodule K) = 10 ∧
    Module.finrank K (chtAdjointFixed (symplecticJ4GL K)) = 10 ∧
    (Module.finrank K (sp4ComplexConjPlus K (sympConjMat K)) = 4 ∧
     Module.finrank K (sp4ComplexConjMinus K (sympConjMat K)) = 6 ∧
     IsCompl (sp4ComplexConjPlus K (sympConjMat K)) (sp4ComplexConjMinus K (sympConjMat K))) ∧
    (Module.finrank K (sp4ComplexConjPlus K (klingenConjMat K)) = 4 ∧
     Module.finrank K (sp4ComplexConjMinus K (klingenConjMat K)) = 6 ∧
     IsCompl (sp4ComplexConjPlus K (klingenConjMat K)) (sp4ComplexConjMinus K (klingenConjMat K)))
    := by
  have h10 : Module.finrank K (sp4LieSubmodule K) = 10 := finrank_sp4LieSubmodule K
  have hcht : Module.finrank K (chtAdjointFixed (symplecticJ4GL K)) = 10 := by
    rw [← sp4LieSubmodule_eq_chtAdjointFixed]; exact h10
  have hsp := finrank_sp4Conj_of_signs h2 (sympConjMat K) ({2, 3, 5, 6} : Finset (Fin 10))
    fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sympConjMat, sp4CoordEquiv, Matrix.mul_apply, Fin.sum_univ_four]
  have hkl := finrank_sp4Conj_of_signs h2 (klingenConjMat K) ({1, 3, 5, 8} : Finset (Fin 10))
    fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [klingenConjMat, sp4CoordEquiv, Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨h10, hcht,
    ⟨hsp.1.trans (by decide), hsp.2.trans (by decide),
      isCompl_sp4ComplexConj_of_sq_one h2 (sympConjMat K)
        (sympConjMat_mul_self K) (isSymplecticSimilitude4_sympConjMat K)⟩,
    ⟨hkl.1.trans (by decide), hkl.2.trans (by decide),
      isCompl_sp4ComplexConj_of_sq_one h2 (klingenConjMat K)
        (klingenConjMat_mul_self K) (isSymplecticSimilitude4_klingenConjMat K)⟩⟩

/-- Coordinate splitting `K × sp4LieSubmodule K ≃ₗ[K] gsp4LieSubmodule K` when `2 ≠ 0`, sending
`(a, X)` to `a • I_4 + X`. -/
@[expose]
def gsp4SplitEquiv (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (K × sp4LieSubmodule K) ≃ₗ[K] gsp4LieSubmodule K where
  toFun p := ⟨p.1 • 1 + p.2.1, (gsp4LieSubmodule K).add_mem (scalar_mem_gsp4LieSubmodule p.1)
    (sp4LieSubmodule_le_gsp4LieSubmodule K p.2.2)⟩
  invFun Y :=
    let c : K := (Y.1.transpose * symplecticJ4 K + symplecticJ4 K * Y.1) 0 3
    let a : K := (2 : K)⁻¹ * c
    (a, ⟨Y.1 - a • 1, by
      rcases Y.2 with ⟨c', hc'⟩
      have hce : c = c' := by
        change (Y.1.transpose * symplecticJ4 K + symplecticJ4 K * Y.1) 0 3 = c'
        rw [hc', Matrix.smul_apply, (symplecticJ4_entries K).1.2.2.2, smul_eq_mul, mul_one]
      have ha2 : a + a = c := by
        dsimp only [a]; rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      change (Y.1 - a • 1).transpose * symplecticJ4 K + symplecticJ4 K * (Y.1 - a • 1) = 0
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      calc Y.1.transpose * symplecticJ4 K - a • symplecticJ4 K +
            (symplecticJ4 K * Y.1 - a • symplecticJ4 K)
          = (Y.1.transpose * symplecticJ4 K + symplecticJ4 K * Y.1) -
            (a + a) • symplecticJ4 K := by rw [add_smul]; abel
        _ = 0 := by rw [hc', ha2, hce, sub_self]⟩)
  map_add' p q := Subtype.ext <| by
    change (p.1 + q.1) • (1 : Matrix (Fin 4) (Fin 4) K) + (p.2.1 + q.2.1) =
      (p.1 • 1 + p.2.1) + (q.1 • 1 + q.2.1)
    rw [add_smul]; abel
  map_smul' r p := Subtype.ext <| by
    change (r * p.1) • 1 + r • p.2.1 = r • (p.1 • 1 + p.2.1); rw [smul_add, smul_smul]
  left_inv p := by
    have h0 : p.2.1.transpose * symplecticJ4 K + symplecticJ4 K * p.2.1 = 0 := p.2.2
    have hE : (p.1 • (1 : Matrix (Fin 4) (Fin 4) K) + p.2.1).transpose * symplecticJ4 K +
        symplecticJ4 K * (p.1 • 1 + p.2.1) = (2 * p.1) • symplecticJ4 K := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      calc p.1 • symplecticJ4 K + p.2.1.transpose * symplecticJ4 K +
            (p.1 • symplecticJ4 K + symplecticJ4 K * p.2.1)
          = (p.1 • symplecticJ4 K + p.1 • symplecticJ4 K) +
            (p.2.1.transpose * symplecticJ4 K + symplecticJ4 K * p.2.1) := by abel
        _ = (2 * p.1) • symplecticJ4 K := by rw [h0, add_zero, two_mul, add_smul]
    have ha : (2 : K)⁻¹ * ((p.1 • (1 : Matrix (Fin 4) (Fin 4) K) + p.2.1).transpose *
        symplecticJ4 K + symplecticJ4 K * (p.1 • 1 + p.2.1)) 0 3 = p.1 := by
      rw [hE, Matrix.smul_apply, (symplecticJ4_entries K).1.2.2.2, smul_eq_mul, mul_one,
        ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    refine Prod.ext ha (Subtype.ext ?_)
    change p.1 • (1 : Matrix (Fin 4) (Fin 4) K) + p.2.1 - _ • 1 = p.2.1
    rw [ha, add_sub_cancel_left]
  right_inv Y := Subtype.ext (by simp)

/-- **Unfixed-Similitude Dimension Shift**: when `2 ≠ 0`, $\dim_K \mathfrak{gsp}_4(K) = 11$ and
$\dim_K \mathfrak{gsp}_4(K)^+ = 5$. -/
theorem finrank_gsp4LieSubmodule_and_plus (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (gsp4LieSubmodule K) = 11 ∧
    Module.finrank K (gsp4ComplexConjPlus K (sympConjMat K)) = 5 := by
  have h11 : Module.finrank K (gsp4LieSubmodule K) = 11 := by
    rw [(gsp4SplitEquiv K h2).symm.finrank_eq, Module.finrank_prod, Module.finrank_self,
      finrank_sp4LieSubmodule K]
  let ePlus : (K × sp4ComplexConjPlus K (sympConjMat K)) ≃ₗ[K]
      gsp4ComplexConjPlus K (sympConjMat K) :=
    { toFun := fun p ↦ ⟨gsp4SplitEquiv K h2 (p.1, p.2.1), by
        change sympConjMat K * (p.1 • 1 + p.2.1.1) * sympConjMat K = p.1 • 1 + p.2.1.1
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          sympConjMat_mul_self, p.2.2]⟩
      invFun := fun Y ↦
        let q := (gsp4SplitEquiv K h2).symm Y.1
        (q.1, ⟨q.2, by
          have hY : sympConjMat K * Y.1.1 * sympConjMat K = Y.1.1 := Y.2
          have hEq : Y.1.1 = q.1 • 1 + q.2.1 :=
            (congrArg Subtype.val ((gsp4SplitEquiv K h2).apply_symm_apply Y.1)).symm
          rw [hEq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, sympConjMat_mul_self] at hY
          exact add_left_cancel hY⟩)
      map_add' := fun p q ↦ Subtype.ext <| by
        change gsp4SplitEquiv K h2 ((p.1, p.2.1) + (q.1, q.2.1)) =
          gsp4SplitEquiv K h2 (p.1, p.2.1) + gsp4SplitEquiv K h2 (q.1, q.2.1)
        exact map_add _ _ _
      map_smul' := fun r p ↦ Subtype.ext <| by
        change gsp4SplitEquiv K h2 (r • (p.1, p.2.1)) = r • gsp4SplitEquiv K h2 (p.1, p.2.1)
        exact map_smul _ _ _
      left_inv := fun p ↦ by
        have h : (gsp4SplitEquiv K h2).symm (gsp4SplitEquiv K h2 (p.1, p.2.1)) = (p.1, p.2.1) :=
          (gsp4SplitEquiv K h2).symm_apply_apply (p.1, p.2.1)
        exact Prod.ext (congrArg (Prod.fst : K × sp4LieSubmodule K → K) h)
          (Subtype.ext (congrArg (Prod.snd : K × sp4LieSubmodule K → sp4LieSubmodule K) h))
      right_inv := fun Y ↦ Subtype.ext ((gsp4SplitEquiv K h2).apply_symm_apply Y.1) }
  exact ⟨h11, by rw [ePlus.symm.finrank_eq, Module.finrank_prod, Module.finrank_self,
    (sp4Adjoint_complexConj_plus_minus_finranks K h2).2.2.1.1]⟩

end SymplecticLieAndConjugation

/-! ### 2. Regular Fontaine--Laffaille / Crystalline Filtration and Local Smoothness -/

section LocalCrystallineHodgeFiltration

/-- Cohomological Siegel weight $(2m + 2, 3)$ with spinor Hodge--Tate weights
$(0, 1, 2m + 1, 2m + 2)$. -/
@[expose]
def siegelRegularWeight (m : ℕ) : SiegelWeight := ⟨2 * m + 2, 3⟩

/-- `siegelRegularWeight m` is cohomologically regular if and only if $1 \le m$. -/
theorem isRegularWt_siegelRegularWeight_iff (m : ℕ) :
    IsRegularWt (siegelRegularWeight m) ↔ 1 ≤ m := by
  change (3 ≤ 3 ∧ 3 ≤ 2 * m + 2) ↔ 1 ≤ m; omega

/-- Coordinate formulas for `CrysSpinWeight4.spinHodge w`. -/
theorem spinHodge_entries (w : SiegelWeight) :
    spinHodge w 0 = 0 ∧ spinHodge w 1 = w.k2 - 2 ∧
    spinHodge w 2 = w.k1 - 1 ∧ spinHodge w 3 = w.k1 + w.k2 - 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact spinor Hodge--Tate quadruple $(0, 1, 2m + 1, 2m + 2)$ of `siegelRegularWeight m`. -/
@[simp]
theorem spinHodge_siegelRegularWeight (m : ℕ) :
    spinHodge (siegelRegularWeight m) = ![0, 1, 2 * m + 1, 2 * m + 2] := by
  rcases spinHodge_entries (siegelRegularWeight m) with ⟨h0, h1, h2, h3⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Hodge filtration $\mathrm{Fil}^r \mathfrak{sp}_4(w) = \{X \in \mathfrak{sp}_4(K) \mid
\forall i, j,\, w_j - w_i < r \implies X_{i, j} = 0\}$. -/
@[expose]
def sp4HodgeFil (K : Type*) [CommRing K] (w : SiegelWeight) (r : ℤ) :
    Submodule K (sp4LieSubmodule K) where
  carrier := {X | ∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < r → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by
    change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- Hodge filtration $\mathrm{Fil}^r \mathfrak{gsp}_4(w)$ on $\mathfrak{gsp}_4(K)$. -/
@[expose]
def gsp4HodgeFil (K : Type*) [CommRing K] (w : SiegelWeight) (r : ℤ) :
    Submodule K (gsp4LieSubmodule K) where
  carrier := {X | ∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < r → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by
    change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- Siegel parabolic subalgebra $\mathfrak{p}_{\mathrm{Siegel}} \le \mathfrak{sp}_4(K)$
stabilizing $\mathrm{span}(e_0, e_1)$. -/
@[expose]
def sp4SiegelParabolic (K : Type*) [CommRing K] : Submodule K (sp4LieSubmodule K) where
  carrier := {X | X.1 2 0 = 0 ∧ X.1 2 1 = 0 ∧ X.1 3 0 = 0 ∧ X.1 3 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2.1, hY.2.1],
    by simp [hX.2.2.1, hY.2.2.1], by simp [hX.2.2.2, hY.2.2.2]⟩
  smul_mem' c {X} hX := ⟨by simp [hX.1], by simp [hX.2.1],
    by simp [hX.2.2.1], by simp [hX.2.2.2]⟩

/-- Diagonal Cartan subalgebra $\mathfrak{t} \le \mathfrak{sp}_4(K)$ of rank $2$. -/
@[expose]
def sp4Cartan (K : Type*) [CommRing K] : Submodule K (sp4LieSubmodule K) where
  carrier := {X | ∀ i j : Fin 4, i ≠ j → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0; rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by
    change c * X.1 i j = 0; rw [hX i j hij, mul_zero]

/-- Exact dimensions $\dim \mathfrak{p}_{\mathrm{Siegel}} = 7$,
$\dim(\mathfrak{sp}_4/\mathfrak{p}_{\mathrm{Siegel}}) = 3$, and $\dim \mathfrak{t} = 2$. -/
theorem finrank_sp4SiegelParabolic_and_cartan (K : Type*) [Field K] :
    Module.finrank K (sp4SiegelParabolic K) = 7 ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4SiegelParabolic K) = 3 ∧
    Module.finrank K (sp4Cartan K) = 2 := by
  have hp : Module.finrank K (sp4SiegelParabolic K) = 7 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4SiegelParabolic K)
      ({2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    change (v 1 = 0 ∧ v 4 = 0 ∧ v 0 = 0 ∧ v 1 = 0) ↔
      ∀ i : Fin 10, i ∉ ({2, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) → v i = 0
    refine ⟨fun h i hi ↦ ?_, fun hv ↦ ⟨hv 1 (by decide), hv 4 (by decide),
      hv 0 (by decide), hv 1 (by decide)⟩⟩
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact absurd (by decide) hi
  have hq : Module.finrank K (sp4LieSubmodule K ⧸ sp4SiegelParabolic K) = 3 := by
    have hsum := Submodule.finrank_quotient_add_finrank (sp4SiegelParabolic K)
    rw [hp, finrank_sp4LieSubmodule K] at hsum; omega
  have ht : Module.finrank K (sp4Cartan K) = 2 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4Cartan K) ({3, 5} : Finset (Fin 10))
      fun v ↦ ?_).trans (by decide)
    change (∀ i j : Fin 4, i ≠ j → (sp4CoordEquiv K v).1 i j = 0) ↔
      ∀ i : Fin 10, i ∉ ({3, 5} : Finset (Fin 10)) → v i = 0
    constructor
    · intro h i hi
      fin_cases i
      · exact h 3 0 (by decide)
      · exact h 3 1 (by decide)
      · exact h 3 2 (by decide)
      · exact absurd (by decide : (3 : Fin 10) ∈ _) hi
      · exact h 2 1 (by decide)
      · exact absurd (by decide : (5 : Fin 10) ∈ _) hi
      · exact h 2 3 (by decide)
      · exact neg_eq_zero.mp (h 1 2 (by decide))
      · exact neg_eq_zero.mp (h 1 3 (by decide))
      · exact neg_eq_zero.mp (h 0 3 (by decide))
    · intro hv i j hij
      fin_cases i <;> fin_cases j <;>
        simp [sp4CoordEquiv, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide),
          hv 4 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide),
          hv 9 (by decide)] at hij ⊢
  exact ⟨hp, hq, ht⟩

/-- **Fontaine--Laffaille / Crystalline Tangent Dimension Theorem at Regular Siegel Weights**:
for any regular weight `w` (`IsRegularWt w`), $\dim \mathrm{Fil}^0 = 6$, $\dim \mathrm{Fil}^1 = 4$,
$\dim(\mathfrak{sp}_4/\mathrm{Fil}^0) = 4 = \dim(\mathfrak{sp}_4/\mathfrak{p}_{\mathrm{Siegel}})
+ 1$, and $\dim(\mathfrak{sp}_4/\mathrm{Fil}^1) = 6 = \dim(\mathfrak{sp}_4/
\mathfrak{p}_{\mathrm{Siegel}}) + 1 + \dim \mathfrak{t}$. -/
theorem sp4HodgeFil_regular_finranks (K : Type*) [Field K] {w : SiegelWeight}
    (hreg : IsRegularWt w) :
    Module.finrank K (sp4HodgeFil K w 0) = 6 ∧
    Module.finrank K (sp4HodgeFil K w 1) = 4 ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 0) = 4 ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 1) = 6 ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 0) =
      Module.finrank K (sp4LieSubmodule K ⧸ sp4SiegelParabolic K) + 1 ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 1) =
      Module.finrank K (sp4LieSubmodule K ⧸ sp4SiegelParabolic K) + 1 +
        Module.finrank K (sp4Cartan K) := by
  have hsm : StrictMono (spinHodge w) := spinHodge_strictMono hreg
  have hlt : ∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < 0 ↔ j < i := fun i j ↦ by
    rw [sub_lt_zero, Nat.cast_lt]; exact hsm.lt_iff_lt
  have hle : ∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < 1 ↔ j ≤ i := fun i j ↦
    ⟨fun h ↦ hsm.le_iff_le.mp (by omega), fun h ↦ by have := hsm.monotone h; omega⟩
  have hfil0 : Module.finrank K (sp4HodgeFil K w 0) = 6 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4HodgeFil K w 0)
      ({3, 5, 6, 7, 8, 9} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    change (∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < 0 →
      (sp4CoordEquiv K v).1 i j = 0) ↔ ∀ i, i ∉ ({3, 5, 6, 7, 8, 9} : Finset (Fin 10)) → v i = 0
    simp_rw [hlt]
    refine ⟨fun h i hi ↦ ?_, fun hv i j hji ↦ ?_⟩
    · fin_cases i <;> first
        | exact h 3 0 (by decide) | exact h 3 1 (by decide) | exact h 3 2 (by decide)
        | exact h 2 1 (by decide) | exact absurd (by decide) hi
    · fin_cases i <;> fin_cases j <;>
        simp [sp4CoordEquiv, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide),
          hv 4 (by decide)] at hji ⊢
  have hfil1 : Module.finrank K (sp4HodgeFil K w 1) = 4 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4HodgeFil K w 1)
      ({6, 7, 8, 9} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    change (∀ i j : Fin 4, ((spinHodge w j : ℤ) - (spinHodge w i : ℤ)) < 1 →
      (sp4CoordEquiv K v).1 i j = 0) ↔ ∀ i, i ∉ ({6, 7, 8, 9} : Finset (Fin 10)) → v i = 0
    simp_rw [hle]
    refine ⟨fun h i hi ↦ ?_, fun hv i j hji ↦ ?_⟩
    · fin_cases i <;> first
        | exact h 3 0 (by decide) | exact h 3 1 (by decide) | exact h 3 2 (by decide)
        | exact h 3 3 (by decide) | exact h 2 1 (by decide) | exact h 2 2 (by decide)
        | exact absurd (by decide) hi
    · fin_cases i <;> fin_cases j <;>
        simp [sp4CoordEquiv, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide),
          hv 3 (by decide), hv 4 (by decide), hv 5 (by decide)] at hji ⊢
  have hq0 : Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 0) = 4 := by
    have hsum := Submodule.finrank_quotient_add_finrank (sp4HodgeFil K w 0)
    rw [hfil0, finrank_sp4LieSubmodule K] at hsum; omega
  have hq1 : Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 1) = 6 := by
    have hsum := Submodule.finrank_quotient_add_finrank (sp4HodgeFil K w 1)
    rw [hfil1, finrank_sp4LieSubmodule K] at hsum; omega
  obtain ⟨_, hpq, hct⟩ := finrank_sp4SiegelParabolic_and_cartan K
  exact ⟨hfil0, hfil1, hq0, hq1, by omega, by omega⟩

/-- Exact Taylor--Wiles $\ell_0 = 0$ balance for regular Siegel weights with fixed similitude:
$\dim(\mathfrak{sp}_4 / \mathrm{Fil}^0) = \dim \mathfrak{sp}_4^+ = 4$ and
$\dim(\mathfrak{sp}_4 / \mathrm{Fil}^1) = \dim \mathfrak{sp}_4^- = 6$. -/
theorem sp4_taylorWiles_balance_of_regularWt (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {w : SiegelWeight} (hreg : IsRegularWt w) :
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 0) =
      Module.finrank K (sp4ComplexConjPlus K (sympConjMat K)) ∧
    Module.finrank K (sp4LieSubmodule K ⧸ sp4HodgeFil K w 1) =
      Module.finrank K (sp4ComplexConjMinus K (sympConjMat K)) := by
  have hfl := sp4HodgeFil_regular_finranks K hreg
  have hcc := sp4Adjoint_complexConj_plus_minus_finranks K h2
  exact ⟨hfl.2.2.1.trans hcc.2.2.1.1.symm, hfl.2.2.2.1.trans hcc.2.2.1.2.1.symm⟩

/-- **Local Unobstructed Smoothness and Krull Dimension (Fontaine--Laffaille / Steinberg /
Unramified)**: over a complete DVR `O` with residue field `k`, any unobstructed local deformation
functor `D` of tangent dimension `d` pro-represented by `R : CNLAlg O k` is isomorphic in
`CNLAlg O k` to `O⟦X_1, ..., X_d⟧`, is a regular local ring, and has exact Krull dimension
`d + 1`. -/
theorem localSymplecticSmooth_of_unobstructed {O k : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field k] [Algebra O k] [IsResidueAlgebra O k]
    {D : ArtinLocalAlg O k ⥤ Type u} (R : CNLAlg O k) (iso : proRepFunctor R ≅ D)
    [IsUnobstructedFunctor D] {d : ℕ}
    (hd : let _ := hasSchlessingerH0_of_proRepresentable R iso
          let _ := hasSchlessingerH2_of_proRepresentable R iso
          Module.finrank k (TangentSpace D) = d) :
    Nonempty (CNLEquiv R (mvPowerSeriesCNLAlg O k d)) ∧
    IsRegularLocalRing (mvPowerSeriesCNLAlg O k d).carrier ∧
    krullDimNat R.carrier = d + 1 := by
  let _ := hasSchlessingerH0_of_proRepresentable R iso
  let _ := hasSchlessingerH2_of_proRepresentable R iso
  let _ := isMiniversalHull_of_natIso R iso
  let e : CNLEquiv R (mvPowerSeriesCNLAlg O k d) :=
    (unobstructedFunctorMiniversalHullCNLEquiv R iso.hom).trans (cnlEquivMvPowerSeriesOfEq hd)
  exact ⟨⟨e⟩, isRegularLocalRing_mvPowerSeries_fin O d,
    (unobstructed_miniversalHull_dvr_krullDimNat R iso.hom).trans (by rw [hd])⟩

end LocalCrystallineHodgeFiltration

/-! ### 3. Symplectic Adjoint Continuous $G$-Module and Framing Gap -/

section Sp4AdjointGModule

variable {k G : Type*} [Field k] [Group G]

/-- Symplectic adjoint representation $\mathfrak{sp}_4(\bar{\rho})$ attached to a symplectic
residual representation `ρ₀ : G →* GL_4(k)` with similitude `ν₀ : G →* kˣ`. -/
@[ext]
structure Sp4AdjointModule (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)) where
  /-- Underlying element of `GaloisDeformation.AdjointModule ρ₀`. -/
  val : GaloisDeformation.AdjointModule ρ₀
  /-- Symplectic Lie algebra membership `val.toMatrix ∈ sp4LieSubmodule k`. -/
  mem : val.toMatrix ∈ sp4LieSubmodule k

variable {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k} {ν₀ : G →* kˣ}
  {hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)}

/-- Symplectic conjugation preserves `sp4LieSubmodule k`. -/
theorem conj_mem_sp4LieSubmodule {M : Matrix.GeneralLinearGroup (Fin 4) k} {μ : k}
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) k) μ)
    {X : Matrix (Fin 4) (Fin 4) k} (hX : X ∈ sp4LieSubmodule k) :
    (M : Matrix (Fin 4) (Fin 4) k) * X * (↑M⁻¹ : Matrix (Fin 4) (Fin 4) k) ∈
      sp4LieSubmodule k := by
  let Minv : Matrix (Fin 4) (Fin 4) k := ↑M⁻¹
  change (M.1 * X * Minv).transpose * symplecticJ4 k + symplecticJ4 k * (M.1 * X * Minv) = 0
  have hMM : Minv * M.1 = 1 := Units.inv_mul M
  have hMM' : M.1 * Minv = 1 := Units.mul_inv M
  have hMt : M.1.transpose * Minv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
  have hMt' : Minv.transpose * M.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, hMM', Matrix.transpose_one]
  have h1 : M.1.transpose * ((M.1 * X * Minv).transpose * symplecticJ4 k) * M.1 =
      μ • (X.transpose * symplecticJ4 k) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc _ = (M.1.transpose * Minv.transpose) * X.transpose *
              (M.1.transpose * symplecticJ4 k * M.1) := by simp only [Matrix.mul_assoc]
      _ = μ • (X.transpose * symplecticJ4 k) := by rw [hMt, Matrix.one_mul, hM, Matrix.mul_smul]
  have h2 : M.1.transpose * (symplecticJ4 k * (M.1 * X * Minv)) * M.1 =
      μ • (symplecticJ4 k * X) := by
    calc _ = (M.1.transpose * symplecticJ4 k * M.1) * X * (Minv * M.1) := by
              simp only [Matrix.mul_assoc]
      _ = μ • (symplecticJ4 k * X) := by rw [hM, hMM, Matrix.mul_one, Matrix.smul_mul]
  have hmul : M.1.transpose * ((M.1 * X * Minv).transpose * symplecticJ4 k +
      symplecticJ4 k * (M.1 * X * Minv)) * M.1 = 0 := by
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2, ← smul_add, hX, smul_zero]
  have h3 := congrArg (fun A ↦ Minv.transpose * A * Minv) hmul
  rw [Matrix.mul_zero, Matrix.zero_mul] at h3
  calc (M.1 * X * Minv).transpose * symplecticJ4 k + symplecticJ4 k * (M.1 * X * Minv)
      = (Minv.transpose * M.1.transpose) * ((M.1 * X * Minv).transpose * symplecticJ4 k +
          symplecticJ4 k * (M.1 * X * Minv)) * (M.1 * Minv) := by
          rw [hMt', hMM', Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simpa only [Matrix.mul_assoc] using h3

instance instZeroSp4AdjointModule : Zero (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨⟨0, (sp4LieSubmodule k).zero_mem⟩⟩

instance instAddSp4AdjointModule : Add (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun x y ↦ ⟨x.val + y.val, (sp4LieSubmodule k).add_mem x.mem y.mem⟩⟩

instance instNegSp4AdjointModule : Neg (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun x ↦ ⟨-x.val, (sp4LieSubmodule k).neg_mem x.mem⟩⟩

instance instSubSp4AdjointModule : Sub (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun x y ↦ ⟨x.val - y.val, (sp4LieSubmodule k).sub_mem x.mem y.mem⟩⟩

instance instSMulNatSp4AdjointModule : SMul ℕ (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun n x ↦ ⟨n • x.val, (sp4LieSubmodule k).nsmul_mem x.mem n⟩⟩

instance instSMulIntSp4AdjointModule : SMul ℤ (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun z x ↦ ⟨z • x.val, (sp4LieSubmodule k).toAddSubgroup.zsmul_mem x.mem z⟩⟩

instance instAddCommGroupSp4AdjointModule : AddCommGroup (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  Function.Injective.addCommGroup Sp4AdjointModule.val (fun _ _ ↦ Sp4AdjointModule.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulFieldSp4AdjointModule : SMul k (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun c x ↦ ⟨c • x.val, (sp4LieSubmodule k).smul_mem c x.mem⟩⟩

instance instModuleSp4AdjointModule : Module k (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  Function.Injective.module k
    { toFun := Sp4AdjointModule.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Sp4AdjointModule.ext) fun _ _ ↦ rfl

instance instSMulGroupSp4AdjointModule : SMul G (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  ⟨fun g x ↦ ⟨g • x.val, conj_mem_sp4LieSubmodule (hρ₀ g) x.mem⟩⟩

@[simp]
theorem Sp4AdjointModule.val_smul (g : G) (x : Sp4AdjointModule ρ₀ ν₀ hρ₀) :
    (g • x).val = g • x.val := rfl

@[simp]
theorem Sp4AdjointModule.val_smul_field (c : k) (x : Sp4AdjointModule ρ₀ ν₀ hρ₀) :
    (c • x).val = c • x.val := rfl

instance instDistribMulActionSp4AdjointModule :
    DistribMulAction G (Sp4AdjointModule ρ₀ ν₀ hρ₀) where
  one_smul x := Sp4AdjointModule.ext (one_smul G x.val)
  mul_smul g h x := Sp4AdjointModule.ext (mul_smul g h x.val)
  smul_zero g := Sp4AdjointModule.ext (smul_zero g)
  smul_add g x y := Sp4AdjointModule.ext (smul_add g x.val y.val)

instance instSMulCommClassGFieldSp4AdjointModule :
    SMulCommClass G k (Sp4AdjointModule ρ₀ ν₀ hρ₀) where
  smul_comm g c x := Sp4AdjointModule.ext (smul_comm g c x.val)

instance instSMulCommClassFieldGSp4AdjointModule :
    SMulCommClass k G (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  SMulCommClass.symm G k (Sp4AdjointModule ρ₀ ν₀ hρ₀)

/-- Canonical `k`-linear equivalence `Sp4AdjointModule ρ₀ ν₀ hρ₀ ≃ₗ[k] sp4LieSubmodule k`. -/
@[expose]
def sp4AdjointModuleEquivLie (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k)
    (ν₀ : G →* kˣ) (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k)
      (ν₀ g : k)) : Sp4AdjointModule ρ₀ ν₀ hρ₀ ≃ₗ[k] sp4LieSubmodule k where
  toFun x := ⟨x.val.toMatrix, x.mem⟩
  invFun X := ⟨GaloisDeformation.AdjointModule.ofMatrix X.1, X.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

instance instModuleFiniteSp4AdjointModule : Module.Finite k (Sp4AdjointModule ρ₀ ν₀ hρ₀) :=
  Module.Finite.equiv ((sp4CoordEquiv k).trans (sp4AdjointModuleEquivLie ρ₀ ν₀ hρ₀).symm)

/-- `Sp4AdjointModule ρ₀ ν₀ hρ₀` has exact $k$-dimension $10$. -/
@[simp]
theorem finrank_sp4AdjointModule : Module.finrank k (Sp4AdjointModule ρ₀ ν₀ hρ₀) = 10 :=
  (sp4AdjointModuleEquivLie ρ₀ ν₀ hρ₀).finrank_eq.trans (finrank_sp4LieSubmodule k)

/-- Canonical $G$-equivariant inclusion `Sp4AdjointModule ρ₀ ν₀ hρ₀ →ₗ[k] AdjointModule ρ₀`. -/
@[expose]
def sp4AdjointIncl (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)) :
    Sp4AdjointModule ρ₀ ν₀ hρ₀ →ₗ[k] GaloisDeformation.AdjointModule ρ₀ where
  toFun x := x.val; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem sp4AdjointIncl_injective : Function.Injective (sp4AdjointIncl ρ₀ ν₀ hρ₀) :=
  fun _ _ h ↦ Sp4AdjointModule.ext h

@[simp]
theorem sp4AdjointIncl_apply (x : Sp4AdjointModule ρ₀ ν₀ hρ₀) :
    sp4AdjointIncl ρ₀ ν₀ hρ₀ x = x.val := rfl

theorem sp4AdjointIncl_smul (g : G) (x : Sp4AdjointModule ρ₀ ν₀ hρ₀) :
    sp4AdjointIncl ρ₀ ν₀ hρ₀ (g • x) = g • sp4AdjointIncl ρ₀ ν₀ hρ₀ x := rfl

/-- Canonical $G$-equivariant retraction
$P_{\mathfrak{sp}_4}(X) = \frac{1}{2}(X + J_4 X^{\mathsf{T}} J_4)$ onto `Sp4AdjointModule`
(which is a left inverse to `sp4AdjointIncl` whenever `2 ≠ 0`). -/
@[expose]
def sp4AdjointProj (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k)
    (ν₀ : G →* kˣ) (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k)
      (ν₀ g : k)) :
    GaloisDeformation.AdjointModule ρ₀ →ₗ[k] Sp4AdjointModule ρ₀ ν₀ hρ₀ where
  toFun x :=
    ⟨GaloisDeformation.AdjointModule.ofMatrix
        ((2 : k)⁻¹ • (x.toMatrix + symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k)), by
      rw [sp4LieSubmodule_eq_chtAdjointFixed, mem_chtAdjointFixed_iff, chtAdjointOp_apply,
        symplecticJ4GL_val, symplecticJ4GL_inv_val, Matrix.mul_neg, neg_neg]
      have htr : (symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k).transpose =
          symplecticJ4 k * x.toMatrix * symplecticJ4 k := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, symplecticJ4_transpose,
          Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
          Matrix.mul_assoc]
      have hsq : symplecticJ4 k * (symplecticJ4 k * x.toMatrix * symplecticJ4 k) *
          symplecticJ4 k = x.toMatrix := by
        calc _ = (symplecticJ4 k * symplecticJ4 k) * x.toMatrix *
                  (symplecticJ4 k * symplecticJ4 k) := by simp only [Matrix.mul_assoc]
          _ = x.toMatrix := by
                rw [symplecticJ4_mul_self, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
                  Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.transpose_smul, Matrix.transpose_add, htr, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul, hsq, add_comm]⟩
  map_add' x y := Sp4AdjointModule.ext <| GaloisDeformation.AdjointModule.ext <| by
    change (2 : k)⁻¹ • ((x.toMatrix + y.toMatrix) +
        symplecticJ4 k * (x.toMatrix + y.toMatrix).transpose * symplecticJ4 k) =
      (2 : k)⁻¹ • (x.toMatrix + symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k) +
      (2 : k)⁻¹ • (y.toMatrix + symplecticJ4 k * y.toMatrix.transpose * symplecticJ4 k)
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← smul_add]; congr 1; abel
  map_smul' c x := Sp4AdjointModule.ext <| GaloisDeformation.AdjointModule.ext <| by
    change (2 : k)⁻¹ • (c • x.toMatrix +
        symplecticJ4 k * (c • x.toMatrix).transpose * symplecticJ4 k) =
      c • ((2 : k)⁻¹ • (x.toMatrix + symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

/-- Underlying matrix formula for `sp4AdjointProj`. -/
@[simp]
theorem sp4AdjointProj_apply_toMatrix (x : GaloisDeformation.AdjointModule ρ₀) :
    (sp4AdjointProj ρ₀ ν₀ hρ₀ x).val.toMatrix =
      (2 : k)⁻¹ • (x.toMatrix + symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k) := rfl

/-- `sp4AdjointProj` is a left inverse to `sp4AdjointIncl` whenever `2 ≠ 0`. -/
@[simp]
theorem sp4AdjointProj_comp_incl (h2 : (2 : k) ≠ 0) :
    (sp4AdjointProj ρ₀ ν₀ hρ₀).comp (sp4AdjointIncl ρ₀ ν₀ hρ₀) = LinearMap.id := by
  ext1 x
  apply Sp4AdjointModule.ext; apply GaloisDeformation.AdjointModule.ext
  have hcht : symplecticJ4 k * x.val.toMatrix.transpose * symplecticJ4 k = x.val.toMatrix := by
    have hm := x.mem
    rwa [sp4LieSubmodule_eq_chtAdjointFixed, mem_chtAdjointFixed_iff, chtAdjointOp_apply,
      symplecticJ4GL_val, symplecticJ4GL_inv_val, Matrix.mul_neg, neg_neg] at hm
  change (2 : k)⁻¹ • (x.val.toMatrix +
      symplecticJ4 k * x.val.toMatrix.transpose * symplecticJ4 k) = x.val.toMatrix
  rw [hcht, ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- `sp4AdjointProj` is $G$-equivariant under every symplectic similitude representation `ρ₀`. -/
theorem sp4AdjointProj_smul (g : G) (x : GaloisDeformation.AdjointModule ρ₀) :
    sp4AdjointProj ρ₀ ν₀ hρ₀ (g • x) = g • sp4AdjointProj ρ₀ ν₀ hρ₀ x := by
  let M := ρ₀ g; let Minv : Matrix (Fin 4) (Fin 4) k := ↑M⁻¹; let μ : kˣ := ν₀ g
  have hM : M.1.transpose * symplecticJ4 k * M.1 = (μ : k) • symplecticJ4 k := hρ₀ g
  have hMtJ : M.1.transpose * symplecticJ4 k = (μ : k) • (symplecticJ4 k * Minv) := by
    have h1 := congrArg (fun A ↦ A * Minv) hM
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, show M.1 * Minv = 1 from Units.mul_inv M,
      Matrix.mul_one, Matrix.smul_mul] at h1
  have hJM : symplecticJ4 k * M.1 = (μ : k) • (Minv.transpose * symplecticJ4 k) := by
    have h1 := congrArg Matrix.transpose hMtJ
    rw [Matrix.transpose_mul, symplecticJ4_transpose, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_mul, symplecticJ4_transpose,
      Matrix.neg_mul, Matrix.mul_neg, smul_neg] at h1
    exact neg_inj.mp h1
  have hMJ : M.1 * symplecticJ4 k = (μ : k) • (symplecticJ4 k * Minv.transpose) := by
    have h1 := congrArg (fun A ↦ symplecticJ4 k * A * symplecticJ4 k) hJM
    have hL : symplecticJ4 k * (symplecticJ4 k * M.1) * symplecticJ4 k = -(M.1 * symplecticJ4 k) :=
      by rw [← Matrix.mul_assoc, symplecticJ4_mul_self, Matrix.neg_mul, Matrix.one_mul,
        Matrix.neg_mul]
    have hR : symplecticJ4 k * ((μ : k) • (Minv.transpose * symplecticJ4 k)) * symplecticJ4 k =
        -((μ : k) • (symplecticJ4 k * Minv.transpose)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        symplecticJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg, smul_neg]
    rw [hL, hR] at h1
    exact neg_inj.mp h1
  have hcomm : symplecticJ4 k * (M.1 * x.toMatrix * Minv).transpose * symplecticJ4 k =
      M.1 * (symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k) * Minv := by
    have hsc : (μ : k) • (symplecticJ4 k * (M.1 * x.toMatrix * Minv).transpose * symplecticJ4 k) =
        (μ : k) • (M.1 * (symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k) * Minv) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc _ = ((μ : k) • (symplecticJ4 k * Minv.transpose)) * x.toMatrix.transpose *
                (M.1.transpose * symplecticJ4 k) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (M.1 * symplecticJ4 k) * x.toMatrix.transpose *
              ((μ : k) • (symplecticJ4 k * Minv)) := by rw [← hMJ, hMtJ]
        _ = _ := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
    have h2' := congrArg (fun A ↦ (↑μ⁻¹ : k) • A) hsc
    rwa [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at h2'
  apply Sp4AdjointModule.ext; apply GaloisDeformation.AdjointModule.ext
  change (2 : k)⁻¹ • (M.1 * x.toMatrix * Minv +
      symplecticJ4 k * (M.1 * x.toMatrix * Minv).transpose * symplecticJ4 k) =
    M.1 * ((2 : k)⁻¹ • (x.toMatrix +
      symplecticJ4 k * x.toMatrix.transpose * symplecticJ4 k)) * Minv
  rw [hcomm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- Open-kernel continuity makes `Sp4AdjointModule ρ₀ ν₀ hρ₀` a discrete continuous `G`-module. -/
theorem isDiscreteContGModule_sp4AdjointModule [TopologicalSpace G] [IsTopologicalGroup G]
    (hopen : IsOpen (ρ₀.ker : Set G)) : IsDiscreteContGModule G (Sp4AdjointModule ρ₀ ν₀ hρ₀) := by
  let _ := isDiscreteContGModule_adjointModule_of_isOpen_ker hopen
  refine IsDiscreteContGModule.of_isOpen_stabilizer fun x ↦ ?_
  have heq : {g : G | g • x = x} = {g : G | g • x.val = x.val} :=
    Set.ext fun g ↦ ⟨fun h ↦ congrArg Sp4AdjointModule.val h, fun h ↦ Sp4AdjointModule.ext h⟩
  rw [heq]; exact IsDiscreteContGModule.isOpen_stabilizer x.val

/-- Framed symplectic tangent dimension $\dim_k Z^1_{\mathrm{cont}}(G, \mathfrak{sp}_4)$. -/
abbrev symplecticFramedTangentDim [TopologicalSpace G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)) :
    ℕ := Module.finrank k (ContZ1 k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀))

/-- Unframed symplectic tangent dimension $\dim_k H^1_{\mathrm{cont}}(G, \mathfrak{sp}_4)$. -/
abbrev symplecticTangentDim [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)) :
    ℕ :=
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  Module.finrank k (ContH1 k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀))

/-- Symplectic obstruction dimension $\dim_k H^2_{\mathrm{cont}}(G, \mathfrak{sp}_4)$. -/
abbrev symplecticObstructionDim [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)) :
    ℕ :=
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  Module.finrank k (ContH2 k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀))

/-- Under Mazur's $\Phi_p$ condition, $Z^1_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho}))$ is
finite-dimensional over `k`. -/
theorem moduleFinite_contZ1_sp4 [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [TopologicalSpace G] (ρ₀ : ContinuousResidualRep G (Fin 4) k)
    (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    Module.Finite k (ContZ1 k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀)) := by
  have _ := moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact Module.Finite.of_injective (contZ1Map (G := G) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀)
    (sp4AdjointIncl_smul (hρ₀ := hρ₀))) fun _ _ h ↦ Subtype.ext <| funext fun g ↦
      sp4AdjointIncl_injective (congrFun (congrArg Subtype.val h) g)

/-- **Exact Symplectic Framing Gap**: under Mazur's $\Phi_p$ condition,
$d_1^{\square, \mathrm{sp}_4} + \dim_k H^0(G, \mathfrak{sp}_4(\bar{\rho})) =
d_1^{\mathrm{sp}_4} + 10$. -/
theorem symplecticFramedTangentDim_add_invariants [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [TopologicalSpace G] [IsTopologicalGroup G] (ρ₀ : ContinuousResidualRep G (Fin 4) k)
    (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    symplecticFramedTangentDim ρ₀ ν₀ hρ₀ +
        Module.finrank k (invariantsSubmodule k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀)) =
      symplecticTangentDim ρ₀ ν₀ hρ₀ + 10 := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  have _ := moduleFinite_contZ1_sp4 p ρ₀ ν₀ hρ₀ hPhi
  have hdim := finrank_contZ1_add_finrank_invariants k G (Sp4AdjointModule ρ₀.hom ν₀ hρ₀)
  rwa [finrank_sp4AdjointModule] at hdim

end Sp4AdjointGModule

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticDeformationRing
