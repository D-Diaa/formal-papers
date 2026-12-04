/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
public import PaperLib.NumberTheory.GaloisDeformation.BorelQuotientGsp4
public import PaperLib.NumberTheory.GaloisRepresentations.ThorneAdequateAvoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Lift
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple

import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Symplectic Group $\mathrm{GSp}_4$, Square-Zero Smoothness, and Symplectic Adequacy

This module builds the group-theoretic, Lie-algebraic, and big-image foundations for symplectic
Ramakrishna and Khare--Wintenberger adequate lifting into $\mathrm{GSp}_4$, using the anti-diagonal
alternating form $J_4$ (`SymplecticSpinorCharpoly.symplecticJ4`) under strictly standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `gsp4Subgroup`, `gsp4SimilitudeHom`, `sp4Subgroup`: the general symplectic group
  $\mathrm{GSp}_4(R) \le \mathrm{GL}_4(R)$, its constructive similitude character
  $\nu \colon \mathrm{GSp}_4(R) \to R^\times$, and its kernel $\mathrm{Sp}_4(R)$.
* `similitudeScaling`, `gsp4Map`, `sp4Map`, `gsp4RepToPseudoRep4`: diagonal similitude scaling
  $\mathrm{diag}(\nu, \nu, 1, 1)$, base-change homomorphisms along ring homomorphisms, and the
  canonical bridge to `EichlerShimuraQuartic.SymplecticPseudoRep4`.
* `sp4SubgroupEquivGLSymplecticFin`: explicit conjugation isomorphism
  $\mathrm{Sp}_4(R) \simeq^* \mathrm{TauCeti.GLSymplecticFin}\ 2\ R$.
* `gsp4AdjointAct`, `sp4LieProj`, `gsp4AdjFixed`: the adjoint action of $\mathrm{GSp}_4(R)$ on
  $\mathfrak{sp}_4(R)$, the trace-preserving symplectic Lie projection
  $A \mapsto \frac{1}{2}(A + J_4 A^T J_4)$, and invariants $H^0(\Gamma, \mathfrak{sp}_4)$.
* `IsSymplecticAdequate`, `sp4TorusGL`: Thorne adequacy (`IsThorneAdequate ℓ Γ`) inside
  $\mathrm{GSp}_4(\mathbb{F}_\ell)$ for $\ell > 10$ and split diagonal symplectic tori.

## Main results

* `sp4Map_quotient_mk_surjective_of_sq_eq_bot`,
  `exists_gsp4_lift_with_similitude_of_sq_eq_bot`: formal smoothness of $\mathrm{Sp}_4$ and
  fixed-similitude square-zero lifting for $\mathrm{GSp}_4$ over arbitrary commutative rings.
* `commutator_sp4Subgroup_and_simple_psp4`: perfection of $\mathrm{Sp}_4(K)$ and simplicity of
  $\mathrm{PSp}_4(K)$ over any field $K$ with $2 \ne 0$.
* `coprimeSpan_sp4Subgroup_eq_top`, `isSymplecticAdequate_sp4Subgroup`,
  `isSymplecticAdequate_gsp4Subgroup`: unconditional adequacy of $\mathrm{Sp}_4(\mathbb{F}_\ell)$
  and $\mathrm{GSp}_4(\mathbb{F}_\ell)$ for every prime $\ell \ge 11$.
* `symplecticAdequate_irred_cent_and_adjFixed`, `sp4LieProj_coprimeElems_span_top`,
  `isSymplecticAdequate_mono`, `isSymplecticAdequate_conj`,
  `isSymplecticAdequate_of_disjoint_galois`, `isSymplecticAdequate_solvable_tower`,
  `isSymplecticAdequate_of_lift_reduction`: big-image preservation and adjoint invariant vanishing.

## References

* R. Ramakrishna, *Lifting Galois representations*, Invent. Math. **138** (1999), 537--562.
* R. Ramakrishna, *Deforming Galois representations and the conjectures of Serre and
  Fontaine--Mazur*, Ann. of Math. (2) **156** (2002), 115--154.
* C. Khare and J.-P. Wintenberger, *On Serre's conjecture for 2-dimensional mod $p$
  representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Ann. of Math. (2) **169**
  (2009), 229--253.
* J. Thorne, *On the adequacy of Galois representations and applications to potential modularity*,
  J. Inst. Math. Jussieu **11** (2012), 855--920.
* S. Patrikis, *Deformations of Galois representations and exceptional monodromy*, Invent. Math.
  **205** (2016), 269--336.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, Astérisque
  **302** (2005), 177--290.
-/

public section

noncomputable section

open Matrix Polynomial
open NumberTheory.GaloisRepresentations.ThorneAdequateAvoid
open NumberTheory.GaloisDeformation.BorelQuotientGsp4 hiding sp4LieSubmodule finrank_sp4LieSubmodule
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.EichlerShimuraQuartic
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase

/-! ### 1. The Symplectic Group $\mathrm{GSp}_4(R)$, Smooth Lifting, and Adjoint Action -/

section SymplecticGroupStructure

private theorem symplecticJ4_eq_mat (R : Type*) [CommRing R] :
    symplecticJ4 R = !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem stdBlockJ4_eq_mat (R : Type*) [CommRing R] :
    stdBlockJ4 R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem antiDiagPerm4_eq_mat (R : Type*) [CommRing R] :
    antiDiagPerm4 R = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem symplecticJ4_transpose (R : Type*) [CommRing R] :
    (symplecticJ4 R)ᵀ = -symplecticJ4 R :=
  antiDiagJ4_transpose R

private theorem symplecticJ4_mul_self (R : Type*) [CommRing R] :
    symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) :=
  antiDiagJ4_sq R

private theorem symplecticJ4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (symplecticJ4 R).map f = symplecticJ4 S := by
  rw [symplecticJ4_eq_mat R, symplecticJ4_eq_mat S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem isSymplecticSimilitude4_diagonal {R : Type*} [CommRing R]
    (d : Fin 4 → R) (ν : R) (h03 : d 0 * d 3 = ν) (h12 : d 1 * d 2 = ν) :
    IsSymplecticSimilitude4 (Matrix.diagonal d) ν := by
  change (Matrix.diagonal d)ᵀ * symplecticJ4 R * Matrix.diagonal d = ν • symplecticJ4 R
  rw [Matrix.diagonal_transpose, symplecticJ4_eq_mat R]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [h03, h12, mul_comm]

private theorem transpose_mul_J4_mul_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (Xᵀ * symplecticJ4 R * X) i j =
      X 0 i * X 3 j + X 1 i * X 2 j - X 2 i * X 1 j - X 3 i * X 0 j := by
  rw [symplecticJ4_eq_mat R]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

private theorem sp4Lie_rel_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (Xᵀ * symplecticJ4 R + symplecticJ4 R * X) i j =
      (match j with | 0 => -X 3 i | 1 => -X 2 i | 2 => X 1 i | 3 => X 0 i) +
      (match i with | 0 => X 3 j | 1 => X 2 j | 2 => -X 1 j | 3 => -X 0 j) := by
  rw [symplecticJ4_eq_mat R]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private theorem isSymplecticSimilitude4_one (R : Type*) [CommRing R] :
    IsSymplecticSimilitude4 (1 : Matrix (Fin 4) (Fin 4) R) 1 := by
  change (1 : Matrix (Fin 4) (Fin 4) R)ᵀ * symplecticJ4 R * 1 = (1 : R) • symplecticJ4 R
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]

private theorem isSymplecticSimilitude4_mul {R : Type*} [CommRing R]
    {M N : Matrix (Fin 4) (Fin 4) R} {μ ν : R}
    (hM : IsSymplecticSimilitude4 M μ) (hN : IsSymplecticSimilitude4 N ν) :
    IsSymplecticSimilitude4 (M * N) (μ * ν) := by
  change (M * N)ᵀ * symplecticJ4 R * (M * N) = (μ * ν) • symplecticJ4 R
  calc
    (M * N)ᵀ * symplecticJ4 R * (M * N)
        = Nᵀ * (Mᵀ * symplecticJ4 R * M) * N := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = Nᵀ * (μ • symplecticJ4 R) * N := by rw [hM]
    _ = μ • (Nᵀ * symplecticJ4 R * N) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = μ • (ν • symplecticJ4 R) := by rw [hN]
    _ = (μ * ν) • symplecticJ4 R := smul_smul μ ν (symplecticJ4 R)

private theorem isSymplecticSimilitude4_inv {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) (ν : Rˣ)
    (hg : IsSymplecticSimilitude4 g.1 (ν : R)) :
    IsSymplecticSimilitude4 (g⁻¹).1 ((ν⁻¹ : Rˣ) : R) := by
  change (g⁻¹).1ᵀ * symplecticJ4 R * (g⁻¹).1 = ((ν⁻¹ : Rˣ) : R) • symplecticJ4 R
  have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel g)
  have h2 : (g⁻¹).1ᵀ * g.1ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc
    (g⁻¹).1ᵀ * symplecticJ4 R * (g⁻¹).1
        = ((ν⁻¹ : Rˣ) : R) •
            ((g⁻¹).1ᵀ * ((ν : R) • symplecticJ4 R) * (g⁻¹).1) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
    _ = ((ν⁻¹ : Rˣ) : R) •
          ((g⁻¹).1ᵀ * (g.1ᵀ * symplecticJ4 R * g.1) * (g⁻¹).1) := by
          rw [hg]
    _ = ((ν⁻¹ : Rˣ) : R) •
          (((g⁻¹).1ᵀ * g.1ᵀ) * symplecticJ4 R * (g.1 * (g⁻¹).1)) := by
          simp only [Matrix.mul_assoc]
    _ = ((ν⁻¹ : Rˣ) : R) • symplecticJ4 R := by
          rw [h2, h1, Matrix.one_mul, Matrix.mul_one]

/-- Constructive similitude readout `(Mᵀ * J_4 * M) 0 3` extracting the multiplier $\nu$ of any
symplectic similitude $M^T J_4 M = \nu J_4$. -/
@[expose]
def gsp4SimilitudeVal {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  (Mᵀ * symplecticJ4 R * M) 0 3

/-- For any symplectic similitude `IsSymplecticSimilitude4 M ν`, `gsp4SimilitudeVal M = ν`. -/
theorem gsp4SimilitudeVal_eq {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R} {ν : R}
    (hM : IsSymplecticSimilitude4 M ν) : gsp4SimilitudeVal M = ν := by
  have h03 : (Mᵀ * symplecticJ4 R * M) 0 3 = (ν • symplecticJ4 R) 0 3 :=
    congrFun (congrFun hM 0) 3
  have hj03 : symplecticJ4 R 0 3 = 1 := rfl
  rw [gsp4SimilitudeVal, h03, Matrix.smul_apply, smul_eq_mul, hj03, mul_one]

/-- The general symplectic group $\mathrm{GSp}_4(R) \le \mathrm{GL}_4(R)$ preserving the
anti-diagonal alternating form $J_4$ up to a unit similitude multiplier $\nu \in R^\times$. -/
def gsp4Subgroup (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 4) R) where
  carrier := {g | ∃ ν : Rˣ, IsSymplecticSimilitude4 g.1 (ν : R)}
  one_mem' := ⟨1, isSymplecticSimilitude4_one R⟩
  mul_mem' {a b} := by
    rintro ⟨μ, hμ⟩ ⟨ν, hν⟩
    exact ⟨μ * ν, isSymplecticSimilitude4_mul hμ hν⟩
  inv_mem' {g} := by
    rintro ⟨ν, hν⟩
    exact ⟨ν⁻¹, isSymplecticSimilitude4_inv g ν hν⟩

/-- Membership criterion for `gsp4Subgroup R`. -/
theorem mem_gsp4Subgroup_iff {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ gsp4Subgroup R ↔ ∃ ν : Rˣ, IsSymplecticSimilitude4 g.1 (ν : R) :=
  Iff.rfl

/-- Constructive symplectic similitude character $\nu \colon \mathrm{GSp}_4(R) \to R^\times$. -/
def gsp4SimilitudeHom (R : Type*) [CommRing R] : gsp4Subgroup R →* Rˣ where
  toFun g :=
    { val := gsp4SimilitudeVal g.1.1
      inv := gsp4SimilitudeVal (g.1⁻¹).1
      val_inv := by
        rcases g.2 with ⟨ν, hν⟩
        rw [gsp4SimilitudeVal_eq hν, gsp4SimilitudeVal_eq (isSymplecticSimilitude4_inv g.1 ν hν)]
        exact Units.mul_inv ν
      inv_val := by
        rcases g.2 with ⟨ν, hν⟩
        rw [gsp4SimilitudeVal_eq hν, gsp4SimilitudeVal_eq (isSymplecticSimilitude4_inv g.1 ν hν)]
        exact Units.inv_mul ν }
  map_one' := Units.ext (gsp4SimilitudeVal_eq (isSymplecticSimilitude4_one R))
  map_mul' a b := Units.ext <| by
    rcases a.2 with ⟨μ, hμ⟩
    rcases b.2 with ⟨ν, hν⟩
    change gsp4SimilitudeVal (a.1.1 * b.1.1) = gsp4SimilitudeVal a.1.1 * gsp4SimilitudeVal b.1.1
    rw [gsp4SimilitudeVal_eq (isSymplecticSimilitude4_mul hμ hν),
      gsp4SimilitudeVal_eq hμ, gsp4SimilitudeVal_eq hν]

/-- Every element `g : gsp4Subgroup R` satisfies `IsSymplecticSimilitude4 g.1.1 (ν g)`. -/
theorem isSymplecticSimilitude4_gsp4Subgroup {R : Type*} [CommRing R] (g : gsp4Subgroup R) :
    IsSymplecticSimilitude4 g.1.1 (gsp4SimilitudeHom R g : R) := by
  rcases g.2 with ⟨ν, hν⟩
  have hval : (gsp4SimilitudeHom R g : R) = (ν : R) := gsp4SimilitudeVal_eq hν
  rwa [hval]

/-- Determinant identity $\det g = \nu(g)^2$ on `gsp4Subgroup R`. -/
theorem det_gsp4Subgroup {R : Type*} [CommRing R] (g : gsp4Subgroup R) :
    g.1.1.det = (gsp4SimilitudeHom R g : R) ^ 2 :=
  det_eq_sq_of_symplecticSimilitude4 g.1.1 (isSymplecticSimilitude4_gsp4Subgroup g)

/-- The symplectic group $\mathrm{Sp}_4(R) \le \mathrm{GL}_4(R)$ preserving the anti-diagonal
alternating form $J_4$ with multiplier $1$. -/
def sp4Subgroup (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 4) R) where
  carrier := {g | IsSymplecticSimilitude4 g.1 1}
  one_mem' := isSymplecticSimilitude4_one R
  mul_mem' {a b} ha hb := by
    change IsSymplecticSimilitude4 (a.1 * b.1) 1
    simpa only [mul_one] using isSymplecticSimilitude4_mul ha hb
  inv_mem' {g} hg := by
    change IsSymplecticSimilitude4 (g⁻¹).1 1
    simpa only [inv_one, Units.val_one] using isSymplecticSimilitude4_inv g 1 hg

/-- Membership criterion for `sp4Subgroup R`. -/
theorem mem_sp4Subgroup_iff {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ sp4Subgroup R ↔ IsSymplecticSimilitude4 g.1 1 :=
  Iff.rfl

/-- Inclusion $\mathrm{Sp}_4(R) \le \mathrm{GSp}_4(R)$. -/
theorem sp4Subgroup_le_gsp4Subgroup (R : Type*) [CommRing R] :
    sp4Subgroup R ≤ gsp4Subgroup R :=
  fun _ hg ↦ ⟨1, hg⟩

/-- Canonical inclusion homomorphism $\mathrm{Sp}_4(R) \hookrightarrow \mathrm{GSp}_4(R)$. -/
@[expose]
def sp4ToGsp4 (R : Type*) [CommRing R] : sp4Subgroup R →* gsp4Subgroup R :=
  Subgroup.inclusion (sp4Subgroup_le_gsp4Subgroup R)

/-- Underlying `GL₄` element of `sp4ToGsp4`. -/
@[simp]
theorem sp4ToGsp4_val {R : Type*} [CommRing R] (g : sp4Subgroup R) :
    (sp4ToGsp4 R g).1 = g.1 :=
  (rfl)

/-- Every element of `sp4Subgroup R` has similitude `1`. -/
@[simp]
theorem gsp4SimilitudeHom_sp4ToGsp4 {R : Type*} [CommRing R] (g : sp4Subgroup R) :
    gsp4SimilitudeHom R (sp4ToGsp4 R g) = 1 :=
  Units.ext (gsp4SimilitudeVal_eq g.2)

/-- Every element of `sp4Subgroup R` has determinant `1`. -/
@[simp]
theorem det_sp4Subgroup {R : Type*} [CommRing R] (g : sp4Subgroup R) :
    g.1.1.det = 1 := by
  simpa using det_eq_sq_of_symplecticSimilitude4 g.1.1 g.2

/-- Diagonal similitude scaling matrix $\mathrm{diag}(\nu, \nu, 1, 1) \in \mathrm{GSp}_4(R)$ with
similitude $\nu \in R^\times$, splitting the exact sequence
$1 \to \mathrm{Sp}_4(R) \to \mathrm{GSp}_4(R) \xrightarrow{\nu} R^\times \to 1$. -/
def similitudeScaling {R : Type*} [CommRing R] : Rˣ →* gsp4Subgroup R where
  toFun ν :=
    ⟨{ val := Matrix.diagonal ![(ν : R), (ν : R), 1, 1]
       inv := Matrix.diagonal ![((ν⁻¹ : Rˣ) : R), ((ν⁻¹ : Rˣ) : R), 1, 1]
       val_inv := by
         rw [Matrix.diagonal_mul_diagonal]
         refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
         fin_cases i
         all_goals simp
       inv_val := by
         rw [Matrix.diagonal_mul_diagonal]
         refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
         fin_cases i
         all_goals simp },
     ⟨ν, isSymplecticSimilitude4_diagonal ![(ν : R), (ν : R), 1, 1] (ν : R)
       (mul_one (ν : R)) (mul_one (ν : R))⟩⟩
  map_one' := Subtype.ext <| Units.ext <| by
    change Matrix.diagonal ![(1 : R), 1, 1, 1] = 1
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp
  map_mul' μ ν := Subtype.ext <| Units.ext <| by
    change Matrix.diagonal ![((μ * ν : Rˣ) : R), ((μ * ν : Rˣ) : R), 1, 1] =
      Matrix.diagonal ![(μ : R), (μ : R), 1, 1] * Matrix.diagonal ![(ν : R), (ν : R), 1, 1]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    all_goals simp

/-- Underlying matrix formula for `similitudeScaling`. -/
@[simp]
theorem similitudeScaling_val {R : Type*} [CommRing R] (ν : Rˣ) :
    (similitudeScaling ν).1.1 = Matrix.diagonal ![(ν : R), (ν : R), 1, 1] :=
  (rfl)

/-- `similitudeScaling` splits `gsp4SimilitudeHom R`: $\nu(\mathrm{diag}(\nu, \nu, 1, 1)) = \nu$. -/
@[simp]
theorem gsp4SimilitudeHom_similitudeScaling {R : Type*} [CommRing R] (ν : Rˣ) :
    gsp4SimilitudeHom R (similitudeScaling ν) = ν := by
  apply Units.ext
  exact gsp4SimilitudeVal_eq
    (isSymplecticSimilitude4_diagonal ![(ν : R), (ν : R), 1, 1] (ν : R) (mul_one _) (mul_one _))

/-- Base-change homomorphism $\mathrm{GSp}_4(R) \to \mathrm{GSp}_4(S)$ induced by
`f : R →+* S`. -/
def gsp4Map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    gsp4Subgroup R →* gsp4Subgroup S where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map f g.1, by
      rcases g.2 with ⟨ν, hν⟩
      refine ⟨Units.map f.toMonoidHom ν, ?_⟩
      change (g.1.1.map f)ᵀ * symplecticJ4 S * (g.1.1.map f) =
        (f (ν : R)) • symplecticJ4 S
      rw [← symplecticJ4_map f, ← Matrix.transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul, hν]
      ext i j
      simp⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) a.1 b.1)

/-- Matrix base-change formula for `gsp4Map`. -/
@[simp]
theorem gsp4Map_val_mat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : gsp4Subgroup R) : (gsp4Map f g).1.1 = g.1.1.map f :=
  (rfl)

/-- Entrywise base-change formula for `gsp4Map`. -/
@[simp]
theorem gsp4Map_val_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : gsp4Subgroup R) (i j : Fin 4) : (gsp4Map f g).1.1 i j = f (g.1.1 i j) :=
  (rfl)

/-- Base-change homomorphism $\mathrm{Sp}_4(R) \to \mathrm{Sp}_4(S)$ induced by `f : R →+* S`. -/
def sp4Map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    sp4Subgroup R →* sp4Subgroup S where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map f g.1, by
      change (g.1.1.map f)ᵀ * symplecticJ4 S * (g.1.1.map f) = (1 : S) • symplecticJ4 S
      rw [← symplecticJ4_map f, ← Matrix.transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul, g.2]
      ext i j
      simp⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) a.1 b.1)

/-- Matrix base-change formula for `sp4Map`. -/
@[simp]
theorem sp4Map_val_mat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : sp4Subgroup R) : (sp4Map f g).1.1 = g.1.1.map f :=
  (rfl)

/-- Entrywise base-change formula for `sp4Map`. -/
@[simp]
theorem sp4Map_val_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : sp4Subgroup R) (i j : Fin 4) : (sp4Map f g).1.1 i j = f (g.1.1 i j) :=
  (rfl)

/-- Naturality of `gsp4SimilitudeHom` under ring homomorphisms. -/
@[simp]
theorem gsp4Map_similitudeHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : gsp4Subgroup R) :
    gsp4SimilitudeHom S (gsp4Map f g) = Units.map f.toMonoidHom (gsp4SimilitudeHom R g) := by
  apply Units.ext
  have hsim := isSymplecticSimilitude4_gsp4Subgroup g
  have hmap : IsSymplecticSimilitude4 (gsp4Map f g).1.1 (f (gsp4SimilitudeHom R g : R)) := by
    change (g.1.1.map f)ᵀ * symplecticJ4 S * (g.1.1.map f) =
      (f (gsp4SimilitudeHom R g : R)) • symplecticJ4 S
    rw [← symplecticJ4_map f, ← Matrix.transpose_map, ← Matrix.map_mul,
      ← Matrix.map_mul, hsim]
    ext i j
    simp
  exact gsp4SimilitudeVal_eq hmap

/-- Naturality of `similitudeScaling` under ring homomorphisms. -/
@[simp]
theorem gsp4Map_similitudeScaling {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ν : Rˣ) :
    gsp4Map f (similitudeScaling ν) = similitudeScaling (Units.map f.toMonoidHom ν) := by
  apply Subtype.ext
  apply Units.ext
  change (Matrix.diagonal ![(ν : R), (ν : R), 1, 1]).map f =
    Matrix.diagonal ![f (ν : R), f (ν : R), 1, 1]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp

/-- Canonical degree-$4$ symplectic pseudorepresentation
(`EichlerShimuraQuartic.SymplecticPseudoRep4`) induced by any homomorphism
$\rho \colon G \to \mathrm{GSp}_4(R)$. -/
@[expose]
def gsp4RepToPseudoRep4 {G R : Type*} [Group G] [CommRing R] (ρ : G →* gsp4Subgroup R) :
    SymplecticPseudoRep4 G R :=
  SymplecticPseudoRep4.ofGSp4Rep
    ((gsp4Subgroup R).subtype.comp ρ)
    ((gsp4SimilitudeHom R).comp ρ)
    (fun g ↦ isSymplecticSimilitude4_gsp4Subgroup (ρ g))

/-- Similitude character of `gsp4RepToPseudoRep4 ρ`. -/
@[simp]
theorem gsp4RepToPseudoRep4_similitude {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* gsp4Subgroup R) (g : G) :
    (gsp4RepToPseudoRep4 ρ).similitude g = gsp4SimilitudeHom R (ρ g) :=
  rfl

/-- Characteristic polynomial of `gsp4RepToPseudoRep4 ρ`. -/
theorem gsp4RepToPseudoRep4_charpoly {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* gsp4Subgroup R) (g : G) :
    (gsp4RepToPseudoRep4 ρ).charpoly g = (ρ g).1.1.charpoly :=
  SymplecticPseudoRep4.charpoly_ofGSp4Rep _ _ _ g

private theorem stdBlockJ4_eq_neg_JFin (R : Type*) [CommRing R] :
    stdBlockJ4 R = -TauCeti.JFin 2 R := by
  rw [stdBlockJ4_eq_mat R, TauCeti.JFin_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem antiDiagPerm4_transpose (R : Type*) [CommRing R] :
    (antiDiagPerm4 R)ᵀ = antiDiagPerm4 R := by
  rw [antiDiagPerm4_eq_mat R]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem antiDiagPerm4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (antiDiagPerm4 R).map f = antiDiagPerm4 S := by
  rw [antiDiagPerm4_eq_mat R, antiDiagPerm4_eq_mat S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem conj_antiDiagJ4_eq_neg_JFin (R : Type*) [CommRing R] :
    (antiDiagPermGL4 R).1ᵀ * symplecticJ4 R * (antiDiagPermGL4 R).1 = -TauCeti.JFin 2 R :=
  (conj_antiDiagJ4_eq_stdBlockJ4 R).trans (stdBlockJ4_eq_neg_JFin R)

private theorem conj_invol_sandwich {R : Type*} [CommRing R]
    (P A B : Matrix (Fin 4) (Fin 4) R) (hP : P * P = 1) (hPT : Pᵀ = P) :
    (P * A * P)ᵀ * -(P * B * P) * (P * A * P) = -(P * (Aᵀ * B * A) * P) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hPT]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  congr 1
  calc
    P * (Aᵀ * (P * (P * (B * (P * (P * (A * P)))))))
        = P * (Aᵀ * ((P * P) * (B * ((P * P) * (A * P))))) := by
          simp only [Matrix.mul_assoc]
    _ = P * (Aᵀ * (B * (A * P))) := by rw [hP, Matrix.one_mul, Matrix.one_mul]

private theorem conj_invol_id {R : Type*} [CommRing R]
    (P A : Matrix (Fin 4) (Fin 4) R) (hP : P * P = 1) :
    P * (P * A * P) * P = A := by
  calc
    P * (P * A * P) * P = (P * P) * A * (P * P) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hP, Matrix.one_mul, Matrix.mul_one]

/-- Explicit group isomorphism $\mathrm{Sp}_4(R) \simeq^* \mathrm{TauCeti.GLSymplecticFin}\ 2\ R$
obtained by conjugating with the $(2, 3)$-transposition `BorelQuotientGsp4.antiDiagPermGL4 R`. -/
def sp4SubgroupEquivGLSymplecticFin (R : Type*) [CommRing R] :
    sp4Subgroup R ≃* TauCeti.GLSymplecticFin 2 R where
  toFun g :=
    ⟨(antiDiagPermGL4 R) * g.1 * (antiDiagPermGL4 R), by
      rw [TauCeti.GLSymplecticFin.mem_iff']
      have hP : (antiDiagPermGL4 R).1 * (antiDiagPermGL4 R).1 = 1 := antiDiagPerm4_mul_self R
      have hPT : (antiDiagPermGL4 R).1ᵀ = (antiDiagPermGL4 R).1 := antiDiagPerm4_transpose R
      have hJ : TauCeti.JFin 2 R =
          -((antiDiagPermGL4 R).1 * symplecticJ4 R * (antiDiagPermGL4 R).1) := by
        have hc := conj_antiDiagJ4_eq_neg_JFin R
        rw [hPT] at hc; rw [hc, neg_neg]
      change ((antiDiagPermGL4 R).1 * g.1.1 * (antiDiagPermGL4 R).1)ᵀ * TauCeti.JFin 2 R *
          ((antiDiagPermGL4 R).1 * g.1.1 * (antiDiagPermGL4 R).1) = TauCeti.JFin 2 R
      rw [hJ, conj_invol_sandwich (antiDiagPermGL4 R).1 g.1.1 (symplecticJ4 R) hP hPT,
        g.2, one_smul]⟩
  invFun h :=
    ⟨(antiDiagPermGL4 R) * h.1 * (antiDiagPermGL4 R), by
      have hmem := TauCeti.GLSymplecticFin.mem_iff'.mp h.2
      have hP : (antiDiagPermGL4 R).1 * (antiDiagPermGL4 R).1 = 1 := antiDiagPerm4_mul_self R
      have hPT : (antiDiagPermGL4 R).1ᵀ = (antiDiagPermGL4 R).1 := antiDiagPerm4_transpose R
      have hJ : symplecticJ4 R =
          -((antiDiagPermGL4 R).1 * TauCeti.JFin 2 R * (antiDiagPermGL4 R).1) := by
        have hc := conj_antiDiagJ4_eq_neg_JFin R
        rw [hPT] at hc
        calc
          symplecticJ4 R = (antiDiagPermGL4 R).1 *
              ((antiDiagPermGL4 R).1 * symplecticJ4 R * (antiDiagPermGL4 R).1) *
              (antiDiagPermGL4 R).1 := (conj_invol_id _ _ hP).symm
          _ = -((antiDiagPermGL4 R).1 * TauCeti.JFin 2 R * (antiDiagPermGL4 R).1) := by
            rw [hc]; simp only [Matrix.mul_neg, Matrix.neg_mul]
      change ((antiDiagPermGL4 R).1 * h.1.1 * (antiDiagPermGL4 R).1)ᵀ * symplecticJ4 R *
          ((antiDiagPermGL4 R).1 * h.1.1 * (antiDiagPermGL4 R).1) = (1 : R) • symplecticJ4 R
      rw [one_smul, hJ, conj_invol_sandwich (antiDiagPermGL4 R).1 h.1.1 (TauCeti.JFin 2 R) hP hPT,
        hmem]⟩
  left_inv g := Subtype.ext <| Units.ext <| conj_invol_id _ _ (antiDiagPerm4_mul_self R)
  right_inv h := Subtype.ext <| Units.ext <| conj_invol_id _ _ (antiDiagPerm4_mul_self R)
  map_mul' a b := Subtype.ext <| Units.ext <| by
    have hP : (antiDiagPermGL4 R).1 * (antiDiagPermGL4 R).1 = 1 := antiDiagPerm4_mul_self R
    change (antiDiagPermGL4 R).1 * (a.1.1 * b.1.1) * (antiDiagPermGL4 R).1 =
      ((antiDiagPermGL4 R).1 * a.1.1 * (antiDiagPermGL4 R).1) *
        ((antiDiagPermGL4 R).1 * b.1.1 * (antiDiagPermGL4 R).1)
    calc
      (antiDiagPermGL4 R).1 * (a.1.1 * b.1.1) * (antiDiagPermGL4 R).1
          = (antiDiagPermGL4 R).1 * a.1.1 * ((antiDiagPermGL4 R).1 * (antiDiagPermGL4 R).1) *
              b.1.1 * (antiDiagPermGL4 R).1 := by
            rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((antiDiagPermGL4 R).1 * a.1.1 * (antiDiagPermGL4 R).1) *
            ((antiDiagPermGL4 R).1 * b.1.1 * (antiDiagPermGL4 R).1) := by
          simp only [Matrix.mul_assoc]

private theorem sp4SubgroupEquiv_natural {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : sp4Subgroup R) :
    sp4SubgroupEquivGLSymplecticFin S (sp4Map f g) =
      TauCeti.GLSymplecticFin.map 2 R f (sp4SubgroupEquivGLSymplecticFin R g) := by
  apply Subtype.ext
  rw [TauCeti.GLSymplecticFin.coe_map]
  apply Units.ext
  change antiDiagPerm4 S * (g.1.1.map f) * antiDiagPerm4 S =
    (antiDiagPerm4 R * g.1.1 * antiDiagPerm4 R).map f
  rw [Matrix.map_mul, Matrix.map_mul, antiDiagPerm4_map f]

/-- **Square-zero formal smoothness of $\mathrm{Sp}_4$**: for any commutative ring $R$ and any
square-zero ideal $I \le R$ ($I^2 = \bot$), reduction modulo $I$ surjects
$\mathrm{Sp}_4(R) \twoheadrightarrow \mathrm{Sp}_4(R / I)$. -/
theorem sp4Map_quotient_mk_surjective_of_sq_eq_bot {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I ^ 2 = ⊥) :
    Function.Surjective (sp4Map (Ideal.Quotient.mk I)) := by
  intro y
  let eR := (sp4SubgroupEquivGLSymplecticFin R).trans
    (TauCeti.GLSymplecticFin.mulEquivGLSymplectic 2 R)
  let eQ := (sp4SubgroupEquivGLSymplecticFin (R ⧸ I)).trans
    (TauCeti.GLSymplecticFin.mulEquivGLSymplectic 2 (R ⧸ I))
  obtain ⟨x', hx'⟩ := TauCeti.GLSymplectic.map_quotient_mk_surjective_of_sq_eq_bot
    (l := Fin 2) I hI (eQ y)
  refine ⟨eR.symm x', eQ.injective ?_⟩
  have hnat : ∀ g : sp4Subgroup R,
      eQ (sp4Map (Ideal.Quotient.mk I) g) =
        TauCeti.GLSymplectic.map (Fin 2) (Ideal.Quotient.mk I) (eR g) := fun g ↦ by
    dsimp only [eQ, eR, MulEquiv.trans_apply]
    rw [sp4SubgroupEquiv_natural, TauCeti.GLSymplecticFin.mulEquivGLSymplectic_map]
  rw [hnat, eR.apply_symm_apply, hx']

/-- **Fixed-similitude square-zero lifting for $\mathrm{GSp}_4$**: for any square-zero ideal
$I \le R$ ($I^2 = \bot$), any $\bar{g} \in \mathrm{GSp}_4(R / I)$, and any prescribed unit lift
$\nu \in R^\times$ of $\nu(\bar{g}) \in (R / I)^\times$, there exists $g \in \mathrm{GSp}_4(R)$
reducing to $\bar{g}$ modulo $I$ with exact similitude $\nu(g) = \nu$. -/
theorem exists_gsp4_lift_with_similitude_of_sq_eq_bot {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I ^ 2 = ⊥)
    (gbar : gsp4Subgroup (R ⧸ I)) (ν : Rˣ)
    (hν : Units.map (Ideal.Quotient.mk I).toMonoidHom ν = gsp4SimilitudeHom (R ⧸ I) gbar) :
    ∃ g : gsp4Subgroup R,
      gsp4Map (Ideal.Quotient.mk I) g = gbar ∧ gsp4SimilitudeHom R g = ν := by
  let νbar : (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom ν
  let sbar_g : gsp4Subgroup (R ⧸ I) := (similitudeScaling νbar)⁻¹ * gbar
  have hsbar_sim : gsp4SimilitudeHom (R ⧸ I) sbar_g = 1 := by
    rw [map_mul, map_inv, gsp4SimilitudeHom_similitudeScaling, ← hν]
    exact inv_mul_cancel νbar
  have hsbar_sp : sbar_g.1 ∈ sp4Subgroup (R ⧸ I) := by
    rw [mem_sp4Subgroup_iff]
    have h := isSymplecticSimilitude4_gsp4Subgroup sbar_g
    rwa [hsbar_sim, Units.val_one] at h
  obtain ⟨s, hs⟩ := sp4Map_quotient_mk_surjective_of_sq_eq_bot I hI ⟨sbar_g.1, hsbar_sp⟩
  let g : gsp4Subgroup R := similitudeScaling ν * sp4ToGsp4 R s
  refine ⟨g, ?_, ?_⟩
  · have hmap_s : gsp4Map (Ideal.Quotient.mk I) (sp4ToGsp4 R s) = sbar_g :=
      Subtype.ext <| Units.ext <| by
        rw [gsp4Map_val_mat, sp4ToGsp4_val, ← sp4Map_val_mat, hs]
    rw [map_mul, gsp4Map_similitudeScaling, hmap_s]
    exact mul_inv_cancel_left (similitudeScaling νbar) gbar
  · rw [map_mul, gsp4SimilitudeHom_similitudeScaling, gsp4SimilitudeHom_sp4ToGsp4, mul_one]

/-- **Perfection of $\mathrm{Sp}_4(K)$** and **simplicity of $\mathrm{PSp}_4(K)$** over any field
$K$ of characteristic $\ne 2$, transported from `TauCeti.GLSymplecticFin`. -/
theorem commutator_sp4Subgroup_and_simple_psp4 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    commutator (sp4Subgroup K) = ⊤ ∧
      IsSimpleGroup (sp4Subgroup K ⧸ Subgroup.center (sp4Subgroup K)) := by
  let e := sp4SubgroupEquivGLSymplecticFin K
  have hperf_fin : commutator (TauCeti.GLSymplecticFin 2 K) = ⊤ :=
    TauCeti.GLSymplecticFin.commutator_eq_top_of_two_ne_zero (le_refl 2) h2
  have hperf : commutator (sp4Subgroup K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ commutator (TauCeti.GLSymplecticFin 2 K) :=
      hperf_fin ▸ Subgroup.mem_top (e x)
    have hmap : Subgroup.map e.symm.toMonoidHom (commutator (TauCeti.GLSymplecticFin 2 K)) ≤
        commutator (sp4Subgroup K) := by
      change Subgroup.map e.symm.toMonoidHom ⁅⊤, ⊤⁆ ≤ ⁅⊤, ⊤⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hmem : e.symm (e x) ∈ commutator (sp4Subgroup K) := hmap (Subgroup.mem_map_of_mem _ hx)
    rwa [e.symm_apply_apply] at hmem
  have hsimp_fin : IsSimpleGroup
      (TauCeti.GLSymplecticFin 2 K ⧸ Subgroup.center (TauCeti.GLSymplecticFin 2 K)) :=
    TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center (m := 2) hperf_fin
  have hcenter : Subgroup.map e.toMonoidHom (Subgroup.center (sp4Subgroup K)) =
      Subgroup.center (TauCeti.GLSymplecticFin 2 K) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hx
      rw [Subgroup.mem_center_iff]
      intro z
      have hxz := hx (e.symm z)
      have := congrArg e hxz
      simpa only [MulEquiv.coe_toMonoidHom, map_mul, e.apply_symm_apply] using this
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Subgroup.mem_center_iff] at hy
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro z
      have hyz := hy (e z)
      have := congrArg e.symm hyz
      simpa only [map_mul, e.symm_apply_apply] using this
  let eQuot : (sp4Subgroup K ⧸ Subgroup.center (sp4Subgroup K)) ≃*
      (TauCeti.GLSymplecticFin 2 K ⧸ Subgroup.center (TauCeti.GLSymplecticFin 2 K)) :=
    QuotientGroup.congr (Subgroup.center (sp4Subgroup K))
      (Subgroup.center (TauCeti.GLSymplecticFin 2 K)) e hcenter
  refine ⟨hperf, ?_⟩
  let _ := hsimp_fin
  exact MulEquiv.isSimpleGroup eQuot

/-- Conjugation by any element of $\mathrm{GSp}_4(R)$ preserves the symplectic Lie algebra
$\mathfrak{sp}_4(R)$. -/
theorem conj_mem_sp4LieSubmodule {R : Type*} [CommRing R] (g : gsp4Subgroup R)
    {X : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ sp4LieSubmodule R) :
    g.1.1 * X * (g.1⁻¹).1 ∈ sp4LieSubmodule R := by
  let ν : Rˣ := gsp4SimilitudeHom R g
  have hsim : g.1.1ᵀ * symplecticJ4 R * g.1.1 = (ν : R) • symplecticJ4 R :=
    isSymplecticSimilitude4_gsp4Subgroup g
  have hgg : g.1.1 * (g.1⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel g.1)
  have hgT : (g.1⁻¹).1ᵀ * g.1.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hgg, Matrix.transpose_one]
  have hJg : symplecticJ4 R * g.1.1 = (ν : R) • ((g.1⁻¹).1ᵀ * symplecticJ4 R) := by
    calc
      symplecticJ4 R * g.1.1 = (g.1⁻¹).1ᵀ * (g.1.1ᵀ * symplecticJ4 R * g.1.1) := by
        simp only [← Matrix.mul_assoc, hgT, Matrix.one_mul]
      _ = (ν : R) • ((g.1⁻¹).1ᵀ * symplecticJ4 R) := by rw [hsim, Matrix.mul_smul]
  have hJTg : g.1.1ᵀ * symplecticJ4 R = (ν : R) • (symplecticJ4 R * (g.1⁻¹).1) := by
    calc
      g.1.1ᵀ * symplecticJ4 R = (g.1.1ᵀ * symplecticJ4 R * g.1.1) * (g.1⁻¹).1 := by
        simp only [Matrix.mul_assoc, hgg, Matrix.mul_one]
      _ = (ν : R) • (symplecticJ4 R * (g.1⁻¹).1) := by rw [hsim, Matrix.smul_mul]
  change (g.1.1 * X * (g.1⁻¹).1)ᵀ * symplecticJ4 R +
      symplecticJ4 R * (g.1.1 * X * (g.1⁻¹).1) = 0
  have hXeq : Xᵀ * symplecticJ4 R + symplecticJ4 R * X = 0 := hX
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  have ht1 : (g.1⁻¹).1ᵀ * (Xᵀ * g.1.1ᵀ) * symplecticJ4 R =
      (ν : R) • ((g.1⁻¹).1ᵀ * (Xᵀ * symplecticJ4 R) * (g.1⁻¹).1) := by
    simp only [Matrix.mul_assoc, hJTg, Matrix.mul_smul]
  have ht2 : symplecticJ4 R * (g.1.1 * X * (g.1⁻¹).1) =
      (ν : R) • ((g.1⁻¹).1ᵀ * (symplecticJ4 R * X) * (g.1⁻¹).1) := by
    calc
      symplecticJ4 R * (g.1.1 * X * (g.1⁻¹).1)
          = (symplecticJ4 R * g.1.1) * X * (g.1⁻¹).1 := by
        simp only [Matrix.mul_assoc]
      _ = (ν : R) • ((g.1⁻¹).1ᵀ * (symplecticJ4 R * X) * (g.1⁻¹).1) := by
        rw [hJg]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [ht1, ht2, ← smul_add,
    show (g.1⁻¹).1ᵀ * (Xᵀ * symplecticJ4 R) * (g.1⁻¹).1 +
        (g.1⁻¹).1ᵀ * (symplecticJ4 R * X) * (g.1⁻¹).1 =
      (g.1⁻¹).1ᵀ * (Xᵀ * symplecticJ4 R + symplecticJ4 R * X) * (g.1⁻¹).1 by
      rw [Matrix.mul_add, Matrix.add_mul],
    hXeq, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- Adjoint representation $\mathrm{Ad}^0 \colon \mathrm{GSp}_4(R) \to
\mathrm{End}_R(\mathfrak{sp}_4(R))$, sending $g \mapsto (X \mapsto g X g^{-1})$. -/
@[expose]
def gsp4AdjointAct (R : Type*) [CommRing R] :
    gsp4Subgroup R →* Module.End R (sp4LieSubmodule R) where
  toFun g :=
    { toFun := fun X ↦ ⟨g.1.1 * X.1 * (g.1⁻¹).1, conj_mem_sp4LieSubmodule g X.2⟩
      map_add' := fun X Y ↦ Subtype.ext <| by
        change g.1.1 * (X.1 + Y.1) * (g.1⁻¹).1 =
          g.1.1 * X.1 * (g.1⁻¹).1 + g.1.1 * Y.1 * (g.1⁻¹).1
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ Subtype.ext <| by
        change g.1.1 * (c • X.1) * (g.1⁻¹).1 = c • (g.1.1 * X.1 * (g.1⁻¹).1)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := LinearMap.ext fun X ↦ Subtype.ext <| by
    change (1 : Matrix (Fin 4) (Fin 4) R) * X.1 * 1 = X.1
    rw [Matrix.one_mul, Matrix.mul_one]
  map_mul' a b := LinearMap.ext fun X ↦ Subtype.ext <| by
    change (a.1.1 * b.1.1) * X.1 * ((b.1⁻¹).1 * (a.1⁻¹).1) =
      a.1.1 * (b.1.1 * X.1 * (b.1⁻¹).1) * (a.1⁻¹).1
    simp only [Matrix.mul_assoc]

/-- Underlying matrix formula for `gsp4AdjointAct`. -/
@[simp]
theorem gsp4AdjointAct_apply_val {R : Type*} [CommRing R] (g : gsp4Subgroup R)
    (X : sp4LieSubmodule R) :
    (gsp4AdjointAct R g X).1 = g.1.1 * X.1 * (g.1⁻¹).1 :=
  rfl

/-- The adjoint action of $\mathrm{GSp}_4(R)$ preserves the trace bilinear pairing on
$\mathfrak{sp}_4(R)$. -/
theorem trace_gsp4AdjointAct {R : Type*} [CommRing R] (g : gsp4Subgroup R)
    (X Y : sp4LieSubmodule R) :
    ((gsp4AdjointAct R g X).1 * (gsp4AdjointAct R g Y).1).trace = (X.1 * Y.1).trace := by
  have hgg : (g.1⁻¹).1 * g.1.1 = 1 := congrArg Units.val (inv_mul_cancel g.1)
  rw [gsp4AdjointAct_apply_val, gsp4AdjointAct_apply_val]
  have hprod :
      (g.1.1 * X.1 * (g.1⁻¹).1) * (g.1.1 * Y.1 * (g.1⁻¹).1) =
        g.1.1 * (X.1 * Y.1) * (g.1⁻¹).1 := by
    calc
      (g.1.1 * X.1 * (g.1⁻¹).1) * (g.1.1 * Y.1 * (g.1⁻¹).1)
          = g.1.1 * X.1 * ((g.1⁻¹).1 * g.1.1) * Y.1 * (g.1⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = g.1.1 * (X.1 * Y.1) * (g.1⁻¹).1 := by
            rw [hgg, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm (g.1.1 * (X.1 * Y.1)) (g.1⁻¹).1, ← Matrix.mul_assoc, hgg,
    Matrix.one_mul]

/-- Invariant submodule $H^0(\Gamma, \mathfrak{sp}_4(K))$ for a subgroup
$\Gamma \le \mathrm{GSp}_4(K)$. -/
@[expose]
def gsp4AdjFixed {K : Type*} [Field K] (Γ : Subgroup (gsp4Subgroup K)) :
    Submodule K (sp4LieSubmodule K) where
  carrier := {X | ∀ g ∈ Γ, gsp4AdjointAct K g X = X}
  zero_mem' := fun g _ ↦ map_zero (gsp4AdjointAct K g)
  add_mem' {X Y} hX hY g hg := by
    rw [map_add, hX g hg, hY g hg]
  smul_mem' c {X} hX g hg := by
    rw [map_smul, hX g hg]

/-- Trace-preserving symplectic Lie projection $A \mapsto \frac{1}{2}(A + J_4 A^T J_4)$ from
$M_4(K)$ onto $\mathfrak{sp}_4(K)$ over any field $K$ with $2 \ne 0$. -/
def sp4LieProj (K : Type*) [Field K] :
    Matrix (Fin 4) (Fin 4) K →ₗ[K] sp4LieSubmodule K where
  toFun A :=
    ⟨(2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K), by
      change ((2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K))ᵀ * symplecticJ4 K +
        symplecticJ4 K * ((2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K)) = 0
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      have hinner :
          (A + symplecticJ4 K * Aᵀ * symplecticJ4 K)ᵀ * symplecticJ4 K +
            symplecticJ4 K * (A + symplecticJ4 K * Aᵀ * symplecticJ4 K) = 0 := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, symplecticJ4_transpose, Matrix.add_mul, Matrix.mul_add]
        have h1 : (-symplecticJ4 K * (A * -symplecticJ4 K)) * symplecticJ4 K =
            -(symplecticJ4 K * A) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
            symplecticJ4_mul_self, Matrix.mul_one]
        have h2 : symplecticJ4 K * (symplecticJ4 K * Aᵀ * symplecticJ4 K) =
            -(Aᵀ * symplecticJ4 K) := by
          simp only [← Matrix.mul_assoc, symplecticJ4_mul_self, Matrix.neg_mul, Matrix.one_mul]
        rw [h1, h2]
        abel
      rw [hinner, smul_zero]⟩
  map_add' A B := Subtype.ext <| by
    change (2 : K)⁻¹ • ((A + B) + symplecticJ4 K * (A + B)ᵀ * symplecticJ4 K) =
      (2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K) +
        (2 : K)⁻¹ • (B + symplecticJ4 K * Bᵀ * symplecticJ4 K)
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1
    abel
  map_smul' c A := Subtype.ext <| by
    change (2 : K)⁻¹ • (c • A + symplecticJ4 K * (c • A)ᵀ * symplecticJ4 K) =
      c • ((2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

/-- Underlying matrix formula for `sp4LieProj`. -/
@[simp]
theorem sp4LieProj_apply_val {K : Type*} [Field K] (A : Matrix (Fin 4) (Fin 4) K) :
    (sp4LieProj K A).1 = (2 : K)⁻¹ • (A + symplecticJ4 K * Aᵀ * symplecticJ4 K) :=
  (rfl)

/-- For $(2 : K) \ne 0$, `sp4LieProj K` restricts to the identity on $\mathfrak{sp}_4(K)$ and
preserves the trace pairing against every $X \in \mathfrak{sp}_4(K)$:
$\mathrm{tr}(X \cdot \pi_{\mathfrak{sp}_4}(A)) = \mathrm{tr}(X A)$. -/
theorem sp4LieProj_self_and_trace {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (X : sp4LieSubmodule K) (A : Matrix (Fin 4) (Fin 4) K) :
    sp4LieProj K X.1 = X ∧ ((X.1 * (sp4LieProj K A).1).trace = (X.1 * A).trace) := by
  have hXeq : X.1ᵀ * symplecticJ4 K + symplecticJ4 K * X.1 = 0 := X.2
  have hJX : symplecticJ4 K * X.1ᵀ * symplecticJ4 K = X.1 := by
    have hXTJ : X.1ᵀ * symplecticJ4 K = -(symplecticJ4 K * X.1) :=
      eq_neg_of_add_eq_zero_left hXeq
    calc
      symplecticJ4 K * X.1ᵀ * symplecticJ4 K
          = symplecticJ4 K * (X.1ᵀ * symplecticJ4 K) := Matrix.mul_assoc _ _ _
      _ = symplecticJ4 K * -(symplecticJ4 K * X.1) := by rw [hXTJ]
      _ = -(symplecticJ4 K * symplecticJ4 K * X.1) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(-(1 : Matrix (Fin 4) (Fin 4) K) * X.1) := by rw [symplecticJ4_mul_self]
      _ = X.1 := by rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have hJXA : symplecticJ4 K * X.1 * symplecticJ4 K = X.1ᵀ := by
    have h := congrArg Matrix.transpose hJX
    rw [Matrix.transpose_mul, Matrix.transpose_mul, symplecticJ4_transpose,
      Matrix.transpose_transpose] at h
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] using h
  refine ⟨Subtype.ext ?_, ?_⟩
  · rw [sp4LieProj_apply_val, hJX, ← two_smul K X.1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · rw [sp4LieProj_apply_val, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
    have htr2 : (X.1 * (symplecticJ4 K * Aᵀ * symplecticJ4 K)).trace = (X.1 * A).trace := by
      calc
        (X.1 * (symplecticJ4 K * Aᵀ * symplecticJ4 K)).trace
            = ((X.1 * symplecticJ4 K * Aᵀ) * symplecticJ4 K).trace := by
              simp only [Matrix.mul_assoc]
        _ = (symplecticJ4 K * (X.1 * symplecticJ4 K * Aᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = ((symplecticJ4 K * X.1 * symplecticJ4 K) * Aᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (X.1ᵀ * Aᵀ).trace := by rw [hJXA]
        _ = ((A * X.1)ᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (A * X.1).trace := Matrix.trace_transpose _
        _ = (X.1 * A).trace := Matrix.trace_mul_comm _ _
    rw [htr2, smul_eq_mul]
    have hsum : (X.1 * A).trace + (X.1 * A).trace = (2 : K) * (X.1 * A).trace := by ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Surjectivity of `sp4LieProj K` whenever `(2 : K) ≠ 0`. -/
theorem sp4LieProj_surjective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (sp4LieProj K) :=
  fun X ↦ ⟨X.1, (sp4LieProj_self_and_trace h2 X 0).1⟩

end SymplecticGroupStructure

/-! ### 2. Symplectic Adequacy and Unconditional Adequacy of $\mathrm{Sp}_4(\mathbb{F}_\ell)$ -/

section SymplecticAdequacy

/-- Symplectic Thorne adequacy of a subgroup $\Gamma \le \mathrm{GSp}_4(\mathbb{F}_\ell)$ at
prime $\ell > 10 = 2(4 + 1)$. -/
@[expose]
def IsSymplecticAdequate (ℓ : ℕ) [Fact ℓ.Prime]
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))) : Prop :=
  thorneBound 4 < ℓ ∧ Γ ≤ gsp4Subgroup (ZMod ℓ) ∧ IsThorneAdequate ℓ Γ

private theorem zmod_two_three_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) :
    (2 : ZMod ℓ) ≠ 0 ∧ (3 : ZMod ℓ) ≠ 0 := by
  refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2))
    omega
  · have hle : ℓ ≤ 3 := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 3 ℓ).mp (by simpa using h3))
    omega

/-- Semisimple diagonal torus element $\mathrm{diag}(a, b, b^{-1}, a^{-1}) \in \mathrm{Sp}_4(K)$
for units $a, b \in K^\times$. -/
@[expose]
def sp4TorusGL {K : Type*} [Field K] (a b : Kˣ) : Matrix.GeneralLinearGroup (Fin 4) K where
  val := Matrix.diagonal ![(a : K), (b : K), ((b⁻¹ : Kˣ) : K), ((a⁻¹ : Kˣ) : K)]
  inv := Matrix.diagonal ![((a⁻¹ : Kˣ) : K), ((b⁻¹ : Kˣ) : K), (b : K), (a : K)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i
    all_goals simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i
    all_goals simp

/-- Every diagonal torus matrix `sp4TorusGL a b` lies in `sp4Subgroup (ZMod ℓ)` and has
order coprime to `ℓ`. -/
theorem sp4TorusGL_mem_and_coprime {ℓ : ℕ} [Fact ℓ.Prime] (a b : (ZMod ℓ)ˣ) :
    sp4TorusGL a b ∈ sp4Subgroup (ZMod ℓ) ∧ Nat.Coprime (orderOf (sp4TorusGL a b)) ℓ := by
  have hp : Nat.Prime ℓ := Fact.out
  have h2 : 2 ≤ ℓ := hp.two_le
  refine ⟨isSymplecticSimilitude4_diagonal _ 1 (Units.mul_inv a) (Units.mul_inv b), ?_⟩
  have hpow : (sp4TorusGL a b) ^ (ℓ - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (Matrix.diagonal ![(a : ZMod ℓ), (b : ZMod ℓ), ((b⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ),
      ((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)]) ^ (ℓ - 1) = 1
    rw [Matrix.diagonal_pow]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    have hu : ∀ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) ^ (ℓ - 1) = 1 := fun u ↦ by
      rw [← Units.val_pow_eq_pow_val]
      have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [← hcard, pow_card_eq_one, Units.val_one]
    fin_cases i
    · exact hu a
    · exact hu b
    · exact hu b⁻¹
    · exact hu a⁻¹
  have hdvd : orderOf (sp4TorusGL a b) ∣ ℓ - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hcop : Nat.Coprime (ℓ - 1) ℓ := by
    refine (hp.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    have := Nat.le_of_dvd (by omega) h
    omega
  exact hcop.coprime_dvd_left hdvd

private def sp4UnipGL {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R)
    (hsq : X * X = 0) : Matrix.GeneralLinearGroup (Fin 4) R where
  val := 1 + X
  inv := 1 - X
  val_inv := by
    simp [add_mul, mul_sub, hsq]
  inv_val := by
    simp [sub_mul, mul_add, hsq]

private theorem sp4UnipGL_mem {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hsq : X * X = 0) (hlie : X ∈ sp4LieSubmodule R) (hquad : Xᵀ * symplecticJ4 R * X = 0) :
    sp4UnipGL X hsq ∈ sp4Subgroup R := by
  change (1 + X)ᵀ * symplecticJ4 R * (1 + X) = (1 : R) • symplecticJ4 R
  have hX : Xᵀ * symplecticJ4 R + symplecticJ4 R * X = 0 := hlie
  rw [one_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  calc
    symplecticJ4 R + Xᵀ * symplecticJ4 R + (symplecticJ4 R * X + Xᵀ * symplecticJ4 R * X)
        = symplecticJ4 R + (Xᵀ * symplecticJ4 R + symplecticJ4 R * X) +
            Xᵀ * symplecticJ4 R * X := by abel
    _ = symplecticJ4 R := by rw [hX, hquad, add_zero, add_zero]

private theorem sp4Unip_conj_sub_mem_coprimeSpan {ℓ : ℕ} [Fact ℓ.Prime]
    {X : Matrix (Fin 4) (Fin 4) (ZMod ℓ)} (hsq : X * X = 0)
    (hlie : X ∈ sp4LieSubmodule (ZMod ℓ)) (hquad : Xᵀ * symplecticJ4 (ZMod ℓ) * X = 0)
    (a b : (ZMod ℓ)ˣ) (hXdX : X * (sp4TorusGL a b).1 * X = 0) :
    X * (sp4TorusGL a b).1 - (sp4TorusGL a b).1 * X ∈
      coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
  let u := sp4UnipGL X hsq
  let d := sp4TorusGL a b
  have hu : u ∈ sp4Subgroup (ZMod ℓ) := sp4UnipGL_mem hsq hlie hquad
  have hd := sp4TorusGL_mem_and_coprime a b
  have hud : u * d * u⁻¹ ∈ sp4Subgroup (ZMod ℓ) := mul_mem (mul_mem hu hd.1) (inv_mem hu)
  have hcop : Nat.Coprime (orderOf (u * d * u⁻¹)) ℓ :=
    (MulEquiv.orderOf_eq (MulAut.conj u) d).symm ▸ hd.2
  have hmem : (u * d * u⁻¹).1 - d.1 ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨u * d * u⁻¹, hud, hcop, rfl⟩)
      (Submodule.subset_span ⟨d, hd.1, hd.2, rfl⟩)
  have hconj : (u * d * u⁻¹).1 - d.1 = X * d.1 - d.1 * X := by
    change (1 + X) * d.1 * (1 - X) - d.1 = X * d.1 - d.1 * X
    calc
      (1 + X) * d.1 * (1 - X) - d.1
          = (d.1 + X * d.1) * (1 - X) - d.1 := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = (d.1 + X * d.1) - (d.1 * X + X * d.1 * X) - d.1 := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul]
      _ = X * d.1 - d.1 * X := by rw [hXdX, add_zero]; abel
  rwa [hconj] at hmem

private theorem single_diag_mem_sp4_coprimeSpan {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 5 ≤ ℓ) (i : Fin 4) :
    Matrix.single i i (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
  rcases zmod_two_three_ne_zero hℓ with ⟨h2, h3⟩
  let u2 : (ZMod ℓ)ˣ := Units.mk0 2 h2
  let c : ZMod ℓ := 1 - (2 : ZMod ℓ)⁻¹ * (2 : ZMod ℓ)⁻¹
  have hc_ne : c ≠ 0 := by
    have hc_eq : c = (3 : ZMod ℓ) * ((2 : ZMod ℓ) * 2)⁻¹ := by
      dsimp [c]; field_simp [h2]; ring
    exact hc_eq ▸ mul_ne_zero h3 (inv_ne_zero (mul_ne_zero h2 h2))
  have hI : (1 : Matrix (Fin 4) (Fin 4) (ZMod ℓ)) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) :=
    Submodule.subset_span (one_mem_coprime ℓ _)
  have hmemT : ∀ a b : (ZMod ℓ)ˣ,
      (sp4TorusGL a b).1 ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := fun a b ↦
    Submodule.subset_span ⟨sp4TorusGL a b, (sp4TorusGL_mem_and_coprime a b).1,
      (sp4TorusGL_mem_and_coprime a b).2, rfl⟩
  have hscale : ∀ (a₁ b₁ a₂ b₂ : (ZMod ℓ)ˣ) (k : Fin 4),
      ((sp4TorusGL a₁ b₁).1 - 1) + (2 : ZMod ℓ)⁻¹ • ((sp4TorusGL a₂ b₂).1 - 1) =
        c • Matrix.single k k (1 : ZMod ℓ) →
      Matrix.single k k (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
    intro a₁ b₁ a₂ b₂ k heq
    have hcomb :
        ((sp4TorusGL a₁ b₁).1 - 1) + (2 : ZMod ℓ)⁻¹ • ((sp4TorusGL a₂ b₂).1 - 1) ∈
        coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) :=
      Submodule.add_mem _ (Submodule.sub_mem _ (hmemT a₁ b₁) hI)
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmemT a₂ b₂) hI))
    rw [heq] at hcomb
    simpa [smul_smul, inv_mul_cancel₀ hc_ne] using
      Submodule.smul_mem (coprimeSpan ℓ (sp4Subgroup (ZMod ℓ))) c⁻¹ hcomb
  fin_cases i
  all_goals
    first
    | refine hscale u2 1 u2⁻¹ 1 0 (Matrix.ext fun r s ↦ ?_)
    | refine hscale 1 u2 1 u2⁻¹ 1 (Matrix.ext fun r s ↦ ?_)
    | refine hscale 1 u2⁻¹ 1 u2 2 (Matrix.ext fun r s ↦ ?_)
    | refine hscale u2⁻¹ 1 u2 1 3 (Matrix.ext fun r s ↦ ?_)
    fin_cases r
    all_goals fin_cases s
    all_goals simp [sp4TorusGL, u2, c]
    all_goals field_simp [h2]
    all_goals ring

private theorem single_mul_diag {R : Type*} [CommRing R] (r s : Fin 4) (d : Fin 4 → R) :
    Matrix.single r s (1 : R) * Matrix.diagonal d -
        Matrix.diagonal d * Matrix.single r s 1 =
      (d s - d r) • Matrix.single r s 1 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    ring
  · ring

private theorem single_mul_diag_mul_single {R : Type*} [CommRing R]
    {r s : Fin 4} (hne : r ≠ s) (d : Fin 4 → R) :
    Matrix.single r s (1 : R) * Matrix.diagonal d * Matrix.single r s 1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

private theorem longRoot_single_mem_sp4_coprimeSpan {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
    {i j : Fin 4}
    (hpair : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) :
    Matrix.single i j (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
  rcases zmod_two_three_ne_zero hℓ with ⟨h2, h3⟩
  let u2 : (ZMod ℓ)ˣ := Units.mk0 2 h2
  have hne_sub : (2 : ZMod ℓ)⁻¹ - 2 ≠ 0 := by
    have heq : (2 : ZMod ℓ)⁻¹ - 2 = -(3 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ := by
      field_simp [h2]; ring
    exact heq ▸ mul_ne_zero (neg_ne_zero.mpr h3) (inv_ne_zero h2)
  have hne_sub' : (2 : ZMod ℓ) - (2 : ZMod ℓ)⁻¹ ≠ 0 := by
    have heq : (2 : ZMod ℓ) - (2 : ZMod ℓ)⁻¹ = (3 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ := by
      field_simp [h2]; ring
    exact heq ▸ mul_ne_zero h3 (inv_ne_zero h2)
  have hfrom : ∀ (r s : Fin 4) (a b : (ZMod ℓ)ˣ) (hne : r ≠ s),
      let d : Fin 4 → ZMod ℓ := ![(a : ZMod ℓ), (b : ZMod ℓ),
        ((b⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ), ((a⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)]
      d s - d r ≠ 0 →
      Matrix.single r s (1 : ZMod ℓ) ∈ sp4LieSubmodule (ZMod ℓ) →
      (Matrix.single r s (1 : ZMod ℓ))ᵀ * symplecticJ4 (ZMod ℓ) * Matrix.single r s 1 = 0 →
      Matrix.single r s (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
    intro r s a b hne d hc hlie hquad
    have hsq : Matrix.single r s (1 : ZMod ℓ) * Matrix.single r s 1 = 0 :=
      Matrix.single_mul_single_of_ne (c := (1 : ZMod ℓ)) r s r hne.symm 1
    have hm := sp4Unip_conj_sub_mem_coprimeSpan hsq hlie hquad a b
      (single_mul_diag_mul_single hne d)
    have hcomm : Matrix.single r s (1 : ZMod ℓ) * (sp4TorusGL a b).1 -
        (sp4TorusGL a b).1 * Matrix.single r s 1 = (d s - d r) • Matrix.single r s 1 :=
      single_mul_diag r s d
    rw [hcomm] at hm
    simpa [smul_smul, inv_mul_cancel₀ hc] using
      Submodule.smul_mem (coprimeSpan ℓ (sp4Subgroup (ZMod ℓ))) (d s - d r)⁻¹ hm
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | refine hfrom 0 3 u2 1 (by decide) (by simpa [u2] using hne_sub) ?_ ?_
    | refine hfrom 3 0 u2 1 (by decide) (by simpa [u2] using hne_sub') ?_ ?_
    | refine hfrom 1 2 1 u2 (by decide) (by simpa [u2] using hne_sub) ?_ ?_
    | refine hfrom 2 1 1 u2 (by decide) (by simpa [u2] using hne_sub') ?_ ?_
    · change _ = 0
      ext r s
      rw [sp4Lie_rel_apply]
      fin_cases r
      all_goals fin_cases s
      all_goals simp
    · ext r s
      rw [transpose_mul_J4_mul_apply]
      fin_cases r
      all_goals fin_cases s
      all_goals simp

private theorem pair_solve_mem {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {S : Submodule K M} {x y : M} {α β γ δ : K}
    (h1 : α • x + β • y ∈ S) (h2 : γ • x + δ • y ∈ S)
    (hdet : α * δ - β * γ ≠ 0) :
    x ∈ S ∧ y ∈ S := by
  have hx :
      (α * δ - β * γ) • x = δ • (α • x + β • y) - β • (γ • x + δ • y) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul,
      mul_comm δ α, mul_comm δ β]
    abel
  have hy :
      (α * δ - β * γ) • y = α • (γ • x + δ • y) - γ • (α • x + β • y) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul,
      mul_comm α γ, mul_comm γ β]
    abel
  have hxS : (α * δ - β * γ) • x ∈ S :=
    hx ▸ S.sub_mem (S.smul_mem δ h1) (S.smul_mem β h2)
  have hyS : (α * δ - β * γ) • y ∈ S :=
    hy ▸ S.sub_mem (S.smul_mem α h2) (S.smul_mem γ h1)
  exact
    ⟨by simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (α * δ - β * γ)⁻¹ hxS,
     by simpa [smul_smul, inv_mul_cancel₀ hdet] using S.smul_mem (α * δ - β * γ)⁻¹ hyS⟩

private theorem shortRoot_pair_mem {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
    (r₁ s₁ r₂ s₂ : Fin 4) (ε : ZMod ℓ)
    (hsq : (Matrix.single r₁ s₁ (1 : ZMod ℓ) + ε • Matrix.single r₂ s₂ 1) *
      (Matrix.single r₁ s₁ 1 + ε • Matrix.single r₂ s₂ 1) = 0)
    (hlie : Matrix.single r₁ s₁ (1 : ZMod ℓ) + ε • Matrix.single r₂ s₂ 1 ∈
      sp4LieSubmodule (ZMod ℓ))
    (hquad : (Matrix.single r₁ s₁ (1 : ZMod ℓ) + ε • Matrix.single r₂ s₂ 1)ᵀ *
      symplecticJ4 (ZMod ℓ) * (Matrix.single r₁ s₁ 1 + ε • Matrix.single r₂ s₂ 1) = 0)
    (hdisj : s₁ ≠ r₁ ∧ s₁ ≠ r₂ ∧ s₂ ≠ r₁ ∧ s₂ ≠ r₂)
    (hdet :
      let u2 : (ZMod ℓ)ˣ := Units.mk0 2 (zmod_two_three_ne_zero hℓ).1
      let d₁ : Fin 4 → ZMod ℓ :=
        ![(u2 : ZMod ℓ), 1, 1, ((u2⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)]
      let d₂ : Fin 4 → ZMod ℓ :=
        ![((u2⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ), 1, 1, (u2 : ZMod ℓ)]
      (d₁ s₁ - d₁ r₁) * (ε * (d₂ s₂ - d₂ r₂)) -
        (ε * (d₁ s₂ - d₁ r₂)) * (d₂ s₁ - d₂ r₁) ≠ 0) :
    Matrix.single r₁ s₁ (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) ∧
      Matrix.single r₂ s₂ (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
  have h2 := (zmod_two_three_ne_zero hℓ).1
  let u2 : (ZMod ℓ)ˣ := Units.mk0 2 h2
  let X : Matrix (Fin 4) (Fin 4) (ZMod ℓ) :=
    Matrix.single r₁ s₁ (1 : ZMod ℓ) + ε • Matrix.single r₂ s₂ 1
  have hXdX : ∀ d : Fin 4 → ZMod ℓ, X * Matrix.diagonal d * X = 0 := fun d ↦ by
    rcases hdisj with ⟨h11, h12, h21, h22⟩
    have hmul : ∀ (a b c e : Fin 4), b ≠ c →
        Matrix.single a b (1 : ZMod ℓ) * Matrix.diagonal d * Matrix.single c e 1 = 0 :=
      fun a b c e hne ↦ by
        ext i j
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
        split_ifs <;> simp_all
    dsimp only [X]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      hmul r₁ s₁ r₁ s₁ h11, hmul r₁ s₁ r₂ s₂ h12,
      hmul r₂ s₂ r₁ s₁ h21, hmul r₂ s₂ r₂ s₂ h22]
    simp
  have hcomm : ∀ d : Fin 4 → ZMod ℓ,
      X * Matrix.diagonal d - Matrix.diagonal d * X =
        (d s₁ - d r₁) • Matrix.single r₁ s₁ 1 +
          (ε * (d s₂ - d r₂)) • Matrix.single r₂ s₂ 1 := fun d ↦ by
    dsimp only [X]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      show Matrix.single r₁ s₁ (1 : ZMod ℓ) * Matrix.diagonal d +
            ε • (Matrix.single r₂ s₂ 1 * Matrix.diagonal d) -
          (Matrix.diagonal d * Matrix.single r₁ s₁ 1 +
            ε • (Matrix.diagonal d * Matrix.single r₂ s₂ 1)) =
          (Matrix.single r₁ s₁ 1 * Matrix.diagonal d -
            Matrix.diagonal d * Matrix.single r₁ s₁ 1) +
          ε • (Matrix.single r₂ s₂ 1 * Matrix.diagonal d -
            Matrix.diagonal d * Matrix.single r₂ s₂ 1) by
        rw [smul_sub]; abel,
      single_mul_diag r₁ s₁ d, single_mul_diag r₂ s₂ d, smul_smul]
  have hm1 := sp4Unip_conj_sub_mem_coprimeSpan hsq hlie hquad u2 1 (hXdX _)
  have hm2 := sp4Unip_conj_sub_mem_coprimeSpan hsq hlie hquad u2⁻¹ 1 (hXdX _)
  exact pair_solve_mem (hcomm _ ▸ hm1) (hcomm _ ▸ hm2) hdet

private theorem shortRoot_all_mem {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
    {r₁ s₁ r₂ s₂ : Fin 4} (ε : ZMod ℓ)
    (hcase : (r₁ = 0 ∧ s₁ = 1 ∧ r₂ = 2 ∧ s₂ = 3 ∧ ε = -1) ∨
      (r₁ = 1 ∧ s₁ = 0 ∧ r₂ = 3 ∧ s₂ = 2 ∧ ε = -1) ∨
      (r₁ = 0 ∧ s₁ = 2 ∧ r₂ = 1 ∧ s₂ = 3 ∧ ε = 1) ∨
      (r₁ = 2 ∧ s₁ = 0 ∧ r₂ = 3 ∧ s₂ = 1 ∧ ε = 1)) :
    Matrix.single r₁ s₁ (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) ∧
      Matrix.single r₂ s₂ (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
  rcases zmod_two_three_ne_zero hℓ with ⟨h2, h3⟩
  have hpos : (3 : ZMod ℓ) * ((2 : ZMod ℓ) * 2)⁻¹ ≠ 0 :=
    mul_ne_zero h3 (inv_ne_zero (mul_ne_zero h2 h2))
  rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    first
    | refine shortRoot_pair_mem hℓ 0 1 2 3 (-1) ?_ ?_ ?_ (by decide) ?_
    | refine shortRoot_pair_mem hℓ 1 0 3 2 (-1) ?_ ?_ ?_ (by decide) ?_
    | refine shortRoot_pair_mem hℓ 0 2 1 3 1 ?_ ?_ ?_ (by decide) ?_
    | refine shortRoot_pair_mem hℓ 2 0 3 1 1 ?_ ?_ ?_ (by decide) ?_
    · ext a b
      fin_cases a
      all_goals fin_cases b
      all_goals simp [Matrix.mul_apply, Matrix.single_apply]
    · change _ = 0
      ext a b
      rw [sp4Lie_rel_apply]
      fin_cases a
      all_goals fin_cases b
      all_goals simp
    · ext a b
      rw [transpose_mul_J4_mul_apply]
      fin_cases a
      all_goals fin_cases b
      all_goals simp
    · dsimp only
      intro h0
      have h0' :
          ((1 : ZMod ℓ) - 2) * (-1 * (2 - 1)) - (-1 * ((2 : ZMod ℓ)⁻¹ - 1)) * (1 - 2⁻¹) = 0 ∨
          ((2 : ZMod ℓ) - 1) * (-1 * (1 - 2)) - (-1 * (1 - (2 : ZMod ℓ)⁻¹)) * (2⁻¹ - 1) = 0 ∨
          ((1 : ZMod ℓ) - 2) * (1 * (2 - 1)) - (1 * ((2 : ZMod ℓ)⁻¹ - 1)) * (1 - 2⁻¹) = 0 ∨
          ((2 : ZMod ℓ) - 1) * (1 * (1 - 2)) - (1 * (1 - (2 : ZMod ℓ)⁻¹)) * (2⁻¹ - 1) = 0 := by
        first
        | exact Or.inl h0
        | exact Or.inr (Or.inl h0)
        | exact Or.inr (Or.inr (Or.inl h0))
        | exact Or.inr (Or.inr (Or.inr h0))
      rcases h0' with h | h | h | h
      all_goals
        have hsq : ((3 : ZMod ℓ) * ((2 : ZMod ℓ) * 2)⁻¹) ^ 2 = 0 := by
          have h0sq := congrArg (· ^ 2) h
          simp only [zero_pow (by decide : 2 ≠ 0)] at h0sq
          rw [← h0sq]
          field_simp [h2]
          ring
        exact mul_ne_zero hpos hpos (by simpa only [sq] using hsq)

/-- **Full prime-to-$\ell$ matrix spanning of $\mathrm{Sp}_4(\mathbb{F}_\ell)$**: for every prime
$\ell \ge 5$, the prime-to-$\ell$ order elements of `sp4Subgroup (ZMod ℓ)` span all of
$M_4(\mathbb{F}_\ell)$. -/
theorem coprimeSpan_sp4Subgroup_eq_top {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) :
    coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) = ⊤ := by
  have hu0 := shortRoot_all_mem hℓ (-1) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have hl0 := shortRoot_all_mem hℓ (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have hu1 := shortRoot_all_mem hℓ 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  have hl1 := shortRoot_all_mem hℓ 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
  have hsingle : ∀ i j : Fin 4,
      Matrix.single i j (1 : ZMod ℓ) ∈ coprimeSpan ℓ (sp4Subgroup (ZMod ℓ)) := by
    intro i j
    fin_cases i
    · fin_cases j
      · exact single_diag_mem_sp4_coprimeSpan hℓ 0
      · exact hu0.1
      · exact hu1.1
      · exact longRoot_single_mem_sp4_coprimeSpan hℓ (Or.inl ⟨rfl, rfl⟩)
    · fin_cases j
      · exact hl0.1
      · exact single_diag_mem_sp4_coprimeSpan hℓ 1
      · exact longRoot_single_mem_sp4_coprimeSpan hℓ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact hu1.2
    · fin_cases j
      · exact hl1.1
      · exact longRoot_single_mem_sp4_coprimeSpan hℓ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact single_diag_mem_sp4_coprimeSpan hℓ 2
      · exact hu0.2
    · fin_cases j
      · exact longRoot_single_mem_sp4_coprimeSpan hℓ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hl1.2
      · exact hl0.2
      · exact single_diag_mem_sp4_coprimeSpan hℓ 3
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hsmul : M i j • Matrix.single i j (1 : ZMod ℓ) = Matrix.single i j (M i j) := by
    ext a b
    simp [Matrix.single_apply]
  rw [← hsmul]
  exact Submodule.smul_mem _ (M i j) (hsingle i j)

/-- **Unconditional adequacy of $\mathrm{Sp}_4(\mathbb{F}_\ell)$**: for every prime $\ell \ge 11$,
`sp4Subgroup (ZMod ℓ)` satisfies `IsSymplecticAdequate ℓ`. -/
theorem isSymplecticAdequate_sp4Subgroup {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 11 ≤ ℓ) :
    IsSymplecticAdequate ℓ (sp4Subgroup (ZMod ℓ)) := by
  have hp : Nat.Prime ℓ := Fact.out
  have hgt : thorneBound 4 < ℓ := by rw [thorneBound_apply]; omega
  have hcop : Nat.Coprime ℓ 4 := (coprime_of_gt_bd (by omega) hp hgt).1
  exact ⟨hgt, sp4Subgroup_le_gsp4Subgroup (ZMod ℓ),
    adeq_of_span_top (by omega) (natCast_zmod_ne hcop).1
      (coprimeSpan_sp4Subgroup_eq_top (by omega))⟩

/-- **Big-image monotonicity**: enlarging a symplectic adequate subgroup
$\Gamma \le \Gamma' \le \mathrm{GSp}_4(\mathbb{F}_\ell)$ preserves `IsSymplecticAdequate`. -/
theorem isSymplecticAdequate_mono {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ Γ' : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))}
    (hle : Γ ≤ Γ') (hgsp : Γ' ≤ gsp4Subgroup (ZMod ℓ))
    (hadeq : IsSymplecticAdequate ℓ Γ) :
    IsSymplecticAdequate ℓ Γ' :=
  ⟨hadeq.1, hgsp, adeq_mono hle hadeq.2.2⟩

/-- **Unconditional adequacy of $\mathrm{GSp}_4(\mathbb{F}_\ell)$** for every prime
$\ell \ge 11$. -/
theorem isSymplecticAdequate_gsp4Subgroup {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 11 ≤ ℓ) :
    IsSymplecticAdequate ℓ (gsp4Subgroup (ZMod ℓ)) :=
  isSymplecticAdequate_mono (sp4Subgroup_le_gsp4Subgroup (ZMod ℓ)) le_rfl
    (isSymplecticAdequate_sp4Subgroup hℓ)

/-- **Adjoint invariant vanishing and irreducibility under symplectic adequacy**: any symplectic
adequate subgroup $\Gamma \le \mathrm{GSp}_4(\mathbb{F}_\ell)$ acts irreducibly on
$\mathbb{F}_\ell^4$, has scalar centralizer, and satisfies $H^0(\Gamma, \mathfrak{sp}_4) = 0$. -/
theorem symplecticAdequate_irred_cent_and_adjFixed {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))}
    (hadeq : IsSymplecticAdequate ℓ Γ) :
    IsIrredSubgroup Γ ∧ HasScalarCent Γ ∧ NoInvCoinv Γ ∧
      gsp4AdjFixed (Γ.subgroupOf (gsp4Subgroup (ZMod ℓ))) = ⊥ := by
  have hnc := adeq_noInv_cent hadeq.2.2
  refine ⟨hadeq.2.2.2.2.1, hnc.2, hnc.1, ?_⟩
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  have hcomm : ∀ g ∈ Γ, X.1 * g.1 = g.1 * X.1 := fun g hg ↦ by
    have hfix := hX ⟨g, hadeq.2.1 hg⟩ hg
    have hmat : g.1 * X.1 * (g⁻¹).1 = X.1 := congrArg Subtype.val hfix
    have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
    calc
      X.1 * g.1 = (g.1 * X.1 * (g⁻¹).1) * g.1 := by rw [hmat]
      _ = g.1 * X.1 * ((g⁻¹).1 * g.1) := by simp only [Matrix.mul_assoc]
      _ = g.1 * X.1 := by rw [hinv, Matrix.mul_one]
  obtain ⟨c, hc⟩ := hnc.2 X.1 hcomm
  have htr0 : X.1.trace = 0 :=
    NumberTheory.GaloisDeformation.BorelQuotientGsp4.trace_eq_zero_of_mem_sp4 X.2
  have htrc : X.1.trace = (4 : ZMod ℓ) * c := by
    rw [hc]
    simp only [Matrix.scalar_apply, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four]
    ring
  have h4ne : (4 : ZMod ℓ) ≠ 0 := hadeq.2.2.2.1
  have hc0 : c = 0 := (mul_eq_zero.mp (htrc.symm.trans htr0)).resolve_left h4ne
  apply Subtype.ext
  rw [hc, hc0, map_zero, Submodule.coe_zero]

/-- **Symplectic Lie spanning from adequacy**: for any symplectic adequate subgroup
$\Gamma \le \mathrm{GSp}_4(\mathbb{F}_\ell)$, the image of `coprimeElems ℓ Γ` under
`sp4LieProj (ZMod ℓ)` spans all of $\mathfrak{sp}_4(\mathbb{F}_\ell)$. -/
theorem sp4LieProj_coprimeElems_span_top {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))}
    (hadeq : IsSymplecticAdequate ℓ Γ) :
    Submodule.span (ZMod ℓ) (sp4LieProj (ZMod ℓ) '' coprimeElems ℓ Γ) = ⊤ := by
  have hgt : thorneBound 4 < ℓ := hadeq.1
  rw [thorneBound_apply] at hgt
  have h2 : (2 : ZMod ℓ) ≠ 0 := (zmod_two_three_ne_zero (by omega)).1
  have hspan : coprimeSpan ℓ Γ = ⊤ := hadeq.2.2.2.2.2
  rw [← Submodule.map_span]
  change Submodule.map (sp4LieProj (ZMod ℓ)) (coprimeSpan ℓ Γ) = ⊤
  rw [hspan, Submodule.map_top, LinearMap.range_eq_top.mpr (sp4LieProj_surjective h2)]

/-- **Conjugation invariance** of `IsSymplecticAdequate` under $\mathrm{GSp}_4(\mathbb{F}_\ell)$. -/
theorem isSymplecticAdequate_conj {ℓ : ℕ} [Fact ℓ.Prime]
    (h : gsp4Subgroup (ZMod ℓ))
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 4) (ZMod ℓ))) :
    IsSymplecticAdequate ℓ (Subgroup.map (MulAut.conj h.1).toMonoidHom Γ) ↔
      IsSymplecticAdequate ℓ Γ := by
  have hle_iff : Subgroup.map (MulAut.conj h.1).toMonoidHom Γ ≤ gsp4Subgroup (ZMod ℓ) ↔
      Γ ≤ gsp4Subgroup (ZMod ℓ) := by
    constructor
    · intro hmap g hg
      have hm : h.1 * g * h.1⁻¹ ∈ gsp4Subgroup (ZMod ℓ) :=
        hmap (Subgroup.mem_map_of_mem _ hg)
      have hback : h.1⁻¹ * (h.1 * g * h.1⁻¹) * h.1 ∈ gsp4Subgroup (ZMod ℓ) :=
        mul_mem (mul_mem (inv_mem h.2) hm) h.2
      simpa [mul_assoc] using hback
    · intro hΓ _ hmem
      rcases hmem with ⟨g, hg, rfl⟩
      exact mul_mem (mul_mem h.2 (hΓ hg)) (inv_mem h.2)
  rw [IsSymplecticAdequate, IsSymplecticAdequate, hle_iff, adeq_conj_invar]

/-- **Linearly disjoint Galois base-change preservation** of symplectic adequacy. -/
theorem isSymplecticAdequate_of_disjoint_galois {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {A B : IntermediateField F E}
    {ℓ : ℕ} [Fact ℓ.Prime]
    (ρbar : (E ≃ₐ[F] E) →* gsp4Subgroup (ZMod ℓ))
    (hdisj : A.LinearDisjoint B)
    (hker : B.fixingSubgroup ≤ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).ker) :
    IsSymplecticAdequate ℓ
        ((((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).comp A.fixingSubgroup.subtype).range) ↔
      IsSymplecticAdequate ℓ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range := by
  let rBar := (gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar
  have hrange : (rBar.comp A.fixingSubgroup.subtype).range = rBar.range :=
    gal_range_of_disj rBar hdisj hker
  rw [hrange]

/-- **Solvable tower preservation** of symplectic adequacy along a linearly disjoint tower. -/
theorem isSymplecticAdequate_solvable_tower {G : Type*} [Group G] {ℓ : ℕ} [Fact ℓ.Prime]
    (H : ℕ → Subgroup G) (K : Subgroup G) (ρbar : G →* gsp4Subgroup (ZMod ℓ))
    (h0 : H 0 = ⊤) (hstep : ∀ i : ℕ, H i ≤ H (i + 1) ⊔ K)
    (hker : K ≤ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).ker) (m : ℕ) :
    IsSymplecticAdequate ℓ
        ((((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).comp (H m).subtype).range) ↔
      IsSymplecticAdequate ℓ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range := by
  let rBar := (gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar
  have hrange := (tower_adeq_pres ℓ H K rBar h0 hstep hker m).1
  rw [hrange]

/-- **Characteristic-$0$ lift residual adequacy**: if
$\rho \colon G \to \mathrm{GSp}_4(\mathcal{O})$ lifts
$\bar{\rho} \colon G \to \mathrm{GSp}_4(\mathbb{F}_\ell)$ along
$\pi \colon \mathcal{O} \to \mathbb{F}_\ell$, then the residual image of $\rho$ equals the image
of $\bar{\rho}$ and inherits `IsSymplecticAdequate`. -/
theorem isSymplecticAdequate_of_lift_reduction {G O : Type*} [Group G] [CommRing O]
    {ℓ : ℕ} [Fact ℓ.Prime] (π : O →+* ZMod ℓ)
    (ρ : G →* gsp4Subgroup O) (ρbar : G →* gsp4Subgroup (ZMod ℓ))
    (hlift : (gsp4Map π).comp ρ = ρbar) :
    ((gsp4Subgroup (ZMod ℓ)).subtype.comp ((gsp4Map π).comp ρ)).range =
        ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range ∧
      (IsSymplecticAdequate ℓ
          ((gsp4Subgroup (ZMod ℓ)).subtype.comp ((gsp4Map π).comp ρ)).range ↔
        IsSymplecticAdequate ℓ ((gsp4Subgroup (ZMod ℓ)).subtype.comp ρbar).range) := by
  rw [hlift]
  exact ⟨rfl, Iff.rfl⟩

end SymplecticAdequacy

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticAdequateBase

end
