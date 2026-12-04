/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Separation.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.TaylorPseudorepresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weissauer--Taylor Four-Dimensional Symplectic Spinor Galois Representations

Formalizes the algebraic, analytic, and Galois-theoretic foundations of four-dimensional symplectic
spinor representations of `GSp₄` following Taylor (1991, 1993), Weissauer (2005, 2009), Laumon
(2005), and Bellaïche--Chenevier (2009), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic 4-Dimensional Frobenius Matrices, Similitude Group, and Palindromic Inverse Euler
   Polynomials**: defines the pure-data carrier `SympGsp4Mat R` (`(mat, sim)` with zero `Prop`
   fields), its validity predicate `IsSympGsp4Mat` (`Mᵀ J₄ M = μ • J₄`), and the genuine Mathlib
   subgroup `sympGsp4Subgroup R : Subgroup (GL (Fin 4) R × Rˣ)`. Bridges the anti-diagonal form
   `SpinorHeckeQuartic.symplecticJ4` and the block form `TaylorPseudorepresentation.symplecticForm4`
   via the coordinate swap `sympPerm23`, proves the universal inverse characteristic polynomial
   identity `det (1 - X • M) = M.charpoly.reflect 4` and its palindromic spinor Euler expansion
   `1 - tr(M) X + tr(∧² M) X² - μ tr(M) X³ + μ² X⁴` for every `M ∈ GSp₄(R)`, and establishes the
   **Symplectic Self-Duality & Exact Weight-Purity Equivalence** over `ℂ` (`‖α_j‖ = q^{m+1}` iff
   unit-circle symplectic Satake parameters `β_j = α_j / q^{m+1}` with `‖tr(M)‖ ≤ 4 q^{m+1}`).
2. **Taylor--Weissauer Pseudorepresentation Gluing, Eichler--Shimura Relation, and Non-CAP
   Exclusion**: constructs `ofSympGsp4Rep` from any `GSp₄(R)`-representation preserving `J₄`,
   proves the exact quartic Eichler--Shimura Frobenius relation
   `Polynomial.aeval (ρ (Frob q)) (spinorHeckePoly A B m q) = 0` via Cayley--Hamilton, proves
   Brauer--Nesbitt / Chebotarev uniqueness (`symplecticPseudorep_eq_of_dense_frobenius_traces` and
   `weissauer_taylor_pseudorep_uniqueness_and_determinant`) over any Hausdorff ring with `2`
   left-regular (in particular any Dedekind ring `𝓞 K`), and proves strict **non-CAP exclusion**
   at regular weight `(2m + 2, 3)` for every Saito--Kurokawa eigenvalue quadruple
   `{q^{m+2}, q^m, γ₁, γ₂}`.

## Main definitions

* `SympGsp4Mat`, `IsSympGsp4Mat`, `sympGsp4Subgroup`: pure-data `GSp₄(R)` matrix-similitude pair,
  symplectic similitude predicate, and subgroup `GSp₄(R) ≤ GL₄(R) × Rˣ`.
* `sympPerm23`: involution swapping coordinates `2 ↔ 3` conjugating `symplecticForm4` to
  `symplecticJ4`.
* `ofSympGsp4Rep`, `IsContinuousSymplecticPseudorep`: `SymplecticPseudorep` induced by a
  `GSp₄(R)`-representation preserving `symplecticJ4`, and its continuity predicate.

## Main results

* `det_one_sub_mul_X_eq_reflect_charpoly`, `det_one_sub_mul_X_of_isSympGsp4Mat`: universal
  palindromic degree-`4` inverse Euler factor
  `det (I₄ - X M) = spinorInvLFactor (tr M) (tr ∧² M) μ`.
* `sympGsp4_weightPurity_equivalence`: symplectic pairing `α₀ α₃ = α₁ α₂ = q^{2m+2}`, Ramanujan
  bound `‖tr(M)‖ ≤ 4 q^{m+1}`, and unit-circle Satake equivalence for `M ∈ GSp₄(ℂ)`.
* `eichlerShimura_cayleyHamilton_of_sympGsp4Rep`: exact quartic Eichler--Shimura Frobenius relation
  and determinant `q^{4m+4}`.
* `symplecticPseudorep_eq_of_dense_frobenius_traces`,
  `weissauer_taylor_pseudorep_uniqueness_and_determinant`: Chebotarev-dense trace uniqueness and
  exact Frobenius polynomial matching over Dedekind rings `𝓞 K`.
* `saitoKurokawa_cap_nonPurity_exclusion`: strict weight-purity failure and Ramanujan violation for
  Saito--Kurokawa CAP eigenvalue matrices.

## References

* R. Taylor, *On the $\ell$-adic cohomology of Siegel threefolds*, Invent. Math. **114** (1993),
  289--310.
* R. Weissauer, *Four dimensional Galois representations*, Astérisque **302** (2005), 67--150.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Mathematics **1968**, Springer-Verlag, Berlin, 2009.
* G. Laumon, *Fonctions zêtas des variétés de Siegel de dimension trois*, Astérisque **302**
  (2005), 1--66.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009.
-/

public section

noncomputable section

open Finset Matrix NumberField Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.TaylorPseudorepresentation
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symplectic `GSp₄` Group, Palindromic Euler Factor, and Weight-Purity Equivalence -/

section SympGsp4Matrices

/-- Pure-data carrier for a `4 × 4` symplectic similitude matrix `mat ∈ M₄(R)` together with its
unit similitude multiplier `sim ∈ Rˣ` (zero `Prop` fields). -/
@[ext]
structure SympGsp4Mat (R : Type*) [CommRing R] where
  /-- Underlying `4 × 4` matrix `M ∈ Matrix (Fin 4) (Fin 4) R`. -/
  mat : Matrix (Fin 4) (Fin 4) R
  /-- Unit symplectic similitude multiplier `μ ∈ Rˣ`. -/
  sim : Rˣ

/-- Symplectic similitude condition `Mᵀ J₄ M = μ • J₄` with respect to the anti-diagonal form
`SpinorHeckeQuartic.symplecticJ4 R`. -/
@[expose]
def IsSympGsp4Mat {R : Type*} [CommRing R] (g : SympGsp4Mat R) : Prop :=
  SpinorHeckeQuartic.IsSymplecticSimilitude4 g.mat (g.sim : R)

/-- Identity element `(I₄, 1)` of `SympGsp4Mat R`. -/
@[expose]
def SympGsp4Mat.one (R : Type*) [CommRing R] : SympGsp4Mat R :=
  ⟨1, 1⟩

/-- Product of two `SympGsp4Mat R` pairs `(M₁ * M₂, μ₁ * μ₂)`. -/
@[expose]
def SympGsp4Mat.mul {R : Type*} [CommRing R] (g₁ g₂ : SympGsp4Mat R) : SympGsp4Mat R :=
  ⟨g₁.mat * g₂.mat, g₁.sim * g₂.sim⟩

/-- `SympGsp4Mat.one R` satisfies `IsSympGsp4Mat`. -/
theorem isSympGsp4Mat_one (R : Type*) [CommRing R] :
    IsSympGsp4Mat (SympGsp4Mat.one R) :=
  SpinorHeckeQuartic.isSymplecticSimilitude4_one R

/-- Closure of `IsSympGsp4Mat` under matrix-similitude multiplication. -/
theorem isSympGsp4Mat_mul {R : Type*} [CommRing R] {g₁ g₂ : SympGsp4Mat R}
    (h₁ : IsSympGsp4Mat g₁) (h₂ : IsSympGsp4Mat g₂) :
    IsSympGsp4Mat (SympGsp4Mat.mul g₁ g₂) := by
  change SpinorHeckeQuartic.IsSymplecticSimilitude4 (g₁.mat * g₂.mat) ((g₁.sim : R) * (g₂.sim : R))
  exact SpinorHeckeQuartic.isSymplecticSimilitude4_mul h₁ h₂

/-- Determinant and invertibility of any valid `SympGsp4Mat R`: `det M = μ²` and `IsUnit M`. -/
theorem IsSympGsp4Mat.det_and_isUnit {R : Type*} [CommRing R] {g : SympGsp4Mat R}
    (hg : IsSympGsp4Mat g) :
    g.mat.det = (g.sim : R) ^ 2 ∧ IsUnit g.mat := by
  have hdet : g.mat.det = (g.sim : R) ^ 2 :=
    SpinorHeckeQuartic.det_of_isSymplecticSimilitude4 hg
  refine ⟨hdet, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact g.sim.isUnit.pow 2

/-- Genuine Mathlib subgroup `GSp₄(R) ≤ GL₄(R) × Rˣ` consisting of invertible `4 × 4` matrices
preserving `symplecticJ4 R` up to their paired unit similitude multiplier `μ ∈ Rˣ`. -/
@[expose]
def sympGsp4Subgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) R × Rˣ) where
  carrier := {p | SpinorHeckeQuartic.IsSymplecticSimilitude4
    (p.1 : Matrix (Fin 4) (Fin 4) R) (p.2 : R)}
  one_mem' := SpinorHeckeQuartic.isSymplecticSimilitude4_one R
  mul_mem' {p q} hp hq := by
    change SpinorHeckeQuartic.IsSymplecticSimilitude4
      ((p.1 : Matrix (Fin 4) (Fin 4) R) * (q.1 : Matrix (Fin 4) (Fin 4) R))
      ((p.2 : R) * (q.2 : R))
    exact SpinorHeckeQuartic.isSymplecticSimilitude4_mul hp hq
  inv_mem' {p} hp := by
    change SpinorHeckeQuartic.IsSymplecticSimilitude4
      (((p.1⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ) : Matrix (Fin 4) (Fin 4) R))
      ((p.2⁻¹ : Rˣ) : R)
    exact SpinorHeckeQuartic.isSymplecticSimilitude4_inv p.1 p.2 hp

/-- Diagonal symplectic similitude criterion with respect to `symplecticJ4` for any scalar `μ : R`:
`diagonal d` satisfies `Mᵀ J₄ M = μ • J₄` if and only if `d 0 * d 3 = μ` and `d 1 * d 2 = μ`. -/
theorem isSymplecticSimilitude4_diagonal_iff {R : Type*} [CommRing R] (d : Fin 4 → R) (μ : R) :
    SpinorHeckeQuartic.IsSymplecticSimilitude4 (Matrix.diagonal d) μ ↔
      d 0 * d 3 = μ ∧ d 1 * d 2 = μ := by
  let J : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  change (Matrix.diagonal d)ᵀ * J * Matrix.diagonal d = μ • J ↔ _
  constructor
  · intro h
    have h03 := congrFun (congrFun h 0) 3
    have h12 := congrFun (congrFun h 1) 2
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h03 h12
    refine ⟨?_, ?_⟩
    · simpa using h03
    · simpa using h12
  · rintro ⟨h03, h12⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      simp [mul_comm, h03, h12]

/-- Diagonal `GSp₄` criterion with respect to `symplecticJ4`: `diagonal d` preserves `J₄` with
unit similitude `μ : Rˣ` if and only if `d 0 * d 3 = μ` and `d 1 * d 2 = μ`. -/
theorem isSympGsp4Mat_diagonal_iff {R : Type*} [CommRing R] (d : Fin 4 → R) (μ : Rˣ) :
    IsSympGsp4Mat ⟨Matrix.diagonal d, μ⟩ ↔
      d 0 * d 3 = (μ : R) ∧ d 1 * d 2 = (μ : R) :=
  isSymplecticSimilitude4_diagonal_iff d (μ : R)

/-- Permutation involution `P₂₃ ∈ GL₄(R)` swapping coordinates `2` and `3`, intertwining the block
symplectic form `TaylorPseudorepresentation.symplecticForm4` with the anti-diagonal form
`SpinorHeckeQuartic.symplecticJ4`. -/
@[expose]
def sympPerm23 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

/-- Symmetry `(sympPerm23 R)ᵀ = sympPerm23 R`. -/
@[simp]
theorem sympPerm23_transpose (R : Type*) [CommRing R] :
    (sympPerm23 R)ᵀ = sympPerm23 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Involutivity `sympPerm23 R * sympPerm23 R = 1`. -/
@[simp]
theorem sympPerm23_mul_self (R : Type*) [CommRing R] :
    sympPerm23 R * sympPerm23 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sympPerm23, Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact intertwining `P₂₃ᵀ * symplecticForm4 R * P₂₃ = symplecticJ4 R`. -/
theorem sympPerm23_conj_symplecticForm4 (R : Type*) [CommRing R] :
    (sympPerm23 R)ᵀ * symplecticForm4 R * sympPerm23 R = symplecticJ4 R := by
  let Jb : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
  let Ja : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  change (sympPerm23 R)ᵀ * Jb * sympPerm23 R = Ja
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sympPerm23, Jb, Ja, Matrix.mul_apply, Fin.sum_univ_four]

/-- Conjugation by `sympPerm23 R` equates `SpinorHeckeQuartic.IsSymplecticSimilitude4`
(anti-diagonal `J₄`) with `TaylorPseudorepresentation.IsSymplecticSimilitude4` (block
`symplecticForm4`). -/
theorem isSympGsp4Mat_iff_conj_taylor {R : Type*} [CommRing R] (g : SympGsp4Mat R) :
    IsSympGsp4Mat g ↔
      TaylorPseudorepresentation.IsSymplecticSimilitude4
        (sympPerm23 R * g.mat * sympPerm23 R) g.sim := by
  have hP := sympPerm23_mul_self R
  have hPt := sympPerm23_transpose R
  have hJ0 : sympPerm23 R * symplecticForm4 R * sympPerm23 R = symplecticJ4 R := by
    simpa only [hPt] using sympPerm23_conj_symplecticForm4 R
  have hJ' : sympPerm23 R * symplecticJ4 R * sympPerm23 R = symplecticForm4 R := by
    rw [← hJ0]
    calc sympPerm23 R * (sympPerm23 R * symplecticForm4 R * sympPerm23 R) * sympPerm23 R
        = (sympPerm23 R * sympPerm23 R) * symplecticForm4 R * (sympPerm23 R * sympPerm23 R) := by
          simp only [Matrix.mul_assoc]
      _ = symplecticForm4 R := by rw [hP, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro hg
    change (sympPerm23 R * g.mat * sympPerm23 R)ᵀ * symplecticForm4 R *
        (sympPerm23 R * g.mat * sympPerm23 R) = (g.sim : R) • symplecticForm4 R
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt]
    calc sympPerm23 R * (g.matᵀ * sympPerm23 R) * symplecticForm4 R *
            (sympPerm23 R * g.mat * sympPerm23 R)
        = sympPerm23 R * (g.matᵀ * (sympPerm23 R * symplecticForm4 R * sympPerm23 R) * g.mat) *
            sympPerm23 R := by simp only [Matrix.mul_assoc]
      _ = sympPerm23 R * (g.matᵀ * symplecticJ4 R * g.mat) * sympPerm23 R := by rw [hJ0]
      _ = sympPerm23 R * ((g.sim : R) • symplecticJ4 R) * sympPerm23 R := by rw [hg]
      _ = (g.sim : R) • (sympPerm23 R * symplecticJ4 R * sympPerm23 R) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (g.sim : R) • symplecticForm4 R := by rw [hJ']
  · intro ht
    change g.matᵀ * symplecticJ4 R * g.mat = (g.sim : R) • symplecticJ4 R
    have ht' : sympPerm23 R * (g.matᵀ * symplecticJ4 R * g.mat) * sympPerm23 R =
        (g.sim : R) • symplecticForm4 R := by
      have h1 : (sympPerm23 R * g.mat * sympPerm23 R)ᵀ * symplecticForm4 R *
          (sympPerm23 R * g.mat * sympPerm23 R) = (g.sim : R) • symplecticForm4 R := ht
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt] at h1
      calc sympPerm23 R * (g.matᵀ * symplecticJ4 R * g.mat) * sympPerm23 R
          = sympPerm23 R * (g.matᵀ * (sympPerm23 R * symplecticForm4 R * sympPerm23 R) * g.mat) *
              sympPerm23 R := by rw [hJ0]
        _ = sympPerm23 R * (g.matᵀ * sympPerm23 R) * symplecticForm4 R *
              (sympPerm23 R * g.mat * sympPerm23 R) := by simp only [Matrix.mul_assoc]
        _ = (g.sim : R) • symplecticForm4 R := h1
    calc g.matᵀ * symplecticJ4 R * g.mat
        = (sympPerm23 R * sympPerm23 R) * (g.matᵀ * symplecticJ4 R * g.mat) *
            (sympPerm23 R * sympPerm23 R) := by rw [hP, Matrix.one_mul, Matrix.mul_one]
      _ = sympPerm23 R * (sympPerm23 R * (g.matᵀ * symplecticJ4 R * g.mat) * sympPerm23 R) *
            sympPerm23 R := by simp only [Matrix.mul_assoc]
      _ = sympPerm23 R * ((g.sim : R) • symplecticForm4 R) * sympPerm23 R := by rw [ht']
      _ = (g.sim : R) • (sympPerm23 R * symplecticForm4 R * sympPerm23 R) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (g.sim : R) • symplecticJ4 R := by rw [hJ0]

private lemma det_fin4_explicit {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.coe_ofNat_eq_mod, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp only [h2, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]
  ring

/-- **Universal `4 × 4` Inverse Characteristic Polynomial Identity**: over any commutative ring `R`
and for any `4 × 4` matrix `M`, the determinant `det (I₄ - X • M)` equals the degree-`4` reflection
`M.charpoly.reflect 4`. -/
theorem det_one_sub_mul_X_eq_reflect_charpoly {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    ((1 : Matrix (Fin 4) (Fin 4) R[X]) - (X : R[X]) • M.map C).det = M.charpoly.reflect 4 := by
  set t1 : R := M 0 0 + M 1 1 + M 2 2 + M 3 3
  set c2 : R := M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 0 0 * M 3 3 + M 1 1 * M 2 2 + M 1 1 * M 3 3 +
    M 2 2 * M 3 3 - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 0 3 * M 3 0 - M 1 2 * M 2 1 -
    M 1 3 * M 3 1 - M 2 3 * M 3 2
  set c1 : R := -(M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 1 * M 3 3 + M 0 0 * M 2 2 * M 3 3 +
    M 1 1 * M 2 2 * M 3 3) + M 0 0 * (M 1 2 * M 2 1 + M 1 3 * M 3 1 + M 2 3 * M 3 2) +
    M 1 1 * (M 0 2 * M 2 0 + M 0 3 * M 3 0 + M 2 3 * M 3 2) +
    M 2 2 * (M 0 1 * M 1 0 + M 0 3 * M 3 0 + M 1 3 * M 3 1) +
    M 3 3 * (M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 1 2 * M 2 1) -
    (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0 + M 0 1 * M 1 3 * M 3 0 +
      M 0 3 * M 3 1 * M 1 0 + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 3 2 * M 2 0 +
      M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 3 2 * M 2 1)
  set c0 : R := M.det
  have hchar : M.charpoly = X ^ 4 - C t1 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
    change (charmatrix M).det = _
    rw [det_fin4_explicit (charmatrix M), show c0 = M.det from rfl, det_fin4_explicit M,
      charmatrix_apply_eq M 0, charmatrix_apply_eq M 1, charmatrix_apply_eq M 2,
      charmatrix_apply_eq M 3, charmatrix_apply_ne M 0 1 (by omega),
      charmatrix_apply_ne M 0 2 (by omega), charmatrix_apply_ne M 0 3 (by omega),
      charmatrix_apply_ne M 1 0 (by omega), charmatrix_apply_ne M 1 2 (by omega),
      charmatrix_apply_ne M 1 3 (by omega), charmatrix_apply_ne M 2 0 (by omega),
      charmatrix_apply_ne M 2 1 (by omega), charmatrix_apply_ne M 2 3 (by omega),
      charmatrix_apply_ne M 3 0 (by omega), charmatrix_apply_ne M 3 1 (by omega),
      charmatrix_apply_ne M 3 2 (by omega)]
    simp only [t1, c2, c1, map_add, map_sub, map_mul, map_neg]
    ring
  have hinv : ((1 : Matrix (Fin 4) (Fin 4) R[X]) - (X : R[X]) • M.map C).det =
      1 - C t1 * X + C c2 * X ^ 2 + C c1 * X ^ 3 + C c0 * X ^ 4 := by
    rw [det_fin4_explicit, show c0 = M.det from rfl, det_fin4_explicit M]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_sub, t1, c2, c1, map_add,
      map_sub, map_mul, map_neg]
    ring
  rw [hinv, hchar]
  ext k
  rw [Polynomial.coeff_reflect]
  rcases le_or_gt k 4 with hk | hk
  · interval_cases k <;>
      simp [Polynomial.revAt_le, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_one]
  · have hrev : Polynomial.revAt 4 k = k := Polynomial.revAt_eq_self_of_lt hk
    rw [hrev]
    have hk0 : k ≠ 0 := by omega
    have hk1 : 1 ≠ k := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
    simp [hk0, hk1, hk2, hk3, hk4]

/-- **Palindromic Degree-4 Inverse Euler Factor Theorem for `GSp₄(R)`**: for every symplectic
similitude matrix `g : SympGsp4Mat R` (`Mᵀ J₄ M = μ • J₄`), over ANY commutative ring `R`:
1. `det (I₄ - X • M) = 1 - tr(M) X + tr(∧² M) X² - μ tr(M) X³ + μ² X⁴`
   (matching `SpinorHeckeQuartic.spinorInvLFactor`);
2. `M.charpoly = X⁴ - tr(M) X³ + tr(∧² M) X² - μ tr(M) X + μ²`
   (matching `SpinorHeckeQuartic.spinorHeckePolySimilitude`);
3. `det M = μ²` and `IsUnit M`. -/
theorem det_one_sub_mul_X_of_isSympGsp4Mat {R : Type*} [CommRing R] {g : SympGsp4Mat R}
    (hg : IsSympGsp4Mat g) :
    ((1 : Matrix (Fin 4) (Fin 4) R[X]) - (X : R[X]) • g.mat.map C).det =
        spinorInvLFactor g.mat.trace (exteriorTrace2 g.mat) (g.sim : R) ∧
      ((1 : Matrix (Fin 4) (Fin 4) R[X]) - (X : R[X]) • g.mat.map C).det =
        1 - C g.mat.trace * X + C (exteriorTrace2 g.mat) * X ^ 2 -
          C ((g.sim : R) * g.mat.trace) * X ^ 3 + C ((g.sim : R) ^ 2) * X ^ 4 ∧
      g.mat.charpoly =
        spinorHeckePolySimilitude g.mat.trace (exteriorTrace2 g.mat) (g.sim : R) ∧
      g.mat.det = (g.sim : R) ^ 2 ∧
      IsUnit g.mat := by
  have hchar : g.mat.charpoly =
      spinorHeckePolySimilitude g.mat.trace (exteriorTrace2 g.mat) (g.sim : R) :=
    SpinorHeckeQuartic.charpoly_of_isSymplecticSimilitude4 hg
  have hinv : ((1 : Matrix (Fin 4) (Fin 4) R[X]) - (X : R[X]) • g.mat.map C).det =
      spinorInvLFactor g.mat.trace (exteriorTrace2 g.mat) (g.sim : R) := by
    rw [det_one_sub_mul_X_eq_reflect_charpoly, hchar, reflect_spinorHeckePolySimilitude]
  exact ⟨hinv, hinv, hchar, hg.det_and_isUnit.1, hg.det_and_isUnit.2⟩

/-- **Symplectic Self-Duality & Exact Weight-Purity Equivalence**: let `g : SympGsp4Mat ℂ` be a
complex symplectic similitude matrix (`Mᵀ J₄ M = μ • J₄`) with similitude `μ = q^{2m+2}` (`1 ≤ q`).
Then the following are equivalent:
1. Every complex eigenvalue (root of `M.charpoly`) satisfies Deligne--Weissauer middle-degree
   purity `‖α‖ = q^{m+1}` (equivalently `IsQuarticWeilPure (RingHom.id ℂ) m q M.trace (∧² M)`);
2. `M.charpoly` splits over a unit-circle symplectic Satake quadruple `β : Fin 4 → ℂ`
   (`β₀ β₃ = β₁ β₂ = 1`, `∀ j, ‖β_j‖ = 1`) as `∏ j, (X - C (q^{m+1} * β_j))`.
Moreover, whenever (1) holds, there exist eigenvalues `α : Fin 4 → ℂ` with exact symplectic pairing
`α₀ α₃ = α₁ α₂ = q^{2m+2}`, `‖α_j‖ = q^{m+1}`, `‖tr(M)‖ ≤ 4 q^{m+1}`, `‖tr(∧² M)‖ ≤ 6 q^{2m+2}`,
and `tr(M) = q^{m+1} ∑ β_j` for `β_j = α_j / q^{m+1}`. -/
theorem sympGsp4_weightPurity_equivalence {g : SympGsp4Mat ℂ} (hg : IsSympGsp4Mat g)
    {m q : ℕ} (hq : 1 ≤ q) (hsim : (g.sim : ℂ) = (q : ℂ) ^ (2 * m + 2)) :
    ((∀ z : ℂ, g.mat.charpoly.IsRoot z → ‖z‖ = (q : ℝ) ^ (m + 1)) ↔
        IsQuarticWeilPure (RingHom.id ℂ) m q g.mat.trace (exteriorTrace2 g.mat)) ∧
      (IsQuarticWeilPure (RingHom.id ℂ) m q g.mat.trace (exteriorTrace2 g.mat) ↔
        ∃ β : Fin 4 → ℂ, IsSymplecticSatakePair β 1 ∧ (∀ j : Fin 4, ‖β j‖ = 1) ∧
          g.mat.charpoly = ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j))) ∧
      (IsQuarticWeilPure (RingHom.id ℂ) m q g.mat.trace (exteriorTrace2 g.mat) →
        ∃ α β : Fin 4 → ℂ,
          g.mat.charpoly = ∏ j : Fin 4, (X - C (α j)) ∧
          (α 0 * α 3 = (q : ℂ) ^ (2 * m + 2) ∧ α 1 * α 2 = (q : ℂ) ^ (2 * m + 2)) ∧
          (∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1)) ∧
          (∀ j : Fin 4, β j = α j / (q : ℂ) ^ (m + 1)) ∧
          (β 0 * β 3 = 1 ∧ β 1 * β 2 = 1) ∧
          (∀ j : Fin 4, ‖β j‖ = 1) ∧
          g.mat.trace = (q : ℂ) ^ (m + 1) * ∑ j : Fin 4, β j ∧
          ‖g.mat.trace‖ ≤ 4 * (q : ℝ) ^ (m + 1) ∧
          ‖exteriorTrace2 g.mat‖ ≤ 6 * (q : ℝ) ^ (2 * m + 2)) := by
  have hchar : g.mat.charpoly =
      spinorHeckePolySimilitude g.mat.trace (exteriorTrace2 g.mat)
        ((q : ℂ) ^ siegelMotivicWeight m) := by
    rw [SpinorHeckeQuartic.charpoly_of_isSymplecticSimilitude4 hg, hsim, siegelMotivicWeight_eq]
  have hmap_id : (spinorHeckePolySimilitude g.mat.trace (exteriorTrace2 g.mat)
      ((q : ℂ) ^ siegelMotivicWeight m)).map (RingHom.id ℂ) = g.mat.charpoly := by
    rw [Polynomial.map_id, hchar]
  have hiff1 : (∀ z : ℂ, g.mat.charpoly.IsRoot z → ‖z‖ = (q : ℝ) ^ (m + 1)) ↔
      IsQuarticWeilPure (RingHom.id ℂ) m q g.mat.trace (exteriorTrace2 g.mat) := by
    constructor
    · intro h z hz; exact h z (hmap_id ▸ hz)
    · intro h z hz; exact h z (hmap_id.symm ▸ hz)
  have hiff2 : IsQuarticWeilPure (RingHom.id ℂ) m q g.mat.trace (exteriorTrace2 g.mat) ↔
      ∃ β : Fin 4 → ℂ, IsSymplecticSatakePair β 1 ∧ (∀ j : Fin 4, ‖β j‖ = 1) ∧
        g.mat.charpoly = ∏ j : Fin 4, (X - C ((q : ℂ) ^ (m + 1) * β j)) := by
    rw [isQuarticWeilPure_iff_exists_unit_satake (RingHom.id ℂ) hq, hmap_id]
  refine ⟨hiff1, hiff2, fun hpure ↦ ?_⟩
  obtain ⟨β, hpair, hunit, hprod, htr, hba, hbb⟩ :=
    ramanujan_satake_of_isQuarticWeilPure (RingHom.id ℂ) hq hpure
  rw [hmap_id] at hprod
  let α : Fin 4 → ℂ := fun j ↦ (q : ℂ) ^ (m + 1) * β j
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowC : (q : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hqC
  have hsqC : ((q : ℂ) ^ (m + 1)) * ((q : ℂ) ^ (m + 1)) = (q : ℂ) ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  have hα03 : α 0 * α 3 = (q : ℂ) ^ (2 * m + 2) := by
    dsimp only [α]
    calc (q : ℂ) ^ (m + 1) * β 0 * ((q : ℂ) ^ (m + 1) * β 3)
        = ((q : ℂ) ^ (m + 1) * (q : ℂ) ^ (m + 1)) * (β 0 * β 3) := by ring
      _ = (q : ℂ) ^ (2 * m + 2) := by rw [hsqC, hpair.1, mul_one]
  have hα12 : α 1 * α 2 = (q : ℂ) ^ (2 * m + 2) := by
    dsimp only [α]
    calc (q : ℂ) ^ (m + 1) * β 1 * ((q : ℂ) ^ (m + 1) * β 2)
        = ((q : ℂ) ^ (m + 1) * (q : ℂ) ^ (m + 1)) * (β 1 * β 2) := by ring
      _ = (q : ℂ) ^ (2 * m + 2) := by rw [hsqC, hpair.2, mul_one]
  have hα_norm : ∀ j : Fin 4, ‖α j‖ = (q : ℝ) ^ (m + 1) := fun j ↦ by
    dsimp only [α]
    rw [norm_mul, norm_pow, Complex.norm_natCast, hunit.2 j, mul_one]
  have hβ_div : ∀ j : Fin 4, β j = α j / (q : ℂ) ^ (m + 1) := fun j ↦ by
    dsimp only [α]
    rw [mul_div_cancel_left₀ _ hpowC]
  rw [siegelMotivicWeight_eq] at hbb
  exact ⟨α, β, hprod, ⟨hα03, hα12⟩, hα_norm, hβ_div, ⟨hpair.1, hpair.2⟩, hunit.2, htr, hba, hbb⟩

end SympGsp4Matrices

/-! ### 2. Taylor--Weissauer Pseudorepresentation Gluing, Eichler--Shimura, and Non-CAP Exclusion -/

section TaylorWeissauerGalois

/-- Conjugation by `sympPerm23 R` as a group automorphism of `GL₄(R)`. -/
@[expose]
def sympPerm23ConjGL (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 4) R →* Matrix.GeneralLinearGroup (Fin 4) R where
  toFun M :=
    { val := sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R
      inv := sympPerm23 R * ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R)
        * sympPerm23 R
      val_inv := by
        have hM : (M : Matrix (Fin 4) (Fin 4) R) *
            ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) = 1 :=
          congrArg Units.val (mul_inv_cancel M)
        calc sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R *
              (sympPerm23 R * ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) :
                Matrix (Fin 4) (Fin 4) R) * sympPerm23 R)
            = sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * (sympPerm23 R * sympPerm23 R) *
              ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
              sympPerm23 R := by simp only [Matrix.mul_assoc]
          _ = sympPerm23 R * ((M : Matrix (Fin 4) (Fin 4) R) *
              ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R)) *
              sympPerm23 R := by
                rw [sympPerm23_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM, Matrix.mul_one, sympPerm23_mul_self]
      inv_val := by
        have hM : ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
            (M : Matrix (Fin 4) (Fin 4) R) = 1 :=
          congrArg Units.val (inv_mul_cancel M)
        calc sympPerm23 R * ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) :
                Matrix (Fin 4) (Fin 4) R) * sympPerm23 R *
              (sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R)
            = sympPerm23 R * ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) :
                Matrix (Fin 4) (Fin 4) R) * (sympPerm23 R * sympPerm23 R) *
              (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R := by simp only [Matrix.mul_assoc]
          _ = sympPerm23 R * (((M⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) :
                Matrix (Fin 4) (Fin 4) R) * (M : Matrix (Fin 4) (Fin 4) R)) *
              sympPerm23 R := by
                rw [sympPerm23_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hM, Matrix.mul_one, sympPerm23_mul_self] }
  map_one' := Units.ext <| by
    change sympPerm23 R * (1 : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R = 1
    rw [Matrix.mul_one, sympPerm23_mul_self]
  map_mul' M N := Units.ext <| by
    change sympPerm23 R * ((M : Matrix (Fin 4) (Fin 4) R) * (N : Matrix (Fin 4) (Fin 4) R)) *
        sympPerm23 R =
      (sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R) *
        (sympPerm23 R * (N : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R)
    calc sympPerm23 R * ((M : Matrix (Fin 4) (Fin 4) R) * (N : Matrix (Fin 4) (Fin 4) R)) *
            sympPerm23 R
        = sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * (sympPerm23 R * sympPerm23 R) *
            (N : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R := by
          rw [sympPerm23_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (sympPerm23 R * (M : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R) *
            (sympPerm23 R * (N : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R) := by
          simp only [Matrix.mul_assoc]

/-- Canonical `TaylorPseudorepresentation.SymplecticPseudorep` attached to any `GSp₄(R)`-valued
representation `ρ : G →* GL₄(R)` preserving `SpinorHeckeQuartic.symplecticJ4 R` with similitude
character `ν : G →* Rˣ`. -/
@[expose]
def ofSympGsp4Rep {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ) :
    SymplecticPseudorep G R :=
  TaylorPseudorepresentation.ofGSp4Rep ((sympPerm23ConjGL R).comp ρ) ν

/-- Every `GSp₄(R)`-representation preserving `symplecticJ4 R` induces a valid
`TaylorPseudorepresentation.SymplecticPseudorep`. -/
theorem isSymplecticPseudorep_ofSympGsp4Rep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ)
    (hρ : ∀ g : G, IsSympGsp4Mat ⟨(ρ g : Matrix (Fin 4) (Fin 4) R), ν g⟩) :
    IsSymplecticPseudorep (ofSympGsp4Rep ρ ν) :=
  TaylorPseudorepresentation.isSymplecticPseudorep_ofGSp4Rep ((sympPerm23ConjGL R).comp ρ) ν
    fun g ↦ (isSympGsp4Mat_iff_conj_taylor ⟨(ρ g : Matrix (Fin 4) (Fin 4) R), ν g⟩).mp (hρ g)

/-- Conjugation by `sympPerm23 R` preserves `Matrix.charpoly`. -/
theorem charpoly_conj_sympPerm23 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    (sympPerm23 R * M * sympPerm23 R).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, sympPerm23_mul_self, Matrix.one_mul]

/-- Exact trace, exterior-trace, and characteristic-polynomial matching for `ofSympGsp4Rep`. -/
theorem ofSympGsp4Rep_spec {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ)
    (hρ : ∀ g : G, IsSympGsp4Mat ⟨(ρ g : Matrix (Fin 4) (Fin 4) R), ν g⟩) (g : G) :
    (ofSympGsp4Rep ρ ν).tr g = (ρ g : Matrix (Fin 4) (Fin 4) R).trace ∧
      (ofSympGsp4Rep ρ ν).quad g = exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) R) ∧
      (ofSympGsp4Rep ρ ν).sim g = ν g ∧
      (ofSympGsp4Rep ρ ν).charPoly g = (ρ g : Matrix (Fin 4) (Fin 4) R).charpoly ∧
      (ofSympGsp4Rep ρ ν).charPoly g =
        spinorHeckePolySimilitude (ρ g : Matrix (Fin 4) (Fin 4) R).trace
          (exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) R)) (ν g : R) := by
  have htr : (ofSympGsp4Rep ρ ν).tr g = (ρ g : Matrix (Fin 4) (Fin 4) R).trace := by
    change (sympPerm23 R * (ρ g : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sympPerm23_mul_self, Matrix.one_mul]
  have hquad : (ofSympGsp4Rep ρ ν).quad g = exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) R) := by
    change (sympPerm23 R * (ρ g : Matrix (Fin 4) (Fin 4) R) * sympPerm23 R).charpoly.coeff 2 = _
    rw [charpoly_conj_sympPerm23, SpinorHeckeQuartic.coeff_two_charpoly_fin4]
  have hchar : (ofSympGsp4Rep ρ ν).charPoly g = (ρ g : Matrix (Fin 4) (Fin 4) R).charpoly := by
    have h1 := TaylorPseudorepresentation.charPoly_ofGSp4Rep ((sympPerm23ConjGL R).comp ρ) ν
      (fun x ↦ (isSympGsp4Mat_iff_conj_taylor ⟨(ρ x : Matrix (Fin 4) (Fin 4) R), ν x⟩).mp (hρ x)) g
    exact h1.trans (charpoly_conj_sympPerm23 _)
  have hspin : (ofSympGsp4Rep ρ ν).charPoly g =
      spinorHeckePolySimilitude (ρ g : Matrix (Fin 4) (Fin 4) R).trace
        (exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) R)) (ν g : R) :=
    hchar.trans (SpinorHeckeQuartic.charpoly_of_isSymplecticSimilitude4 (hρ g))
  exact ⟨htr, hquad, rfl, hchar, hspin⟩

/-- **Exact Eichler--Shimura Quartic Frobenius Relation (Cayley--Hamilton)**: for any `GSp₄(R)`
representation `ρ : G →* GL₄(R)` preserving `symplecticJ4 R` with Frobenius traces
`tr(ρ(Frob q)) = A q`, exterior traces `tr(∧² ρ(Frob q)) = B q`, and similitude `q^{2m+2}` at an
unramified prime `q`, the Frobenius matrix satisfies the exact degree-`4` spinor Hecke relation
`Polynomial.aeval (ρ (Frob q)) (spinorHeckePoly A B m q) = 0` and has determinant `q^{4m+4}`. -/
theorem eichlerShimura_cayleyHamilton_of_sympGsp4Rep {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ)
    (hρ : ∀ g : G, IsSympGsp4Mat ⟨(ρ g : Matrix (Fin 4) (Fin 4) R), ν g⟩)
    (A B : ℕ → R) (m q : ℕ) (frob_q : G)
    (htr : (ρ frob_q : Matrix (Fin 4) (Fin 4) R).trace = A q)
    (hquad : exteriorTrace2 (ρ frob_q : Matrix (Fin 4) (Fin 4) R) = B q)
    (hsim : (ν frob_q : R) = (q : R) ^ (2 * m + 2)) :
    (ρ frob_q : Matrix (Fin 4) (Fin 4) R).charpoly = spinorHeckePoly A B m q ∧
      Polynomial.aeval (ρ frob_q : Matrix (Fin 4) (Fin 4) R) (spinorHeckePoly A B m q) = 0 ∧
      (ρ frob_q : Matrix (Fin 4) (Fin 4) R).det = (q : R) ^ (4 * m + 4) := by
  have hchar : (ρ frob_q : Matrix (Fin 4) (Fin 4) R).charpoly = spinorHeckePoly A B m q := by
    rw [SpinorHeckeQuartic.charpoly_of_isSymplecticSimilitude4 (hρ frob_q), htr, hquad, hsim,
      spinorHeckePoly_eq_similitude, siegelMotivicWeight_eq]
  have hch :
      Polynomial.aeval (ρ frob_q : Matrix (Fin 4) (Fin 4) R) (spinorHeckePoly A B m q) = 0 := by
    rw [← hchar]
    exact Matrix.aeval_self_charpoly (ρ frob_q : Matrix (Fin 4) (Fin 4) R)
  have hdet : (ρ frob_q : Matrix (Fin 4) (Fin 4) R).det = (q : R) ^ (4 * m + 4) := by
    rw [(hρ frob_q).det_and_isUnit.1, hsim, ← pow_mul]
    congr 1; omega
  exact ⟨hchar, hch, hdet⟩

/-- Continuity predicate for a `TaylorPseudorepresentation.SymplecticPseudorep G R` valued in a
topological commutative ring `R`. -/
@[expose]
def IsContinuousSymplecticPseudorep {G R : Type*} [Monoid G] [TopologicalSpace G]
    [CommRing R] [TopologicalSpace R] (P : SymplecticPseudorep G R) : Prop :=
  Continuous P.tr ∧ Continuous P.quad ∧ Continuous (fun g : G ↦ (P.sim g : R))

/-- **Brauer--Nesbitt / Chebotarev Dense-Frobenius Uniqueness Theorem**: over any Hausdorff
topological commutative ring `R` in which `2` is left-regular, two continuous valid dimension-`4`
symplectic pseudorepresentations whose linear traces and similitudes agree on a dense Frobenius
subset `D ⊆ G` are **identical** (`P₁ = P₂`), and hence share identical exterior traces and
quartic characteristic polynomials at every `g : G`. -/
theorem symplecticPseudorep_eq_of_dense_frobenius_traces {G R : Type*} [Group G]
    [TopologicalSpace G] [CommRing R] [TopologicalSpace R] [T2Space R]
    (h2 : IsLeftRegular (2 : R))
    {P₁ P₂ : SymplecticPseudorep G R}
    (hP₁ : IsSymplecticPseudorep P₁) (hP₂ : IsSymplecticPseudorep P₂)
    (hc₁ : IsContinuousSymplecticPseudorep P₁) (hc₂ : IsContinuousSymplecticPseudorep P₂)
    {D : Set G} (hD : Dense D)
    (htr : ∀ g ∈ D, P₁.tr g = P₂.tr g)
    (hsim : ∀ g ∈ D, (P₁.sim g : R) = (P₂.sim g : R)) :
    P₁ = P₂ ∧ (∀ g : G, P₁.charPoly g = P₂.charPoly g) := by
  have htr_all : P₁.tr = P₂.tr := Continuous.ext_on hD hc₁.1 hc₂.1 htr
  have hsim_val : (fun g : G ↦ (P₁.sim g : R)) = (fun g : G ↦ (P₂.sim g : R)) :=
    Continuous.ext_on hD hc₁.2.2 hc₂.2.2 hsim
  have hsim_all : P₁.sim = P₂.sim :=
    MonoidHom.ext fun g ↦ Units.ext (congrFun hsim_val g)
  have hEq : P₁ = P₂ :=
    TaylorPseudorepresentation.IsSymplecticPseudorep.eq_of_tr_eq_of_sim_eq
      h2 hP₁ hP₂ htr_all hsim_all
  exact ⟨hEq, fun g ↦ hEq ▸ rfl⟩

/-- **Taylor--Weissauer Uniqueness and Unramified Determinant Identity over Number-Field Rings of
Integers `𝓞 K`**: given a continuous `4`-dimensional symplectic pseudorepresentation
`P : SymplecticPseudorep G (𝓞 K)` with similitude `χ_cyc^{2m+2}` (hence determinant `χ_cyc^{4m+4}`)
matching unramified Kottwitz--Weissauer traces `A_π(q)` and exterior traces `B_π(q)` on a dense
Frobenius set `{Frob q | q ∈ S}`:
1. Any other continuous valid `P' : SymplecticPseudorep G (𝓞 K)` with the same Frobenius traces
   and similitude on `S` equals `P` identically (`P' = P`);
2. At every `q ∈ S`, `P.charPoly (Frob q) = spinorHeckePoly A_π B_π m q` with constant term
   (determinant) `q^{4m+4}` and degree-`4` reflection
   `spinorInvLFactor (A_π q) (B_π q) (q^{2m+2})`. -/
theorem weissauer_taylor_pseudorep_uniqueness_and_determinant {G K : Type*} [Group G]
    [TopologicalSpace G] [Field K] [NumberField K] [TopologicalSpace (𝓞 K)] [T2Space (𝓞 K)]
    {P : SymplecticPseudorep G (𝓞 K)} (hP : IsSymplecticPseudorep P)
    (hcP : IsContinuousSymplecticPseudorep P)
    (m : ℕ) (S : Set ℕ) (Frob : ℕ → G) (hDense : Dense (Frob '' S))
    (A_π B_π : ℕ → 𝓞 K)
    (hFrob_tr : ∀ q ∈ S, P.tr (Frob q) = A_π q)
    (hFrob_quad : ∀ q ∈ S, P.quad (Frob q) = B_π q)
    (hFrob_sim : ∀ q ∈ S, (P.sim (Frob q) : 𝓞 K) = (q : 𝓞 K) ^ (2 * m + 2)) :
    (∀ {P' : SymplecticPseudorep G (𝓞 K)}, IsSymplecticPseudorep P' →
      IsContinuousSymplecticPseudorep P' →
      (∀ q ∈ S, P'.tr (Frob q) = A_π q) →
      (∀ q ∈ S, (P'.sim (Frob q) : 𝓞 K) = (q : 𝓞 K) ^ (2 * m + 2)) → P' = P) ∧
    (∀ q ∈ S,
      P.charPoly (Frob q) = spinorHeckePoly A_π B_π m q ∧
      (P.charPoly (Frob q)).coeff 0 = (q : 𝓞 K) ^ (4 * m + 4) ∧
      (P.charPoly (Frob q)).reflect 4 =
        spinorInvLFactor (A_π q) (B_π q) ((q : 𝓞 K) ^ (2 * m + 2))) := by
  have h2 : IsLeftRegular (2 : 𝓞 K) := mul_right_injective₀ (by norm_num)
  refine ⟨fun {P'} hP' hcP' htr' hsim' ↦ ?_, fun q hqS ↦ ?_⟩
  · refine (symplecticPseudorep_eq_of_dense_frobenius_traces h2 hP' hP hcP' hcP hDense ?_ ?_).1
    · rintro _ ⟨q, hqS, rfl⟩
      rw [htr' q hqS, hFrob_tr q hqS]
    · rintro _ ⟨q, hqS, rfl⟩
      rw [hsim' q hqS, hFrob_sim q hqS]
  · have hpoly : P.charPoly (Frob q) = spinorHeckePoly A_π B_π m q := by
      rw [spinorHeckePoly_eq_similitude, siegelMotivicWeight_eq]
      ext k
      rw [coeff_spinorHeckePolySimilitude]
      rcases le_or_gt k 4 with hk | hk
      · interval_cases k
        · rw [P.coeff_charPoly_zero, hFrob_sim q hqS]; rfl
        · rw [P.coeff_charPoly_one, hFrob_sim q hqS, hFrob_tr q hqS]; rfl
        · rw [P.coeff_charPoly_two, hFrob_quad q hqS]; rfl
        · rw [P.coeff_charPoly_three, hFrob_tr q hqS]; rfl
        · rw [P.coeff_charPoly_four]; rfl
      · have hgt : (P.charPoly (Frob q)).natDegree < k := by
          rw [P.natDegree_charPoly]; exact hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        match k with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
    have hc0 : (P.charPoly (Frob q)).coeff 0 = (q : 𝓞 K) ^ (4 * m + 4) := by
      rw [P.coeff_charPoly_zero, hFrob_sim q hqS, ← pow_mul]
      congr 1; omega
    have hrefl : (P.charPoly (Frob q)).reflect 4 =
        spinorInvLFactor (A_π q) (B_π q) ((q : 𝓞 K) ^ (2 * m + 2)) := by
      rw [hpoly, spinorHeckePoly_eq_similitude, siegelMotivicWeight_eq,
        reflect_spinorHeckePolySimilitude]
    exact ⟨hpoly, hc0, hrefl⟩

/-- **Strict Non-CAP Exclusion at Regular Weight `(2m + 2, 3)`**: for every prime/integer `2 ≤ q`,
every `m : ℕ`, and every `M : Matrix (Fin 4) (Fin 4) ℂ` of Saito--Kurokawa CAP eigenvalue type
`{q^{m+2}, q^m, γ₁, γ₂}` with `γ₁ * γ₂ = q^{2m+2}` and `‖γ₁‖ = ‖γ₂‖ = q^{m+1}`:
1. `M.charpoly = saitoKurokawaPoly (γ₁ + γ₂) m q`;
2. `M` has an eigenvalue `q^{m+2}` with `‖(q : ℂ)^{m+2}‖ = q^{m+2} > q^{m+1}`, so `M` strictly
   violates weight-`(2m + 2)` Weil purity;
3. Whenever `M` is a symplectic similitude with `μ = q^{2m+2}`, `M` fails
   `IsQuarticWeilPure (RingHom.id ℂ) m q M.trace (exteriorTrace2 M)`;
4. Whenever `γ₁ + γ₂ = 0` (e.g. `γ₁ = q^{m+1} i, γ₂ = -q^{m+1} i`) and `4 ≤ q`, the trace even
   violates the Ramanujan bound: `4 * q^{m+1} < ‖M.trace‖`. -/
theorem saitoKurokawa_cap_nonPurity_exclusion {M : Matrix (Fin 4) (Fin 4) ℂ}
    {m q : ℕ} (hq : 2 ≤ q) {γ₁ γ₂ : ℂ}
    (hγmul : γ₁ * γ₂ = (q : ℂ) ^ (2 * m + 2))
    (hchar : M.charpoly = (X - C ((q : ℂ) ^ (m + 2))) * (X - C ((q : ℂ) ^ m)) *
      (X - C γ₁) * (X - C γ₂)) :
    M.charpoly = saitoKurokawaPoly (γ₁ + γ₂) m q ∧
      M.charpoly.IsRoot ((q : ℂ) ^ (m + 2)) ∧
      (q : ℝ) ^ (m + 1) < ‖(q : ℂ) ^ (m + 2)‖ ∧
      M.trace = (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + γ₁ + γ₂ ∧
      (SpinorHeckeQuartic.IsSymplecticSimilitude4 M ((q : ℂ) ^ (2 * m + 2)) →
        ¬ IsQuarticWeilPure (RingHom.id ℂ) m q M.trace (exteriorTrace2 M)) ∧
      (γ₁ + γ₂ = 0 → 4 ≤ q → 4 * (q : ℝ) ^ (m + 1) < ‖M.trace‖) := by
  have hquad_fac : (X - C γ₁) * (X - C γ₂) =
      X ^ 2 - C (γ₁ + γ₂) * X + C ((q : ℂ) ^ siegelMotivicWeight m) := by
    rw [siegelMotivicWeight_eq, ← hγmul]
    simp only [map_add, map_mul]
    ring
  have hsk : M.charpoly = saitoKurokawaPoly (γ₁ + γ₂) m q := by
    rw [saitoKurokawaPoly_eq_mul, ← hquad_fac, hchar]
    ring
  have hroot : M.charpoly.IsRoot ((q : ℂ) ^ (m + 2)) := by
    rw [Polynomial.IsRoot.def, hchar]
    simp
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hnorm_gt : (q : ℝ) ^ (m + 1) < ‖(q : ℂ) ^ (m + 2)‖ := by
    rw [norm_pow, Complex.norm_natCast]
    exact pow_lt_pow_right₀ hq1 (by omega)
  have htr : M.trace = (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + γ₁ + γ₂ := by
    have ht := Matrix.trace_eq_neg_charpoly_coeff M
    simp only [Fintype.card_fin, show (4 - 1 : ℕ) = 3 from rfl] at ht
    have hc3 : M.charpoly.coeff 3 = -((q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + γ₁ + γ₂) := by
      rw [hsk]
      change (spinorHeckePolySimilitude ((γ₁ + γ₂) + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m) _ _).coeff 3
        = _
      rw [coeff_spinorHeckePolySimilitude]
      change -((γ₁ + γ₂) + (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m) = _
      ring
    rw [hc3, neg_neg] at ht
    exact ht
  refine ⟨hsk, hroot, hnorm_gt, htr, fun hsymp hpure ↦ ?_, fun hγ0 hq4 ↦ ?_⟩
  · have hMchar : (spinorHeckePolySimilitude M.trace (exteriorTrace2 M)
        ((q : ℂ) ^ siegelMotivicWeight m)).map (RingHom.id ℂ) = M.charpoly := by
      rw [Polynomial.map_id, siegelMotivicWeight_eq,
        ← SpinorHeckeQuartic.charpoly_of_isSymplecticSimilitude4 hsymp]
    have heq := hpure ((q : ℂ) ^ (m + 2)) (hMchar.symm ▸ hroot)
    linarith
  · have htr0 : M.trace = ((q ^ (m + 2) + q ^ m : ℕ) : ℂ) := by
      rw [htr, show (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + γ₁ + γ₂ =
        (q : ℂ) ^ (m + 2) + (q : ℂ) ^ m + (γ₁ + γ₂) by ring, hγ0, add_zero]
      push_cast; rfl
    rw [htr0, Complex.norm_natCast]
    push_cast
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by linarith) m
    have hq4R : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hpow2 : (q : ℝ) ^ (m + 2) = (q : ℝ) ^ m * (q : ℝ) ^ 2 := by rw [pow_add]
    have hpow1 : (q : ℝ) ^ (m + 1) = (q : ℝ) ^ m * (q : ℝ) := by rw [pow_succ]
    rw [hpow2, hpow1]
    have hquad : (0 : ℝ) ≤ (q : ℝ) ^ m * ((q : ℝ) * ((q : ℝ) - 4)) :=
      mul_nonneg hq_pos.le (mul_nonneg (by linarith) (by linarith))
    linarith

end TaylorWeissauerGalois

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
