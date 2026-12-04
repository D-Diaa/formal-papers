/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.RegularSemisimpleProjector
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.TraceZeroPairing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Lie Algebra $\mathfrak{sp}_4$, Trace Pairing, and Split Regular Semisimple Tori

Develops the linear-algebraic and Lie-theoretic foundations for $\mathrm{Sp}_4 \le \mathrm{GSp}_4$
and the $10$-dimensional symplectic Lie algebra $\mathfrak{sp}_4$ with respect to the standard
block symplectic form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Standard Symplectic Form, Groups $\mathrm{Sp}_4 \le \mathrm{GSp}_4$, and $10$-Dimensional Lie
   Algebra $\mathfrak{sp}_4$**: defines `gsp4BigImgStdJ`, `gsp4BigImgSp4Subgroup` (coinciding
   with `TauCeti.GLSymplecticFin 2`), `gsp4BigImgGsp4Subgroup` with constructive similitude
   character `gsp4BigImgSimilitudeHom` and odd-similitude conjugation `gsp4BigImgOddConjMat`, and
   the symplectic Lie algebra `gsp4BigImgSp4Lie`, establishing `Module.finrank k (sp4Lie k) = 10`,
   trace-zero containment `sp4Lie k ≤ sl_4(k)`, Lie-bracket and $\mathrm{GSp}_4$-conjugation
   closure, and the trace-preserving symplectic Lie projection `gsp4BigImgSp4LieProj`.
2. **Trace Pairing Non-Degeneracy**: defines `gsp4BigImgTracePairing` (`(X, Y) ↦ tr(X Y)`),
   proves symmetry, $\mathrm{GSp}_4$-invariance, the exact non-degeneracy criterion
   `(gsp4BigImgTracePairing k).Nondegenerate ↔ (2 : k) ≠ 0`, and all characteristic guards
   (`2, 3, 4, 5, 6, 7 ≠ 0`) for primes $\ell \ge 11$.
3. **Regular Semisimple Symplectic Tori and Cartan Centralizer**: constructs diagonal symplectic
   tori `gsp4BigImgTorusMat a b = diag(a, b, a⁻¹, b⁻¹)`, proves existence of regular semisimple
   elements with $4$ pairwise distinct eigenvalues both from `5 ≤ |kˣ|` and explicitly via
   `(a, b) = (2, 3)` for every field of characteristic $\ell \ge 11$, and proves that the
   centralizer in $\mathfrak{sp}_4(k)$ equals the $2$-dimensional Cartan subalgebra
   `gsp4BigImgCartanSubalg`.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  **129**, Springer, 1991.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, Astérisque
  **302** (2005), 177--290.
-/

public section

open Matrix
open NumberTheory.ModularityLifting
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Standard Symplectic Form, $\mathrm{Sp}_4 \le \mathrm{GSp}_4$, and $\mathfrak{sp}_4$ -/

section StandardSymplecticForm

/-- The standard block $4 \times 4$ symplectic form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0
\end{pmatrix}$ over any commutative ring `R`. -/
@[expose]
def gsp4BigImgStdJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- Explicit matrix formula for `gsp4BigImgStdJ R`. -/
theorem gsp4BigImg_stdJ_eq (R : Type*) [CommRing R] :
    gsp4BigImgStdJ R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] := rfl

/-- `gsp4BigImgStdJ R` equals the negation of `TauCeti.JFin 2 R`. -/
theorem gsp4BigImg_stdJ_eq_neg_JFin (R : Type*) [CommRing R] :
    gsp4BigImgStdJ R = -TauCeti.JFin 2 R := by
  rw [TauCeti.JFin_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gsp4BigImgStdJ]

/-- Skew-symmetry $J^{\mathsf{T}} = -J$ of `gsp4BigImgStdJ R`. -/
@[simp]
theorem gsp4BigImg_stdJ_transpose (R : Type*) [CommRing R] :
    (gsp4BigImgStdJ R)ᵀ = -gsp4BigImgStdJ R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gsp4BigImgStdJ]

/-- Involution identity $J^2 = -I_4$ of `gsp4BigImgStdJ R`. -/
@[simp]
theorem gsp4BigImg_stdJ_mul_self (R : Type*) [CommRing R] :
    gsp4BigImgStdJ R * gsp4BigImgStdJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gsp4BigImgStdJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- Determinant identity $\det J = 1$ for `gsp4BigImgStdJ R`. -/
@[simp]
theorem gsp4BigImg_stdJ_det (R : Type*) [CommRing R] :
    (gsp4BigImgStdJ R).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [gsp4BigImgStdJ, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove]

/-- The standard symplectic form $J$ packaged as an invertible matrix in $\mathrm{GL}_4(R)$ with
two-sided inverse $-J$. -/
@[expose]
def gsp4BigImgStdJGL (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 4) R where
  val := gsp4BigImgStdJ R
  inv := -gsp4BigImgStdJ R
  val_inv := by rw [Matrix.mul_neg, gsp4BigImg_stdJ_mul_self, neg_neg]
  inv_val := by rw [Matrix.neg_mul, gsp4BigImg_stdJ_mul_self, neg_neg]

@[simp]
theorem gsp4BigImg_stdJGL_val (R : Type*) [CommRing R] :
    (gsp4BigImgStdJGL R).1 = gsp4BigImgStdJ R := rfl

private lemma gsp4BigImg_similitude_mul {R : Type*} [CommRing R]
    {A B : Matrix (Fin 4) (Fin 4) R} {μ ν : R}
    (hA : Aᵀ * gsp4BigImgStdJ R * A = μ • gsp4BigImgStdJ R)
    (hB : Bᵀ * gsp4BigImgStdJ R * B = ν • gsp4BigImgStdJ R) :
    (A * B)ᵀ * gsp4BigImgStdJ R * (A * B) = (μ * ν) • gsp4BigImgStdJ R := by
  calc
    (A * B)ᵀ * gsp4BigImgStdJ R * (A * B)
        = Bᵀ * (Aᵀ * gsp4BigImgStdJ R * A) * B := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Bᵀ * (μ • gsp4BigImgStdJ R) * B := by rw [hA]
    _ = μ • (Bᵀ * gsp4BigImgStdJ R * B) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ * ν) • gsp4BigImgStdJ R := by rw [hB, smul_smul]

private lemma gsp4BigImg_similitude_inv {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) (ν : Rˣ)
    (hg : g.1ᵀ * gsp4BigImgStdJ R * g.1 = (ν : R) • gsp4BigImgStdJ R) :
    (g⁻¹).1ᵀ * gsp4BigImgStdJ R * (g⁻¹).1 = ((ν⁻¹ : Rˣ) : R) • gsp4BigImgStdJ R := by
  have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel g)
  have h2 : (g⁻¹).1ᵀ * g.1ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc
    (g⁻¹).1ᵀ * gsp4BigImgStdJ R * (g⁻¹).1
        = ((ν⁻¹ : Rˣ) : R) • ((g⁻¹).1ᵀ * ((ν : R) • gsp4BigImgStdJ R) * (g⁻¹).1) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
    _ = ((ν⁻¹ : Rˣ) : R) • ((g⁻¹).1ᵀ * (g.1ᵀ * gsp4BigImgStdJ R * g.1) * (g⁻¹).1) := by
          rw [hg]
    _ = ((ν⁻¹ : Rˣ) : R) • (((g⁻¹).1ᵀ * g.1ᵀ) * gsp4BigImgStdJ R * (g.1 * (g⁻¹).1)) := by
          simp only [Matrix.mul_assoc]
    _ = ((ν⁻¹ : Rˣ) : R) • gsp4BigImgStdJ R := by
          rw [h2, h1, Matrix.one_mul, Matrix.mul_one]

/-- The symplectic group $\mathrm{Sp}_4(R) \le \mathrm{GL}_4(R)$ preserving `gsp4BigImgStdJ R`. -/
@[expose]
def gsp4BigImgSp4Subgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) R) where
  carrier := {g | g.1ᵀ * gsp4BigImgStdJ R * g.1 = gsp4BigImgStdJ R}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1)ᵀ * gsp4BigImgStdJ R * (a.1 * b.1) = gsp4BigImgStdJ R
    have ha0 : a.1ᵀ * gsp4BigImgStdJ R * a.1 = (1 : R) • gsp4BigImgStdJ R := by
      rw [one_smul]; exact ha
    have hb0 : b.1ᵀ * gsp4BigImgStdJ R * b.1 = (1 : R) • gsp4BigImgStdJ R := by
      rw [one_smul]; exact hb
    have h := gsp4BigImg_similitude_mul ha0 hb0
    simpa only [mul_one, one_smul] using h
  inv_mem' {g} hg := by
    change (g⁻¹).1ᵀ * gsp4BigImgStdJ R * (g⁻¹).1 = gsp4BigImgStdJ R
    have hg0 : g.1ᵀ * gsp4BigImgStdJ R * g.1 = gsp4BigImgStdJ R := hg
    have h := gsp4BigImg_similitude_inv g (1 : Rˣ) (by rwa [Units.val_one, one_smul])
    simpa only [inv_one, Units.val_one, one_smul] using h

/-- Membership characterization of `gsp4BigImgSp4Subgroup R`. -/
@[simp]
theorem gsp4BigImg_mem_sp4Subgroup_iff {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin 4) R} :
    g ∈ gsp4BigImgSp4Subgroup R ↔ g.1ᵀ * gsp4BigImgStdJ R * g.1 = gsp4BigImgStdJ R := Iff.rfl

/-- `gsp4BigImgSp4Subgroup R` coincides exactly with `TauCeti.GLSymplecticFin 2 R`. -/
theorem gsp4BigImg_sp4Subgroup_eq_GLSymplecticFin (R : Type*) [CommRing R] :
    gsp4BigImgSp4Subgroup R = TauCeti.GLSymplecticFin 2 R := by
  ext g
  rw [gsp4BigImg_mem_sp4Subgroup_iff, TauCeti.GLSymplecticFin.mem_iff',
    gsp4BigImg_stdJ_eq_neg_JFin]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The standard symplectic form $J$ itself belongs to $\mathrm{Sp}_4(R)$. -/
theorem gsp4BigImg_stdJGL_mem_sp4Subgroup (R : Type*) [CommRing R] :
    gsp4BigImgStdJGL R ∈ gsp4BigImgSp4Subgroup R := by
  rw [gsp4BigImg_mem_sp4Subgroup_iff, gsp4BigImg_stdJGL_val, gsp4BigImg_stdJ_transpose,
    Matrix.neg_mul, gsp4BigImg_stdJ_mul_self, neg_neg, Matrix.one_mul]

/-- The general symplectic group $\mathrm{GSp}_4(R) \le \mathrm{GL}_4(R)$ preserving
`gsp4BigImgStdJ R` up to a unit similitude multiplier $\nu \in R^\times$. -/
@[expose]
def gsp4BigImgGsp4Subgroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) R) where
  carrier := {g | ∃ ν : Rˣ, g.1ᵀ * gsp4BigImgStdJ R * g.1 = (ν : R) • gsp4BigImgStdJ R}
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨μ, hμ⟩ ⟨ν, hν⟩
    exact ⟨μ * ν, gsp4BigImg_similitude_mul hμ hν⟩
  inv_mem' {g} := by
    rintro ⟨ν, hν⟩
    exact ⟨ν⁻¹, gsp4BigImg_similitude_inv g ν hν⟩

/-- Membership characterization of `gsp4BigImgGsp4Subgroup R`. -/
theorem gsp4BigImg_mem_gsp4Subgroup_iff {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin 4) R} :
    g ∈ gsp4BigImgGsp4Subgroup R ↔
      ∃ ν : Rˣ, g.1ᵀ * gsp4BigImgStdJ R * g.1 = (ν : R) • gsp4BigImgStdJ R := Iff.rfl

/-- Inclusion $\mathrm{Sp}_4(R) \le \mathrm{GSp}_4(R)$. -/
theorem gsp4BigImg_sp4Subgroup_le_gsp4 (R : Type*) [CommRing R] :
    gsp4BigImgSp4Subgroup R ≤ gsp4BigImgGsp4Subgroup R :=
  fun _ hg ↦ ⟨1, by simpa using hg⟩

/-- Constructive similitude readout `(gᵀ J g)_{0,2}` on $4 \times 4$ matrices. -/
@[expose]
def gsp4BigImgSimilitudeVal {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  (Mᵀ * gsp4BigImgStdJ R * M) 0 2

/-- Whenever $M^{\mathsf{T}} J M = \nu J$, `gsp4BigImgSimilitudeVal M = ν`. -/
theorem gsp4BigImg_similitudeVal_eq {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R} {ν : R}
    (hM : Mᵀ * gsp4BigImgStdJ R * M = ν • gsp4BigImgStdJ R) :
    gsp4BigImgSimilitudeVal M = ν := by
  have h02 := congrFun (congrFun hM 0) 2
  have hj02 : gsp4BigImgStdJ R 0 2 = 1 := rfl
  rw [gsp4BigImgSimilitudeVal, h02, Matrix.smul_apply, smul_eq_mul, hj02, mul_one]

/-- Constructive similitude character $\nu : \mathrm{GSp}_4(R) \to R^\times$. -/
@[expose]
def gsp4BigImgSimilitudeHom (R : Type*) [CommRing R] : gsp4BigImgGsp4Subgroup R →* Rˣ where
  toFun g :=
    { val := gsp4BigImgSimilitudeVal g.1.1
      inv := gsp4BigImgSimilitudeVal (g.1⁻¹).1
      val_inv := by
        rcases g.2 with ⟨ν, hν⟩
        rw [gsp4BigImg_similitudeVal_eq hν,
          gsp4BigImg_similitudeVal_eq (gsp4BigImg_similitude_inv g.1 ν hν)]
        exact Units.mul_inv ν
      inv_val := by
        rcases g.2 with ⟨ν, hν⟩
        rw [gsp4BigImg_similitudeVal_eq hν,
          gsp4BigImg_similitudeVal_eq (gsp4BigImg_similitude_inv g.1 ν hν)]
        exact Units.inv_mul ν }
  map_one' := Units.ext (gsp4BigImg_similitudeVal_eq (ν := 1) (by simp))
  map_mul' a b := Units.ext <| by
    rcases a.2 with ⟨μ, hμ⟩
    rcases b.2 with ⟨ν, hν⟩
    change gsp4BigImgSimilitudeVal (a.1.1 * b.1.1) =
      gsp4BigImgSimilitudeVal a.1.1 * gsp4BigImgSimilitudeVal b.1.1
    rw [gsp4BigImg_similitudeVal_eq (gsp4BigImg_similitude_mul hμ hν),
      gsp4BigImg_similitudeVal_eq hμ, gsp4BigImg_similitudeVal_eq hν]

/-- Every element of $\mathrm{GSp}_4(R)$ satisfies $g^{\mathsf{T}} J g = \nu(g) J$. -/
theorem gsp4BigImg_similitude_apply {R : Type*} [CommRing R] (g : gsp4BigImgGsp4Subgroup R) :
    g.1.1ᵀ * gsp4BigImgStdJ R * g.1.1 =
      (gsp4BigImgSimilitudeHom R g : R) • gsp4BigImgStdJ R := by
  rcases g.2 with ⟨ν, hν⟩
  have hval : (gsp4BigImgSimilitudeHom R g : R) = (ν : R) := gsp4BigImg_similitudeVal_eq hν
  rwa [hval]

/-- The kernel of `gsp4BigImgSimilitudeHom R` consists exactly of $\mathrm{Sp}_4(R)$. -/
theorem gsp4BigImg_mem_ker_similitudeHom_iff {R : Type*} [CommRing R]
    (g : gsp4BigImgGsp4Subgroup R) :
    g ∈ (gsp4BigImgSimilitudeHom R).ker ↔ g.1 ∈ gsp4BigImgSp4Subgroup R := by
  rw [MonoidHom.mem_ker, gsp4BigImg_mem_sp4Subgroup_iff]
  refine ⟨fun h1 ↦ ?_, fun hsp ↦ Units.ext (gsp4BigImg_similitudeVal_eq (by simpa using hsp))⟩
  have h := gsp4BigImg_similitude_apply g
  rwa [h1, Units.val_one, one_smul] at h

/-- Canonical odd-similitude complex conjugation matrix $c = \mathrm{diag}(1, 1, -1, -1) \in
\mathrm{GSp}_4(R)$ satisfying $c^2 = 1$ and $\nu(c) = -1$. -/
@[expose]
def gsp4BigImgOddConjMat (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 4) R where
  val := Matrix.diagonal ![1, 1, -1, -1]
  inv := Matrix.diagonal ![1, 1, -1, -1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp

/-- `gsp4BigImgOddConjMat R` belongs to $\mathrm{GSp}_4(R)$ with similitude $-1$ and order $2$. -/
theorem gsp4BigImg_oddConjMat_mem_and_similitude (R : Type*) [CommRing R] :
    gsp4BigImgOddConjMat R ∈ gsp4BigImgGsp4Subgroup R ∧
      (gsp4BigImgOddConjMat R) ^ 2 = 1 ∧
      gsp4BigImgSimilitudeVal (gsp4BigImgOddConjMat R).1 = -1 := by
  have hsim : (gsp4BigImgOddConjMat R).1ᵀ * gsp4BigImgStdJ R * (gsp4BigImgOddConjMat R).1 =
      (-1 : R) • gsp4BigImgStdJ R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gsp4BigImgOddConjMat, gsp4BigImgStdJ, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨⟨-1, by simpa using hsim⟩, ?_, gsp4BigImg_similitudeVal_eq hsim⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
  exact (gsp4BigImgOddConjMat R).val_inv

/-- The $10$-dimensional symplectic Lie algebra
$\mathfrak{sp}_4(R) = \{X \in M_4(R) \mid X^{\mathsf{T}} J + J X = 0\}$. -/
@[expose]
def gsp4BigImgSp4Lie (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 4) (Fin 4) R) where
  carrier := {X | Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * (X + Y) = 0
    have hX' : Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0 := hX
    have hY' : Yᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * Y = 0 := hY
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      (Xᵀ * gsp4BigImgStdJ R + Yᵀ * gsp4BigImgStdJ R) +
          (gsp4BigImgStdJ R * X + gsp4BigImgStdJ R * Y)
          = (Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X) +
              (Yᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * Y) := by abel
      _ = 0 := by rw [hX', hY', add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * (c • X) = 0
    have hX' : Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0 := hX
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX', smul_zero]

private lemma gsp4BigImg_sp4Lie_rel_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X) i j =
      (match j with | 0 => -X 2 i | 1 => -X 3 i | 2 => X 0 i | 3 => X 1 i) +
      (match i with | 0 => X 2 j | 1 => X 3 j | 2 => -X 0 j | 3 => -X 1 j) := by
  fin_cases i <;> fin_cases j <;>
    simp [gsp4BigImgStdJ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- Entrywise block characterization of $\mathfrak{sp}_4(R)$: $X = \begin{pmatrix} A & B \\ C & D
\end{pmatrix} \in \mathfrak{sp}_4(R)$ iff $D = -A^{\mathsf{T}}$, $B^{\mathsf{T}} = B$, and
$C^{\mathsf{T}} = C$. -/
theorem gsp4BigImg_mem_sp4Lie_iff {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R} :
    X ∈ gsp4BigImgSp4Lie R ↔
      X 2 2 = -X 0 0 ∧ X 2 3 = -X 1 0 ∧ X 3 2 = -X 0 1 ∧ X 3 3 = -X 1 1 ∧
      X 0 3 = X 1 2 ∧ X 2 1 = X 3 0 := by
  change Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0 ↔ _
  refine ⟨fun h ↦ ?_, fun ⟨h22, h23, h32, h33, h03, h21⟩ ↦ ?_⟩
  · have hAt : ∀ i j : Fin 4, (Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X) i j = 0 :=
      fun i j ↦ congrFun (congrFun h i) j
    have e20 := hAt 2 0; rw [gsp4BigImg_sp4Lie_rel_apply] at e20
    have e30 := hAt 3 0; rw [gsp4BigImg_sp4Lie_rel_apply] at e30
    have e21 := hAt 2 1; rw [gsp4BigImg_sp4Lie_rel_apply] at e21
    have e31 := hAt 3 1; rw [gsp4BigImg_sp4Lie_rel_apply] at e31
    have e01 := hAt 0 1; rw [gsp4BigImg_sp4Lie_rel_apply] at e01
    have e23 := hAt 2 3; rw [gsp4BigImg_sp4Lie_rel_apply] at e23
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact eq_neg_of_add_eq_zero_left (by linear_combination -e20)
    · exact eq_neg_of_add_eq_zero_left (by linear_combination -e30)
    · exact eq_neg_of_add_eq_zero_left (by linear_combination -e21)
    · exact eq_neg_of_add_eq_zero_left (by linear_combination -e31)
    · linear_combination -e23
    · linear_combination e01
  · ext i j
    rw [gsp4BigImg_sp4Lie_rel_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h22, h23, h32, h33, h03, h21] <;> ring

/-- Explicit $R$-linear coordinate isomorphism $\mathfrak{sp}_4(R) \simeq_R R^{10}$ extracting
`(a₀₀, a₀₁, a₁₀, a₁₁, b₀₀, b₀₁, b₁₁, c₀₀, c₀₁, c₁₁)`. -/
@[expose]
def gsp4BigImgSp4LieEquivFin10 (R : Type*) [CommRing R] :
    gsp4BigImgSp4Lie R ≃ₗ[R] (Fin 10 → R) where
  toFun X :=
    ![X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1, X.1 0 2, X.1 0 3, X.1 1 3, X.1 2 0, X.1 2 1, X.1 3 1]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun v :=
    ⟨!![v 0, v 1, v 4, v 5;
        v 2, v 3, v 5, v 6;
        v 7, v 8, -v 0, -v 2;
        v 8, v 9, -v 1, -v 3],
      gsp4BigImg_mem_sp4Lie_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨h22, h23, h32, h33, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.2
    fin_cases i <;> fin_cases j <;> simp [h22, h23, h32, h33, h03, h21]
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl

/-- Over every field `k`, the symplectic Lie algebra `gsp4BigImgSp4Lie k` has exact dimension `10`.
-/
theorem gsp4BigImg_finrank_sp4Lie (k : Type*) [Field k] :
    Module.finrank k (gsp4BigImgSp4Lie k) = 10 := by
  rw [(gsp4BigImgSp4LieEquivFin10 k).finrank_eq, Module.finrank_fin_fun]

/-- Every matrix in `gsp4BigImgSp4Lie R` has trace zero over any commutative ring `R`. -/
theorem gsp4BigImg_trace_eq_zero {R : Type*} [CommRing R] {X : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ gsp4BigImgSp4Lie R) : X.trace = 0 := by
  obtain ⟨h22, _, _, h33, _, _⟩ := gsp4BigImg_mem_sp4Lie_iff.mp hX
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, h22, h33]
  ring

/-- Containment $\mathfrak{sp}_4(k) \le \mathfrak{sl}_4(k)$ inside `TraceZeroPairing`. -/
theorem gsp4BigImg_sp4Lie_le_traceZero (k : Type*) [Field k] :
    gsp4BigImgSp4Lie k ≤ TraceZeroPairing.traceZeroSubmodule k 4 :=
  fun _ hX ↦ gsp4BigImg_trace_eq_zero hX

/-- Closure of `gsp4BigImgSp4Lie R` under the Lie commutator $[X, Y] = XY - YX$. -/
theorem gsp4BigImg_lieBracket_mem {R : Type*} [CommRing R] {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ gsp4BigImgSp4Lie R) (hY : Y ∈ gsp4BigImgSp4Lie R) :
    X * Y - Y * X ∈ gsp4BigImgSp4Lie R := by
  change (X * Y - Y * X)ᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * (X * Y - Y * X) = 0
  have hX' : Xᵀ * gsp4BigImgStdJ R = -(gsp4BigImgStdJ R * X) := eq_neg_of_add_eq_zero_left hX
  have hY' : Yᵀ * gsp4BigImgStdJ R = -(gsp4BigImgStdJ R * Y) := eq_neg_of_add_eq_zero_left hY
  have hXY : (X * Y)ᵀ * gsp4BigImgStdJ R = gsp4BigImgStdJ R * Y * X := by
    calc
      (X * Y)ᵀ * gsp4BigImgStdJ R = Yᵀ * (Xᵀ * gsp4BigImgStdJ R) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Yᵀ * gsp4BigImgStdJ R * X) := by
        rw [hX', Matrix.mul_neg, Matrix.mul_assoc]
      _ = gsp4BigImgStdJ R * Y * X := by
        rw [hY', Matrix.neg_mul, neg_neg]
  have hYX : (Y * X)ᵀ * gsp4BigImgStdJ R = gsp4BigImgStdJ R * X * Y := by
    calc
      (Y * X)ᵀ * gsp4BigImgStdJ R = Xᵀ * (Yᵀ * gsp4BigImgStdJ R) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Xᵀ * gsp4BigImgStdJ R * Y) := by
        rw [hY', Matrix.mul_neg, Matrix.mul_assoc]
      _ = gsp4BigImgStdJ R * X * Y := by
        rw [hX', Matrix.neg_mul, neg_neg]
  rw [Matrix.transpose_sub, Matrix.sub_mul, hXY, hYX, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- Conjugation by any $g \in \mathrm{GSp}_4(R)$ preserves `gsp4BigImgSp4Lie R`. -/
theorem gsp4BigImg_conj_mem_sp4Lie {R : Type*} [CommRing R] (g : gsp4BigImgGsp4Subgroup R)
    {X : Matrix (Fin 4) (Fin 4) R} (hX : X ∈ gsp4BigImgSp4Lie R) :
    g.1.1 * X * (g.1⁻¹).1 ∈ gsp4BigImgSp4Lie R := by
  let ν : Rˣ := gsp4BigImgSimilitudeHom R g
  have hsim : g.1.1ᵀ * gsp4BigImgStdJ R * g.1.1 = (ν : R) • gsp4BigImgStdJ R :=
    gsp4BigImg_similitude_apply g
  have hgg : g.1.1 * (g.1⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel g.1)
  have hgT : (g.1⁻¹).1ᵀ * g.1.1ᵀ = 1 := by rw [← Matrix.transpose_mul, hgg, Matrix.transpose_one]
  have hJg : gsp4BigImgStdJ R * g.1.1 = (ν : R) • ((g.1⁻¹).1ᵀ * gsp4BigImgStdJ R) := by
    calc
      gsp4BigImgStdJ R * g.1.1 = (g.1⁻¹).1ᵀ * (g.1.1ᵀ * gsp4BigImgStdJ R * g.1.1) := by
        simp only [← Matrix.mul_assoc, hgT, Matrix.one_mul]
      _ = (ν : R) • ((g.1⁻¹).1ᵀ * gsp4BigImgStdJ R) := by rw [hsim, Matrix.mul_smul]
  have hJTg : g.1.1ᵀ * gsp4BigImgStdJ R = (ν : R) • (gsp4BigImgStdJ R * (g.1⁻¹).1) := by
    calc
      g.1.1ᵀ * gsp4BigImgStdJ R = (g.1.1ᵀ * gsp4BigImgStdJ R * g.1.1) * (g.1⁻¹).1 := by
        simp only [Matrix.mul_assoc, hgg, Matrix.mul_one]
      _ = (ν : R) • (gsp4BigImgStdJ R * (g.1⁻¹).1) := by rw [hsim, Matrix.smul_mul]
  change (g.1.1 * X * (g.1⁻¹).1)ᵀ * gsp4BigImgStdJ R +
      gsp4BigImgStdJ R * (g.1.1 * X * (g.1⁻¹).1) = 0
  have hXeq : Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X = 0 := hX
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  have ht1 : (g.1⁻¹).1ᵀ * (Xᵀ * g.1.1ᵀ) * gsp4BigImgStdJ R =
      (ν : R) • ((g.1⁻¹).1ᵀ * (Xᵀ * gsp4BigImgStdJ R) * (g.1⁻¹).1) := by
    simp only [Matrix.mul_assoc, hJTg, Matrix.mul_smul]
  have ht2 : gsp4BigImgStdJ R * (g.1.1 * X * (g.1⁻¹).1) =
      (ν : R) • ((g.1⁻¹).1ᵀ * (gsp4BigImgStdJ R * X) * (g.1⁻¹).1) := by
    calc
      gsp4BigImgStdJ R * (g.1.1 * X * (g.1⁻¹).1)
          = (gsp4BigImgStdJ R * g.1.1) * X * (g.1⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = (ν : R) • ((g.1⁻¹).1ᵀ * (gsp4BigImgStdJ R * X) * (g.1⁻¹).1) := by
        rw [hJg]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
  rw [ht1, ht2, ← smul_add,
    show (g.1⁻¹).1ᵀ * (Xᵀ * gsp4BigImgStdJ R) * (g.1⁻¹).1 +
        (g.1⁻¹).1ᵀ * (gsp4BigImgStdJ R * X) * (g.1⁻¹).1 =
      (g.1⁻¹).1ᵀ * (Xᵀ * gsp4BigImgStdJ R + gsp4BigImgStdJ R * X) * (g.1⁻¹).1 by
      rw [Matrix.mul_add, Matrix.add_mul],
    hXeq, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- Trace-preserving symplectic Lie projection $A \mapsto \frac{1}{2}(A + J A^{\mathsf{T}} J)$
from $M_4(k)$ onto `gsp4BigImgSp4Lie k`. -/
@[expose]
noncomputable def gsp4BigImgSp4LieProj (k : Type*) [Field k] :
    Matrix (Fin 4) (Fin 4) k →ₗ[k] gsp4BigImgSp4Lie k where
  toFun A :=
    ⟨(2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k), by
      change ((2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k))ᵀ *
          gsp4BigImgStdJ k +
        gsp4BigImgStdJ k * ((2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k)) = 0
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      have hinner :
          (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k)ᵀ * gsp4BigImgStdJ k +
            gsp4BigImgStdJ k * (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k) = 0 := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, gsp4BigImg_stdJ_transpose, Matrix.add_mul, Matrix.mul_add]
        have h1 : (-gsp4BigImgStdJ k * (A * -gsp4BigImgStdJ k)) * gsp4BigImgStdJ k =
            -(gsp4BigImgStdJ k * A) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
            gsp4BigImg_stdJ_mul_self, Matrix.mul_one]
        have h2 : gsp4BigImgStdJ k * (gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k) =
            -(Aᵀ * gsp4BigImgStdJ k) := by
          simp only [← Matrix.mul_assoc, gsp4BigImg_stdJ_mul_self, Matrix.neg_mul, Matrix.one_mul]
        rw [h1, h2]
        abel
      rw [hinner, smul_zero]⟩
  map_add' A B := Subtype.ext <| by
    change (2 : k)⁻¹ • ((A + B) + gsp4BigImgStdJ k * (A + B)ᵀ * gsp4BigImgStdJ k) =
      (2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k) +
        (2 : k)⁻¹ • (B + gsp4BigImgStdJ k * Bᵀ * gsp4BigImgStdJ k)
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1
    abel
  map_smul' c A := Subtype.ext <| by
    change (2 : k)⁻¹ • (c • A + gsp4BigImgStdJ k * (c • A)ᵀ * gsp4BigImgStdJ k) =
      c • ((2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

/-- For `(2 : k) ≠ 0`, `gsp4BigImgSp4LieProj k` fixes every $X \in \mathfrak{sp}_4(k)$ and
preserves $\mathrm{tr}(X \cdot \pi_{\mathfrak{sp}_4}(A)) = \mathrm{tr}(X A)$. -/
theorem gsp4BigImg_sp4LieProj_self_and_trace {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (X : gsp4BigImgSp4Lie k) (A : Matrix (Fin 4) (Fin 4) k) :
    gsp4BigImgSp4LieProj k X.1 = X ∧
      (X.1 * (gsp4BigImgSp4LieProj k A).1).trace = (X.1 * A).trace := by
  have hXeq : X.1ᵀ * gsp4BigImgStdJ k + gsp4BigImgStdJ k * X.1 = 0 := X.2
  have hJX : gsp4BigImgStdJ k * X.1ᵀ * gsp4BigImgStdJ k = X.1 := by
    have hXTJ : X.1ᵀ * gsp4BigImgStdJ k = -(gsp4BigImgStdJ k * X.1) :=
      eq_neg_of_add_eq_zero_left hXeq
    calc
      gsp4BigImgStdJ k * X.1ᵀ * gsp4BigImgStdJ k
          = gsp4BigImgStdJ k * (X.1ᵀ * gsp4BigImgStdJ k) := Matrix.mul_assoc _ _ _
      _ = gsp4BigImgStdJ k * -(gsp4BigImgStdJ k * X.1) := by rw [hXTJ]
      _ = -(gsp4BigImgStdJ k * gsp4BigImgStdJ k * X.1) := by
        simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = X.1 := by rw [gsp4BigImg_stdJ_mul_self, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have hJXA : gsp4BigImgStdJ k * X.1 * gsp4BigImgStdJ k = X.1ᵀ := by
    have h := congrArg Matrix.transpose hJX
    rw [Matrix.transpose_mul, Matrix.transpose_mul, gsp4BigImg_stdJ_transpose,
      Matrix.transpose_transpose] at h
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] using h
  refine ⟨Subtype.ext ?_, ?_⟩
  · change (2 : k)⁻¹ • (X.1 + gsp4BigImgStdJ k * X.1ᵀ * gsp4BigImgStdJ k) = X.1
    rw [hJX, ← two_smul k X.1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · change (X.1 * ((2 : k)⁻¹ • (A + gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k))).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
    have htr2 : (X.1 * (gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k)).trace = (X.1 * A).trace := by
      calc
        (X.1 * (gsp4BigImgStdJ k * Aᵀ * gsp4BigImgStdJ k)).trace
            = ((X.1 * gsp4BigImgStdJ k * Aᵀ) * gsp4BigImgStdJ k).trace := by
              simp only [Matrix.mul_assoc]
        _ = (gsp4BigImgStdJ k * (X.1 * gsp4BigImgStdJ k * Aᵀ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((gsp4BigImgStdJ k * X.1 * gsp4BigImgStdJ k) * Aᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (X.1ᵀ * Aᵀ).trace := by rw [hJXA]
        _ = ((A * X.1)ᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (A * X.1).trace := Matrix.trace_transpose _
        _ = (X.1 * A).trace := Matrix.trace_mul_comm _ _
    rw [htr2, smul_eq_mul]
    have hsum : (X.1 * A).trace + (X.1 * A).trace = (2 : k) * (X.1 * A).trace := by ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Surjectivity of `gsp4BigImgSp4LieProj k` whenever `(2 : k) ≠ 0`. -/
theorem gsp4BigImg_sp4LieProj_surjective {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Function.Surjective (gsp4BigImgSp4LieProj k) :=
  fun X ↦ ⟨X.1, (gsp4BigImg_sp4LieProj_self_and_trace h2 X 0).1⟩

end StandardSymplecticForm

/-! ### 2. Symplectic Trace Pairing Non-Degeneracy and Odd-Characteristic Guards -/

section SymplecticTracePairing

/-- The invariant trace bilinear pairing `(X, Y) ↦ Matrix.trace (X * Y)` on
`gsp4BigImgSp4Lie R`. -/
@[expose]
def gsp4BigImgTracePairing (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (gsp4BigImgSp4Lie R) :=
  LinearMap.mk₂ R (fun X Y ↦ (X.1 * Y.1).trace)
    (fun X₁ X₂ Y ↦ by
      change ((X₁.1 + X₂.1) * Y.1).trace = (X₁.1 * Y.1).trace + (X₂.1 * Y.1).trace
      rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y ↦ by
      change ((c • X.1) * Y.1).trace = c • (X.1 * Y.1).trace
      rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y₁ Y₂ ↦ by
      change (X.1 * (Y₁.1 + Y₂.1)).trace = (X.1 * Y₁.1).trace + (X.1 * Y₂.1).trace
      rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y ↦ by
      change (X.1 * (c • Y.1)).trace = c • (X.1 * Y.1).trace
      rw [Matrix.mul_smul, Matrix.trace_smul])

@[simp]
theorem gsp4BigImg_tracePairing_apply {R : Type*} [CommRing R] (X Y : gsp4BigImgSp4Lie R) :
    gsp4BigImgTracePairing R X Y = (X.1 * Y.1).trace := rfl

/-- Symmetry of `gsp4BigImgTracePairing R`. -/
theorem gsp4BigImg_tracePairing_isSymm (R : Type*) [CommRing R] :
    (gsp4BigImgTracePairing R).IsSymm :=
  ⟨fun X Y ↦ Matrix.trace_mul_comm X.1 Y.1⟩

/-- $\mathrm{GSp}_4(R)$-conjugation invariance of `gsp4BigImgTracePairing R`. -/
theorem gsp4BigImg_tracePairing_conj {R : Type*} [CommRing R] (g : gsp4BigImgGsp4Subgroup R)
    (X Y : gsp4BigImgSp4Lie R) :
    gsp4BigImgTracePairing R
        ⟨g.1.1 * X.1 * (g.1⁻¹).1, gsp4BigImg_conj_mem_sp4Lie g X.2⟩
        ⟨g.1.1 * Y.1 * (g.1⁻¹).1, gsp4BigImg_conj_mem_sp4Lie g Y.2⟩ =
      gsp4BigImgTracePairing R X Y := by
  have hgg : (g.1⁻¹).1 * g.1.1 = 1 := congrArg Units.val (inv_mul_cancel g.1)
  change ((g.1.1 * X.1 * (g.1⁻¹).1) * (g.1.1 * Y.1 * (g.1⁻¹).1)).trace = (X.1 * Y.1).trace
  have hmul :
      (g.1.1 * X.1 * (g.1⁻¹).1) * (g.1.1 * Y.1 * (g.1⁻¹).1) = g.1.1 * (X.1 * Y.1) * (g.1⁻¹).1 := by
    calc
      (g.1.1 * X.1 * (g.1⁻¹).1) * (g.1.1 * Y.1 * (g.1⁻¹).1)
          = g.1.1 * X.1 * ((g.1⁻¹).1 * g.1.1) * Y.1 * (g.1⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1.1 * (X.1 * Y.1) * (g.1⁻¹).1 := by
          rw [hgg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm (g.1.1 * (X.1 * Y.1)) (g.1⁻¹).1, ← Matrix.mul_assoc, hgg,
    Matrix.one_mul]

/-- Explicit $10$-coordinate formula for `gsp4BigImgTracePairing R`. -/
theorem gsp4BigImg_tracePairing_coord_formula {R : Type*} [CommRing R]
    (X Y : gsp4BigImgSp4Lie R) :
    let u := gsp4BigImgSp4LieEquivFin10 R X
    let v := gsp4BigImgSp4LieEquivFin10 R Y
    gsp4BigImgTracePairing R X Y =
      2 * u 0 * v 0 + 2 * u 1 * v 2 + 2 * u 2 * v 1 + 2 * u 3 * v 3 +
      u 4 * v 7 + 2 * u 5 * v 8 + u 6 * v 9 + u 7 * v 4 + 2 * u 8 * v 5 + u 9 * v 6 := by
  obtain ⟨hx22, hx23, hx32, hx33, hx03, hx21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.2
  obtain ⟨hy22, hy23, hy32, hy33, hy03, hy21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp Y.2
  dsimp only [gsp4BigImg_tracePairing_apply, gsp4BigImgSp4LieEquivFin10, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four, hx22, hx23, hx32, hx33,
    ← hx03, ← hx21, hy22, hy23, hy32, hy33, ← hy03, ← hy21, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Exact Non-Degeneracy Criterion for the Symplectic Trace Pairing**: over any field `k`,
`gsp4BigImgTracePairing k` is nondegenerate if and only if `(2 : k) ≠ 0`. -/
theorem gsp4BigImg_tracePairing_nondegenerate_iff (k : Type*) [Field k] :
    (gsp4BigImgTracePairing k).Nondegenerate ↔ (2 : k) ≠ 0 := by
  constructor
  · intro hnd h2
    let X₀ : gsp4BigImgSp4Lie k := (gsp4BigImgSp4LieEquivFin10 k).symm (Pi.single 0 1)
    have hrad : ∀ Y : gsp4BigImgSp4Lie k, gsp4BigImgTracePairing k X₀ Y = 0 := fun Y ↦ by
      rw [gsp4BigImg_tracePairing_coord_formula]
      simp only [X₀, LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, mul_zero, zero_mul, add_zero, mul_one, h2]
    have hX₀ : X₀ = 0 := hnd.1 X₀ hrad
    have h10 : (1 : k) = 0 := by
      have h := congrFun (congrArg (gsp4BigImgSp4LieEquivFin10 k) hX₀) 0
      simpa only [X₀, LinearEquiv.apply_symm_apply, map_zero, Pi.single_eq_same,
        Pi.zero_apply] using h
    exact one_ne_zero h10
  · intro h2
    have hleft : (gsp4BigImgTracePairing k).SeparatingLeft := by
      intro X hX
      apply (gsp4BigImgSp4LieEquivFin10 k).injective
      rw [map_zero]
      ext i
      have hpair : ∀ j : Fin 10,
          gsp4BigImgTracePairing k X ((gsp4BigImgSp4LieEquivFin10 k).symm (Pi.single j 1)) = 0 :=
        fun j ↦ hX _
      fin_cases i
      · have h := hpair 0; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 2; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 1; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 3; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 7; rw [gsp4BigImg_tracePairing_coord_formula] at h
        change (gsp4BigImgSp4LieEquivFin10 k) X 4 = 0
        simpa only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] using h
      · have h := hpair 8; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 9; rw [gsp4BigImg_tracePairing_coord_formula] at h
        change (gsp4BigImgSp4LieEquivFin10 k) X 6 = 0
        simpa only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] using h
      · have h := hpair 4; rw [gsp4BigImg_tracePairing_coord_formula] at h
        change (gsp4BigImgSp4LieEquivFin10 k) X 7 = 0
        simpa only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] using h
      · have h := hpair 5; rw [gsp4BigImg_tracePairing_coord_formula] at h
        simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      · have h := hpair 6; rw [gsp4BigImg_tracePairing_coord_formula] at h
        change (gsp4BigImgSp4LieEquivFin10 k) X 9 = 0
        simpa only [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one] using h
    refine ⟨hleft, fun Y hY ↦ hleft Y fun X ↦ ?_⟩
    rw [(gsp4BigImg_tracePairing_isSymm k).eq]
    exact hY X

/-- Characteristic guards for any field `k` of prime characteristic $\ell \ge 11$: `2, 3, 4, 5, 6,
7` are all nonzero in `k` and `gsp4BigImgTracePairing k` is nondegenerate. -/
theorem gsp4BigImg_char_guards_of_ge_eleven {k : Type*} [Field k] {ℓ : ℕ} [CharP k ℓ]
    (h11 : 11 ≤ ℓ) :
    (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 ∧ (4 : k) ≠ 0 ∧ (5 : k) ≠ 0 ∧ (6 : k) ≠ 0 ∧ (7 : k) ≠ 0 ∧
      (gsp4BigImgTracePairing k).Nondegenerate := by
  have hcast : ∀ m : ℕ, 1 ≤ m → m < ℓ → (m : k) ≠ 0 := fun m hm1 hml h0 ↦ by
    have hdvd : ℓ ∣ m := (CharP.cast_eq_zero_iff k ℓ m).mp h0
    have hle : ℓ ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2 : (2 : k) ≠ 0 := by simpa using hcast 2 (by omega) (by omega)
  have h3 : (3 : k) ≠ 0 := by simpa using hcast 3 (by omega) (by omega)
  have h4 : (4 : k) ≠ 0 := by simpa using hcast 4 (by omega) (by omega)
  have h5 : (5 : k) ≠ 0 := by simpa using hcast 5 (by omega) (by omega)
  have h6 : (6 : k) ≠ 0 := by simpa using hcast 6 (by omega) (by omega)
  have h7 : (7 : k) ≠ 0 := by simpa using hcast 7 (by omega) (by omega)
  exact ⟨h2, h3, h4, h5, h6, h7, (gsp4BigImg_tracePairing_nondegenerate_iff k).mpr h2⟩

end SymplecticTracePairing

/-! ### 3. Regular Semisimple Symplectic Tori and Cartan Centralizer -/

section RegularSemisimpleTorus

/-- Eigenvalue tuple `![a, b, a⁻¹, b⁻¹]` of a split diagonal symplectic torus element. -/
@[expose]
def gsp4BigImgTorusDiag {R : Type*} [CommRing R] (a b : Rˣ) : Fin 4 → R :=
  ![(a : R), (b : R), ((a⁻¹ : Rˣ) : R), ((b⁻¹ : Rˣ) : R)]

/-- Explicit vector formula for `gsp4BigImgTorusDiag a b`. -/
theorem gsp4BigImg_torusDiag_eq {R : Type*} [CommRing R] (a b : Rˣ) :
    gsp4BigImgTorusDiag a b = ![(a : R), (b : R), ((a⁻¹ : Rˣ) : R), ((b⁻¹ : Rˣ) : R)] := rfl

/-- Split diagonal symplectic matrix `diag(a, b, a⁻¹, b⁻¹)` in $\mathrm{GL}_4(R)$. -/
@[expose]
def gsp4BigImgTorusMat {R : Type*} [CommRing R] (a b : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 4) R where
  val := Matrix.diagonal (gsp4BigImgTorusDiag a b)
  inv := Matrix.diagonal (gsp4BigImgTorusDiag a⁻¹ b⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp [gsp4BigImgTorusDiag]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp [gsp4BigImgTorusDiag]

@[simp]
theorem gsp4BigImg_torusMat_val {R : Type*} [CommRing R] (a b : Rˣ) :
    (gsp4BigImgTorusMat a b).1 = Matrix.diagonal (gsp4BigImgTorusDiag a b) := rfl

/-- Every diagonal torus matrix `gsp4BigImgTorusMat a b` belongs to `gsp4BigImgSp4Subgroup R`. -/
theorem gsp4BigImg_torusMat_mem_sp4 {R : Type*} [CommRing R] (a b : Rˣ) :
    gsp4BigImgTorusMat a b ∈ gsp4BigImgSp4Subgroup R := by
  rw [gsp4BigImg_mem_sp4Subgroup_iff, gsp4BigImg_torusMat_val, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [gsp4BigImgStdJ, gsp4BigImgTorusDiag, Units.mul_inv, Units.inv_mul]

/-- Pairwise distinctness criterion for `gsp4BigImgTorusDiag a b` over a field `k`. -/
theorem gsp4BigImg_torusDiag_injective_iff {k : Type*} [Field k] (a b : kˣ) :
    Function.Injective (gsp4BigImgTorusDiag a b) ↔
      a ≠ b ∧ a ≠ a⁻¹ ∧ a ≠ b⁻¹ ∧ b ≠ a⁻¹ ∧ b ≠ b⁻¹ := by
  refine ⟨fun hinj ↦ ?_, fun ⟨hab, haa, habi, hbai, hbb⟩ i j hij ↦ ?_⟩
  · refine ⟨fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 1) (congrArg Units.val h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 2) (congrArg Units.val h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 0) (a₂ := 3) (congrArg Units.val h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 2) (congrArg Units.val h)) (by decide),
      fun h ↦ absurd (hinj (a₁ := 1) (a₂ := 3) (congrArg Units.val h)) (by decide)⟩
  · have hinv : a⁻¹ ≠ b⁻¹ := fun h ↦ hab (inv_injective h)
    fin_cases i <;> fin_cases j
    all_goals try rfl
    · exact absurd (Units.ext hij) hab
    · exact absurd (Units.ext hij) haa
    · exact absurd (Units.ext hij) habi
    · exact absurd (Units.ext hij.symm) hab
    · exact absurd (Units.ext hij) hbai
    · exact absurd (Units.ext hij) hbb
    · exact absurd (Units.ext hij.symm) haa
    · exact absurd (Units.ext hij.symm) hbai
    · exact absurd (Units.ext hij) hinv
    · exact absurd (Units.ext hij.symm) habi
    · exact absurd (Units.ext hij.symm) hbb
    · exact absurd (Units.ext hij.symm) hinv

/-- Whenever `gsp4BigImgTorusDiag a b` is injective, `gsp4BigImgTorusMat a b` is split regular
semisimple and semisimple. -/
theorem gsp4BigImg_torusMat_isSplitRegularSemisimple {k : Type*} [Field k] {a b : kˣ}
    (hinj : Function.Injective (gsp4BigImgTorusDiag a b)) :
    RegularSemisimpleProjector.IsSplitRegularSemisimple k (gsp4BigImgTorusMat a b).1 ∧
      Module.End.IsSemisimple (Matrix.toLin' (gsp4BigImgTorusMat a b).1) := by
  have hreg : RegularSemisimpleProjector.IsSplitRegularSemisimple k (gsp4BigImgTorusMat a b).1 :=
    RegularSemisimpleProjector.isSplitRegularSemisimple_diagonal_of_injective hinj
  exact ⟨hreg, hreg.isSemisimple⟩

/-- Over any finite field `k` with `5 ≤ Fintype.card kˣ` (in particular any finite field of
characteristic $\ell \ge 11$, where `|kˣ| ≥ 10 ≥ 6`), there exist units `a, b : kˣ` such that
`diag(a, b, a⁻¹, b⁻¹) ∈ Sp_4(k)` has $4$ pairwise distinct eigenvalues. -/
theorem gsp4BigImg_exists_regSemisimple_torus_of_card_units_ge_five {k : Type*} [Field k]
    [Fintype kˣ] (hcard : 5 ≤ Fintype.card kˣ) :
    ∃ a b : kˣ, Function.Injective (gsp4BigImgTorusDiag a b) ∧
      gsp4BigImgTorusMat a b ∈ gsp4BigImgSp4Subgroup k := by
  classical
  let s1 : Finset kˣ := {1, -1}
  have hs1 : s1.card ≤ 2 := Finset.card_le_two
  have hlt1 : s1.card < (Finset.univ : Finset kˣ).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
  have ha1 : a ≠ 1 := fun h ↦ ha_not (by simp [s1, h])
  have han1 : a ≠ -1 := fun h ↦ ha_not (by simp [s1, h])
  have ha_inv : a ≠ a⁻¹ := fun h ↦ by
    have hsq : (a : k) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul]
      simpa using congrArg Units.val (mul_eq_one_iff_eq_inv.mpr h)
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact ha1 (Units.ext h1)
    · exact han1 (Units.ext hm1)
  let s2 : Finset kˣ := {1, -1, a, a⁻¹}
  have hs2 : s2.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h3 : ({-1, a, a⁻¹} : Finset kˣ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  have hlt2 : s2.card < (Finset.univ : Finset kˣ).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨b, _, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
  have hb1 : b ≠ 1 := fun h ↦ hb_not (by simp [s2, h])
  have hbn1 : b ≠ -1 := fun h ↦ hb_not (by simp [s2, h])
  have hba : a ≠ b := fun h ↦ hb_not (by simp [s2, h])
  have hbai : b ≠ a⁻¹ := fun h ↦ hb_not (by simp [s2, h])
  have habi : a ≠ b⁻¹ := fun h ↦ hbai (by rw [h, inv_inv])
  have hb_inv : b ≠ b⁻¹ := fun h ↦ by
    have hsq : (b : k) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul]
      simpa using congrArg Units.val (mul_eq_one_iff_eq_inv.mpr h)
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact hb1 (Units.ext h1)
    · exact hbn1 (Units.ext hm1)
  exact ⟨a, b, (gsp4BigImg_torusDiag_injective_iff a b).mpr ⟨hba, ha_inv, habi, hbai, hb_inv⟩,
    gsp4BigImg_torusMat_mem_sp4 a b⟩

/-- Over any field `k` in which `2, 3, 5` are nonzero (in particular any field of characteristic
$\ell \ge 11$), the explicit units `a = 2, b = 3` yield a split regular semisimple symplectic
torus element `diag(2, 3, 2⁻¹, 3⁻¹) ∈ Sp_4(k)` with $4$ pairwise distinct eigenvalues. -/
theorem gsp4BigImg_torusDiag_two_three_injective {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) :
    Function.Injective (gsp4BigImgTorusDiag (Units.mk0 (2 : k) h2) (Units.mk0 (3 : k) h3)) := by
  rw [gsp4BigImg_torusDiag_injective_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hv : (2 : k) = 3 := congrArg Units.val h
    exact one_ne_zero (by linear_combination -hv)
  · intro h
    have hv : (2 : k) = (2 : k)⁻¹ := congrArg Units.val h
    have hsq : (2 : k) * 2 = 1 := by
      have hm := congrArg (· * (2 : k)) hv
      rwa [inv_mul_cancel₀ h2] at hm
    exact h3 (by linear_combination hsq)
  · intro h
    have hv : (2 : k) = (3 : k)⁻¹ := congrArg Units.val h
    have h6 : (2 : k) * 3 = 1 := by
      have hm := congrArg (· * (3 : k)) hv
      rwa [inv_mul_cancel₀ h3] at hm
    exact h5 (by linear_combination h6)
  · intro h
    have hv : (3 : k) = (2 : k)⁻¹ := congrArg Units.val h
    have h6 : (3 : k) * 2 = 1 := by
      have hm := congrArg (· * (2 : k)) hv
      rwa [inv_mul_cancel₀ h2] at hm
    exact h5 (by linear_combination h6)
  · intro h
    have hv : (3 : k) = (3 : k)⁻¹ := congrArg Units.val h
    have h9 : (3 : k) * 3 = 1 := by
      have hm := congrArg (· * (3 : k)) hv
      rwa [inv_mul_cancel₀ h3] at hm
    have h8 : (2 : k) * ((2 : k) * 2) = 0 := by linear_combination h9
    exact mul_ne_zero h2 (mul_ne_zero h2 h2) h8

/-- For any finite field `k` of prime characteristic $\ell \ge 11$, `10 ≤ Fintype.card kˣ`. -/
theorem gsp4BigImg_card_units_ge_ten_of_char_ge_eleven {k : Type*} [Field k] [Fintype k]
    [DecidableEq k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (h11 : 11 ≤ ℓ) :
    10 ≤ Fintype.card kˣ := by
  have hinj : Function.Injective (ZMod.castHom (dvd_refl ℓ) k) := RingHom.injective _
  have hle : Fintype.card (ZMod ℓ) ≤ Fintype.card k := Fintype.card_le_of_injective _ hinj
  rw [ZMod.card ℓ] at hle
  have hcard : Fintype.card kˣ = Fintype.card k - 1 := Fintype.card_units k
  omega

/-- The $2$-dimensional diagonal Cartan subalgebra
$\mathfrak{t} = \{\mathrm{diag}(t_1, t_2, -t_1, -t_2)\} \le \mathfrak{sp}_4(R)$. -/
@[expose]
def gsp4BigImgCartanSubalg (R : Type*) [CommRing R] : Submodule R (gsp4BigImgSp4Lie R) where
  carrier := {X | ∀ i j : Fin 4, i ≠ j → X.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by
    change X.1 i j + Y.1 i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' c {X} hX i j hij := by
    change c * X.1 i j = 0
    rw [hX i j hij, mul_zero]

/-- Explicit $R$-linear isomorphism `gsp4BigImgCartanSubalg R ≃ₗ[R] (Fin 2 → R)`. -/
@[expose]
def gsp4BigImgCartanEquivFin2 (R : Type*) [CommRing R] :
    gsp4BigImgCartanSubalg R ≃ₗ[R] (Fin 2 → R) where
  toFun X := ![X.1.1 0 0, X.1.1 1 1]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun t :=
    ⟨⟨Matrix.diagonal ![t 0, t 1, -t 0, -t 1],
      gsp4BigImg_mem_sp4Lie_iff.mpr ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩⟩,
      fun i j hij ↦ Matrix.diagonal_apply_ne _ hij⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨h22, _, _, h33, _, _⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.1.2
    change Matrix.diagonal ![X.1.1 0 0, X.1.1 1 1, -X.1.1 0 0, -X.1.1 1 1] i j = X.1.1 i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [h22, h33]
    · rw [Matrix.diagonal_apply_ne _ hij, X.2 i j hij]
  right_inv t := funext fun i ↦ by fin_cases i <;> simp

/-- Over every field `k`, the Cartan subalgebra `gsp4BigImgCartanSubalg k` has dimension `2`. -/
theorem gsp4BigImg_finrank_cartanSubalg (k : Type*) [Field k] :
    Module.finrank k (gsp4BigImgCartanSubalg k) = 2 := by
  rw [(gsp4BigImgCartanEquivFin2 k).finrank_eq, Module.finrank_fin_fun]

/-- The centralizer of $g \in \mathrm{GL}_4(R)$ inside $\mathfrak{sp}_4(R)$. -/
@[expose]
def gsp4BigImgCentralizerInSp4Lie (R : Type*) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) : Submodule R (gsp4BigImgSp4Lie R) where
  carrier := {X | g.1 * X.1 = X.1 * g.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change g.1 * (X.1 + Y.1) = (X.1 + Y.1) * g.1
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' c {X} hX := by
    change g.1 * (c • X.1) = (c • X.1) * g.1
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- **Cartan Centralizer Theorem**: for any regular semisimple diagonal symplectic torus element
$t = \mathrm{diag}(a, b, a^{-1}, b^{-1})$ with $4$ pairwise distinct eigenvalues, its centralizer
in $\mathfrak{sp}_4(k)$ equals the $2$-dimensional Cartan subalgebra `gsp4BigImgCartanSubalg k`.
-/
theorem gsp4BigImg_centralizer_regSemisimple_torus_eq_cartan {k : Type*} [Field k] {a b : kˣ}
    (hinj : Function.Injective (gsp4BigImgTorusDiag a b)) :
    gsp4BigImgCentralizerInSp4Lie k (gsp4BigImgTorusMat a b) = gsp4BigImgCartanSubalg k ∧
      Module.finrank k (gsp4BigImgCentralizerInSp4Lie k (gsp4BigImgTorusMat a b)) = 2 := by
  have heq :
      gsp4BigImgCentralizerInSp4Lie k (gsp4BigImgTorusMat a b) = gsp4BigImgCartanSubalg k := by
    ext X
    change Matrix.diagonal (gsp4BigImgTorusDiag a b) * X.1 =
        X.1 * Matrix.diagonal (gsp4BigImgTorusDiag a b) ↔
      ∀ i j : Fin 4, i ≠ j → X.1 i j = 0
    refine ⟨fun hcomm i j hij ↦ ?_, fun hdiag ↦ Matrix.ext fun i j ↦ ?_⟩
    · have hij_eq := congrFun (congrFun hcomm i) j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij_eq
      have hdiff : (gsp4BigImgTorusDiag a b i - gsp4BigImgTorusDiag a b j) * X.1 i j = 0 := by
        linear_combination hij_eq
      have hne : gsp4BigImgTorusDiag a b i - gsp4BigImgTorusDiag a b j ≠ 0 :=
        sub_ne_zero.mpr (fun he ↦ hij (hinj he))
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    · rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; ring
      · rw [hdiag i j hij, mul_zero, zero_mul]
  exact ⟨heq, heq ▸ gsp4BigImg_finrank_cartanSubalg k⟩

end RegularSemisimpleTorus

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
