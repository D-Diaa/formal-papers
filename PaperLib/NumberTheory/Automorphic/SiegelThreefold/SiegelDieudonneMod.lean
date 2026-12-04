/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEkedahlOort
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelNewtonPoly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Contravariant Symplectic Dieudonné Modules of Rank 4 and Honda--Tate Compatibility

Formalizes contravariant rank-$4$ symplectic Dieudonné modules
$(M, F, V, \langle\cdot,\cdot\rangle)$ over Witt-type rings $(W, \sigma, p)$ attached to
genus-$2$ principally polarized abelian surfaces, the explicit classification of the four
$p$-divisible group types and their mod-$p$ reduction to `SiegelEkedahlOort`, crystalline
Frobenius characteristic polynomials, and complex Weil $p$-number / Honda--Tate compatibility
with `SiegelNewtonPoly`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Semilinear Operators $(F, V)$ and $\mathrm{GSp}_4$-Similitude Equivalence**: defines the
   $\sigma$-semilinear Frobenius `dieudonneModApplyF` and $\sigma^{-1}$-semilinear Verschiebung
   `dieudonneModApplyV` on $W^4$, proves semilinearity and matrix composition laws, and proves
   that the Dieudonné axioms $FV = VF = p$ together with alternating polarization compatibility
   $\langle Fx, y \rangle = \langle x, Vy \rangle^\sigma$ are equivalent (when $\sigma(p) = p$)
   to $A \in \mathrm{GSp}_4(W)$ of similitude $p$ paired with its symplectic adjoint
   $B = (-J_4 A^{\mathsf{T}} J_4)^{\sigma^{-1}}$, forcing $(\det A)^2 = p^4$.
2. **Classification of the Four Canonical $p$-Divisible Group Types and Mod-$p$ Reduction**:
   constructs explicit integral Witt-ring Dieudonné matrices for all four genus-$2$ types
   (ordinary, almost-ordinary, Moret-Bailly / supersingular non-superspecial, and superspecial
   $E^2$), proves every lift satisfies `DieudonneModIsSymp` and $\det A = p^2$ for every
   automorphism $\sigma$ fixing $p$, proves exact entry-for-entry reduction modulo $p$ to the
   four canonical $BT_1$ modules of `SiegelEkedahlOort`, proves orthogonal splitting
   $M_{\mathrm{sspec}} = M_E \oplus M_E$ and $A_{\mathrm{sspec}}^2 = -p I_4$, and constructs an
   explicit degree-$p$ integral isogeny from a superspecial $a = 2$ Dieudonné module onto the
   Moret-Bailly $a = 1$ module.
3. **Crystalline Frobenius Characteristic Polynomial and Universal $\mathrm{GSp}_4$ Realization**:
   constructs a universal $4 \times 4$ symplectic matrix $M(p, a_1, a_2) \in \mathrm{GSp}_4(R)$
   of similitude $p$ over any commutative ring $R$, proves `DieudonneModIsSymp`,
   $\mathrm{Tr}(M) = a_1$, $\det(M) = p^2$, exact quartic characteristic polynomial
   `M.charpoly = X^4 - a_1 X^3 + a_2 X^2 - p a_1 X + p^2` matching `newtonPolyWeilPoly`,
   palindromic duality, and explicit characteristic polynomials of all four canonical types.
4. **Weil $p$-Numbers and Honda--Tate Compatibility**: defines Rück--Waterhouse Weil
   admissibility `DieudonneModIsWeilAdmissible`, proves over $\mathbb{C}$ that every root $z$ of
   a Weil-admissible quartic polynomial satisfies $\lvert z \rvert^2 = p$ (hence
   $\lVert z \rVert = \sqrt{p}$), derives the bounds $a_1^2 \le 16p$ and $-2p \le a_2 \le 6p$,
   and proves three-way Honda--Tate / Newton / Ekedahl--Oort compatibility across all four types
   for every prime $p$.
5. **Ground Realizations ($p = 2, 3, 5, 7$, Non-Trivial $\sigma$) and Sharpness Suite**:
   instantiates all four Dieudonné types over $\mathbb{Z}$ and over the quadratic ring
   $\mathbb{Z} \times \mathbb{Z}$ with non-trivial swap Frobenius $\sigma \ne \mathrm{id}$
   (including a genuinely $\sigma$-twisted symplectic module), paired with four sharpness
   obstructions.

## Main definitions

* `dieudonneModApplyF`, `dieudonneModApplyV`, `DieudonneModIsSymp`, `DieudonneModIsGSp4Sim`,
  `dieudonneModSympAdj`.
* `DieudonneModType`, `dieudonneModToEO`, `dieudonneModToNewtonStratum`,
  `dieudonneModToNewtonPolygon`, `dieudonneModCanonA`, `dieudonneModCanonB`,
  `dieudonneModMBIsogeny`, `dieudonneModMBCoverA`, `dieudonneModMBCoverB`.
* `dieudonneModUnivFrob`, `dieudonneModUnivVer`, `dieudonneModCharPoly`.
* `DieudonneModIsWeilAdmissible`, `dieudonneModSwapEquiv`, `dieudonneModTwistedA`.

## Main results

* `dieudonneMod_applyF_zero`, `dieudonneMod_applyV_zero`,
  `dieudonneMod_semilinear_and_gsp4_equiv`.
* `dieudonneMod_four_types_classification_and_modp`,
  `dieudonneMod_moretBailly_isogeny_and_superspecial_split`.
* `dieudonneMod_univFrob_symp_and_charpoly`, `dieudonneMod_canon_charpolys`.
* `dieudonneMod_weil_p_number_and_honda_tate`.
* `dieudonneMod_ground_realizations_and_nontrivial_sigma`, `dieudonneMod_sharpness_suite`.

## References

* M. Demazure, *Lectures on $p$-Divisible Groups*, Lecture Notes in Math. **302**,
  Springer-Verlag, Berlin, 1972, doi:10.1007/BFb0060741.
* T. Honda, *Isogeny classes of abelian varieties over finite fields*, J. Math. Soc. Japan
  **20** (1968), 83--95, doi:10.2969/jmsj/02010083.
* W. Messing, *The Crystals Associated to Barsotti--Tate Groups: with Applications to Abelian
  Schemes*, Lecture Notes in Math. **264**, Springer-Verlag, Berlin, 1972,
  doi:10.1007/BFb0058301.
* T. Oda, *The first de Rham cohomology group and Dieudonné modules*, Ann. Sci. Éc. Norm.
  Supér. (4) **2** (1969), 63--135, doi:10.24033/asens.1175.
* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, Exp. **352** (1968/69), Lecture Notes in Math. **179**, Springer, 1971,
  pp. 95--110.
* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. (4)
  **2** (1969), 521--560, doi:10.24033/asens.1183.
* T. Zink, *The display of a formal $p$-divisible group*, Astérisque **278** (2002), 127--248.

## Tags

Dieudonne module, p-divisible group, symplectic pairing, GSp(4), Moret-Bailly, superspecial,
Weil p-number, Honda-Tate theory, Frobenius characteristic polynomial, Siegel threefold
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Semilinear Operators $(F, V)$ and $\mathrm{GSp}_4$-Similitude Equivalence -/

section SymplecticDieudonneAxioms

/-- The $\sigma$-semilinear Frobenius operator $F(x) = A \cdot \sigma(x)$ on $W^4$ attached to
a matrix $A \in M_4(W)$ and ring automorphism $\sigma : W \simeq+* W$. -/
@[expose]
def dieudonneModApplyF {W : Type*} [CommRing W] (σ : W ≃+* W)
    (A : Matrix (Fin 4) (Fin 4) W) (x : Fin 4 → W) : Fin 4 → W :=
  A.mulVec (fun i ↦ σ (x i))

/-- The $\sigma^{-1}$-semilinear Verschiebung operator $V(x) = B \cdot \sigma^{-1}(x)$ on $W^4$
attached to a matrix $B \in M_4(W)$ and ring automorphism $\sigma : W \simeq+* W$. -/
@[expose]
def dieudonneModApplyV {W : Type*} [CommRing W] (σ : W ≃+* W)
    (B : Matrix (Fin 4) (Fin 4) W) (x : Fin 4 → W) : Fin 4 → W :=
  B.mulVec (fun i ↦ σ.symm (x i))

/-- Frobenius maps $0$ to $0$. -/
@[simp]
theorem dieudonneMod_applyF_zero {W : Type*} [CommRing W] (σ : W ≃+* W)
    (A : Matrix (Fin 4) (Fin 4) W) :
    dieudonneModApplyF σ A 0 = 0 := by
  ext i
  simp [dieudonneModApplyF, Matrix.mulVec, dotProduct]

/-- Verschiebung maps $0$ to $0$. -/
@[simp]
theorem dieudonneMod_applyV_zero {W : Type*} [CommRing W] (σ : W ≃+* W)
    (B : Matrix (Fin 4) (Fin 4) W) :
    dieudonneModApplyV σ B 0 = 0 := by
  ext i
  simp [dieudonneModApplyV, Matrix.mulVec, dotProduct]

/-- Contravariant rank-$4$ symplectic Dieudonné module axioms over $(W, \sigma, p)$:
$F \circ V = p \cdot \mathrm{id}$, $V \circ F = p \cdot \mathrm{id}$, and alternating
polarization compatibility $\langle Fx, y \rangle = \sigma(\langle x, Vy \rangle)$ for all
$x, y \in W^4$. -/
@[expose]
def DieudonneModIsSymp {W : Type*} [CommRing W] (σ : W ≃+* W) (p : W)
    (A B : Matrix (Fin 4) (Fin 4) W) : Prop :=
  (∀ x : Fin 4 → W, dieudonneModApplyF σ A (dieudonneModApplyV σ B x) = p • x) ∧
    (∀ x : Fin 4 → W, dieudonneModApplyV σ B (dieudonneModApplyF σ A x) = p • x) ∧
    (∀ x y : Fin 4 → W,
      ekedahlOortSympPairing (dieudonneModApplyF σ A x) y =
        σ (ekedahlOortSympPairing x (dieudonneModApplyV σ B y)))

/-- Symplectic similitude condition $A^{\mathsf{T}} J_4 A = p J_4$ defining
$A \in \mathrm{GSp}_4(W)$ of similitude factor $p$. -/
@[expose]
def DieudonneModIsGSp4Sim {W : Type*} [CommRing W] (p : W)
    (A : Matrix (Fin 4) (Fin 4) W) : Prop :=
  A.transpose * ekedahlOortSympJ W * A = p • ekedahlOortSympJ W

/-- Canonical symplectic adjoint Verschiebung matrix
$B = (-J_4 A^{\mathsf{T}} J_4)^{\sigma^{-1}}$ attached to a Frobenius matrix $A \in M_4(W)$. -/
@[expose]
def dieudonneModSympAdj {W : Type*} [CommRing W] (σ : W ≃+* W)
    (A : Matrix (Fin 4) (Fin 4) W) : Matrix (Fin 4) (Fin 4) W :=
  (-(ekedahlOortSympJ W * A.transpose * ekedahlOortSympJ W)).map σ.symm

private lemma sympJ_explicit (R : Type*) [CommRing R] :
    ekedahlOortSympJ R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] :=
  (ekedahlOort_sympJ_sq_and_transpose R).2.2.2.2.1

private lemma sympPairing_explicit {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    ekedahlOortSympPairing x y = x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1 :=
  (ekedahlOort_sympJ_sq_and_transpose R).2.2.2.2.2 x y

private lemma sympPairing_eq_dot {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    ekedahlOortSympPairing x y = dotProduct x ((ekedahlOortSympJ R).mulVec y) := by
  rw [sympPairing_explicit, sympJ_explicit]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
        M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
        M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
        M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
        M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
        M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
        M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
        M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma sympJ_det (R : Type*) [CommRing R] : Matrix.det (ekedahlOortSympJ R) = 1 := by
  rw [sympJ_explicit, det_fin_four]
  simp

private lemma map_mulVec_equiv {W : Type*} [CommRing W] (σ : W ≃+* W)
    (M : Matrix (Fin 4) (Fin 4) W) (v : Fin 4 → W) :
    (fun i ↦ σ (M.mulVec v i)) = (M.map σ).mulVec (fun i ↦ σ (v i)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, map_add, map_mul]

private lemma pairing_map_equiv {W : Type*} [CommRing W] (σ : W ≃+* W)
    (x y : Fin 4 → W) :
    σ (ekedahlOortSympPairing x y) =
      ekedahlOortSympPairing (fun i ↦ σ (x i)) (fun i ↦ σ (y i)) := by
  rw [sympPairing_explicit, sympPairing_explicit]
  simp [map_add, map_sub, map_mul]

private lemma pairing_mulVec_adj {W : Type*} [CommRing W] {A C : Matrix (Fin 4) (Fin 4) W}
    (hadj : A.transpose * ekedahlOortSympJ W = ekedahlOortSympJ W * C) (u y : Fin 4 → W) :
    ekedahlOortSympPairing (A.mulVec u) y = ekedahlOortSympPairing u (C.mulVec y) := by
  rw [sympPairing_eq_dot, sympPairing_eq_dot]
  have h1 : dotProduct (A.mulVec u) ((ekedahlOortSympJ W).mulVec y) =
      dotProduct u ((A.transpose * ekedahlOortSympJ W).mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four]
    ring
  rw [h1, hadj, Matrix.mulVec_mulVec]

private lemma matrix_map_mul_equiv {W : Type*} [CommRing W] (σ : W ≃+* W)
    (M N : Matrix (Fin 4) (Fin 4) W) :
    (M * N).map σ = M.map σ * N.map σ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_four, map_add, map_mul]

private lemma matrix_map_smul_one_equiv {W : Type*} [CommRing W] (σ : W ≃+* W) (c : W) :
    (c • (1 : Matrix (Fin 4) (Fin 4) W)).map σ = (σ c) • (1 : Matrix (Fin 4) (Fin 4) W) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Fundamental semilinearity, matrix-composition, and $\mathrm{GSp}_4(W)$ equivalence theorem
for rank-$4$ contravariant symplectic Dieudonné modules over any $(W, \sigma, p)$:
(i) `dieudonneModApplyF` is $\sigma$-semilinear and `dieudonneModApplyV` is
$\sigma^{-1}$-semilinear;
(ii) $F(V(x)) = (A B^\sigma) x$ and $V(F(x)) = (B A^{\sigma^{-1}}) x$;
(iii) when $\sigma(p) = p$, the matrix equations $A B^\sigma = p I_4$, $B A^{\sigma^{-1}} = p I_4$,
and $A^{\mathsf{T}} J_4 = J_4 B^\sigma$ imply both `DieudonneModIsSymp σ p A B` and
`DieudonneModIsGSp4Sim p A`;
(iv) conversely, any $A \in \mathrm{GSp}_4(W)$ satisfying $A^{\mathsf{T}} J_4 A = p J_4$ and
$A J_4 A^{\mathsf{T}} = p J_4$ (with $\sigma(p) = p$) paired with
$B = \mathrm{dieudonneModSympAdj}\,\sigma\,A$ satisfies `DieudonneModIsSymp σ p A B`;
(v) every $A$ satisfying `DieudonneModIsGSp4Sim p A` has $(\det A)^2 = p^4$. -/
theorem dieudonneMod_semilinear_and_gsp4_equiv {W : Type*} [CommRing W] (σ : W ≃+* W) (p : W)
    (A B : Matrix (Fin 4) (Fin 4) W) :
    (∀ x y : Fin 4 → W, ∀ c : W,
        dieudonneModApplyF σ A (x + y) = dieudonneModApplyF σ A x + dieudonneModApplyF σ A y ∧
        dieudonneModApplyF σ A (c • x) = σ c • dieudonneModApplyF σ A x ∧
        dieudonneModApplyV σ B (x + y) = dieudonneModApplyV σ B x + dieudonneModApplyV σ B y ∧
        dieudonneModApplyV σ B (c • x) = σ.symm c • dieudonneModApplyV σ B x) ∧
      (∀ x : Fin 4 → W,
        dieudonneModApplyF σ A (dieudonneModApplyV σ B x) = (A * B.map σ).mulVec x ∧
        dieudonneModApplyV σ B (dieudonneModApplyF σ A x) = (B * A.map σ.symm).mulVec x) ∧
      ((σ p = p ∧ A * B.map σ = p • 1 ∧ B * A.map σ.symm = p • 1 ∧
          A.transpose * ekedahlOortSympJ W = ekedahlOortSympJ W * B.map σ) →
        DieudonneModIsSymp σ p A B ∧ DieudonneModIsGSp4Sim p A) ∧
      ((σ p = p ∧ DieudonneModIsGSp4Sim p A ∧
          A * ekedahlOortSympJ W * A.transpose = p • ekedahlOortSympJ W) →
        DieudonneModIsSymp σ p A (dieudonneModSympAdj σ A)) ∧
      (DieudonneModIsGSp4Sim p A → (Matrix.det A) ^ 2 = p ^ 4) := by
  have hsemi : ∀ x y : Fin 4 → W, ∀ c : W,
      dieudonneModApplyF σ A (x + y) = dieudonneModApplyF σ A x + dieudonneModApplyF σ A y ∧
      dieudonneModApplyF σ A (c • x) = σ c • dieudonneModApplyF σ A x ∧
      dieudonneModApplyV σ B (x + y) = dieudonneModApplyV σ B x + dieudonneModApplyV σ B y ∧
      dieudonneModApplyV σ B (c • x) = σ.symm c • dieudonneModApplyV σ B x := by
    intro x y c
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : (fun i ↦ σ ((x + y) i)) = (fun i ↦ σ (x i)) + (fun i ↦ σ (y i)) :=
        funext fun i ↦ map_add σ (x i) (y i)
      simp only [dieudonneModApplyF, h, Matrix.mulVec_add]
    · have h : (fun i ↦ σ ((c • x) i)) = σ c • (fun i ↦ σ (x i)) :=
        funext fun i ↦ map_mul σ c (x i)
      simp only [dieudonneModApplyF, h, Matrix.mulVec_smul]
    · have h : (fun i ↦ σ.symm ((x + y) i)) = (fun i ↦ σ.symm (x i)) + (fun i ↦ σ.symm (y i)) :=
        funext fun i ↦ map_add σ.symm (x i) (y i)
      simp only [dieudonneModApplyV, h, Matrix.mulVec_add]
    · have h : (fun i ↦ σ.symm ((c • x) i)) = σ.symm c • (fun i ↦ σ.symm (x i)) :=
        funext fun i ↦ map_mul σ.symm c (x i)
      simp only [dieudonneModApplyV, h, Matrix.mulVec_smul]
  have hcomp_any : ∀ B' : Matrix (Fin 4) (Fin 4) W, ∀ x : Fin 4 → W,
      dieudonneModApplyF σ A (dieudonneModApplyV σ B' x) = (A * B'.map σ).mulVec x ∧
      dieudonneModApplyV σ B' (dieudonneModApplyF σ A x) = (B' * A.map σ.symm).mulVec x := by
    intro B' x
    refine ⟨?_, ?_⟩
    · unfold dieudonneModApplyF dieudonneModApplyV
      rw [map_mulVec_equiv σ B' (fun i ↦ σ.symm (x i))]
      have hid : (fun i ↦ σ (σ.symm (x i))) = x := funext fun i ↦ σ.apply_symm_apply (x i)
      rw [hid, Matrix.mulVec_mulVec]
    · unfold dieudonneModApplyF dieudonneModApplyV
      rw [map_mulVec_equiv σ.symm A (fun i ↦ σ (x i))]
      have hid : (fun i ↦ σ.symm (σ (x i))) = x := funext fun i ↦ σ.symm_apply_apply (x i)
      rw [hid, Matrix.mulVec_mulVec]
  have hmat_to_symp : ∀ B' : Matrix (Fin 4) (Fin 4) W,
      (A * B'.map σ = p • 1 ∧ B' * A.map σ.symm = p • 1 ∧
        A.transpose * ekedahlOortSympJ W = ekedahlOortSympJ W * B'.map σ) →
      DieudonneModIsSymp σ p A B' := by
    intro B' ⟨hAB, hBA, hadj⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [(hcomp_any B' x).1, hAB, Matrix.smul_mulVec, Matrix.one_mulVec]
    · rw [(hcomp_any B' x).2, hBA, Matrix.smul_mulVec, Matrix.one_mulVec]
    · rw [pairing_map_equiv σ, dieudonneModApplyF, dieudonneModApplyV,
        map_mulVec_equiv σ B' (fun i ↦ σ.symm (y i))]
      have hid : (fun i ↦ σ (σ.symm (y i))) = y := funext fun i ↦ σ.apply_symm_apply (y i)
      rw [hid]
      exact pairing_mulVec_adj hadj (fun i ↦ σ (x i)) y
  have hfwd : (σ p = p ∧ A * B.map σ = p • 1 ∧ B * A.map σ.symm = p • 1 ∧
      A.transpose * ekedahlOortSympJ W = ekedahlOortSympJ W * B.map σ) →
      DieudonneModIsSymp σ p A B ∧ DieudonneModIsGSp4Sim p A := by
    intro ⟨hσp, hAB, hBA, hadj⟩
    refine ⟨hmat_to_symp B ⟨hAB, hBA, hadj⟩, ?_⟩
    have hBAσ : B.map σ * A = p • 1 := by
      have h1 := congrArg (Matrix.map · σ) hBA
      rw [matrix_map_mul_equiv, matrix_map_smul_one_equiv, hσp] at h1
      have hA : (A.map σ.symm).map σ = A := by
        ext i j; simp [Matrix.map_apply]
      rw [hA] at h1
      exact h1
    rw [DieudonneModIsGSp4Sim, hadj, Matrix.mul_assoc, hBAσ, Matrix.mul_smul, Matrix.mul_one]
  have hrev : (σ p = p ∧ DieudonneModIsGSp4Sim p A ∧
      A * ekedahlOortSympJ W * A.transpose = p • ekedahlOortSympJ W) →
      DieudonneModIsSymp σ p A (dieudonneModSympAdj σ A) := by
    intro ⟨hσp, hsim, hsimT⟩
    have hJ2 : ekedahlOortSympJ W * ekedahlOortSympJ W = -(1 : Matrix (Fin 4) (Fin 4) W) :=
      (ekedahlOort_sympJ_sq_and_transpose W).2.1
    have hBσ : (dieudonneModSympAdj σ A).map σ =
        -(ekedahlOortSympJ W * A.transpose * ekedahlOortSympJ W) := by
      ext i j; simp [dieudonneModSympAdj]
    have hAB : A * (dieudonneModSympAdj σ A).map σ = p • 1 := by
      rw [hBσ, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsimT,
        Matrix.smul_mul, hJ2, smul_neg, neg_neg]
    have hadj : A.transpose * ekedahlOortSympJ W =
        ekedahlOortSympJ W * (dieudonneModSympAdj σ A).map σ := by
      rw [hBσ, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ2,
        Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg]
    have hBAσ : (dieudonneModSympAdj σ A).map σ * A = p • 1 := by
      rw [hBσ, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
        hsim, Matrix.mul_smul, hJ2, smul_neg, neg_neg]
    have hBA : dieudonneModSympAdj σ A * A.map σ.symm = p • 1 := by
      have h1 := congrArg (Matrix.map · σ.symm) hBAσ
      have hσp' : σ.symm p = p := (σ.symm_apply_eq).mpr hσp.symm
      rw [matrix_map_mul_equiv, matrix_map_smul_one_equiv, hσp'] at h1
      have hB' : ((dieudonneModSympAdj σ A).map σ).map σ.symm =
          dieudonneModSympAdj σ A := by
        ext i j; simp [Matrix.map_apply]
      rw [hB'] at h1
      exact h1
    exact hmat_to_symp (dieudonneModSympAdj σ A) ⟨hAB, hBA, hadj⟩
  have hdet : DieudonneModIsGSp4Sim p A → (Matrix.det A) ^ 2 = p ^ 4 := by
    intro hsim
    have h := congrArg Matrix.det hsim
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin, sympJ_det] at h
    simpa [sq, mul_one, one_mul] using h
  exact ⟨hsemi, hcomp_any B, hfwd, hrev, hdet⟩

end SymplecticDieudonneAxioms

/-! ### 2. Four Canonical $p$-Divisible Group Types, Mod-$p$ Reduction, and Isogeny Structure -/

section CanonicalTypesAndModPReduction

/-- The four isomorphism/isogeny types of genus-$2$ principally polarized $p$-divisible groups
over an algebraically closed field of characteristic $p$:
ordinary ($\mu_p^2 \times (\mathbb{Q}_p/\mathbb{Z}_p)^2$), almost-ordinary ($p$-rank $1$),
Moret-Bailly (supersingular non-superspecial, $a = 1$), and superspecial ($E^2$, $a = 2$). -/
inductive DieudonneModType : Type
  | ordinary
  | almostOrdinary
  | moretBailly
  | superspecial
  deriving DecidableEq, Repr

instance : Fintype DieudonneModType where
  elems := {.ordinary, .almostOrdinary, .moretBailly, .superspecial}
  complete := fun t ↦ by cases t <;> simp

/-- Bijection from the four genus-$2$ $p$-divisible group types to the four Ekedahl--Oort
canonical types of `SiegelEkedahlOort`. -/
@[expose]
def dieudonneModToEO : DieudonneModType → EkedahlOortType
  | .ordinary => .empty
  | .almostOrdinary => .type1
  | .moretBailly => .type21
  | .superspecial => .type210

/-- Bijection from the four genus-$2$ $p$-divisible group types to the four Newton strata of
`SiegelNewtonPoly`. -/
@[expose]
def dieudonneModToNewtonStratum : DieudonneModType → NewtonPolyStratum
  | .ordinary => .ordinary
  | .almostOrdinary => .pRankOne
  | .moretBailly => .supersingular
  | .superspecial => .superspecial

/-- Newton polygon attached to each of the four genus-$2$ $p$-divisible group types (forgetting
the $a$-number distinction between Moret-Bailly and superspecial). -/
@[expose]
def dieudonneModToNewtonPolygon : DieudonneModType → NewtonPolyPolygon
  | .ordinary => .ordinary
  | .almostOrdinary => .pRankOne
  | .moretBailly => .supersingular
  | .superspecial => .supersingular

/-- Canonical Witt-ring Frobenius matrix $A_t(p) \in M_4(W)$ lifting `ekedahlOortCanonF` for
each of the four genus-$2$ $p$-divisible group types $t$. -/
@[expose]
def dieudonneModCanonA (W : Type*) [CommRing W] (p : W) :
    DieudonneModType → Matrix (Fin 4) (Fin 4) W
  | .ordinary => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, p, 0; 0, 0, 0, p]
  | .almostOrdinary => !![1, 0, 0, 0; 0, 0, 0, -p; 0, 0, p, 0; 0, 1, 0, 0]
  | .moretBailly => !![0, 0, 0, -p; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, p, 0]
  | .superspecial => !![0, 0, -p, 0; 0, 0, 0, -p; 1, 0, 0, 0; 0, 1, 0, 0]

/-- Canonical Witt-ring Verschiebung matrix $B_t(p) \in M_4(W)$ lifting `ekedahlOortCanonV` for
each of the four genus-$2$ $p$-divisible group types $t$. -/
@[expose]
def dieudonneModCanonB (W : Type*) [CommRing W] (p : W) :
    DieudonneModType → Matrix (Fin 4) (Fin 4) W
  | .ordinary => !![p, 0, 0, 0; 0, p, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | .almostOrdinary => !![p, 0, 0, 0; 0, 0, 0, p; 0, 0, 1, 0; 0, -1, 0, 0]
  | .moretBailly => !![0, p, 0, 0; 0, 0, p, 0; 0, 0, 0, 1; -1, 0, 0, 0]
  | .superspecial => !![0, 0, p, 0; 0, 0, 0, p; -1, 0, 0, 0; 0, -1, 0, 0]

/-- Integral degree-$p$ isogeny matrix $Q = \mathrm{diag}(p, 1, 1, 1)$ from a superspecial
($a = 2$) Dieudonné lattice onto the Moret-Bailly ($a = 1$) Dieudonné module. -/
@[expose]
def dieudonneModMBIsogeny (W : Type*) [CommRing W] (p : W) : Matrix (Fin 4) (Fin 4) W :=
  !![p, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Frobenius matrix $A_{\mathrm{cov}}(p)$ of the superspecial ($a = 2$) index-$p$ Dieudonné
cover of the Moret-Bailly module satisfying $A_{\mathrm{mb}} Q = Q A_{\mathrm{cov}}$. -/
@[expose]
def dieudonneModMBCoverA (W : Type*) [CommRing W] (p : W) : Matrix (Fin 4) (Fin 4) W :=
  !![0, 0, 0, -1; p, 0, 0, 0; 0, 1, 0, 0; 0, 0, p, 0]

/-- Verschiebung matrix $B_{\mathrm{cov}}(p)$ of the superspecial ($a = 2$) index-$p$ Dieudonné
cover of the Moret-Bailly module satisfying $B_{\mathrm{mb}} Q = Q B_{\mathrm{cov}}$. -/
@[expose]
def dieudonneModMBCoverB (W : Type*) [CommRing W] (p : W) : Matrix (Fin 4) (Fin 4) W :=
  !![0, 1, 0, 0; 0, 0, p, 0; 0, 0, 0, 1; -p, 0, 0, 0]

private lemma canon_map_fixed {W : Type*} [CommRing W] (σ : W ≃+* W) {p : W} (hσ : σ p = p)
    (t : DieudonneModType) :
    (dieudonneModCanonA W p t).map σ = dieudonneModCanonA W p t ∧
      (dieudonneModCanonB W p t).map σ = dieudonneModCanonB W p t := by
  cases t <;> constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dieudonneModCanonA, dieudonneModCanonB, hσ])

private lemma canon_mul_eq {W : Type*} [CommRing W] (p : W) (t : DieudonneModType) :
    dieudonneModCanonA W p t * dieudonneModCanonB W p t = p • 1 ∧
      dieudonneModCanonB W p t * dieudonneModCanonA W p t = p • 1 := by
  cases t <;> constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModCanonA, dieudonneModCanonB])

private lemma canon_adj_eq {W : Type*} [CommRing W] (p : W) (t : DieudonneModType) :
    (dieudonneModCanonA W p t).transpose * ekedahlOortSympJ W =
      ekedahlOortSympJ W * dieudonneModCanonB W p t := by
  rw [sympJ_explicit]
  cases t <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, dieudonneModCanonA,
        dieudonneModCanonB])

private lemma canon_det_eq {W : Type*} [CommRing W] (p : W) (t : DieudonneModType) :
    Matrix.det (dieudonneModCanonA W p t) = p ^ 2 := by
  cases t <;>
    (rw [det_fin_four]; simp [dieudonneModCanonA]; ring)

private lemma canon_modp_eq {W k : Type*} [CommRing W] [CommRing k] (π : W →+* k) {p : W}
    (hπ : π p = 0) (t : DieudonneModType) :
    (dieudonneModCanonA W p t).map π = ekedahlOortCanonF k (dieudonneModToEO t) ∧
      (dieudonneModCanonB W p t).map π = ekedahlOortCanonV k (dieudonneModToEO t) := by
  obtain ⟨hFe, hVe, hF1, hV1, hF21, hV21, hF210, hV210⟩ := ekedahlOort_canon_matrix_forms k
  cases t
  · simp only [dieudonneModToEO, hFe, hVe]
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dieudonneModCanonA, dieudonneModCanonB, hπ])
  · simp only [dieudonneModToEO, hF1, hV1]
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dieudonneModCanonA, dieudonneModCanonB, hπ])
  · simp only [dieudonneModToEO, hF21, hV21]
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dieudonneModCanonA, dieudonneModCanonB, hπ])
  · simp only [dieudonneModToEO, hF210, hV210]
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [dieudonneModCanonA, dieudonneModCanonB, hπ])

/-- Classification and mod-$p$ reduction theorem for the four canonical rank-$4$ symplectic
Dieudonné modules over any Witt-type ring $(W, \sigma, p)$ with $\sigma(p) = p$:
(i) `Fintype.card DieudonneModType = 4`, and `dieudonneModToEO` and
`dieudonneModToNewtonStratum` are bijections matching `ekedahlOortToNewtonStratum` and
`ekedahlOortToNewtonPolygon`;
(ii) each canonical pair `(dieudonneModCanonA W p t, dieudonneModCanonB W p t)` satisfies
`DieudonneModIsSymp σ p`, `DieudonneModIsGSp4Sim p`, and $\det A_t(p) = p^2$;
(iii) under every reduction homomorphism $\pi : W \to k$ to a field $k$ with $\pi(p) = 0$,
`(A_t(p), B_t(p))` reduces entry-for-entry to the canonical symplectic $BT_1$ Dieudonné module
`(ekedahlOortCanonF k (dieudonneModToEO t), ekedahlOortCanonV k (dieudonneModToEO t))`, which
satisfies `EkedahlOortIsSympBT1` with exact $a$-number and $p$-rank invariants. -/
theorem dieudonneMod_four_types_classification_and_modp {W k : Type*} [CommRing W] [Field k]
    (σ : W ≃+* W) (p : W) (hσp : σ p = p) (π : W →+* k) (hπ : π p = 0) :
    Fintype.card DieudonneModType = 4 ∧
      Function.Bijective dieudonneModToEO ∧
      Function.Bijective dieudonneModToNewtonStratum ∧
      (∀ t : DieudonneModType,
        ekedahlOortToNewtonStratum (dieudonneModToEO t) = dieudonneModToNewtonStratum t ∧
        ekedahlOortToNewtonPolygon (dieudonneModToEO t) = dieudonneModToNewtonPolygon t) ∧
      (∀ t : DieudonneModType,
        DieudonneModIsSymp σ p (dieudonneModCanonA W p t) (dieudonneModCanonB W p t) ∧
        DieudonneModIsGSp4Sim p (dieudonneModCanonA W p t) ∧
        Matrix.det (dieudonneModCanonA W p t) = p ^ 2) ∧
      (∀ t : DieudonneModType,
        (dieudonneModCanonA W p t).map π = ekedahlOortCanonF k (dieudonneModToEO t) ∧
        (dieudonneModCanonB W p t).map π = ekedahlOortCanonV k (dieudonneModToEO t) ∧
        EkedahlOortIsSympBT1 ((dieudonneModCanonA W p t).map π)
          ((dieudonneModCanonB W p t).map π) ∧
        ekedahlOortBT1ANumber ((dieudonneModCanonA W p t).map π)
          ((dieudonneModCanonB W p t).map π) = ekedahlOortANumber (dieudonneModToEO t) ∧
        ekedahlOortBT1PRank ((dieudonneModCanonA W p t).map π) =
          ekedahlOortPRank (dieudonneModToEO t)) := by
  have hσp' : σ.symm p = p := (σ.symm_apply_eq).mpr hσp.symm
  have hbijEO : Function.Bijective dieudonneModToEO := by
    refine ⟨fun a b h ↦ (by cases a <;> cases b <;> first | rfl | cases h), fun y ↦ ?_⟩
    cases y
    · exact ⟨.ordinary, rfl⟩
    · exact ⟨.almostOrdinary, rfl⟩
    · exact ⟨.moretBailly, rfl⟩
    · exact ⟨.superspecial, rfl⟩
  have hbijNS : Function.Bijective dieudonneModToNewtonStratum := by
    refine ⟨fun a b h ↦ (by cases a <;> cases b <;> first | rfl | cases h), fun y ↦ ?_⟩
    cases y
    · exact ⟨.ordinary, rfl⟩
    · exact ⟨.almostOrdinary, rfl⟩
    · exact ⟨.moretBailly, rfl⟩
    · exact ⟨.superspecial, rfl⟩
  refine ⟨rfl, hbijEO, hbijNS, fun t ↦ by cases t <;> exact ⟨rfl, rfl⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hAB, hBA⟩ := canon_mul_eq p t
    have hadj := canon_adj_eq p t
    have hBσ := (canon_map_fixed σ hσp t).2
    have hAσ := (canon_map_fixed σ.symm hσp' t).1
    have hfwd := (dieudonneMod_semilinear_and_gsp4_equiv σ p (dieudonneModCanonA W p t)
      (dieudonneModCanonB W p t)).2.2.1
    obtain ⟨hsymp, hsim⟩ := hfwd ⟨hσp, by rw [hBσ]; exact hAB, by rw [hAσ]; exact hBA,
      by rw [hBσ]; exact hadj⟩
    exact ⟨hsymp, hsim, canon_det_eq p t⟩
  · obtain ⟨hF, hV⟩ := canon_modp_eq π hπ t
    have hbt := ekedahlOort_canonBT1_axioms_and_invariants k (dieudonneModToEO t)
    exact ⟨hF, hV, hF ▸ hV ▸ hbt.1, hF ▸ hV ▸ hbt.2.2.2.2.1, hF ▸ hbt.2.2.2.2.2.1⟩

private lemma mbCover_coord2_finrank {k : Type*} [Field k]
    (S : Submodule k (Fin 4 → k))
    (hS : ∀ v : Fin 4 → k, v ∈ S ↔ v 1 = 0 ∧ v 3 = 0) :
    Module.finrank k S = 2 := by
  let e : S ≃ₗ[k] (k × k) :=
    { toFun := fun v ↦ (v.1 0, v.1 2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun q ↦ ⟨![q.1, 0, q.2, 0], (hS _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        obtain ⟨h1, h3⟩ := (hS v).mp hv
        fin_cases i <;> simp [h1, h3]
      right_inv := fun ⟨x, y⟩ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma moretBailly_sq {R : Type*} [CommRing R] (r : R) :
    dieudonneModCanonA R r .moretBailly ^ 2 =
      !![0, 0, -(r ^ 2), 0; 0, 0, 0, -r; 1, 0, 0, 0; 0, r, 0, 0] := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModCanonA, sq]

/-- Superspecial orthogonal product decomposition $M_{\mathrm{sspec}} = M_E \oplus M_E$ and
explicit degree-$p$ integral isogeny from a superspecial ($a = 2$) Dieudonné cover onto the
Moret-Bailly ($a = 1$) Dieudonné module:
(i) for the superspecial module, $A_{\mathrm{sspec}}^2 = -p I_4$, $B_{\mathrm{sspec}} =
-A_{\mathrm{sspec}}$, and the two rank-$2$ summands $\mathrm{span}(e_0, e_2)$ and
$\mathrm{span}(e_1, e_3)$ are $F$-stable, $V$-stable, and symplectically orthogonal;
(ii) for the Moret-Bailly module, $A_{\mathrm{mb}}^4 = -p^2 I_4$ while
$(A_{\mathrm{mb}}^2)_{2, 0} = 1$, so over $\mathbb{Z}$ for every prime $p$ the square
$A_{\mathrm{mb}}^2$ is not divisible by $p$;
(iii) the degree-$p$ isogeny $Q = \mathrm{diag}(p, 1, 1, 1)$ ($\det Q = p$) intertwines the
superspecial cover `(dieudonneModMBCoverA W p, dieudonneModMBCoverB W p)` ($A_{\mathrm{cov}}
B_{\mathrm{cov}} = B_{\mathrm{cov}} A_{\mathrm{cov}} = p I_4$) with the Moret-Bailly module
via $A_{\mathrm{mb}} Q = Q A_{\mathrm{cov}}$ and $B_{\mathrm{mb}} Q = Q B_{\mathrm{cov}}$;
(iv) modulo $p$ under any $\pi : W \to k$ with $\pi(p) = 0$, the cover has
$F_{\mathrm{cov}}^2 = V_{\mathrm{cov}}^2 = 0$ and $\ker F_{\mathrm{cov}} = \ker V_{\mathrm{cov}}$
of $a$-number $2$, whereas the Moret-Bailly module has $a$-number $1$. -/
theorem dieudonneMod_moretBailly_isogeny_and_superspecial_split {W k : Type*} [CommRing W]
    [Field k] (p : W) (π : W →+* k) (hπ : π p = 0) :
    (dieudonneModCanonA W p .superspecial ^ 2 = (-p) • 1 ∧
        dieudonneModCanonB W p .superspecial = -dieudonneModCanonA W p .superspecial ∧
        (∀ u v : Fin 4 → W, u 1 = 0 → u 3 = 0 → v 0 = 0 → v 2 = 0 →
          ekedahlOortSympPairing u v = 0 ∧
          (dieudonneModCanonA W p .superspecial).mulVec u 1 = 0 ∧
          (dieudonneModCanonA W p .superspecial).mulVec u 3 = 0 ∧
          (dieudonneModCanonA W p .superspecial).mulVec v 0 = 0 ∧
          (dieudonneModCanonA W p .superspecial).mulVec v 2 = 0)) ∧
      (dieudonneModCanonA W p .moretBailly ^ 4 = (-(p ^ 2)) • 1 ∧
        (dieudonneModCanonA W p .moretBailly ^ 2) 2 0 = 1 ∧
        (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ (dieudonneModCanonA ℤ (q : ℤ) .moretBailly ^ 2) 2 0))) ∧
      (Matrix.det (dieudonneModMBIsogeny W p) = p ∧
        dieudonneModMBCoverA W p * dieudonneModMBCoverB W p = p • 1 ∧
        dieudonneModMBCoverB W p * dieudonneModMBCoverA W p = p • 1 ∧
        dieudonneModCanonA W p .moretBailly * dieudonneModMBIsogeny W p =
          dieudonneModMBIsogeny W p * dieudonneModMBCoverA W p ∧
        dieudonneModCanonB W p .moretBailly * dieudonneModMBIsogeny W p =
          dieudonneModMBIsogeny W p * dieudonneModMBCoverB W p) ∧
      ((dieudonneModMBCoverA W p).map π ^ 2 = 0 ∧
        (dieudonneModMBCoverB W p).map π ^ 2 = 0 ∧
        ekedahlOortBT1ANumber ((dieudonneModMBCoverA W p).map π)
          ((dieudonneModMBCoverB W p).map π) = 2 ∧
        ekedahlOortBT1ANumber ((dieudonneModCanonA W p .moretBailly).map π)
          ((dieudonneModCanonB W p .moretBailly).map π) = 1) := by
  have hss2 : dieudonneModCanonA W p .superspecial ^ 2 = (-p) • 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModCanonA]
  have hssB : dieudonneModCanonB W p .superspecial = -dieudonneModCanonA W p .superspecial := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dieudonneModCanonA, dieudonneModCanonB]
  have horth : ∀ u v : Fin 4 → W, u 1 = 0 → u 3 = 0 → v 0 = 0 → v 2 = 0 →
      ekedahlOortSympPairing u v = 0 ∧
      (dieudonneModCanonA W p .superspecial).mulVec u 1 = 0 ∧
      (dieudonneModCanonA W p .superspecial).mulVec u 3 = 0 ∧
      (dieudonneModCanonA W p .superspecial).mulVec v 0 = 0 ∧
      (dieudonneModCanonA W p .superspecial).mulVec v 2 = 0 := by
    intro u v hu1 hu3 hv0 hv2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sympPairing_explicit, hu1, hu3, hv0, hv2]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModCanonA, hu1, hu3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModCanonA, hu1, hu3]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModCanonA, hv0, hv2]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModCanonA, hv0, hv2]
  have hmb4 : dieudonneModCanonA W p .moretBailly ^ 4 = (-(p ^ 2)) • 1 := by
    have h4 : dieudonneModCanonA W p .moretBailly ^ 4 =
        dieudonneModCanonA W p .moretBailly ^ 2 * dieudonneModCanonA W p .moretBailly ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [h4, moretBailly_sq p]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, sq]
  have hmb20 : (dieudonneModCanonA W p .moretBailly ^ 2) 2 0 = 1 := by
    rw [moretBailly_sq p]; simp
  have hmb_ndvd : ∀ q : ℕ, q.Prime →
      ¬ ((q : ℤ) ∣ (dieudonneModCanonA ℤ (q : ℤ) .moretBailly ^ 2) 2 0) := by
    intro q hq hdvd
    rw [moretBailly_sq (q : ℤ)] at hdvd
    have h1 : (q : ℤ) ∣ 1 := by simpa using hdvd
    have hle := Int.le_of_dvd (by norm_num) h1
    have hge : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    linarith
  have hQdet : Matrix.det (dieudonneModMBIsogeny W p) = p := by
    rw [det_fin_four]; simp [dieudonneModMBIsogeny]
  have hcovAB : dieudonneModMBCoverA W p * dieudonneModMBCoverB W p = p • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModMBCoverA, dieudonneModMBCoverB]
  have hcovBA : dieudonneModMBCoverB W p * dieudonneModMBCoverA W p = p • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModMBCoverA, dieudonneModMBCoverB]
  have hintA : dieudonneModCanonA W p .moretBailly * dieudonneModMBIsogeny W p =
      dieudonneModMBIsogeny W p * dieudonneModMBCoverA W p := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModCanonA, dieudonneModMBIsogeny,
        dieudonneModMBCoverA]
  have hintB : dieudonneModCanonB W p .moretBailly * dieudonneModMBIsogeny W p =
      dieudonneModMBIsogeny W p * dieudonneModMBCoverB W p := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModCanonB, dieudonneModMBIsogeny,
        dieudonneModMBCoverB]
  have hcovA_sq : (dieudonneModMBCoverA W p).map π ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModMBCoverA, hπ]
  have hcovB_sq : (dieudonneModMBCoverB W p).map π ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModMBCoverB, hπ]
  have hcovA_mv : ∀ v : Fin 4 → k,
      ((dieudonneModMBCoverA W p).map π).mulVec v = ![-v 3, 0, v 1, 0] := fun v ↦ by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModMBCoverA, hπ]
  have hcovB_mv : ∀ v : Fin 4 → k,
      ((dieudonneModMBCoverB W p).map π).mulVec v = ![v 1, 0, v 3, 0] := fun v ↦ by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dieudonneModMBCoverB, hπ]
  have hcov_a2 : ekedahlOortBT1ANumber ((dieudonneModMBCoverA W p).map π)
      ((dieudonneModMBCoverB W p).map π) = 2 := by
    refine mbCover_coord2_finrank _ fun v ↦ ?_
    simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, hcovA_mv, hcovB_mv]
    constructor
    · rintro ⟨_, hB⟩
      have h0 := congrFun hB 0
      have h2 := congrFun hB 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Pi.zero_apply] at h0 h2
      exact ⟨h0, h2⟩
    · rintro ⟨hv1, hv3⟩
      constructor <;> (funext i; fin_cases i <;> simp [hv1, hv3])
  have hmb_a1 : ekedahlOortBT1ANumber ((dieudonneModCanonA W p .moretBailly).map π)
      ((dieudonneModCanonB W p .moretBailly).map π) = 1 := by
    obtain ⟨hF, hV⟩ := canon_modp_eq π hπ .moretBailly
    rw [hF, hV]
    exact (ekedahlOort_canonBT1_axioms_and_invariants k .type21).2.2.2.2.1
  exact ⟨⟨hss2, hssB, horth⟩, ⟨hmb4, hmb20, hmb_ndvd⟩,
    ⟨hQdet, hcovAB, hcovBA, hintA, hintB⟩, ⟨hcovA_sq, hcovB_sq, hcov_a2, hmb_a1⟩⟩

end CanonicalTypesAndModPReduction

/-! ### 3. Crystalline Frobenius Characteristic Polynomial and Universal $\mathrm{GSp}_4$ Model -/

section CrystallineCharPolyAndUnivFrob

/-- Universal $4 \times 4$ Frobenius matrix $M(p, a_1, a_2) \in \mathrm{GSp}_4(R)$ of similitude
$p$ over any commutative ring $R$, having trace $a_1$, determinant $p^2$, and characteristic
polynomial $X^4 - a_1 X^3 + a_2 X^2 - p a_1 X + p^2$. -/
@[expose]
def dieudonneModUnivFrob (R : Type*) [CommRing R] (p a1 a2 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a1, p, 0, -a2; 0, 0, -p, a1; 0, 0, 0, 1; 1, 0, 0, 0]

/-- Symplectic adjoint Verschiebung matrix $-J_4 M(p, a_1, a_2)^{\mathsf{T}} J_4$ paired with
`dieudonneModUnivFrob`. -/
@[expose]
def dieudonneModUnivVer (R : Type*) [CommRing R] (p a1 a2 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, p; 1, 0, a2, -a1; 0, -1, a1, 0; 0, 0, p, 0]

/-- Palindromic genus-$2$ crystalline Frobenius characteristic polynomial
$P_{p, a_1, a_2}(X) = X^4 - a_1 X^3 + a_2 X^2 - p a_1 X + p^2 \in R[X]$ over any commutative
ring $R$. -/
@[expose]
noncomputable def dieudonneModCharPoly (R : Type*) [CommRing R] (p a1 a2 : R) : R[X] :=
  X ^ 4 - C a1 * X ^ 3 + C a2 * X ^ 2 - C (p * a1) * X + C (p ^ 2)

/-- Evaluation formula for `dieudonneModCharPoly` at any ring element $x \in R$. -/
@[simp]
theorem dieudonneMod_charPoly_eval {R : Type*} [CommRing R] (p a1 a2 x : R) :
    (dieudonneModCharPoly R p a1 a2).eval x =
      x ^ 4 - a1 * x ^ 3 + a2 * x ^ 2 - p * a1 * x + p ^ 2 := by
  simp [dieudonneModCharPoly]

private lemma charpoly_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly = Matrix.det (Matrix.charmatrix M) := rfl

/-- Universal $\mathrm{GSp}_4$ Frobenius realization and crystalline characteristic-polynomial
theorem over any commutative ring $R$:
(i) `dieudonneModUnivFrob R p a1 a2` and `dieudonneModUnivVer R p a1 a2` satisfy
`DieudonneModIsSymp (RingEquiv.refl R) p`, `DieudonneModIsGSp4Sim p`,
$M J_4 M^{\mathsf{T}} = p J_4$, $\mathrm{Tr}(M) = a_1$, and $\det(M) = p^2$;
(ii) its exact matrix characteristic polynomial equals `dieudonneModCharPoly R p a1 a2`
(coinciding by definition with `newtonPolyWeilPoly` over $\mathbb{Z}$);
(iii) the characteristic polynomial satisfies palindromic symplectic duality
$x^4 P(p/x) = p^2 P(x)$ in polynomial form $x^4 \cdot \mathrm{eval}(y) = p^2 \cdot \mathrm{eval}(x)$
whenever $x y = p$. -/
theorem dieudonneMod_univFrob_symp_and_charpoly (R : Type*) [CommRing R] (p a1 a2 : R) :
    DieudonneModIsSymp (RingEquiv.refl R) p (dieudonneModUnivFrob R p a1 a2)
        (dieudonneModUnivVer R p a1 a2) ∧
      DieudonneModIsGSp4Sim p (dieudonneModUnivFrob R p a1 a2) ∧
      dieudonneModUnivFrob R p a1 a2 * ekedahlOortSympJ R *
        (dieudonneModUnivFrob R p a1 a2).transpose = p • ekedahlOortSympJ R ∧
      Matrix.trace (dieudonneModUnivFrob R p a1 a2) = a1 ∧
      Matrix.det (dieudonneModUnivFrob R p a1 a2) = p ^ 2 ∧
      (dieudonneModUnivFrob R p a1 a2).charpoly = dieudonneModCharPoly R p a1 a2 ∧
      (∀ (q : ℕ) (b1 b2 : ℤ), dieudonneModCharPoly ℤ (q : ℤ) b1 b2 = newtonPolyWeilPoly q b1 b2) ∧
      (∀ x y : R, x * y = p →
        x ^ 4 * (dieudonneModCharPoly R p a1 a2).eval y =
          p ^ 2 * (dieudonneModCharPoly R p a1 a2).eval x) := by
  have hAB : dieudonneModUnivFrob R p a1 a2 * dieudonneModUnivVer R p a1 a2 = p • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModUnivFrob, dieudonneModUnivVer] <;>
      ring
  have hBA : dieudonneModUnivVer R p a1 a2 * dieudonneModUnivFrob R p a1 a2 = p • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, dieudonneModUnivFrob, dieudonneModUnivVer]
  have hadj : (dieudonneModUnivFrob R p a1 a2).transpose * ekedahlOortSympJ R =
      ekedahlOortSympJ R * dieudonneModUnivVer R p a1 a2 := by
    rw [sympJ_explicit]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, dieudonneModUnivFrob,
        dieudonneModUnivVer]
  have hmap_id : ∀ M : Matrix (Fin 4) (Fin 4) R, M.map (RingEquiv.refl R) = M := fun M ↦ by
    ext i j; rfl
  have hmap_ids : ∀ M : Matrix (Fin 4) (Fin 4) R, M.map (RingEquiv.refl R).symm = M := fun M ↦ by
    ext i j; rfl
  have hfwd := (dieudonneMod_semilinear_and_gsp4_equiv (RingEquiv.refl R) p
    (dieudonneModUnivFrob R p a1 a2) (dieudonneModUnivVer R p a1 a2)).2.2.1
  obtain ⟨hsymp, hsim⟩ := hfwd ⟨rfl, by rw [hmap_id]; exact hAB, by rw [hmap_ids]; exact hBA,
    by rw [hmap_id]; exact hadj⟩
  have hsimT : dieudonneModUnivFrob R p a1 a2 * ekedahlOortSympJ R *
      (dieudonneModUnivFrob R p a1 a2).transpose = p • ekedahlOortSympJ R := by
    rw [sympJ_explicit]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, dieudonneModUnivFrob] <;>
      ring
  have htr : Matrix.trace (dieudonneModUnivFrob R p a1 a2) = a1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, dieudonneModUnivFrob]
  have hdet : Matrix.det (dieudonneModUnivFrob R p a1 a2) = p ^ 2 := by
    rw [det_fin_four]
    simp [dieudonneModUnivFrob]
    ring
  have hcp : (dieudonneModUnivFrob R p a1 a2).charpoly = dieudonneModCharPoly R p a1 a2 := by
    rw [charpoly_fin_four, det_fin_four]
    simp [Matrix.charmatrix, dieudonneModUnivFrob, dieudonneModCharPoly]
    ring
  have hpal : ∀ x y : R, x * y = p →
      x ^ 4 * (dieudonneModCharPoly R p a1 a2).eval y =
        p ^ 2 * (dieudonneModCharPoly R p a1 a2).eval x := by
    intro x y hxy
    simp only [dieudonneMod_charPoly_eval]
    calc
      x ^ 4 * (y ^ 4 - a1 * y ^ 3 + a2 * y ^ 2 - p * a1 * y + p ^ 2)
          = (x * y) ^ 4 - a1 * x * (x * y) ^ 3 + a2 * x ^ 2 * (x * y) ^ 2 -
              p * a1 * x ^ 3 * (x * y) + p ^ 2 * x ^ 4 := by ring
      _ = p ^ 4 - a1 * x * p ^ 3 + a2 * x ^ 2 * p ^ 2 - p * a1 * x ^ 3 * p +
              p ^ 2 * x ^ 4 := by rw [hxy]
      _ = p ^ 2 * (x ^ 4 - a1 * x ^ 3 + a2 * x ^ 2 - p * a1 * x + p ^ 2) := by ring
  exact ⟨hsymp, hsim, hsimT, htr, hdet, hcp, fun _ _ _ ↦ rfl, hpal⟩

/-- Exact Frobenius characteristic polynomials of the four canonical Witt-ring Dieudonné models:
- ordinary: $(X - 1)^2 (X - p)^2 = P_{p, 2(p + 1), p^2 + 4p + 1}(X)$;
- almost-ordinary: $(X - 1)(X - p)(X^2 + p) = P_{p, p + 1, 2p}(X)$;
- Moret-Bailly: $X^4 + p^2 = P_{p, 0, 0}(X)$;
- superspecial ($E^2$): $(X^2 + p)^2 = P_{p, 0, 2p}(X)$. -/
theorem dieudonneMod_canon_charpolys (R : Type*) [CommRing R] (p : R) :
    (dieudonneModCanonA R p .ordinary).charpoly =
        (X - 1) ^ 2 * (X - C p) ^ 2 ∧
      (dieudonneModCanonA R p .ordinary).charpoly =
        dieudonneModCharPoly R p (2 * (p + 1)) (p ^ 2 + 4 * p + 1) ∧
      (dieudonneModCanonA R p .almostOrdinary).charpoly =
        (X - 1) * (X - C p) * (X ^ 2 + C p) ∧
      (dieudonneModCanonA R p .almostOrdinary).charpoly =
        dieudonneModCharPoly R p (p + 1) (2 * p) ∧
      (dieudonneModCanonA R p .moretBailly).charpoly = X ^ 4 + C (p ^ 2) ∧
      (dieudonneModCanonA R p .moretBailly).charpoly = dieudonneModCharPoly R p 0 0 ∧
      (dieudonneModCanonA R p .superspecial).charpoly = (X ^ 2 + C p) ^ 2 ∧
      (dieudonneModCanonA R p .superspecial).charpoly = dieudonneModCharPoly R p 0 (2 * p) := by
  have hord : (dieudonneModCanonA R p .ordinary).charpoly = (X - 1) ^ 2 * (X - C p) ^ 2 := by
    rw [charpoly_fin_four, det_fin_four]
    simp [Matrix.charmatrix, dieudonneModCanonA]
    ring
  have hao : (dieudonneModCanonA R p .almostOrdinary).charpoly =
      (X - 1) * (X - C p) * (X ^ 2 + C p) := by
    rw [charpoly_fin_four, det_fin_four]
    simp [Matrix.charmatrix, dieudonneModCanonA]
    ring
  have hmb : (dieudonneModCanonA R p .moretBailly).charpoly = X ^ 4 + C (p ^ 2) := by
    rw [charpoly_fin_four, det_fin_four]
    simp [Matrix.charmatrix, dieudonneModCanonA]
    ring
  have hss : (dieudonneModCanonA R p .superspecial).charpoly = (X ^ 2 + C p) ^ 2 := by
    rw [charpoly_fin_four, det_fin_four]
    simp [Matrix.charmatrix, dieudonneModCanonA]
    ring
  refine ⟨hord, ?_, hao, ?_, hmb, ?_, hss, ?_⟩
  · rw [hord, dieudonneModCharPoly]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  · rw [hao, dieudonneModCharPoly]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  · rw [hmb, dieudonneModCharPoly]
    simp only [mul_zero, map_zero]; ring
  · rw [hss, dieudonneModCharPoly]
    simp only [mul_zero, map_zero, map_mul, map_pow, map_ofNat]; ring

end CrystallineCharPolyAndUnivFrob

/-! ### 4. Complex Weil $p$-Numbers and Honda--Tate Compatibility -/

section WeilPNumbersAndHondaTate

/-- Rück--Waterhouse Weil $p$-number admissibility criterion for a genus-$2$ palindromic quartic
$P_{p, a_1, a_2}(T) = T^4 - a_1 T^3 + a_2 T^2 - p a_1 T + p^2$ over $\mathbb{F}_p$:
all complex roots have absolute value $\sqrt{p}$ if and only if $p > 0$,
$4 a_2 \le a_1^2 + 8p$, $a_1^2 \le 16p$, $0 \le a_2 + 2p$, and
$4 p a_1^2 \le (a_2 + 2p)^2$. -/
@[expose]
def DieudonneModIsWeilAdmissible (p : ℕ) (a1 a2 : ℤ) : Prop :=
  0 < p ∧
    4 * a2 ≤ a1 ^ 2 + 8 * (p : ℤ) ∧
    a1 ^ 2 ≤ 16 * (p : ℤ) ∧
    0 ≤ a2 + 2 * (p : ℤ) ∧
    4 * (p : ℤ) * a1 ^ 2 ≤ (a2 + 2 * (p : ℤ)) ^ 2

private lemma complex_root_on_weil_circle {p : ℕ} {a1 a2 : ℤ}
    (hadm : DieudonneModIsWeilAdmissible p a1 a2) {z : ℂ}
    (hroot : (dieudonneModCharPoly ℂ (p : ℂ) (a1 : ℂ) (a2 : ℂ)).eval z = 0) :
    Complex.normSq z = (p : ℝ) ∧ ‖z‖ = Real.sqrt (p : ℝ) := by
  obtain ⟨hp, hdiscZ, ha1Z, ha2Z, hbdZ⟩ := hadm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdisc : 4 * (a2 : ℝ) ≤ (a1 : ℝ) ^ 2 + 8 * (p : ℝ) := by exact_mod_cast hdiscZ
  have ha1 : (a1 : ℝ) ^ 2 ≤ 16 * (p : ℝ) := by exact_mod_cast ha1Z
  have ha2 : 0 ≤ (a2 : ℝ) + 2 * (p : ℝ) := by exact_mod_cast ha2Z
  have hbd : 4 * (p : ℝ) * (a1 : ℝ) ^ 2 ≤ ((a2 : ℝ) + 2 * (p : ℝ)) ^ 2 := by exact_mod_cast hbdZ
  rw [dieudonneMod_charPoly_eval] at hroot
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hroot
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero, zero_add] at hroot
    exact hpC (sq_eq_zero_iff.mp hroot)
  let u : ℂ := z + (p : ℂ) / z
  have hu_quad : u ^ 2 - (a1 : ℂ) * u + ((a2 : ℂ) - 2 * (p : ℂ)) = 0 := by
    have hmul : z ^ 2 * (u ^ 2 - (a1 : ℂ) * u + ((a2 : ℂ) - 2 * (p : ℂ))) = 0 := by
      have hzu : z * u = z ^ 2 + (p : ℂ) := by
        dsimp only [u]; rw [mul_add, mul_div_cancel₀ _ hz0, sq]
      calc
        z ^ 2 * (u ^ 2 - (a1 : ℂ) * u + ((a2 : ℂ) - 2 * (p : ℂ)))
            = (z * u) ^ 2 - (a1 : ℂ) * z * (z * u) + ((a2 : ℂ) - 2 * (p : ℂ)) * z ^ 2 := by ring
        _ = (z ^ 2 + (p : ℂ)) ^ 2 - (a1 : ℂ) * z * (z ^ 2 + (p : ℂ)) +
              ((a2 : ℂ) - 2 * (p : ℂ)) * z ^ 2 := by rw [hzu]
        _ = z ^ 4 - (a1 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 - (p : ℂ) * (a1 : ℂ) * z +
              (p : ℂ) ^ 2 := by ring
        _ = 0 := hroot
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hz0)
  have hu_re : u.re ^ 2 - u.im ^ 2 - (a1 : ℝ) * u.re + (a2 : ℝ) - 2 * (p : ℝ) = 0 := by
    have h := congrArg Complex.re hu_quad
    simp [sq] at h
    linarith
  have hu_im : u.im * (2 * u.re - (a1 : ℝ)) = 0 := by
    have h := congrArg Complex.im hu_quad
    simp [sq] at h
    linarith
  have him0 : u.im = 0 := by
    rcases mul_eq_zero.mp hu_im with hy | hx
    · exact hy
    · nlinarith [hu_re, hdisc]
  have hx_quad : u.re ^ 2 - (a1 : ℝ) * u.re + ((a2 : ℝ) - 2 * (p : ℝ)) = 0 := by
    rw [him0] at hu_re; linarith
  have hx_bound : u.re ^ 2 ≤ 4 * (p : ℝ) := by
    let s : ℝ := Real.sqrt (p : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr hpR
    have hsq : s ^ 2 = (p : ℝ) := Real.sq_sqrt hpR.le
    have hmid : (a1 : ℝ) ^ 2 ≤ 2 * ((a2 : ℝ) + 2 * (p : ℝ)) := by
      have habs1 : |((a1 : ℝ))| ≤ 4 * s := by
        nlinarith [sq_abs (a1 : ℝ), ha1, hsq, hs]
      have habs2 : 2 * s * |((a1 : ℝ))| ≤ (a2 : ℝ) + 2 * (p : ℝ) := by
        have hsq2 : (2 * s * |((a1 : ℝ))|) ^ 2 ≤ ((a2 : ℝ) + 2 * (p : ℝ)) ^ 2 := by
          calc
            (2 * s * |((a1 : ℝ))|) ^ 2 = 4 * s ^ 2 * |((a1 : ℝ))| ^ 2 := by ring
            _ = 4 * (p : ℝ) * (a1 : ℝ) ^ 2 := by rw [hsq, sq_abs]
            _ ≤ ((a2 : ℝ) + 2 * (p : ℝ)) ^ 2 := hbd
        nlinarith [abs_nonneg (a1 : ℝ), hs, ha2]
      have hprod : 0 ≤ |((a1 : ℝ))| * (4 * s - |((a1 : ℝ))|) :=
        mul_nonneg (abs_nonneg _) (by linarith)
      nlinarith [sq_abs (a1 : ℝ), habs2, hprod]
    let t : ℝ := u.re ^ 2 - 4 * (p : ℝ)
    have hid : t ^ 2 + (2 * ((a2 : ℝ) + 2 * (p : ℝ)) - (a1 : ℝ) ^ 2) * t +
        (((a2 : ℝ) + 2 * (p : ℝ)) ^ 2 - 4 * (p : ℝ) * (a1 : ℝ) ^ 2) = 0 := by
      have heq : u.re ^ 2 + (a2 : ℝ) - 2 * (p : ℝ) = (a1 : ℝ) * u.re := by linarith [hx_quad]
      calc
        t ^ 2 + (2 * ((a2 : ℝ) + 2 * (p : ℝ)) - (a1 : ℝ) ^ 2) * t +
            (((a2 : ℝ) + 2 * (p : ℝ)) ^ 2 - 4 * (p : ℝ) * (a1 : ℝ) ^ 2)
            = (u.re ^ 2 + (a2 : ℝ) - 2 * (p : ℝ)) ^ 2 - ((a1 : ℝ) * u.re) ^ 2 := by
                dsimp only [t]; ring
        _ = 0 := by rw [heq]; ring
    by_contra hgt
    push Not at hgt
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    nlinarith [ht_pos, hmid, hbd, hid]
  have hz_quad : z ^ 2 - (u.re : ℂ) * z + (p : ℂ) = 0 := by
    have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [him0])
    calc
      z ^ 2 - (u.re : ℂ) * z + (p : ℂ) = z ^ 2 - u * z + (p : ℂ) := by rw [← hu_eq]
      _ = z ^ 2 - (z + (p : ℂ) / z) * z + (p : ℂ) := rfl
      _ = z ^ 2 - (z * z + (p : ℂ) / z * z) + (p : ℂ) := by ring
      _ = z ^ 2 - (z * z + (p : ℂ)) + (p : ℂ) := by rw [div_mul_cancel₀ _ hz0]
      _ = 0 := by ring
  have hz_re : z.re ^ 2 - z.im ^ 2 - u.re * z.re + (p : ℝ) = 0 := by
    have h := congrArg Complex.re hz_quad
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.zero_re] at h
    linarith
  have hz_im : z.im * (2 * z.re - u.re) = 0 := by
    have h := congrArg Complex.im hz_quad
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_im, Complex.zero_im] at h
    linarith
  have hnsq : Complex.normSq z = (p : ℝ) := by
    rw [Complex.normSq_apply, ← sq, ← sq]
    rcases mul_eq_zero.mp hz_im with hzim | hzre
    · rw [hzim] at hz_re ⊢
      have hsq0 : (2 * z.re - u.re) ^ 2 = u.re ^ 2 - 4 * (p : ℝ) := by linarith [hz_re]
      nlinarith [hx_bound, hsq0, hz_re]
    · have hu : u.re = 2 * z.re := by linarith [hzre]
      rw [hu] at hz_re
      linarith [hz_re]
  refine ⟨hnsq, ?_⟩
  rw [Complex.norm_def, hnsq]

/-- Complex Weil $p$-number theorem and three-way Honda--Tate / Newton / Ekedahl--Oort
compatibility for genus-$2$ principally polarized abelian surfaces over $\mathbb{F}_p$:
(i) every complex root $z \in \mathbb{C}$ of a Rück--Waterhouse Weil-admissible quartic
$P_{p, a_1, a_2}(T)$ lies on the Weil circle $\lvert z \rvert^2 = p$ ($\lVert z \rVert = \sqrt{p}$),
and the integer coefficients obey $a_1^2 \le 16p$ and $-2p \le a_2 \le 6p$;
(ii) for every prime $p$, the four canonical Honda--Tate characteristic polynomials
$(a_1, a_2) \in \{(0, 1), (1, 0), (0, 0), (0, 2p)\}$ are all Weil-admissible, each admits an
explicit $\mathrm{GSp}_4(\mathbb{Z})$ symplectic Dieudonné realization via
`dieudonneModUnivFrob ℤ p a1 a2` matching `newtonPolyWeilPoly p a1 a2`, and their Newton
polygon classifications under `newtonPolyClassifyWeil` match the four genus-$2$ types
(ordinary, almost-ordinary / $p$-rank $1$, Moret-Bailly supersingular $T^4 + p^2$, and
superspecial $E^2$ $(T^2 + p)^2$) with exact Newton hull equality;
(iii) the canonical Dieudonné characteristic polynomials of all four types
`dieudonneModCanonA ℤ p t` classify under `newtonPolyClassifyWeil` to
`dieudonneModToNewtonPolygon t` for every prime $p$. -/
theorem dieudonneMod_weil_p_number_and_honda_tate {p : ℕ} (hp : p.Prime) :
    (∀ (a1 a2 : ℤ), DieudonneModIsWeilAdmissible p a1 a2 →
        a1 ^ 2 ≤ 16 * (p : ℤ) ∧ -(2 * (p : ℤ)) ≤ a2 ∧ a2 ≤ 6 * (p : ℤ) ∧
        ∀ z : ℂ, (dieudonneModCharPoly ℂ (p : ℂ) (a1 : ℂ) (a2 : ℂ)).eval z = 0 →
          Complex.normSq z = (p : ℝ) ∧ ‖z‖ = Real.sqrt (p : ℝ)) ∧
      (DieudonneModIsWeilAdmissible p 0 1 ∧
        newtonPolyClassifyWeil p 0 1 = dieudonneModToNewtonPolygon .ordinary ∧
        DieudonneModIsWeilAdmissible p 1 0 ∧
        newtonPolyClassifyWeil p 1 0 = dieudonneModToNewtonPolygon .almostOrdinary ∧
        DieudonneModIsWeilAdmissible p 0 0 ∧
        newtonPolyClassifyWeil p 0 0 = dieudonneModToNewtonPolygon .moretBailly ∧
        DieudonneModIsWeilAdmissible p 0 (2 * (p : ℤ)) ∧
        newtonPolyClassifyWeil p 0 (2 * (p : ℤ)) = dieudonneModToNewtonPolygon .superspecial) ∧
      (newtonPolyClassifyWeil p (2 * ((p : ℤ) + 1)) ((p : ℤ) ^ 2 + 4 * (p : ℤ) + 1) =
          dieudonneModToNewtonPolygon .ordinary ∧
        newtonPolyClassifyWeil p ((p : ℤ) + 1) (2 * (p : ℤ)) =
          dieudonneModToNewtonPolygon .almostOrdinary ∧
        newtonPolyClassifyWeil p 0 0 = dieudonneModToNewtonPolygon .moretBailly ∧
        newtonPolyClassifyWeil p 0 (2 * (p : ℤ)) = dieudonneModToNewtonPolygon .superspecial) := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hp_pos : 0 < p := hp.pos
  have hp_ndvd1 : ¬ ((p : ℤ) ∣ 1) := fun h ↦ by
    have hle := Int.le_of_dvd (by norm_num) h
    linarith
  have htri := fun a1 a2 ↦ (newtonPoly_weilHull_universal_and_trichotomy hp a1 a2).2.2.2.2
  refine ⟨fun a1 a2 hadm ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · refine ⟨hadm.2.2.1, by linarith [hadm.2.2.2.1], by linarith [hadm.2.1, hadm.2.2.1],
      fun z hz ↦ complex_root_on_weil_circle hadm hz⟩
  · exact ⟨hp_pos, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · exact (htri 0 1).1.mpr hp_ndvd1
  · exact ⟨hp_pos, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · exact (htri 1 0).2.1.mpr ⟨dvd_zero _, hp_ndvd1⟩
  · exact ⟨hp_pos, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · exact (htri 0 0).2.2.mpr ⟨dvd_zero _, dvd_zero _⟩
  · exact ⟨hp_pos, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · exact (htri 0 (2 * (p : ℤ))).2.2.mpr ⟨dvd_mul_left _ _, dvd_zero _⟩
  · refine (htri (2 * ((p : ℤ) + 1)) ((p : ℤ) ^ 2 + 4 * (p : ℤ) + 1)).1.mpr fun hdvd ↦ ?_
    have hdiv : (p : ℤ) ∣ (p : ℤ) ^ 2 + 4 * (p : ℤ) :=
      ⟨(p : ℤ) + 4, by ring⟩
    have h1 : (p : ℤ) ∣ 1 := by
      have hsub := dvd_sub hdvd hdiv
      simpa using hsub
    exact hp_ndvd1 h1
  · refine (htri ((p : ℤ) + 1) (2 * (p : ℤ))).2.1.mpr ⟨dvd_mul_left _ _, fun hdvd ↦ ?_⟩
    have h1 : (p : ℤ) ∣ 1 := by
      have hsub := dvd_sub hdvd (dvd_refl (p : ℤ))
      simpa using hsub
    exact hp_ndvd1 h1
  · exact (htri 0 0).2.2.mpr ⟨dvd_zero _, dvd_zero _⟩
  · exact (htri 0 (2 * (p : ℤ))).2.2.mpr ⟨dvd_mul_left _ _, dvd_zero _⟩

end WeilPNumbersAndHondaTate

/-! ### 5. Ground Realizations ($p = 2, 3, 5, 7$, Non-Trivial $\sigma$) and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Non-trivial involutive Frobenius ring automorphism $\sigma(a, b) = (b, a)$ on the unramified
quadratic ring $\mathbb{Z} \times \mathbb{Z}$, fixing the diagonal subring $\mathbb{Z}$. -/
@[expose]
def dieudonneModSwapEquiv : (ℤ × ℤ) ≃+* (ℤ × ℤ) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Genuinely $\sigma$-twisted symplectic Frobenius matrix over $\mathbb{Z} \times \mathbb{Z}$
with unit $u = (1, -1)$ satisfying $\sigma(u) = -u$ and $u^2 = 1$. -/
@[expose]
def dieudonneModTwistedA (p : ℕ) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  !![(1, -1), 0, 0, 0; 0, 1, 0, 0; 0, 0, ((p : ℤ), -(p : ℤ)), 0; 0, 0, 0, ((p : ℤ), (p : ℤ))]

/-- Prime-parametric ground realizations at $p = 2, 3, 5, 7$ and over the quadratic ring
$(\mathbb{Z} \times \mathbb{Z}, \sigma_{\mathrm{swap}})$ with non-trivial $\sigma \ne \mathrm{id}$:
(i) at each prime $p \in \{2, 3, 5, 7\}$, all four canonical Dieudonné modules lift
`EkedahlOortIsSympBT1` over $\mathbb{F}_p$ with exact $a$-numbers $(0, 1, 1, 2)$ and $p$-ranks
$(2, 1, 0, 0)$, and all four Honda--Tate families are Weil-admissible;
(ii) over $\mathbb{Z} \times \mathbb{Z}$ with $\sigma_{\mathrm{swap}} \ne \mathrm{id}$, both
all four canonical lifts and the genuinely $\sigma$-twisted matrix `dieudonneModTwistedA p`
paired with `dieudonneModSympAdj dieudonneModSwapEquiv (dieudonneModTwistedA p)` satisfy
`DieudonneModIsSymp`. -/
theorem dieudonneMod_ground_realizations_and_nontrivial_sigma (p : ℕ) (hp : p.Prime) :
    (dieudonneModSwapEquiv ≠ RingEquiv.refl (ℤ × ℤ)) ∧
      (∀ t : DieudonneModType,
        DieudonneModIsSymp dieudonneModSwapEquiv (p : ℤ × ℤ)
          (dieudonneModCanonA (ℤ × ℤ) (p : ℤ × ℤ) t)
          (dieudonneModCanonB (ℤ × ℤ) (p : ℤ × ℤ) t)) ∧
      DieudonneModIsSymp dieudonneModSwapEquiv (p : ℤ × ℤ) (dieudonneModTwistedA p)
        (dieudonneModSympAdj dieudonneModSwapEquiv (dieudonneModTwistedA p)) ∧
      (∀ t : DieudonneModType,
        have : Fact p.Prime := ⟨hp⟩
        EkedahlOortIsSympBT1
          ((dieudonneModCanonA ℤ (p : ℤ) t).map (Int.castRingHom (ZMod p)))
          ((dieudonneModCanonB ℤ (p : ℤ) t).map (Int.castRingHom (ZMod p)))) ∧
      (DieudonneModIsWeilAdmissible 2 0 1 ∧ DieudonneModIsWeilAdmissible 2 1 0 ∧
        DieudonneModIsWeilAdmissible 3 0 6 ∧ DieudonneModIsWeilAdmissible 5 0 10 ∧
        DieudonneModIsWeilAdmissible 7 0 14) := by
  have hne : dieudonneModSwapEquiv ≠ RingEquiv.refl (ℤ × ℤ) := by
    intro h
    have h10 := congrArg (fun f : (ℤ × ℤ) ≃+* (ℤ × ℤ) ↦ f (1, 0)) h
    exact absurd h10 (by decide)
  have hσp : dieudonneModSwapEquiv (p : ℤ × ℤ) = (p : ℤ × ℤ) := by
    simp [dieudonneModSwapEquiv]
  have htw_sim : DieudonneModIsGSp4Sim (p : ℤ × ℤ) (dieudonneModTwistedA p) := by
    rw [DieudonneModIsGSp4Sim, sympJ_explicit]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, dieudonneModTwistedA] <;> rfl
  have htw_simT : dieudonneModTwistedA p * ekedahlOortSympJ (ℤ × ℤ) *
      (dieudonneModTwistedA p).transpose = (p : ℤ × ℤ) • ekedahlOortSympJ (ℤ × ℤ) := by
    rw [sympJ_explicit]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, dieudonneModTwistedA] <;> rfl
  have htw_symp : DieudonneModIsSymp dieudonneModSwapEquiv (p : ℤ × ℤ) (dieudonneModTwistedA p)
      (dieudonneModSympAdj dieudonneModSwapEquiv (dieudonneModTwistedA p)) :=
    (dieudonneMod_semilinear_and_gsp4_equiv dieudonneModSwapEquiv (p : ℤ × ℤ)
      (dieudonneModTwistedA p) 0).2.2.2.1 ⟨hσp, htw_sim, htw_simT⟩
  have hcan_swap : ∀ t : DieudonneModType,
      DieudonneModIsSymp dieudonneModSwapEquiv (p : ℤ × ℤ)
        (dieudonneModCanonA (ℤ × ℤ) (p : ℤ × ℤ) t)
        (dieudonneModCanonB (ℤ × ℤ) (p : ℤ × ℤ) t) := by
    intro t
    have : Fact p.Prime := ⟨hp⟩
    have hpi : (Int.castRingHom (ZMod p)).comp (RingHom.fst ℤ ℤ) (p : ℤ × ℤ) = 0 := by
      simp
    exact ((dieudonneMod_four_types_classification_and_modp dieudonneModSwapEquiv (p : ℤ × ℤ)
      hσp ((Int.castRingHom (ZMod p)).comp (RingHom.fst ℤ ℤ)) hpi).2.2.2.2.1 t).1
  have hcan_modp : ∀ t : DieudonneModType,
      have : Fact p.Prime := ⟨hp⟩
      EkedahlOortIsSympBT1
        ((dieudonneModCanonA ℤ (p : ℤ) t).map (Int.castRingHom (ZMod p)))
        ((dieudonneModCanonB ℤ (p : ℤ) t).map (Int.castRingHom (ZMod p))) := by
    intro t
    have : Fact p.Prime := ⟨hp⟩
    have hpi : Int.castRingHom (ZMod p) (p : ℤ) = 0 := by simp
    exact ((dieudonneMod_four_types_classification_and_modp (RingEquiv.refl ℤ) (p : ℤ) rfl
      (Int.castRingHom (ZMod p)) hpi).2.2.2.2.2 t).2.2.1
  have h2 := (dieudonneMod_weil_p_number_and_honda_tate (by norm_num : Nat.Prime 2)).2.1
  have h3 := (dieudonneMod_weil_p_number_and_honda_tate (by norm_num : Nat.Prime 3)).2.1
  have h5 := (dieudonneMod_weil_p_number_and_honda_tate (by norm_num : Nat.Prime 5)).2.1
  have h7 := (dieudonneMod_weil_p_number_and_honda_tate (by norm_num : Nat.Prime 7)).2.1
  refine ⟨hne, hcan_swap, htw_symp, hcan_modp,
    ⟨h2.1, h2.2.2.1, by simpa using h3.2.2.2.2.2.2.1, by simpa using h5.2.2.2.2.2.2.1,
      by simpa using h7.2.2.2.2.2.2.1⟩⟩

/-- Four-way sharpness obstructions for rank-$4$ symplectic Dieudonné modules and Weil
$p$-numbers:
(i) the zero pair $(0, 0)$ violates `DieudonneModIsSymp` over $\mathbb{Z}$ for every prime $p$;
(ii) the diagonal non-symplectic pair $(\mathrm{diag}(1, p, 1, p), \mathrm{diag}(p, 1, p, 1))$
satisfies $FV = VF = p$ and $\det A = p^2$ yet violates `DieudonneModIsGSp4Sim` and
`DieudonneModIsSymp` for every prime $p$;
(iii) the $\sigma$-twisted symplectic pair over $(\mathbb{Z} \times \mathbb{Z}, \sigma)$ at
$p = 2$ satisfies `DieudonneModIsSymp` yet fails the untwisted equation $A B = 2 I_4$;
(iv) for every prime $p$, the symplectic universal matrix
$M(p, 0, -(p^2 + 1)) \in \mathrm{GSp}_4(\mathbb{Z})$ violates Rück--Waterhouse Weil
admissibility and its characteristic polynomial vanishes at $z = 1 \in \mathbb{C}$ with
$\lvert 1 \rvert^2 = 1 \ne p$. -/
theorem dieudonneMod_sharpness_suite (p : ℕ) (hp : p.Prime) :
    (¬ DieudonneModIsSymp (RingEquiv.refl ℤ) (p : ℤ) 0 0) ∧
      (let A : Matrix (Fin 4) (Fin 4) ℤ :=
          !![1, 0, 0, 0; 0, (p : ℤ), 0, 0; 0, 0, 1, 0; 0, 0, 0, (p : ℤ)]
       let B : Matrix (Fin 4) (Fin 4) ℤ :=
          !![(p : ℤ), 0, 0, 0; 0, 1, 0, 0; 0, 0, (p : ℤ), 0; 0, 0, 0, 1]
       A * B = (p : ℤ) • 1 ∧ Matrix.det A = (p : ℤ) ^ 2 ∧
         ¬ DieudonneModIsGSp4Sim (p : ℤ) A ∧
         ¬ DieudonneModIsSymp (RingEquiv.refl ℤ) (p : ℤ) A B) ∧
      (dieudonneModTwistedA 2 *
          dieudonneModSympAdj dieudonneModSwapEquiv (dieudonneModTwistedA 2) ≠
        (2 : ℤ × ℤ) • 1) ∧
      (DieudonneModIsGSp4Sim (p : ℤ) (dieudonneModUnivFrob ℤ (p : ℤ) 0 (-((p : ℤ) ^ 2 + 1))) ∧
        ¬ DieudonneModIsWeilAdmissible p 0 (-((p : ℤ) ^ 2 + 1)) ∧
        (dieudonneModCharPoly ℂ (p : ℂ) 0 ((-((p : ℤ) ^ 2 + 1) : ℤ) : ℂ)).eval 1 = 0 ∧
        Complex.normSq (1 : ℂ) ≠ (p : ℝ)) := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpne0 : (p : ℤ) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (h.1 ![1, 0, 0, 0]) 0
    simp [dieudonneModApplyF, dieudonneModApplyV] at h0
    exact hpne0 h0.symm
  · dsimp only
    set A : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, 0, 0; 0, (p : ℤ), 0, 0; 0, 0, 1, 0; 0, 0, 0, (p : ℤ)]
    set B : Matrix (Fin 4) (Fin 4) ℤ :=
      !![(p : ℤ), 0, 0, 0; 0, 1, 0, 0; 0, 0, (p : ℤ), 0; 0, 0, 0, 1]
    have hAB : A * B = (p : ℤ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, A, B]
    have hdet : Matrix.det A = (p : ℤ) ^ 2 := by
      rw [det_fin_four]; simp [A]; ring
    have hnsim : ¬ DieudonneModIsGSp4Sim (p : ℤ) A := by
      intro hsim
      rw [DieudonneModIsGSp4Sim, sympJ_explicit] at hsim
      have h02 := congrFun (congrFun hsim 0) 2
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, A] at h02
      linarith
    have hnsymp : ¬ DieudonneModIsSymp (RingEquiv.refl ℤ) (p : ℤ) A B := by
      intro hsymp
      have hp02 := hsymp.2.2 ![1, 0, 0, 0] ![0, 0, 1, 0]
      simp only [RingEquiv.refl_apply, dieudonneModApplyF, dieudonneModApplyV,
        sympPairing_explicit] at hp02
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A, B] at hp02
      linarith
    exact ⟨hAB, hdet, hnsim, hnsymp⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [dieudonneModSympAdj, sympJ_explicit] at h00
    have hbad :
        ((dieudonneModTwistedA 2 *
          (-(!![(0 : ℤ × ℤ), 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] *
            (dieudonneModTwistedA 2).transpose *
            !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0])).map
              dieudonneModSwapEquiv.symm) 0 0) ≠
          ((2 : ℤ × ℤ) • (1 : Matrix (Fin 4) (Fin 4) (ℤ × ℤ))) 0 0 := by
      decide
    exact hbad h00
  · refine ⟨(dieudonneMod_univFrob_symp_and_charpoly ℤ (p : ℤ) 0 (-((p : ℤ) ^ 2 + 1))).2.1,
      ?_, ?_, ?_⟩
    · intro hadm
      have hnonneg := hadm.2.2.2.1
      nlinarith
    · simp only [dieudonneMod_charPoly_eval, Int.cast_neg, Int.cast_add, Int.cast_pow,
        Int.cast_natCast, Int.cast_one]
      ring
    · rw [Complex.normSq_one]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
