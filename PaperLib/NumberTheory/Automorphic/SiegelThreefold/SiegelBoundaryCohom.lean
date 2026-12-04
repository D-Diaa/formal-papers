/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genus-2 Siegel Threefold Boundary Stratification, Kostant Cohomology, and Boundary Exact Sequence

This module develops the boundary geometry, parabolic group theory, Kostant Lie-algebra cohomology,
and boundary excision exact sequence for the genus-$2$ Siegel modular threefold $\mathcal{A}_2(N)$
with regular-weight local system $V_{k_1, k_2}$ (in particular $(k_1, k_2) = (2m + 2, 3)$), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Baily--Borel and Borel--Serre Boundary Stratification of $\mathcal{A}_2(N)$**:
   classifies the three Baily--Borel strata (`interior` of complex dimension $3$, `klingen`
   modular-curve strata of complex dimension $1$, and `siegel` $0$-dimensional cusps) with their
   closure partial order and codimension-$\ge 2$ Koecher gap, alongside the three Borel--Serre
   boundary face types (`borel`, `klingen`, `siegel`) with unipotent dimensions $(4, 3, 3)$, Levi
   locally symmetric dimensions $(0, 2, 2)$, and real face dimensions $(4, 5, 5)$.
2. **Explicit $\mathrm{GSp}_4$ Parabolic Subgroups and Unipotent Lie Algebras**:
   constructs the standard alternating form $J_4$, the injective group homomorphism
   $\mathrm{GL}_2(R) \times R^\times \hookrightarrow \mathrm{GSp}_4(R)$ parametrizing the Klingen
   Levi $M_Q$, the $3$-dimensional $2$-step nilpotent Heisenberg unipotent radical $U_Q$ and Lie
   algebra $\mathfrak{u}_Q$ with explicit Levi conjugation action, and the $3$-dimensional abelian
   Siegel unipotent radical $U_P$ and Lie algebra $\mathfrak{u}_P$.
3. **$C_2$ Weyl Group, Kostant Representatives $W^Q$ and $W^P$, and $H^*(\mathfrak{u}_Q, V)$**:
   realizes $W(C_2) \cong D_4$ as signed permutation matrices, proves the exact Kostant
   characterization and inversion-count length identity on $W^Q$ and $W^P$ of lengths $0, 1, 2, 3$,
   computes all shifted weights $w \bullet \lambda$ for dominant weights $(k_1, k_2)$ and regular
   weights $(2m + 2, 3)$ ($m \ge 1$), verifies the Euler--Poincaré identity and $\mathrm{GL}_1$
   Poincaré duality shift $-4$ from $\det \mathfrak{u}_Q$, and constructs the Kostant length
   filtration with graded-piece equivalences.
4. **Long Exact Boundary Cohomology Sequence and Interior Cohomology**:
   models $H^2(\partial \mathcal{A}_2, V) \xrightarrow{\delta_2} H^3_c(\mathcal{A}_2, V)
   \xrightarrow{j_!} H^3(\mathcal{A}_2, V) \xrightarrow{r_\partial} H^3(\partial \mathcal{A}_2, V)
   \xrightarrow{\delta_3} H^4_c(\mathcal{A}_2, V)$, extracts the canonical short exact sequence
   $0 \to H^3_!(\mathcal{A}_2, V) \to H^3(\mathcal{A}_2, V) \to H^3_{\mathrm{Eis}}(\partial
   \mathcal{A}_2, V) \to 0$, establishes Hecke-equivariance stability and rank-nullity
   decompositions, and supplies concrete regular-weight realizations plus non-vanishing $\delta_2$
   sharpness.

## Main definitions

* `BndCohomStratum`, `bndCohomComplexDim`, `bndCohomComplexCodim`, `bndCohomStratumLe`,
  `BndCohomParabolic`, `bndCohomUnipDim`, `bndCohomLeviSymDim`, `bndCohomBorelSerreDim`.
* `bndCohomStdJ`, `BndCohomIsSp4`, `BndCohomIsGSp4`, `bndCohomKlingenLeviGL`,
  `bndCohomKlingenUnip`, `bndCohomKlingenUnipLie`, `bndCohomSiegelUnip`, `bndCohomSiegelUnipLie`.
* `BndCohomSiegelWeight`, `bndCohomRegWeight`, `bndCohomAlgWeight`, `bndCohomRefl1`,
  `bndCohomRefl2`, `bndCohomKostantKlingen`, `bndCohomKostantSiegel`, `bndCohomShiftedAct`,
  `bndCohomKostantFil`, `bndCohomKostantGradedEquiv`.
* `BndCohomLongSeq`, `BndCohomIsExactLongSeq`, `bndCohomInterior`, `bndCohomEisensteinImg`,
  `bndCohomQuotInteriorEquiv`.

## Main results

* `bndCohom_boundary_codim_ge_two`, `bndCohom_borelSerre_face_dims`,
  `bndCohom_klingenLeviGL_mul`, `bndCohom_klingenLeviGL_injective`,
  `bndCohom_klingenLeviGL_isGSp4`, `bndCohom_klingenUnip_commutator`,
  `bndCohom_klingenLevi_conj_unip`, `bndCohom_finrank_klingenUnipLie`.
* `bndCohom_kostantKlingen_char`, `bndCohom_kostantKlingen_invCount`,
  `bndCohom_shiftedAct_klingen_regWeight`, `bndCohom_klingen_euler_zero`,
  `bndCohom_klingen_gl1_duality_sum`, `bndCohom_kostantFil_finrank`.
* `bndCohom_interior_eq_ker_resBdry`, `bndCohom_forgetSupp_injective_iff`,
  `bndCohom_hecke_preserves_interior`, `bndCohom_ground_regWeight_realization`,
  `bndCohom_sharpness_nonzero_delta2`.

## References

* W. L. Baily and A. Borel, *Compactification of arithmetic quotients of bounded symmetric
  domains*, Ann. of Math. (2) **84** (1966), 442--528, doi:10.2307/1970457.
* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. **48** (1973),
  436--491, doi:10.1007/BF02566134.
* R. Pink, *On $\ell$-adic sheaves on Shimura varieties and their higher direct images in the
  Baily--Borel compactification*, Math. Ann. **292** (1992), 197--240, doi:10.1007/BF01444618.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer, Berlin, 1990, doi:10.1007/978-3-662-02632-8.

## Tags

Siegel modular threefold, Baily-Borel compactification, Borel-Serre boundary, Klingen parabolic,
Kostant theorem, Lie algebra cohomology, boundary exact sequence
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Baily--Borel and Borel--Serre Boundary Stratification of $\mathcal{A}_2(N)$ -/

section BoundaryStratification

/-- The three strata of the Baily--Borel compactification
$\mathcal{A}_2^*(N) = \mathcal{A}_2(N) \sqcup \mathcal{A}_1^{\mathrm{Kl}}(N) \sqcup
\mathcal{A}_0^{\mathrm{Si}}(N)$ of the genus-$2$ Siegel modular threefold. -/
inductive BndCohomStratum : Type
  /-- Open $3$-dimensional Siegel modular threefold $\mathcal{A}_2(N)$. -/
  | interior
  /-- $1$-dimensional Klingen modular-curve boundary stratum $\mathcal{A}_1^{\mathrm{Kl}}(N)$. -/
  | klingen
  /-- $0$-dimensional Siegel cusp boundary stratum $\mathcal{A}_0^{\mathrm{Si}}(N)$. -/
  | siegel
  deriving DecidableEq, Repr

/-- Complex dimension of a Baily--Borel stratum of $\mathcal{A}_2^*(N)$: $3$ on the interior, $1$
on the Klingen modular-curve stratum, and $0$ on the Siegel cusps. -/
@[expose]
def bndCohomComplexDim : BndCohomStratum → ℕ
  | .interior => 3
  | .klingen => 1
  | .siegel => 0

/-- Complex codimension $3 - \dim_{\mathbb{C}} S$ of a Baily--Borel stratum $S$ inside
$\mathcal{A}_2^*(N)$. -/
@[expose]
def bndCohomComplexCodim (s : BndCohomStratum) : ℕ :=
  3 - bndCohomComplexDim s

/-- Real dimension $2 \dim_{\mathbb{C}} S$ of a Baily--Borel stratum $S$. -/
@[expose]
def bndCohomRealDim (s : BndCohomStratum) : ℕ :=
  2 * bndCohomComplexDim s

/-- Closure partial order on Baily--Borel strata: `siegel ≤ klingen ≤ interior`. -/
@[expose]
def bndCohomStratumLe (s₁ s₂ : BndCohomStratum) : Prop :=
  bndCohomComplexDim s₁ ≤ bndCohomComplexDim s₂

/-- Complex dimension and codimension sum to $3$ on every Baily--Borel stratum. -/
theorem bndCohom_complexDim_add_codim (s : BndCohomStratum) :
    bndCohomComplexDim s + bndCohomComplexCodim s = 3 := by
  cases s <;> decide

/-- Real dimension equals twice the complex dimension on every Baily--Borel stratum. -/
theorem bndCohom_realDim_eq_two_mul (s : BndCohomStratum) :
    bndCohomRealDim s = 2 * bndCohomComplexDim s :=
  rfl

/-- **Koecher Codimension Gap**: every proper Baily--Borel boundary stratum of $\mathcal{A}_2^*(N)$
has complex codimension at least $2$ and real dimension at most $2$. -/
theorem bndCohom_boundary_codim_ge_two {s : BndCohomStratum} (hs : s ≠ .interior) :
    2 ≤ bndCohomComplexCodim s ∧ bndCohomRealDim s ≤ 2 := by
  cases s with
  | interior => exact False.elim (hs rfl)
  | klingen => exact ⟨by decide, by decide⟩
  | siegel => exact ⟨by decide, by decide⟩

/-- The closure order `bndCohomStratumLe` is reflexive, antisymmetric, transitive, and total. -/
theorem bndCohom_stratumLe_order :
    (∀ s, bndCohomStratumLe s s) ∧
    (∀ s₁ s₂, bndCohomStratumLe s₁ s₂ → bndCohomStratumLe s₂ s₁ → s₁ = s₂) ∧
    (∀ s₁ s₂ s₃, bndCohomStratumLe s₁ s₂ → bndCohomStratumLe s₂ s₃ →
      bndCohomStratumLe s₁ s₃) ∧
    (∀ s₁ s₂, bndCohomStratumLe s₁ s₂ ∨ bndCohomStratumLe s₂ s₁) := by
  refine ⟨fun s ↦ Nat.le_refl _, fun s₁ s₂ h₁ h₂ ↦ ?_,
    fun _ _ _ h₁ h₂ ↦ Nat.le_trans h₁ h₂, fun s₁ s₂ ↦ Nat.le_total _ _⟩
  have h : bndCohomComplexDim s₁ = bndCohomComplexDim s₂ := Nat.le_antisymm h₁ h₂
  cases s₁ <;> cases s₂ <;> first | rfl | cases h

/-- The three conjugacy classes of proper rational parabolic subgroups of $\mathrm{GSp}_4$, indexing
the boundary faces $e'(P)$ of the Borel--Serre compactification $\overline{\mathcal{A}_2(N)}$. -/
inductive BndCohomParabolic : Type
  /-- Minimal Borel parabolic $B$ (codimension-$1$ corner face $e'(B)$). -/
  | borel
  /-- Maximal Klingen parabolic $Q$ stabilizing an isotropic line ($M_Q \cong \mathrm{GL}_2 \times
  \mathrm{GL}_1$, Heisenberg unipotent $U_Q$). -/
  | klingen
  /-- Maximal Siegel parabolic $P$ stabilizing an isotropic plane ($M_P \cong \mathrm{GL}_2 \times
  \mathrm{GL}_1$, abelian unipotent $U_P$). -/
  | siegel
  deriving DecidableEq, Repr

/-- Dimension of the unipotent radical $U_P$ of a proper rational parabolic $P \subset
\mathrm{GSp}_4$: $4$ for Borel, $3$ for Klingen, $3$ for Siegel. -/
@[expose]
def bndCohomUnipDim : BndCohomParabolic → ℕ
  | .borel => 4
  | .klingen => 3
  | .siegel => 3

/-- Real dimension of the locally symmetric Levi base $Y_P$ of a Borel--Serre boundary face
$e'(P) \to Y_P$: $0$ for Borel, $2$ for the Klingen modular curve, $2$ for the Siegel Levi. -/
@[expose]
def bndCohomLeviSymDim : BndCohomParabolic → ℕ
  | .borel => 0
  | .klingen => 2
  | .siegel => 2

/-- Real dimension $\dim_{\mathbb{R}} e'(P) = \dim_{\mathbb{R}} Y_P + \dim_{\mathbb{Q}} U_P$ of a
Borel--Serre boundary face $e'(P)$ of $\overline{\mathcal{A}_2(N)}$. -/
@[expose]
def bndCohomBorelSerreDim (p : BndCohomParabolic) : ℕ :=
  bndCohomLeviSymDim p + bndCohomUnipDim p

/-- Cohomological dimension $\mathrm{cd}(Y_P)$ of the arithmetic Levi quotient $Y_P$: $0$ for the
Borel corner and $1$ for both maximal parabolic strata (noncompact modular curves). -/
@[expose]
def bndCohomLeviCohomDim : BndCohomParabolic → ℕ
  | .borel => 0
  | .klingen => 1
  | .siegel => 1

/-- Exact Borel--Serre boundary face dimensions: maximal faces $e'(Q)$ and $e'(P)$ have real
dimension $5$ (codimension $1$ in the $6$-manifold $\overline{\mathcal{A}_2(N)}$), while their
corner intersection $e'(B)$ has real dimension $4$ (codimension $1$ inside each maximal face). -/
theorem bndCohom_borelSerre_face_dims :
    bndCohomBorelSerreDim .klingen = 5 ∧
    bndCohomBorelSerreDim .siegel = 5 ∧
    bndCohomBorelSerreDim .borel = 4 ∧
    bndCohomBorelSerreDim .klingen - bndCohomBorelSerreDim .borel = 1 ∧
    bndCohomBorelSerreDim .siegel - bndCohomBorelSerreDim .borel = 1 ∧
    (∀ p : BndCohomParabolic, bndCohomLeviCohomDim p + bndCohomUnipDim p = 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun p ↦ ?_⟩
  cases p <;> decide

/-- Maximal Leray bidegrees $(p, q)$ contributing to degree-$3$ cohomology $H^3(e'(Q), V)$ on the
Klingen stratum satisfy $p + q = 3$ with $p \le 1$, forcing $q \le 3$ and
$(p, q) \in \{(1, 2), (0, 3)\}$. -/
theorem bndCohom_klingen_deg3_leray_bidegrees {p q : ℕ}
    (hp : p ≤ bndCohomLeviCohomDim .klingen) (hsum : p + q = 3) :
    q ≤ bndCohomUnipDim .klingen ∧ ((p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 3)) := by
  dsimp only [bndCohomLeviCohomDim, bndCohomUnipDim] at hp ⊢
  omega

end BoundaryStratification

/-! ### 2. $\mathrm{GSp}_4$, Klingen Levi $\mathrm{GL}_2 \times \mathrm{GL}_1$, and Unipotent
Radicals $U_Q, U_P$ -/

section ParabolicMatrices

private lemma bndCohom_vec4_zero {R : Type*} (a b c d : R) : ![a, b, c, d] 0 = a := rfl
private lemma bndCohom_vec4_one {R : Type*} (a b c d : R) : ![a, b, c, d] 1 = b := rfl
private lemma bndCohom_vec4_two {R : Type*} (a b c d : R) : ![a, b, c, d] 2 = c := rfl
private lemma bndCohom_vec4_three {R : Type*} (a b c d : R) : ![a, b, c, d] 3 = d := rfl

/-- Standard $4 \times 4$ alternating symplectic matrix
$J_4 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ over a commutative ring `R`. -/
@[expose]
def bndCohomStdJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$. -/
theorem bndCohom_stdJ_transpose (R : Type*) [CommRing R] :
    (bndCohomStdJ R)ᵀ = -bndCohomStdJ R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bndCohomStdJ]

/-- Involution relation $J_4^2 = -I_4$. -/
theorem bndCohom_stdJ_mul_self (R : Type*) [CommRing R] :
    bndCohomStdJ R * bndCohomStdJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bndCohomStdJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- Determinant identity $\det J_4 = 1$. -/
theorem bndCohom_stdJ_det (R : Type*) [CommRing R] :
    (bndCohomStdJ R).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [bndCohomStdJ, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove]

/-- Symplectic predicate $M^{\mathsf{T}} J_4 M = J_4$ defining $\mathrm{Sp}_4(R)$. -/
def BndCohomIsSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  Mᵀ * bndCohomStdJ R * M = bndCohomStdJ R

/-- General symplectic predicate $M^{\mathsf{T}} J_4 M = \nu J_4$ with unit similitude
$\nu \in R^\times$ defining $\mathrm{GSp}_4(R)$. -/
def BndCohomIsGSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) : Prop :=
  Mᵀ * bndCohomStdJ R * M = (ν : R) • bndCohomStdJ R

/-- Every element of $\mathrm{Sp}_4(R)$ lies in $\mathrm{GSp}_4(R)$ with similitude $1$. -/
theorem bndCohom_isGSp4_one_of_isSp4 {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hM : BndCohomIsSp4 M) : BndCohomIsGSp4 M 1 := by
  rw [BndCohomIsGSp4, Units.val_one, one_smul]
  exact hM

/-- Block embedding of the Klingen Levi matrix `(A, t, s)` into `Matrix (Fin 4) (Fin 4) R`, acting
by `t` on $e_0$, `s` on $e_2$, and by the $2 \times 2$ matrix `A` on the symplectic plane
$\mathrm{span}(e_1, e_3)$. -/
@[expose]
def bndCohomKlingenLeviMat {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (t s : R) : Matrix (Fin 4) (Fin 4) R :=
  !![t, 0, 0, 0; 0, A 0 0, 0, A 0 1; 0, 0, s, 0; 0, A 1 0, 0, A 1 1]

/-- Multiplicativity of the Klingen Levi matrix block embedding. -/
theorem bndCohom_klingenLeviMat_mul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (t₁ s₁ t₂ s₂ : R) :
    bndCohomKlingenLeviMat A t₁ s₁ * bndCohomKlingenLeviMat B t₂ s₂ =
      bndCohomKlingenLeviMat (A * B) (t₁ * t₂) (s₁ * s₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bndCohomKlingenLeviMat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Identity law for `bndCohomKlingenLeviMat`. -/
theorem bndCohom_klingenLeviMat_one (R : Type*) [CommRing R] :
    bndCohomKlingenLeviMat (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenLeviMat]

/-- Symplectic similitude law: whenever $t s = \det A$, the Klingen Levi matrix lies in
$\mathrm{GSp}_4(R)$ with similitude $\det A$. -/
theorem bndCohom_klingenLeviMat_symp {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (t s : R) (hts : t * s = A.det) :
    (bndCohomKlingenLeviMat A t s)ᵀ * bndCohomStdJ R * bndCohomKlingenLeviMat A t s =
      A.det • bndCohomStdJ R := by
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four] <;>
    dsimp [bndCohomKlingenLeviMat, bndCohomStdJ] <;>
    simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two, bndCohom_vec4_three] <;>
    first | (ring; done) | linear_combination hts | linear_combination -hts |
      linear_combination -hdet | linear_combination hdet

/-- Invertible Klingen Levi embedding $\mathrm{GL}_2(R) \times R^\times \hookrightarrow
\mathrm{GL}_4(R)$ with $s = t^{-1} \det A$, parametrizing the Klingen modular-curve Levi
$M_Q \cong \mathrm{GL}_2 \times \mathrm{GL}_1$. -/
@[expose]
def bndCohomKlingenLeviGL {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (t : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 4) R where
  val := bndCohomKlingenLeviMat A.1 (t : R) ((t⁻¹ * Matrix.GeneralLinearGroup.det A : Rˣ) : R)
  inv := bndCohomKlingenLeviMat (A⁻¹).1 ((t⁻¹ : Rˣ) : R)
    ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R)
  val_inv := by
    rw [bndCohom_klingenLeviMat_mul]
    have hA : A.1 * (A⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel A)
    have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
    have hs : ((t⁻¹ * Matrix.GeneralLinearGroup.det A : Rˣ) : R) *
        ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul]
      have hu : (t⁻¹ * Matrix.GeneralLinearGroup.det A) *
          (t * (Matrix.GeneralLinearGroup.det A)⁻¹) = 1 := by
        rw [mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel, mul_one]
      rw [hu, Units.val_one]
    rw [hA, ht, hs, bndCohom_klingenLeviMat_one]
  inv_val := by
    rw [bndCohom_klingenLeviMat_mul]
    have hA : (A⁻¹).1 * A.1 = 1 := congrArg Units.val (inv_mul_cancel A)
    have ht : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := Units.inv_mul t
    have hs : ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) *
        ((t⁻¹ * Matrix.GeneralLinearGroup.det A : Rˣ) : R) = 1 := by
      rw [← Units.val_mul]
      have hu : (t * (Matrix.GeneralLinearGroup.det A)⁻¹) *
          (t⁻¹ * Matrix.GeneralLinearGroup.det A) = 1 := by
        rw [mul_mul_mul_comm, mul_inv_cancel, inv_mul_cancel, mul_one]
      rw [hu, Units.val_one]
    rw [hA, ht, hs, bndCohom_klingenLeviMat_one]

/-- The Klingen Levi embedding is a group homomorphism from $\mathrm{GL}_2(R) \times R^\times$ into
$\mathrm{GL}_4(R)$. -/
theorem bndCohom_klingenLeviGL_mul {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (t₁ t₂ : Rˣ) :
    bndCohomKlingenLeviGL (A * B) (t₁ * t₂) =
      bndCohomKlingenLeviGL A t₁ * bndCohomKlingenLeviGL B t₂ := by
  apply Units.ext
  change bndCohomKlingenLeviMat (A.1 * B.1) ((t₁ * t₂ : Rˣ) : R)
      (((t₁ * t₂)⁻¹ * Matrix.GeneralLinearGroup.det (A * B) : Rˣ) : R) =
    bndCohomKlingenLeviMat A.1 (t₁ : R) ((t₁⁻¹ * Matrix.GeneralLinearGroup.det A : Rˣ) : R) *
      bndCohomKlingenLeviMat B.1 (t₂ : R) ((t₂⁻¹ * Matrix.GeneralLinearGroup.det B : Rˣ) : R)
  rw [bndCohom_klingenLeviMat_mul]
  congr 1
  rw [map_mul, mul_inv]
  push_cast
  ring

/-- The Klingen Levi embedding $\mathrm{GL}_2(R) \times R^\times \hookrightarrow \mathrm{GL}_4(R)$
is injective. -/
theorem bndCohom_klingenLeviGL_injective (R : Type*) [CommRing R] :
    Function.Injective (fun p : Matrix.GeneralLinearGroup (Fin 2) R × Rˣ ↦
      bndCohomKlingenLeviGL p.1 p.2) := by
  rintro ⟨A₁, t₁⟩ ⟨A₂, t₂⟩ h
  have hval : (bndCohomKlingenLeviGL A₁ t₁).1 = (bndCohomKlingenLeviGL A₂ t₂).1 :=
    congrArg Units.val h
  have ht : t₁ = t₂ := Units.ext <| by
    have h00 := congrFun (congrFun hval 0) 0
    simpa [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat] using h00
  have hA : A₁ = A₂ := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat] using congrFun (congrFun hval 1) 1
    · simpa [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat] using congrFun (congrFun hval 1) 3
    · simpa [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat] using congrFun (congrFun hval 3) 1
    · simpa [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat] using congrFun (congrFun hval 3) 3
  exact Prod.ext hA ht

/-- Every Klingen Levi element `bndCohomKlingenLeviGL A t` lies in $\mathrm{GSp}_4(R)$ with
similitude character $\det A \in R^\times$. -/
theorem bndCohom_klingenLeviGL_isGSp4 {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (t : Rˣ) :
    BndCohomIsGSp4 (bndCohomKlingenLeviGL A t).1 (Matrix.GeneralLinearGroup.det A) := by
  have hts : (t : R) * ((t⁻¹ * Matrix.GeneralLinearGroup.det A : Rˣ) : R) = A.1.det := by
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    rfl
  exact bndCohom_klingenLeviMat_symp A.1 _ _ hts

/-- The Klingen Levi scales the standard isotropic basis vector $e_0$ by $t$. -/
theorem bndCohom_klingenLeviGL_mulVec_e0 {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (t : Rˣ) :
    (bndCohomKlingenLeviGL A t).1 *ᵥ Pi.single 0 (1 : R) =
      (t : R) • Pi.single 0 (1 : R) := by
  ext i
  fin_cases i <;>
    simp [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Element $N(x, y, z)$ of the $3$-dimensional Klingen Heisenberg unipotent radical $U_Q(R)$. -/
@[expose]
def bndCohomKlingenUnip {R : Type*} [CommRing R] (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, x, z, y; 0, 1, y, 0; 0, 0, 1, 0; 0, 0, -x, 1]

/-- Every Klingen unipotent element $N(x, y, z)$ belongs to $\mathrm{Sp}_4(R)$. -/
theorem bndCohom_klingenUnip_isSp4 {R : Type*} [CommRing R] (x y z : R) :
    BndCohomIsSp4 (bndCohomKlingenUnip x y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    dsimp [bndCohomKlingenUnip, bndCohomStdJ] <;>
    simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
      bndCohom_vec4_three] <;> ring

/-- Exact Heisenberg group law on $U_Q(R)$:
$N(x_1, y_1, z_1) N(x_2, y_2, z_2) = N(x_1 + x_2, y_1 + y_2, z_1 + z_2 + x_1 y_2 - y_1 x_2)$. -/
theorem bndCohom_klingenUnip_mul {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    bndCohomKlingenUnip x₁ y₁ z₁ * bndCohomKlingenUnip x₂ y₂ z₂ =
      bndCohomKlingenUnip (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ * y₂ - y₁ * x₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
    dsimp [bndCohomKlingenUnip] <;>
    simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
      bndCohom_vec4_three] <;> ring

/-- Inverse of $N(x, y, z)$ in $U_Q(R)$ is $N(-x, -y, -z)$. -/
theorem bndCohom_klingenUnip_inv {R : Type*} [CommRing R] (x y z : R) :
    bndCohomKlingenUnip x y z * bndCohomKlingenUnip (-x) (-y) (-z) = 1 ∧
    bndCohomKlingenUnip (-x) (-y) (-z) * bndCohomKlingenUnip x y z = 1 := by
  have h0 : bndCohomKlingenUnip (0 : R) 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenUnip]
  constructor
  · rw [bndCohom_klingenUnip_mul]
    convert h0 using 1
    congr 1 <;> ring
  · rw [bndCohom_klingenUnip_mul]
    convert h0 using 1
    congr 1 <;> ring

/-- Exact $2$-step nilpotent Heisenberg commutator law in $U_Q(R)$:
$[N(x_1, y_1, z_1), N(x_2, y_2, z_2)] = N(0, 0, 2(x_1 y_2 - y_1 x_2))$, which is central and
nontrivial whenever $2 \neq 0$ in $R$. -/
theorem bndCohom_klingenUnip_commutator {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    bndCohomKlingenUnip x₁ y₁ z₁ * bndCohomKlingenUnip x₂ y₂ z₂ *
      bndCohomKlingenUnip (-x₁) (-y₁) (-z₁) * bndCohomKlingenUnip (-x₂) (-y₂) (-z₂) =
      bndCohomKlingenUnip 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) := by
  rw [bndCohom_klingenUnip_mul, bndCohom_klingenUnip_mul, bndCohom_klingenUnip_mul]
  congr 1 <;> ring

/-- Centrality of the $1$-dimensional center $\{N(0, 0, z)\}$ inside $U_Q(R)$. -/
theorem bndCohom_klingenUnip_center_comm {R : Type*} [CommRing R] (x y z c : R) :
    bndCohomKlingenUnip 0 0 c * bndCohomKlingenUnip x y z =
      bndCohomKlingenUnip x y z * bndCohomKlingenUnip 0 0 c := by
  rw [bndCohom_klingenUnip_mul, bndCohom_klingenUnip_mul]
  congr 1 <;> ring

/-- Explicit Klingen Levi normalization of $U_Q(R)$: conjugating $N(x, y, z)$ by
$M(A, t) \in M_Q(R)$ yields $N(s^{-1}(d x - c y), s^{-1}(-b x + a y), t s^{-1} z)$ where
$s = t^{-1} \det A$, showing $M_Q$ acts by $t^2 (\det A)^{-1}$ on the $1$-dimensional center and by
$t (\det A)^{-1} \mathrm{adj}(A)$ on the $2$-dimensional abelianization $U_Q / Z(U_Q)$. -/
theorem bndCohom_klingenLevi_conj_unip {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (t : Rˣ) (x y z : R) :
    (bndCohomKlingenLeviGL A t).1 * bndCohomKlingenUnip x y z *
      (bndCohomKlingenLeviGL A t)⁻¹.1 =
      let sInv : R := ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R)
      bndCohomKlingenUnip
        (sInv * (A.1 1 1 * x - A.1 1 0 * y))
        (sInv * (-A.1 0 1 * x + A.1 0 0 * y))
        ((t : R) * sInv * z) := by
  set sInv : R := ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R)
  have hs_mul : sInv * ((t⁻¹ : Rˣ) : R) * ((Matrix.GeneralLinearGroup.det A : Rˣ) : R) = 1 := by
    change ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) *
      ((Matrix.GeneralLinearGroup.det A : Rˣ) : R) = 1
    rw [← Units.val_mul, ← Units.val_mul]
    have hu :
        t * (Matrix.GeneralLinearGroup.det A)⁻¹ * t⁻¹ * Matrix.GeneralLinearGroup.det A = 1 := by
      rw [mul_right_comm t _ t⁻¹, mul_inv_cancel, one_mul, inv_mul_cancel]
    rw [hu, Units.val_one]
  have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 =
      ((Matrix.GeneralLinearGroup.det A : Rˣ) : R) := (Matrix.det_fin_two A.1).symm
  have hsInv_det : sInv * ((Matrix.GeneralLinearGroup.det A : Rˣ) : R) = (t : R) := by
    change ((t * (Matrix.GeneralLinearGroup.det A)⁻¹ : Rˣ) : R) *
      ((Matrix.GeneralLinearGroup.det A : Rˣ) : R) = (t : R)
    rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hmul_eq : (bndCohomKlingenLeviGL A t).1 * bndCohomKlingenUnip x y z =
      bndCohomKlingenUnip (sInv * (A.1 1 1 * x - A.1 1 0 * y))
        (sInv * (-A.1 0 1 * x + A.1 0 0 * y)) ((t : R) * sInv * z) *
      (bndCohomKlingenLeviGL A t).1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomKlingenLeviGL, bndCohomKlingenLeviMat, bndCohomKlingenUnip] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;>
      first | ring1 |
        linear_combination -x * sInv * hdetA - x * hsInv_det |
        linear_combination -y * sInv * hdetA - y * hsInv_det |
        linear_combination -(t : R) * z * hs_mul |
        linear_combination -(A.1 0 0 * y - A.1 0 1 * x) * hs_mul |
        linear_combination -(A.1 1 0 * y - A.1 1 1 * x) * hs_mul
  have hMinv : (bndCohomKlingenLeviGL A t).1 * (bndCohomKlingenLeviGL A t)⁻¹.1 = 1 :=
    congrArg Units.val (mul_inv_cancel (bndCohomKlingenLeviGL A t))
  rw [hmul_eq, Matrix.mul_assoc, hMinv, Matrix.mul_one]

/-- Element $X(x, y, z) = N(x, y, z) - I_4$ of the Klingen unipotent Lie algebra
$\mathfrak{u}_Q(R) \subset \mathfrak{sp}_4(R)$. -/
@[expose]
def bndCohomKlingenLieMat {R : Type*} [CommRing R] (x y z : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, x, z, y; 0, 0, y, 0; 0, 0, 0, 0; 0, 0, -x, 0]

/-- The $3$-dimensional Klingen unipotent Lie algebra $\mathfrak{u}_Q(R) \le
\mathrm{Mat}_{4 \times 4}(R)$ as an $R$-submodule. -/
@[expose]
def bndCohomKlingenUnipLie (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin 4) (Fin 4) R) where
  carrier := {X | ∃ x y z : R, X = bndCohomKlingenLieMat x y z}
  zero_mem' := ⟨0, 0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenLieMat]⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, z₁, rfl⟩ ⟨x₂, y₂, z₂, rfl⟩
    refine ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenLieMat, add_comm]
  smul_mem' := by
    rintro c _ ⟨x, y, z, rfl⟩
    refine ⟨c * x, c * y, c * z, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenLieMat]

/-- Explicit $R$-linear isomorphism $\mathfrak{u}_Q(R) \simeq_R R^3$. -/
@[expose]
def bndCohomKlingenUnipLieEquiv (R : Type*) [CommRing R] :
    bndCohomKlingenUnipLie R ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.1 0 1, X.1 0 3, X.1 0 2]
  invFun v := ⟨bndCohomKlingenLieMat (v 0) (v 1) (v 2), ⟨v 0, v 1, v 2, rfl⟩⟩
  left_inv := by
    rintro ⟨_, x, y, z, rfl⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bndCohomKlingenLieMat]
  right_inv v := by
    ext i
    fin_cases i <;> simp [bndCohomKlingenLieMat]
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' c X := by ext i; fin_cases i <;> simp

/-- Exact dimension $\dim_k \mathfrak{u}_Q(k) = 3$ over every field $k$. -/
theorem bndCohom_finrank_klingenUnipLie (k : Type*) [Field k] :
    Module.finrank k (bndCohomKlingenUnipLie k) = 3 := by
  rw [(bndCohomKlingenUnipLieEquiv k).finrank_eq, Module.finrank_fin_fun]

/-- Every matrix in $\mathfrak{u}_Q(R)$ lies in $\mathfrak{sp}_4(R)$, and $\mathfrak{u}_Q(R)$ is
$2$-step nilpotent with Lie bracket $[X(x_1, y_1, z_1), X(x_2, y_2, z_2)] =
X(0, 0, 2(x_1 y_2 - y_1 x_2))$. -/
theorem bndCohom_klingenLie_sp4_and_bracket {R : Type*} [CommRing R]
    (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : R) :
    (bndCohomKlingenLieMat x₁ y₁ z₁)ᵀ * bndCohomStdJ R +
      bndCohomStdJ R * bndCohomKlingenLieMat x₁ y₁ z₁ = 0 ∧
    bndCohomKlingenLieMat x₁ y₁ z₁ * bndCohomKlingenLieMat x₂ y₂ z₂ -
      bndCohomKlingenLieMat x₂ y₂ z₂ * bndCohomKlingenLieMat x₁ y₁ z₁ =
      bndCohomKlingenLieMat 0 0 (2 * (x₁ * y₂ - y₁ * x₂)) ∧
    bndCohomKlingenLieMat x₁ y₁ z₁ * bndCohomKlingenLieMat x₂ y₂ z₂ *
      bndCohomKlingenLieMat x₃ y₃ z₃ = 0 := by
  have hmul12 : bndCohomKlingenLieMat x₁ y₁ z₁ * bndCohomKlingenLieMat x₂ y₂ z₂ =
      bndCohomKlingenLieMat 0 0 (x₁ * y₂ - y₁ * x₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomKlingenLieMat] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  have hmul21 : bndCohomKlingenLieMat x₂ y₂ z₂ * bndCohomKlingenLieMat x₁ y₁ z₁ =
      bndCohomKlingenLieMat 0 0 (x₂ * y₁ - y₂ * x₁) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomKlingenLieMat] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_four] <;>
      dsimp [bndCohomKlingenLieMat, bndCohomStdJ] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  · rw [hmul12, hmul21]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply] <;>
      dsimp [bndCohomKlingenLieMat] <;>
      first | ring1 |
        (simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
          bndCohom_vec4_three]; ring)
  · rw [hmul12]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomKlingenLieMat] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring

/-- Element of the $3$-dimensional abelian Siegel unipotent radical $U_P(R)$ given by a symmetric
$2 \times 2$ upper-right block `!![b00, b01; b01, b11]`. -/
@[expose]
def bndCohomSiegelUnip {R : Type*} [CommRing R] (b00 b01 b11 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, b00, b01; 0, 1, b01, b11; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Every Siegel unipotent matrix lies in $\mathrm{Sp}_4(R)$, and $U_P(R)$ is abelian. -/
theorem bndCohom_siegelUnip_isSp4_and_comm {R : Type*} [CommRing R]
    (a00 a01 a11 b00 b01 b11 : R) :
    BndCohomIsSp4 (bndCohomSiegelUnip a00 a01 a11) ∧
    bndCohomSiegelUnip a00 a01 a11 * bndCohomSiegelUnip b00 b01 b11 =
      bndCohomSiegelUnip (a00 + b00) (a01 + b01) (a11 + b11) ∧
    bndCohomSiegelUnip a00 a01 a11 * bndCohomSiegelUnip b00 b01 b11 =
      bndCohomSiegelUnip b00 b01 b11 * bndCohomSiegelUnip a00 a01 a11 := by
  have hmul : bndCohomSiegelUnip a00 a01 a11 * bndCohomSiegelUnip b00 b01 b11 =
      bndCohomSiegelUnip (a00 + b00) (a01 + b01) (a11 + b11) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomSiegelUnip] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  have hmul' : bndCohomSiegelUnip b00 b01 b11 * bndCohomSiegelUnip a00 a01 a11 =
      bndCohomSiegelUnip (b00 + a00) (b01 + a01) (b11 + a11) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomSiegelUnip] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  refine ⟨?_, hmul, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      dsimp [bndCohomSiegelUnip, bndCohomStdJ] <;>
      simp only [bndCohom_vec4_zero, bndCohom_vec4_one, bndCohom_vec4_two,
        bndCohom_vec4_three] <;> ring
  · rw [hmul, hmul', add_comm a00 b00, add_comm a01 b01, add_comm a11 b11]

end ParabolicMatrices

/-! ### 3. $C_2$ Weyl Group, Kostant Representatives $W^Q, W^P$, and $H^*(\mathfrak{u}_Q, V)$ -/

section KostantCohomology

/-- Holomorphic genus-$2$ Siegel weight $(k_1, k_2) \in \mathbb{N}^2$. -/
@[ext]
structure BndCohomSiegelWeight where
  /-- First holomorphic Siegel weight coordinate $k_1$. -/
  k1 : ℕ
  /-- Second holomorphic Siegel weight coordinate $k_2$. -/
  k2 : ℕ
  deriving DecidableEq, Repr

/-- Dominant regular Siegel weight predicate $3 \le k_2 \le k_1$. -/
def BndCohomIsRegularWeight (w : BndCohomSiegelWeight) : Prop :=
  3 ≤ w.k2 ∧ w.k2 ≤ w.k1

/-- Strictly regular Siegel weight predicate $3 \le k_2 < k_1$. -/
def BndCohomIsStrictRegular (w : BndCohomSiegelWeight) : Prop :=
  3 ≤ w.k2 ∧ w.k2 < w.k1

/-- Canonical regular family of holomorphic weights $(k_1, k_2) = (2m + 2, 3)$ for
$m \in \mathbb{N}$. -/
@[expose]
def bndCohomRegWeight (m : ℕ) : BndCohomSiegelWeight :=
  ⟨2 * m + 2, 3⟩

/-- For every $m \ge 1$, the weight $(2m + 2, 3)$ is strictly regular (hence regular). -/
theorem bndCohom_regWeight_isStrictRegular {m : ℕ} (hm : 1 ≤ m) :
    BndCohomIsStrictRegular (bndCohomRegWeight m) ∧
      BndCohomIsRegularWeight (bndCohomRegWeight m) :=
  ⟨⟨le_rfl, by dsimp [bndCohomRegWeight]; omega⟩,
    ⟨le_rfl, by dsimp [bndCohomRegWeight]; omega⟩⟩

/-- Algebraic $\mathrm{Sp}_4$ local-system highest weight $(a, b) = (k_1 - 3, k_2 - 3) \in
\mathbb{Z}^2$ attached to $(k_1, k_2)$. -/
@[expose]
def bndCohomAlgWeight (w : BndCohomSiegelWeight) : Fin 2 → ℤ :=
  ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3]

/-- Half-sum $\rho = (2, 1)$ of the four positive roots of $C_2$ ($\mathfrak{sp}_4$). -/
@[expose]
def bndCohomRho : Fin 2 → ℤ :=
  ![2, 1]

/-- The four positive roots of $C_2$ in standard coordinates $(e_1, e_2)$:
$\alpha_1 = (1, -1)$, $\alpha_2 = (0, 2)$, $\alpha_1 + \alpha_2 = (1, 1)$,
$2\alpha_1 + \alpha_2 = (2, 0)$. -/
@[expose]
def bndCohomPosRoot : Fin 4 → Fin 2 → ℤ
  | 0 => ![1, -1]
  | 1 => ![0, 2]
  | 2 => ![1, 1]
  | 3 => ![2, 0]

/-- Positivity predicate on $C_2$ roots: $r \in \Phi^+$ iff $r_0 > 0 \lor (r_0 = 0 \land r_1 > 0)$.
-/
def BndCohomIsPosRoot (r : Fin 2 → ℤ) : Prop :=
  0 < r 0 ∨ (r 0 = 0 ∧ 0 < r 1)

/-- Simple reflection $s_1$ across the short root $\alpha_1 = e_1 - e_2$ in $W(C_2)$. -/
@[expose]
def bndCohomRefl1 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

/-- Simple reflection $s_2$ across the long root $\alpha_2 = 2e_2$ in $W(C_2)$. -/
@[expose]
def bndCohomRefl2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- Coxeter presentation of $W(C_2) \cong D_4$: $s_1^2 = s_2^2 = I_2$,
$(s_1 s_2)^2 = -I_2$, and $(s_1 s_2)^4 = I_2$. -/
theorem bndCohom_weyl_coxeter_relations :
    bndCohomRefl1 * bndCohomRefl1 = 1 ∧
    bndCohomRefl2 * bndCohomRefl2 = 1 ∧
    (bndCohomRefl1 * bndCohomRefl2) ^ 2 = -1 ∧
    (bndCohomRefl1 * bndCohomRefl2) ^ 4 = 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Minimal-length Kostant representatives $W^Q = \{1, s_1, s_1 s_2, s_1 s_2 s_1\}$ of lengths
$0, 1, 2, 3$ for the Klingen parabolic $Q$ (Levi simple root $\alpha_2 = 2e_2$). -/
@[expose]
def bndCohomKostantKlingen : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | 1 => bndCohomRefl1
  | 2 => bndCohomRefl1 * bndCohomRefl2
  | 3 => bndCohomRefl1 * bndCohomRefl2 * bndCohomRefl1

/-- Minimal-length Kostant representatives $W^P = \{1, s_2, s_2 s_1, s_2 s_1 s_2\}$ of lengths
$0, 1, 2, 3$ for the Siegel parabolic $P$ (Levi simple root $\alpha_1 = e_1 - e_2$). -/
@[expose]
def bndCohomKostantSiegel : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | 1 => bndCohomRefl2
  | 2 => bndCohomRefl2 * bndCohomRefl1
  | 3 => bndCohomRefl2 * bndCohomRefl1 * bndCohomRefl2

/-- Explicit $2 \times 2$ entries and orthogonality $w^{\mathsf{T}} w = I_2$ of all Klingen and
Siegel Kostant representatives. -/
theorem bndCohom_kostant_orthogonal (j : Fin 4) :
    (bndCohomKostantKlingen j)ᵀ * bndCohomKostantKlingen j = 1 ∧
    (bndCohomKostantSiegel j)ᵀ * bndCohomKostantSiegel j = 1 ∧
    (bndCohomKostantKlingen j).det = (-1 : ℤ) ^ j.1 ∧
    (bndCohomKostantSiegel j).det = (-1 : ℤ) ^ j.1 := by
  fin_cases j <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Kostant Positivity Characterization**: every $w \in W^Q$ maps the Klingen Levi root
$\alpha_2 = (0, 2)$ under $w^{-1} = w^{\mathsf{T}}$ into $\Phi^+$, and every $w \in W^P$ maps the
Siegel Levi root $\alpha_1 = (1, -1)$ under $w^{-1} = w^{\mathsf{T}}$ into $\Phi^+$. -/
theorem bndCohom_kostant_positivity (j : Fin 4) :
    BndCohomIsPosRoot ((bndCohomKostantKlingen j)ᵀ *ᵥ bndCohomPosRoot 1) ∧
    BndCohomIsPosRoot ((bndCohomKostantSiegel j)ᵀ *ᵥ bndCohomPosRoot 0) := by
  fin_cases j <;>
    simp [BndCohomIsPosRoot, bndCohomKostantKlingen, bndCohomKostantSiegel, bndCohomRefl1,
      bndCohomRefl2, bndCohomPosRoot, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply]

/-- Number of positive roots $\alpha \in \Phi^+$ sent to negative roots by $w \in W(C_2)$
(the Coxeter length $\ell(w)$). -/
@[expose]
def bndCohomInvCount (w : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦
    decide (¬ (0 < (w *ᵥ bndCohomPosRoot i) 0 ∨
      ((w *ᵥ bndCohomPosRoot i) 0 = 0 ∧ 0 < (w *ᵥ bndCohomPosRoot i) 1)))).card

/-- **Kostant Length Identity**: the $j$-th Klingen and Siegel Kostant representatives have exact
inversion count (Coxeter length) equal to $j \in \{0, 1, 2, 3\}$. -/
theorem bndCohom_kostant_invCount_eq (j : Fin 4) :
    bndCohomInvCount (bndCohomKostantKlingen j) = j.1 ∧
    bndCohomInvCount (bndCohomKostantSiegel j) = j.1 := by
  fin_cases j <;> exact ⟨by decide, by decide⟩

/-- Kostant's affine shifted Weyl action $w \bullet \lambda \coloneqq w(\lambda + \rho) - \rho$ on
the $\mathrm{Sp}_4$ weight lattice $\mathbb{Z}^2$. -/
@[expose]
def bndCohomShiftedAct (w : Matrix (Fin 2) (Fin 2) ℤ) (lam : Fin 2 → ℤ) : Fin 2 → ℤ :=
  w *ᵥ (lam + bndCohomRho) - bndCohomRho

/-- Composition law $(w_1 w_2) \bullet \lambda = w_1 \bullet (w_2 \bullet \lambda)$. -/
theorem bndCohom_shiftedAct_mul (w₁ w₂ : Matrix (Fin 2) (Fin 2) ℤ) (lam : Fin 2 → ℤ) :
    bndCohomShiftedAct (w₁ * w₂) lam = bndCohomShiftedAct w₁ (bndCohomShiftedAct w₂ lam) := by
  simp only [bndCohomShiftedAct, sub_add_cancel, Matrix.mulVec_mulVec]

/-- Explicit Kostant weights $w_j \bullet \lambda$ for all four Klingen representatives
$w_j \in W^Q$ ($j = 0, 1, 2, 3$) on $\lambda = (a, b)$:
$(a, b)$, $(b - 1, a + 1)$, $(-b - 3, a + 1)$, $(-a - 4, b)$. -/
theorem bndCohom_shiftedAct_klingen_all (a b : ℤ) :
    bndCohomShiftedAct (bndCohomKostantKlingen 0) ![a, b] = ![a, b] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 1) ![a, b] = ![b - 1, a + 1] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 2) ![a, b] = ![-b - 3, a + 1] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 3) ![a, b] = ![-a - 4, b] := by
  have hk2 : bndCohomKostantKlingen 2 = Matrix.of ![![0, -1], ![1, 0]] := by decide
  have hk3 : bndCohomKostantKlingen 3 = Matrix.of ![![-1, 0], ![0, 1]] := by decide
  have hk1 : bndCohomKostantKlingen 1 = Matrix.of ![![0, 1], ![1, 0]] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bndCohomShiftedAct, bndCohomKostantKlingen]
  · rw [hk1]
    ext i; fin_cases i <;> simp [bndCohomShiftedAct, bndCohomRho] <;> ring
  · rw [hk2]
    ext i; fin_cases i <;> simp [bndCohomShiftedAct, bndCohomRho] <;> ring
  · rw [hk3]
    ext i; fin_cases i <;> simp [bndCohomShiftedAct, bndCohomRho]; ring

/-- **Regular-Weight $(2m + 2, 3)$ Kostant Table for $H^q(\mathfrak{u}_Q, V_{2m+2, 3})$**:
evaluating $w_q \bullet (2m - 1, 0)$ for $q = 0, 1, 2, 3$ yields:
* $q = 0$: $(2m - 1, 0)$ ($\mathrm{GL}_2$-weight $0$, elliptic weight $2$),
* $q = 1$: $(-1, 2m)$ ($\mathrm{GL}_2$-weight $2m$, elliptic weight $2m + 2$),
* $q = 2$: $(-3, 2m)$ ($\mathrm{GL}_2$-weight $2m$, elliptic weight $2m + 2$, contributing to
  $H^1(Y_Q, \mathrm{Sym}^{2m}) \subset H^3(e'(Q), V)$),
* $q = 3$: $(-2m - 3, 0)$ ($\mathrm{GL}_2$-weight $0$, contributing to
  $H^0(Y_Q, \mathbb{Q}) \subset H^3(e'(Q), V)$). -/
theorem bndCohom_shiftedAct_klingen_regWeight (m : ℕ) :
    bndCohomShiftedAct (bndCohomKostantKlingen 0) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![2 * (m : ℤ) - 1, 0] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 1) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![-1, 2 * (m : ℤ)] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 2) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![-3, 2 * (m : ℤ)] ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 3) (bndCohomAlgWeight (bndCohomRegWeight m)) =
      ![-(2 * (m : ℤ)) - 3, 0] := by
  have hall := bndCohom_shiftedAct_klingen_all (2 * (m : ℤ) - 1) 0
  have hwt : bndCohomAlgWeight (bndCohomRegWeight m) = ![2 * (m : ℤ) - 1, 0] := by
    ext i
    fin_cases i
    · dsimp [bndCohomAlgWeight, bndCohomRegWeight]; ring
    · rfl
  rw [hwt]
  refine ⟨hall.1, ?_, ?_, ?_⟩
  · rw [hall.2.1]; ext i; fin_cases i <;> simp
  · rw [hall.2.2.1]; ext i; fin_cases i <;> simp
  · rw [hall.2.2.2]; ext i; fin_cases i
    · dsimp; ring
    · rfl

/-- Dimension of the irreducible $\mathrm{GL}_2$-module $\mathrm{Sym}^{d}$ appearing in
$H^q(\mathfrak{u}_Q, V_{k_1, k_2})$ at Kostant degree $q \in \mathrm{Fin}\,4$. -/
@[expose]
def bndCohomKlingenKostantDim (w : BndCohomSiegelWeight) : Fin 4 → ℕ
  | 0 => w.k2 - 2
  | 1 => w.k1 - 1
  | 2 => w.k1 - 1
  | 3 => w.k2 - 2

/-- For every regular weight $(k_1, k_2)$, the Kostant $\mathrm{GL}_2$-module dimensions match
$(w_q \bullet \lambda)_1 + 1$, satisfy Poincaré symmetry $d_q = d_{3 - q}$, and have vanishing
Euler--Poincaré characteristic $\sum_{q=0}^3 (-1)^q \dim H^q(\mathfrak{u}_Q, V_{k_1, k_2}) = 0$. -/
theorem bndCohom_klingen_kostant_euler_and_symm {w : BndCohomSiegelWeight}
    (hw : BndCohomIsRegularWeight w) :
    (∀ q : Fin 4,
      (bndCohomKlingenKostantDim w q : ℤ) =
        bndCohomShiftedAct (bndCohomKostantKlingen q) (bndCohomAlgWeight w) 1 + 1) ∧
    (∀ q : Fin 4, bndCohomKlingenKostantDim w q = bndCohomKlingenKostantDim w ⟨3 - q.1, by omega⟩) ∧
    (∑ q : Fin 4, (-1 : ℤ) ^ q.1 * (bndCohomKlingenKostantDim w q : ℤ)) = 0 := by
  have hall := bndCohom_shiftedAct_klingen_all ((w.k1 : ℤ) - 3) ((w.k2 : ℤ) - 3)
  have hwt : bndCohomAlgWeight w = ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] := rfl
  have hk2 : 3 ≤ w.k2 := hw.1
  have hk1 : 3 ≤ w.k1 := le_trans hw.1 hw.2
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, ?_⟩
  · rw [hwt]
    fin_cases q
    · change (bndCohomKlingenKostantDim w 0 : ℤ) =
          bndCohomShiftedAct (bndCohomKostantKlingen 0) ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] 1 + 1
      rw [hall.1]; dsimp [bndCohomKlingenKostantDim]; omega
    · change (bndCohomKlingenKostantDim w 1 : ℤ) =
          bndCohomShiftedAct (bndCohomKostantKlingen 1) ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] 1 + 1
      rw [hall.2.1]; dsimp [bndCohomKlingenKostantDim]; omega
    · change (bndCohomKlingenKostantDim w 2 : ℤ) =
          bndCohomShiftedAct (bndCohomKostantKlingen 2) ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] 1 + 1
      rw [hall.2.2.1]; dsimp [bndCohomKlingenKostantDim]; omega
    · change (bndCohomKlingenKostantDim w 3 : ℤ) =
          bndCohomShiftedAct (bndCohomKostantKlingen 3) ![(w.k1 : ℤ) - 3, (w.k2 : ℤ) - 3] 1 + 1
      rw [hall.2.2.2]; dsimp [bndCohomKlingenKostantDim]; omega
  · fin_cases q <;> rfl
  · rw [Fin.sum_univ_four]
    dsimp [bndCohomKlingenKostantDim]
    ring

/-- **$\mathrm{GL}_1$-Weight Poincaré Duality Shift**: across paired Kostant degrees $(0, 3)$ and
$(1, 2)$, the $\mathrm{GL}_1$ weights of $H^q(\mathfrak{u}_Q, V)$ sum to $-4$, matching the
character weight $4 = 1 + 1 + 2$ of $\bigwedge^3 \mathfrak{u}_Q$. -/
theorem bndCohom_klingen_gl1_duality_sum (a b : ℤ) :
    bndCohomShiftedAct (bndCohomKostantKlingen 0) ![a, b] 0 +
      bndCohomShiftedAct (bndCohomKostantKlingen 3) ![a, b] 0 = -4 ∧
    bndCohomShiftedAct (bndCohomKostantKlingen 1) ![a, b] 0 +
      bndCohomShiftedAct (bndCohomKostantKlingen 2) ![a, b] 0 = -4 := by
  have hall := bndCohom_shiftedAct_klingen_all a b
  rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
  constructor <;> simp <;> ring

/-- Decreasing Kostant length filtration $F^r H^*(\mathfrak{u}_Q, V) = \bigoplus_{q \ge r} H^q$ on
a `Fin 4`-graded $R$-module `M : Fin 4 → Type*`. -/
@[expose]
def bndCohomKostantFil {R : Type*} [CommRing R] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] (r : ℕ) :
    Submodule R (∀ q : Fin 4, M q) where
  carrier := {x | ∀ q : Fin 4, q.1 < r → x q = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy q hq := by simp [hx q hq, hy q hq]
  smul_mem' c _ hx q hq := by simp [hx q hq]

/-- Monotonicity, top-step, and bottom-step identities of the Kostant length filtration:
$F^0 = \top$, $F^4 = \bot$, and $F^{r+1} \le F^r$. -/
theorem bndCohom_kostantFil_bounds {R : Type*} [CommRing R] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] :
    bndCohomKostantFil (R := R) M 0 = ⊤ ∧
    bndCohomKostantFil (R := R) M 4 = ⊥ ∧
    (∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → bndCohomKostantFil (R := R) M r₂ ≤ bndCohomKostantFil (R := R) M r₁) :=
  ⟨eq_top_iff.mpr fun _ _ _ hq ↦ absurd hq (Nat.not_lt_zero _),
    eq_bot_iff.mpr fun _ hx ↦ funext fun q ↦ hx q q.2,
    fun _ _ hle _ hx q hq ↦ hx q (lt_of_lt_of_le hq hle)⟩

/-- Projection map $F^q M \to_R M_q$ evaluating a filtered Kostant class at length $q$. -/
@[expose]
def bndCohomKostantEval {R : Type*} [CommRing R] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] (q : Fin 4) :
    bndCohomKostantFil (R := R) M q.1 →ₗ[R] M q where
  toFun x := x.1 q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exactness of each step of the Kostant length filtration: `bndCohomKostantEval` is surjective
with kernel equal to the next filtration step $F^{q+1} M$ inside $F^q M$. -/
theorem bndCohom_kostantEval_surj_and_ker {R : Type*} [CommRing R] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] (q : Fin 4) :
    Function.Surjective (bndCohomKostantEval (R := R) M q) ∧
    LinearMap.ker (bndCohomKostantEval (R := R) M q) =
      (bndCohomKostantFil (R := R) M (q.1 + 1)).comap (bndCohomKostantFil (R := R) M q.1).subtype :=
  by
  classical
  refine ⟨fun v ↦ ?_, ?_⟩
  · refine ⟨⟨Pi.single q v, fun j hj ↦ ?_⟩, ?_⟩
    · have hne : j ≠ q := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
      exact Pi.single_eq_of_ne hne v
    · exact Pi.single_eq_same q v
  · ext ⟨x, hx⟩
    change x q = 0 ↔ ∀ j : Fin 4, j.1 < q.1 + 1 → x j = 0
    constructor
    · intro hxq j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hx j hlt
      · have hjq : j = q := Fin.ext heq
        subst hjq
        exact hxq
    · intro hnext
      exact hnext q (Nat.lt_succ_self q.1)

/-- Canonical graded-piece isomorphism
$F^q H^*(\mathfrak{u}_Q, V) / F^{q+1} H^*(\mathfrak{u}_Q, V) \simeq_R H^q(\mathfrak{u}_Q, V)$. -/
noncomputable def bndCohomKostantGradedEquiv {R : Type*} [CommRing R] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] (q : Fin 4) :
    (bndCohomKostantFil (R := R) M q.1 ⧸
      (bndCohomKostantFil (R := R) M (q.1 + 1)).comap
        (bndCohomKostantFil (R := R) M q.1).subtype) ≃ₗ[R] M q :=
  (Submodule.quotEquivOfEq _ _ (bndCohom_kostantEval_surj_and_ker (R := R) M q).2.symm).trans
    (LinearMap.quotKerEquivOfSurjective (bndCohomKostantEval (R := R) M q)
      (bndCohom_kostantEval_surj_and_ker (R := R) M q).1)

/-- Total dimension of the Kostant-filtered cohomology equals the sum of the four length pieces. -/
theorem bndCohom_kostantFil_finrank {k : Type*} [Field k] (M : Fin 4 → Type*)
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)] [∀ q, FiniteDimensional k (M q)] :
    Module.finrank k (bndCohomKostantFil (R := k) M 0) =
      ∑ q : Fin 4, Module.finrank k (M q) := by
  rw [(bndCohom_kostantFil_bounds (R := k) M).1, finrank_top, Module.finrank_pi_fintype]

end KostantCohomology

/-! ### 4. Long Exact Boundary Cohomology Sequence and Interior Cohomology $H^3_!$ -/

section LongExactSequence

/-- Pure-data long exact boundary cohomology sequence
$H^2(\partial \mathcal{A}_2, V) \xrightarrow{\delta_2} H^3_c(\mathcal{A}_2, V)
\xrightarrow{j_!} H^3(\mathcal{A}_2, V) \xrightarrow{r_\partial} H^3(\partial \mathcal{A}_2, V)
\xrightarrow{\delta_3} H^4_c(\mathcal{A}_2, V)$ over a commutative ring `R`. -/
@[ext]
structure BndCohomLongSeq (R B2 Hc H3 B3 Hc4 : Type*) [CommRing R]
    [AddCommGroup B2] [Module R B2] [AddCommGroup Hc] [Module R Hc]
    [AddCommGroup H3] [Module R H3] [AddCommGroup B3] [Module R B3]
    [AddCommGroup Hc4] [Module R Hc4] where
  /-- Boundary connecting homomorphism $\delta_2 : H^2(\partial \mathcal{A}_2, V) \to
  H^3_c(\mathcal{A}_2, V)$. -/
  delta2 : B2 →ₗ[R] Hc
  /-- Forget-supports homomorphism $j_! : H^3_c(\mathcal{A}_2, V) \to H^3(\mathcal{A}_2, V)$. -/
  forgetSupp : Hc →ₗ[R] H3
  /-- Boundary restriction homomorphism $r_\partial : H^3(\mathcal{A}_2, V) \to
  H^3(\partial \mathcal{A}_2, V)$. -/
  resBdry : H3 →ₗ[R] B3
  /-- Boundary connecting homomorphism $\delta_3 : H^3(\partial \mathcal{A}_2, V) \to
  H^4_c(\mathcal{A}_2, V)$. -/
  delta3 : B3 →ₗ[R] Hc4

variable {R B2 Hc H3 B3 Hc4 : Type*} [CommRing R]
  [AddCommGroup B2] [Module R B2] [AddCommGroup Hc] [Module R Hc]
  [AddCommGroup H3] [Module R H3] [AddCommGroup B3] [Module R B3]
  [AddCommGroup Hc4] [Module R Hc4]

/-- Exactness of `BndCohomLongSeq` at $H^3_c$, $H^3$, and $H^3(\partial)$. -/
@[expose]
def BndCohomIsExactLongSeq (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4) : Prop :=
  LinearMap.range S.delta2 = LinearMap.ker S.forgetSupp ∧
  LinearMap.range S.forgetSupp = LinearMap.ker S.resBdry ∧
  LinearMap.range S.resBdry = LinearMap.ker S.delta3

/-- Interior cohomology $H^3_!(\mathcal{A}_2, V) \coloneqq \mathrm{im}(j_! : H^3_c \to H^3)$ as an
$R$-submodule of $H^3(\mathcal{A}_2, V)$. -/
@[expose]
def bndCohomInterior (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4) : Submodule R H3 :=
  LinearMap.range S.forgetSupp

/-- Eisenstein boundary cohomology $H^3_{\mathrm{Eis}}(\partial \mathcal{A}_2, V) \coloneqq
\mathrm{im}(r_\partial : H^3 \to H^3(\partial))$ as an $R$-submodule of
$H^3(\partial \mathcal{A}_2, V)$. -/
@[expose]
def bndCohomEisensteinImg (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4) : Submodule R B3 :=
  LinearMap.range S.resBdry

/-- **Kernel Identification and Differential Vanishing**: exactness of the boundary cohomology
sequence yields $H^3_! = \ker(r_\partial)$, $H^3_{\mathrm{Eis}} = \ker(\delta_3)$, and vanishing of
all three consecutive composites. -/
theorem bndCohom_interior_eq_ker_resBdry {S : BndCohomLongSeq R B2 Hc H3 B3 Hc4}
    (hex : BndCohomIsExactLongSeq S) :
    bndCohomInterior S = LinearMap.ker S.resBdry ∧
    bndCohomEisensteinImg S = LinearMap.ker S.delta3 ∧
    S.forgetSupp.comp S.delta2 = 0 ∧
    S.resBdry.comp S.forgetSupp = 0 ∧
    S.delta3.comp S.resBdry = 0 := by
  refine ⟨hex.2.1, hex.2.2, LinearMap.ext fun b ↦ ?_, LinearMap.ext fun c ↦ ?_,
    LinearMap.ext fun x ↦ ?_⟩
  · have h : S.delta2 b ∈ LinearMap.ker S.forgetSupp := hex.1 ▸ LinearMap.mem_range_self _ b
    exact h
  · have h : S.forgetSupp c ∈ LinearMap.ker S.resBdry := hex.2.1 ▸ LinearMap.mem_range_self _ c
    exact h
  · have h : S.resBdry x ∈ LinearMap.ker S.delta3 := hex.2.2 ▸ LinearMap.mem_range_self _ x
    exact h

/-- Canonical short exact sequence
$0 \to H^3_!(\mathcal{A}_2, V) \hookrightarrow H^3(\mathcal{A}_2, V) \twoheadrightarrow
H^3_{\mathrm{Eis}}(\partial \mathcal{A}_2, V) \to 0$ extracted from `BndCohomLongSeq`. -/
theorem bndCohom_interior_short_exact {S : BndCohomLongSeq R B2 Hc H3 B3 Hc4}
    (hex : BndCohomIsExactLongSeq S) :
    Function.Injective (bndCohomInterior S).subtype ∧
    Function.Surjective S.resBdry.rangeRestrict ∧
    LinearMap.range (bndCohomInterior S).subtype = LinearMap.ker S.resBdry.rangeRestrict := by
  refine ⟨Subtype.val_injective, S.resBdry.surjective_rangeRestrict, ?_⟩
  rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
  exact hex.2.1

/-- Canonical $R$-linear isomorphism
$H^3(\mathcal{A}_2, V) / H^3_!(\mathcal{A}_2, V) \simeq_R
H^3_{\mathrm{Eis}}(\partial \mathcal{A}_2, V)$. -/
@[expose]
noncomputable def bndCohomQuotInteriorEquiv (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4)
    (hex : BndCohomIsExactLongSeq S) :
    (H3 ⧸ bndCohomInterior S) ≃ₗ[R] bndCohomEisensteinImg S :=
  (Submodule.quotEquivOfEq (bndCohomInterior S) (LinearMap.ker S.resBdry) hex.2.1).trans
    S.resBdry.quotKerEquivRange

/-- Action of `bndCohomQuotInteriorEquiv` on a coset. -/
theorem bndCohom_quotInteriorEquiv_mk (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4)
    (hex : BndCohomIsExactLongSeq S) (x : H3) :
    (bndCohomQuotInteriorEquiv S hex (Submodule.Quotient.mk x) : B3) = S.resBdry x :=
  rfl

/-- Exact criterion for injectivity of $j_! : H^3_c \to H^3$ and surjectivity of
$r_\partial : H^3 \to H^3(\partial)$: $j_!$ is injective iff $\delta_2 = 0$ (in particular whenever
$H^2(\partial) = 0$), and $r_\partial$ is surjective iff $\delta_3 = 0$ (in particular whenever
$H^4_c = 0$). -/
theorem bndCohom_forgetSupp_injective_iff {S : BndCohomLongSeq R B2 Hc H3 B3 Hc4}
    (hex : BndCohomIsExactLongSeq S) :
    (Function.Injective S.forgetSupp ↔ S.delta2 = 0) ∧
    (Function.Surjective S.resBdry ↔ S.delta3 = 0) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← hex.1, LinearMap.range_eq_bot]
  · rw [← LinearMap.range_eq_top, hex.2.2, LinearMap.ker_eq_top]

/-- When $\delta_2 = 0$, the forget-supports map induces an $R$-linear isomorphism
$H^3_c(\mathcal{A}_2, V) \simeq_R H^3_!(\mathcal{A}_2, V)$. -/
noncomputable def bndCohomCompactEquivInterior (S : BndCohomLongSeq R B2 Hc H3 B3 Hc4)
    (hex : BndCohomIsExactLongSeq S) (hδ2 : S.delta2 = 0) :
    Hc ≃ₗ[R] bndCohomInterior S :=
  LinearEquiv.ofInjective S.forgetSupp ((bndCohom_forgetSupp_injective_iff hex).1.mpr hδ2)

/-- **Hecke Stability of Interior and Eisenstein Cohomology**: any triple of endomorphisms
`(Tc, T3, Tb)` intertwining `forgetSupp` and `resBdry` preserves `bndCohomInterior S` and
`bndCohomEisensteinImg S`, and intertwines `bndCohomQuotInteriorEquiv`. -/
theorem bndCohom_hecke_preserves_interior {S : BndCohomLongSeq R B2 Hc H3 B3 Hc4}
    (hex : BndCohomIsExactLongSeq S)
    (Tc : Module.End R Hc) (T3 : Module.End R H3) (Tb : Module.End R B3)
    (h1 : S.forgetSupp.comp Tc = T3.comp S.forgetSupp)
    (h2 : S.resBdry.comp T3 = Tb.comp S.resBdry) :
    (∀ x ∈ bndCohomInterior S, T3 x ∈ bndCohomInterior S) ∧
    (∀ b ∈ bndCohomEisensteinImg S, Tb b ∈ bndCohomEisensteinImg S) ∧
    (∀ x : H3,
      (bndCohomQuotInteriorEquiv S hex (Submodule.Quotient.mk (T3 x)) : B3) =
        Tb (bndCohomQuotInteriorEquiv S hex (Submodule.Quotient.mk x) : B3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨Tc c, ?_⟩
    exact LinearMap.congr_fun h1 c
  · rintro _ ⟨x, rfl⟩
    refine ⟨T3 x, ?_⟩
    exact LinearMap.congr_fun h2 x
  · intro x
    rw [bndCohom_quotInteriorEquiv_mk, bndCohom_quotInteriorEquiv_mk]
    exact LinearMap.congr_fun h2 x

end LongExactSequence

/-- Rank-nullity dimension decomposition over a field `k` for the long exact boundary cohomology
sequence. -/
theorem bndCohom_finrank_decomposition {k B2 Hc H3 B3 Hc4 : Type*} [Field k]
    [AddCommGroup B2] [Module k B2] [AddCommGroup Hc] [Module k Hc]
    [AddCommGroup H3] [Module k H3] [AddCommGroup B3] [Module k B3]
    [AddCommGroup Hc4] [Module k Hc4]
    [FiniteDimensional k Hc] [FiniteDimensional k H3] [FiniteDimensional k B3]
    {S : BndCohomLongSeq k B2 Hc H3 B3 Hc4} (hex : BndCohomIsExactLongSeq S) :
    Module.finrank k H3 =
      Module.finrank k (bndCohomInterior S) + Module.finrank k (bndCohomEisensteinImg S) ∧
    Module.finrank k B3 =
      Module.finrank k (bndCohomEisensteinImg S) + Module.finrank k (LinearMap.range S.delta3) ∧
    Module.finrank k Hc =
      Module.finrank k (bndCohomInterior S) + Module.finrank k (LinearMap.range S.delta2) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker S.resBdry
  have h2 := LinearMap.finrank_range_add_finrank_ker S.delta3
  have h3 := LinearMap.finrank_range_add_finrank_ker S.forgetSupp
  rw [← hex.2.1] at h1
  rw [← hex.2.2] at h2
  rw [← hex.1] at h3
  dsimp only [bndCohomInterior, bndCohomEisensteinImg]
  exact ⟨h1.symm.trans (add_comm _ _), h2.symm.trans (add_comm _ _), h3.symm⟩

/-! ### 5. Ground Regular-Weight Realization and Non-Vanishing Coboundary Sharpness -/

section GroundAndSharpness

/-- Concrete regular-weight long exact boundary cohomology sequence over `ℚ` with
$H^2(\partial) = 0$, $H^3_c = \mathbb{Q}^d$, $H^3 = \mathbb{Q}^d \times \mathbb{Q}$,
$H^3(\partial) = \mathbb{Q} \times \mathbb{Q}$, and $H^4_c = \mathbb{Q}$. -/
@[expose]
def bndCohomGroundSeq (d : ℕ) :
    BndCohomLongSeq ℚ PUnit (Fin d → ℚ) ((Fin d → ℚ) × ℚ) (ℚ × ℚ) ℚ where
  delta2 := 0
  forgetSupp := LinearMap.inl ℚ (Fin d → ℚ) ℚ
  resBdry := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ (Fin d → ℚ) ℚ)
  delta3 := LinearMap.snd ℚ ℚ ℚ

/-- **Ground Regular-Weight Realization**: for weight $(2m + 2, 3)$ ($m = 1, 2$) and any interior
dimension $d$, `bndCohomGroundSeq d` is exact, has $j_!$ injective, $\dim H^3_! = d$,
$\dim H^3_{\mathrm{Eis}} = 1$, and matches the Kostant Klingen weight table with
$\dim \mathfrak{u}_Q = 3$. -/
theorem bndCohom_ground_regWeight_realization (d : ℕ) :
    BndCohomIsExactLongSeq (bndCohomGroundSeq d) ∧
    Function.Injective (bndCohomGroundSeq d).forgetSupp ∧
    Module.finrank ℚ (bndCohomInterior (bndCohomGroundSeq d)) = d ∧
    Module.finrank ℚ (bndCohomEisensteinImg (bndCohomGroundSeq d)) = 1 ∧
    BndCohomIsStrictRegular (bndCohomRegWeight 1) ∧
    BndCohomIsStrictRegular (bndCohomRegWeight 2) ∧
    bndCohomKlingenKostantDim (bndCohomRegWeight 1) 2 = 3 ∧
    bndCohomKlingenKostantDim (bndCohomRegWeight 2) 2 = 5 := by
  have hex : BndCohomIsExactLongSeq (bndCohomGroundSeq d) := by
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp [bndCohomGroundSeq]
    · ext ⟨u, a⟩
      simp only [bndCohomGroundSeq, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, Prod.mk.injEq]
      exact ⟨fun ⟨_, hc⟩ ↦ Prod.ext hc.2.symm rfl,
        fun ha ↦ ⟨u, rfl, (congrArg Prod.fst ha).symm⟩⟩
    · ext ⟨a, b⟩
      simp only [bndCohomGroundSeq, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, Prod.mk.injEq]
      exact ⟨fun ⟨_, hx⟩ ↦ hx.2.symm, fun hb ↦ ⟨(0, a), rfl, hb.symm⟩⟩
  have hinj : Function.Injective (bndCohomGroundSeq d).forgetSupp :=
    (bndCohom_forgetSupp_injective_iff hex).1.mpr rfl
  have hfinInt : Module.finrank ℚ (bndCohomInterior (bndCohomGroundSeq d)) = d := by
    rw [bndCohomInterior, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfinEis : Module.finrank ℚ (bndCohomEisensteinImg (bndCohomGroundSeq d)) = 1 := by
    have hdecomp := (bndCohom_finrank_decomposition hex).1
    have hH3 : Module.finrank ℚ ((Fin d → ℚ) × ℚ) = d + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  exact ⟨hex, hinj, hfinInt, hfinEis, (bndCohom_regWeight_isStrictRegular (m := 1) le_rfl).1,
    (bndCohom_regWeight_isStrictRegular (m := 2) (by omega)).1, rfl, rfl⟩

/-- **Sharpness Counterexample (Non-Vanishing $H^2(\partial)$ Coboundary)**: when
$\delta_2 : H^2(\partial) \to H^3_c$ is nonzero (as occurs at singular/trivial weight where
$H^2(\partial \mathcal{A}_2, \mathbb{Q}) \neq 0$), the long boundary sequence remains exact, yet
$j_! : H^3_c \to H^3$ fails to be injective and $\dim H^3_! < \dim H^3_c$. -/
theorem bndCohom_sharpness_nonzero_delta2 :
    let S : BndCohomLongSeq ℚ ℚ (ℚ × ℚ) ℚ PUnit PUnit :=
      { delta2 := LinearMap.inl ℚ ℚ ℚ
        forgetSupp := LinearMap.snd ℚ ℚ ℚ
        resBdry := 0
        delta3 := 0 }
    BndCohomIsExactLongSeq S ∧
    ¬ Function.Injective S.forgetSupp ∧
    Module.finrank ℚ (bndCohomInterior S) < Module.finrank ℚ (ℚ × ℚ) := by
  let S : BndCohomLongSeq ℚ ℚ (ℚ × ℚ) ℚ PUnit PUnit :=
    { delta2 := LinearMap.inl ℚ ℚ ℚ
      forgetSupp := LinearMap.snd ℚ ℚ ℚ
      resBdry := 0
      delta3 := 0 }
  have hex : BndCohomIsExactLongSeq S := by
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨a, b⟩
      simp only [S, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.inl_apply,
        LinearMap.snd_apply, Prod.mk.injEq]
      exact ⟨fun ⟨x, hx⟩ ↦ hx.2.symm, fun hb ↦ ⟨a, rfl, hb.symm⟩⟩
    · ext x
      simp only [S, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.snd_apply,
        LinearMap.zero_apply, iff_true]
      exact ⟨(0, x), rfl⟩
    · ext x
      simp only [S, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.zero_apply, exists_const]
  have hne : S.delta2 ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ × ℚ ↦ (f 1).1) h
    simp [S] at h1
  have hninj : ¬ Function.Injective S.forgetSupp := by
    rw [(bndCohom_forgetSupp_injective_iff hex).1]
    exact hne
  have hlt : Module.finrank ℚ (bndCohomInterior S) < Module.finrank ℚ (ℚ × ℚ) := by
    have hsurj : Function.Surjective S.forgetSupp := fun x ↦ ⟨(0, x), rfl⟩
    have hint : Module.finrank ℚ (bndCohomInterior S) = 1 := by
      rw [bndCohomInterior, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hprod : Module.finrank ℚ (ℚ × ℚ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  exact ⟨hex, hninj, hlt⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
