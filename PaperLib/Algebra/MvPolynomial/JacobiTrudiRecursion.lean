module

public import PaperLib.Algebra.MvPolynomial.CompleteSymmetricEuler
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Jacobi--Trudi Determinants, Pieri Recursions, and Casselman--Shalika Whittaker Tables

This module establishes combinatorial Schur evaluations on arbitrary rank-$n$ tuples over
commutative semirings and commutative rings, proves the Jacobi--Trudi and dual Jacobi--Trudi
determinant identities together with straightening anti-symmetry and single-row, single-column,
two-row, and hook specializations, proves the horizontal-strip and vertical-strip Pieri
multiplication rules and existence/uniqueness of universal integral polynomials in
$(h_1, \dots, h_{|\mu|})$, and develops unramified $\mathrm{GL}_n$ Casselman--Shalika spherical
Whittaker evaluations, Pieri--Hecke recursions, and full Whittaker table determination from the
local Euler factor $L_{\mathrm{loc}}(X, A)$.

## Main definitions

- `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval`,
  `PaperLib.Algebra.SymmetricFunctions.schurPartitionEval`,
  `PaperLib.Algebra.SymmetricFunctions.jacobiTrudiMatrix`,
  `PaperLib.Algebra.SymmetricFunctions.jacobiTrudiDiagramMatrix`,
  `PaperLib.Algebra.SymmetricFunctions.dualJacobiTrudiDiagramMatrix`:
  combinatorial Schur evaluations and Jacobi--Trudi / dual Jacobi--Trudi matrices.
- `PaperLib.Algebra.SymmetricFunctions.IsHorizStrip`,
  `PaperLib.Algebra.SymmetricFunctions.IsVertStrip`,
  `PaperLib.Algebra.SymmetricFunctions.universalSchurInCompletePoly`:
  horizontal/vertical strips and universal Schur polynomials in complete homogeneous generators.
- `PaperLib.Algebra.SymmetricFunctions.IsDominantCoweight`,
  `PaperLib.Algebra.SymmetricFunctions.twoRhoPairing`,
  `PaperLib.Algebra.SymmetricFunctions.rationalSchurEval`,
  `PaperLib.Algebra.SymmetricFunctions.casselmanShalikaWhittaker`:
  dominant coweights, Weyl $2\rho$-pairings, rational Schur characters, and spherical Whittaker
  functions.

## Main results

- `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_eq_det_jacobiTrudi`,
  `PaperLib.Algebra.SymmetricFunctions.schurEval_eq_jacobiTrudiDet`,
  `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_eq_det_dualJacobiTrudi`,
  `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_twoRow_eq`,
  `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_hook_eq`:
  Jacobi--Trudi identities and two-row / hook formulas.
- `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_mul_completeHomogEval`,
  `PaperLib.Algebra.SymmetricFunctions.schurDiagramEval_mul_elemSymmEval`,
  `PaperLib.Algebra.SymmetricFunctions.aeval_universalSchurInCompletePoly`,
  `PaperLib.Algebra.SymmetricFunctions.eq_universalSchurInCompletePoly_of_forall_eval`:
  horizontal/vertical Pieri rules and unique universal polynomiality in $(h_1, \dots, h_{|\mu|})$.
- `PaperLib.Algebra.SymmetricFunctions.casselmanShalikaWhittaker_mul_primePowerCoeff_eq_sum`,
  `PaperLib.Algebra.SymmetricFunctions.localEulerSeries_eq_iff_forall_casselmanShalikaWhittaker`:
  Pieri--Hecke recursion and Euler determination of spherical Whittaker tables.

## References

- Ian G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI `10.1093/oso/9780198534891.001.0001`.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  DOI `10.1017/cbo9780511609589`.
- William Fulton, *Young Tableaux*, Cambridge University Press, 1996,
  DOI `10.1017/cbo9780511626241`.
- William Casselman and Joseph A. Shalika, *The unramified principal series of $p$-adic groups.
  II. The Whittaker function*, Compositio Mathematica **41** (1980), 207--231.
-/

public section

namespace PaperLib.Algebra.SymmetricFunctions

universe u v

/-! ### 1. Combinatorial Schur Evaluations, Branching, and Jacobi--Trudi Determinants -/

section SchurSemiring

variable {R : Type u} [CommSemiring R] {S : Type v} [CommSemiring S]

/-- Combinatorial Schur evaluation $s_\mu(\alpha)$ summed over bounded semistandard Young tableaux
of shape $\mu$ in the alphabet $\{0, \dots, n - 1\}$. -/
noncomputable def schurDiagramEval {n : ℕ} (μ : YoungDiagram) (α : Fin n → R) : R :=
  ∑ T : TauCeti.BoundedSSYT n μ, ∏ i : Fin n, α i ^ TauCeti.BoundedSSYT.weight T i

/-- Partition-indexed combinatorial Schur evaluation $s_\lambda(\alpha)$. -/
noncomputable def schurPartitionEval {n d : ℕ} (lam : d.Partition) (α : Fin n → R) : R :=
  schurDiagramEval (YoungDiagram.ofPartition lam) α

/-- Two-row Young diagram $(a, b)$ for $b \le a$. -/
def twoRowDiagram (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b]
    (show Antitone ![a, b] from fun i j hij ↦ by
      fin_cases i
      · fin_cases j
        · exact le_rfl
        · simpa using hab
      · fin_cases j
        · exact absurd hij (by decide)
        · exact le_rfl)

private lemma rowLen_twoRowDiagram_zero {a b : ℕ} (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 0 = a := by
  rw [twoRowDiagram]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2)

private lemma rowLen_twoRowDiagram_one {a b : ℕ} (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 1 = b := by
  rw [twoRowDiagram]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ (1 : Fin 2)

private lemma rowLen_twoRowDiagram_of_le {a b i : ℕ} (hab : b ≤ a) (hi : 2 ≤ i) :
    (twoRowDiagram a b hab).rowLen i = 0 := by
  rw [twoRowDiagram]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Hook Young diagram $(k, 1^r)$ of row lengths $(k, 1, \dots, 1)$ ($r + 1$ rows) for $1 \le k$. -/
def hookDiagram (k r : ℕ) (hk : 1 ≤ k) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (r + 1) ↦ if (i : ℕ) = 0 then k else 1)
    (show Antitone (fun i : Fin (r + 1) ↦ if (i : ℕ) = 0 then k else 1) from fun a b hab ↦ by
      dsimp only
      by_cases ha : (a : ℕ) = 0
      · rw [ite_eq_left ha]
        by_cases hb : (b : ℕ) = 0
        · rw [ite_eq_left hb]
        · rw [ite_eq_right hb]
          exact hk
      · have : (a : ℕ) ≤ (b : ℕ) := hab
        rw [ite_eq_right ha, ite_eq_right (by omega : (b : ℕ) ≠ 0)])

/-- `schurDiagramEval μ α` coincides with evaluating `TauCeti.diagramSchurPoly n R μ` at `α`. -/
theorem schurDiagramEval_eq_eval_diagramSchurPoly {n : ℕ} (μ : YoungDiagram) (α : Fin n → R) :
    schurDiagramEval μ α = MvPolynomial.eval α (TauCeti.diagramSchurPoly n R μ) :=
  (TauCeti.eval_diagramSchurPoly α).symm

/-- `schurPartitionEval lam α` coincides with evaluating `TauCeti.schurPoly (Fin n) R lam` at
`α`. -/
theorem schurPartitionEval_eq_eval_schurPoly {n d : ℕ} (lam : d.Partition) (α : Fin n → R) :
    schurPartitionEval lam α = MvPolynomial.eval α (TauCeti.schurPoly (Fin n) R lam) := by
  rw [schurPartitionEval, schurDiagramEval_eq_eval_diagramSchurPoly, TauCeti.schurPoly_eq_rename,
    TauCeti.rename_diagramSchurPoly]

/-- Empty-diagram evaluation $s_\emptyset(\alpha) = 1$. -/
@[scoped simp]
theorem schurDiagramEval_bot {n : ℕ} (α : Fin n → R) :
    schurDiagramEval (⊥ : YoungDiagram) α = 1 := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, TauCeti.diagramSchurPoly_bot, map_one]

/-- Permutation symmetry $s_\mu(\alpha \circ \sigma) = s_\mu(\alpha)$ under `Equiv.Perm (Fin n)`. -/
theorem schurDiagramEval_comp_perm {n : ℕ} (μ : YoungDiagram) (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    schurDiagramEval μ (α ∘ ⇑σ) = schurDiagramEval μ α := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, schurDiagramEval_eq_eval_diagramSchurPoly]
  have heval := congrArg (MvPolynomial.eval α) (TauCeti.isSymmetric_diagramSchurPoly n R μ σ)
  rwa [MvPolynomial.eval_rename] at heval

/-- Degree-$|\mu|$ homogeneity $s_\mu(c \cdot \alpha) = c^{|\mu|} s_\mu(\alpha)$. -/
theorem schurDiagramEval_smul {n : ℕ} (μ : YoungDiagram) (c : R) (α : Fin n → R) :
    schurDiagramEval μ (fun i ↦ c * α i) = c ^ μ.card * schurDiagramEval μ α := by
  rw [schurDiagramEval, schurDiagramEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, TauCeti.BoundedSSYT.sum_weight T]

/-- Functoriality of `schurDiagramEval` along ring homomorphisms `f : R →+* S`. -/
theorem map_schurDiagramEval {n : ℕ} (f : R →+* S) (μ : YoungDiagram) (α : Fin n → R) :
    f (schurDiagramEval μ α) = schurDiagramEval μ (f ∘ α) := by
  simp [schurDiagramEval, map_sum, map_prod, map_pow]

/-- Interlacing branching rule $s_\mu(\alpha, t) = \sum_{\nu \prec_n \mu} t^{|\mu| - |\nu|}
s_\nu(\alpha)$ (Macdonald, Ch. I, (5.9)--(5.12)). -/
theorem schurDiagramEval_snoc {n : ℕ} (μ : YoungDiagram) (α : Fin n → R) (t : R) :
    schurDiagramEval μ (Fin.snoc α t) =
      ∑ ν ∈ YoungDiagram.interlacingShapes n μ,
        t ^ (μ.card - ν.card) * schurDiagramEval ν α := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, TauCeti.eval_snoc_diagramSchurPoly]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [← schurDiagramEval_eq_eval_diagramSchurPoly]

/-- Zero-appending stability $s_\mu(\alpha, 0) = s_\mu(\alpha)$. -/
theorem schurDiagramEval_snoc_zero {n : ℕ} (μ : YoungDiagram) (α : Fin n → R) :
    schurDiagramEval μ (Fin.snoc α 0) = schurDiagramEval μ α := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, schurDiagramEval_eq_eval_diagramSchurPoly,
    ← TauCeti.aeval_snoc_zero_diagramSchurPoly n μ, ← MvPolynomial.aeval_eq_eval]
  have hcomp : (MvPolynomial.aeval α : MvPolynomial (Fin n) R →ₐ[R] R).comp
      (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) 0)) =
      MvPolynomial.aeval (Fin.snoc α 0) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  simpa [MvPolynomial.aeval_eq_eval] using
    (AlgHom.congr_fun hcomp (TauCeti.diagramSchurPoly (n + 1) R μ)).symm

/-- Vanishing of `schurDiagramEval μ α` when $\mu$ has strictly more than $n$ rows. -/
theorem schurDiagramEval_eq_zero_of_lt_colLen {n : ℕ} {μ : YoungDiagram} (h : n < μ.colLen 0)
    (α : Fin n → R) : schurDiagramEval μ α = 0 := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen h,
    map_zero]

/-- Prepending $d$ full columns of height $n$ multiplies $s_\mu(\alpha)$ by
$\bigl(\prod_i \alpha_i\bigr)^d$. -/
theorem schurDiagramEval_prependFullColumns {n d : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (hrow : ∀ j < n, ν.rowLen j = μ.rowLen j + d) (α : Fin n → R) :
    schurDiagramEval ν α = (∏ i : Fin n, α i) ^ d * schurDiagramEval μ α := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly, schurDiagramEval_eq_eval_diagramSchurPoly,
    TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R hμ hν hrow,
    map_mul, map_pow, map_prod]
  simp [MvPolynomial.eval_X]

/-- Single-row specialization $s_\mu(\alpha) = h_{|\mu|}(\alpha)$ when $\mu$ has at most one row. -/
theorem schurDiagramEval_singleRow_eq_completeHomogEval {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) (α : Fin n → R) :
    schurDiagramEval μ α = completeHomogEval μ.card α := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly,
    TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ, completeHomogEval_eq_eval_hsymm]

/-- Single-column specialization $s_{(1^r)}(\alpha) = e_r(\alpha)$. -/
theorem schurPartitionEval_ones_eq_elemSymmEval {n : ℕ} (r : ℕ) (α : Fin n → R) :
    schurPartitionEval (TauCeti.Nat.Partition.ones r) α = elemSymmEval r α := by
  rw [schurPartitionEval_eq_eval_schurPoly, TauCeti.schurPoly_ones, elemSymmEval_eq_eval_esymm]

end SchurSemiring

section JacobiTrudiRing

variable {R : Type u} [CommRing R]

/-- Generalized $\ell \times \ell$ Jacobi--Trudi matrix $\mathrm{JT}_\ell(\beta, \alpha)_{i, j} =
h_{\beta(i) - i + j}(\alpha)$ for an integer row-parameter sequence $\beta : \mathbb{N} \to
\mathbb{Z}$. -/
def jacobiTrudiMatrix {n : ℕ} (ℓ : ℕ) (β : ℕ → ℤ) (α : Fin n → R) : Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun i j : Fin ℓ ↦ completeHomogEvalInt (β i - (i : ℕ) + (j : ℕ)) α

/-- Shape-indexed $\ell \times \ell$ Jacobi--Trudi matrix $\mathrm{JT}_\ell(\mu, \alpha)_{i, j} =
h_{\mu_i - i + j}(\alpha)$. -/
def jacobiTrudiDiagramMatrix {n : ℕ} (ℓ : ℕ) (μ : YoungDiagram) (α : Fin n → R) :
    Matrix (Fin ℓ) (Fin ℓ) R :=
  jacobiTrudiMatrix ℓ (fun i ↦ (μ.rowLen i : ℤ)) α

/-- Dual $r \times r$ Jacobi--Trudi matrix $\mathrm{JT}'_r(\mu, \alpha)_{i, j} =
e_{\mu'_i - i + j}(\alpha)$ indexed by column lengths $\mu'_i$. -/
def dualJacobiTrudiDiagramMatrix {n : ℕ} (r : ℕ) (μ : YoungDiagram) (α : Fin n → R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j : Fin r ↦ elemSymmEvalInt ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ)) α

private lemma eval_hsymmInt_eq_completeHomogEvalInt {n : ℕ} (m : ℤ) (α : Fin n → R) :
    MvPolynomial.eval α (TauCeti.hsymmInt (Fin n) R m) = completeHomogEvalInt m α := by
  cases m with
  | ofNat k =>
    change MvPolynomial.eval α (TauCeti.hsymmInt (Fin n) R (k : ℤ)) = completeHomogEval k α
    rw [TauCeti.hsymmInt_natCast, completeHomogEval_eq_eval_hsymm]
  | negSucc d =>
    have hneg : Int.negSucc d < 0 := Int.negSucc_lt_zero d
    rw [TauCeti.hsymmInt_of_neg hneg, map_zero, completeHomogEvalInt_of_neg hneg]

private lemma eval_esymmInt_eq_elemSymmEvalInt {n : ℕ} (m : ℤ) (α : Fin n → R) :
    MvPolynomial.eval α (TauCeti.esymmInt (Fin n) R m) = elemSymmEvalInt m α := by
  cases m with
  | ofNat k =>
    change MvPolynomial.eval α (TauCeti.esymmInt (Fin n) R (k : ℤ)) = elemSymmEval k α
    rw [TauCeti.esymmInt_natCast, elemSymmEval_eq_eval_esymm]
  | negSucc d =>
    have hneg : Int.negSucc d < 0 := Int.negSucc_lt_zero d
    rw [TauCeti.esymmInt_of_neg hneg, map_zero, elemSymmEvalInt_of_neg hneg]

/-- **Jacobi--Trudi determinant identity** for Young diagrams (Macdonald, Ch. I, (3.4)):
$s_\mu(\alpha) = \det(h_{\mu_i - i + j}(\alpha))_{0 \le i, j < \ell}$ whenever $\mu'_0 \le \ell$. -/
theorem schurDiagramEval_eq_det_jacobiTrudi {n ℓ : ℕ} {μ : YoungDiagram} (hℓ : μ.colLen 0 ≤ ℓ)
    (α : Fin n → R) :
    schurDiagramEval μ α = (jacobiTrudiDiagramMatrix ℓ μ α).det := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly,
    TauCeti.diagramSchurPoly_eq_det_hsymmInt n μ hℓ, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp [jacobiTrudiDiagramMatrix, jacobiTrudiMatrix, eval_hsymmInt_eq_completeHomogEvalInt]

/-- Tuple-indexed **Jacobi--Trudi determinant theorem**: for any weakly decreasing row-length tuple
$\lambda : \mathrm{Fin}\,\ell \to \mathbb{N}$, $s_{\mu(\lambda)}(\alpha) =
\det(h_{\lambda_i - i + j}(\alpha))_{0 \le i, j < \ell}$. -/
theorem schurEval_eq_jacobiTrudiDet {n ℓ : ℕ} (lam : Fin ℓ → ℕ) (hlam : Antitone lam)
    (α : Fin n → R) :
    schurDiagramEval (YoungDiagram.ofRowLensFin lam hlam) α =
      (Matrix.of fun i j : Fin ℓ ↦
        completeHomogEvalInt ((lam i : ℤ) - (i : ℕ) + (j : ℕ)) α).det := by
  rw [schurDiagramEval_eq_det_jacobiTrudi (YoungDiagram.colLen_zero_ofRowLensFin_le lam hlam) α]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp [jacobiTrudiDiagramMatrix, jacobiTrudiMatrix, YoungDiagram.rowLen_ofRowLensFin]

/-- Partition-indexed **Jacobi--Trudi determinant identity**: $s_\lambda(\alpha) =
\det \mathrm{JT}_\ell(\mathrm{diag}(\lambda), \alpha)$ whenever $\lambda$ has at most $\ell$
parts. -/
theorem schurPartitionEval_eq_det_jacobiTrudi {n d ℓ : ℕ} (lam : d.Partition)
    (hℓ : lam.parts.card ≤ ℓ) (α : Fin n → R) :
    schurPartitionEval lam α =
      (jacobiTrudiDiagramMatrix ℓ (YoungDiagram.ofPartition lam) α).det :=
  schurDiagramEval_eq_det_jacobiTrudi ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hℓ) α

/-- **Dual Jacobi--Trudi / Nägelsbach--Kostka identity** for Young diagrams (Macdonald, Ch. I,
(3.5)): $s_\mu(\alpha) = \det(e_{\mu'_i - i + j}(\alpha))_{0 \le i, j < r}$ for $\mu_0 \le r$. -/
theorem schurDiagramEval_eq_det_dualJacobiTrudi {n r : ℕ} {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ r)
    (α : Fin n → R) :
    schurDiagramEval μ α = (dualJacobiTrudiDiagramMatrix r μ α).det := by
  rw [schurDiagramEval_eq_eval_diagramSchurPoly,
    TauCeti.diagramSchurPoly_eq_det_esymmInt n μ hr, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp [dualJacobiTrudiDiagramMatrix, eval_esymmInt_eq_elemSymmEvalInt]

/-- Partition-indexed **dual Jacobi--Trudi identity**: $s_\lambda(\alpha) =
\det \mathrm{JT}'_r(\mathrm{diag}(\lambda), \alpha)$ whenever $\mathrm{diag}(\lambda)_0 \le r$. -/
theorem schurPartitionEval_eq_det_dualJacobiTrudi {n d r : ℕ} (lam : d.Partition)
    (hr : (YoungDiagram.ofPartition lam).rowLen 0 ≤ r) (α : Fin n → R) :
    schurPartitionEval lam α =
      (dualJacobiTrudiDiagramMatrix r (YoungDiagram.ofPartition lam) α).det :=
  schurDiagramEval_eq_det_dualJacobiTrudi hr α

/-- Straightening row-swap sign reversal: if $\tau = \mathrm{swap}(a, b)$ ($a \ne b$) intertwines
$\beta(\tau(i)) - \tau(i) = \gamma(i) - i$, then $\det \mathrm{JT}_\ell(\beta, \alpha) =
-\det \mathrm{JT}_\ell(\gamma, \alpha)$. -/
theorem det_jacobiTrudi_swap_rows {n ℓ : ℕ} {β γ : ℕ → ℤ} {a b : Fin ℓ} (hab : a ≠ b)
    (hswap : ∀ i : Fin ℓ, β (Equiv.swap a b i) - (Equiv.swap a b i : ℕ) = γ i - (i : ℕ))
    (α : Fin n → R) :
    (jacobiTrudiMatrix ℓ β α).det = -(jacobiTrudiMatrix ℓ γ α).det := by
  have hsub : jacobiTrudiMatrix ℓ γ α =
      (jacobiTrudiMatrix ℓ β α).submatrix (Equiv.swap a b) (Equiv.refl (Fin ℓ)) := by
    ext i j
    simp only [jacobiTrudiMatrix, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply]
    rw [hswap i]
  have hdet := Matrix.det_permute (Equiv.swap a b) (jacobiTrudiMatrix ℓ β α)
  rw [Equiv.Perm.sign_swap hab, ← Equiv.coe_refl] at hdet
  have hcast :
      ((jacobiTrudiMatrix ℓ β α).submatrix (Equiv.swap a b) (Equiv.refl (Fin ℓ))).det =
        -(jacobiTrudiMatrix ℓ β α).det := by simpa using hdet
  rw [hsub, hcast, neg_neg]

/-- Singular straightening vanishing: if $\beta(a) - a = \beta(b) - b$ for distinct indices
$a \ne b$ in $\mathrm{Fin}\,\ell$, then $\det \mathrm{JT}_\ell(\beta, \alpha) = 0$. -/
theorem det_jacobiTrudi_eq_zero_of_step_eq {n ℓ : ℕ} {β : ℕ → ℤ} {a b : Fin ℓ} (hab : a ≠ b)
    (heq : β a - (a : ℕ) = β b - (b : ℕ)) (α : Fin n → R) :
    (jacobiTrudiMatrix ℓ β α).det = 0 := by
  refine Matrix.det_zero_of_row_eq hab (funext fun j ↦ ?_)
  simp only [jacobiTrudiMatrix, Matrix.of_apply]
  rw [heq]

/-- Two-row Schur formula $s_{(a, b)}(\alpha) = h_a(\alpha) h_b(\alpha) - h_{a+1}(\alpha)
h_{(b : \mathbb{Z}) - 1}(\alpha)$ for $b \le a$. -/
theorem schurDiagramEval_twoRow_eq {n : ℕ} (a b : ℕ) (hab : b ≤ a) (α : Fin n → R) :
    schurDiagramEval (twoRowDiagram a b hab) α =
      completeHomogEval a α * completeHomogEval b α -
        completeHomogEval (a + 1) α * completeHomogEvalInt ((b : ℤ) - 1) α := by
  rw [twoRowDiagram, schurEval_eq_jacobiTrudiDet, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((a : ℤ) - (0 : ℕ) + (0 : ℕ)) = (a : ℤ) by omega,
    show ((a : ℤ) - (0 : ℕ) + (1 : ℕ)) = ((a + 1 : ℕ) : ℤ) by omega,
    show ((b : ℤ) - (1 : ℕ) + (0 : ℕ)) = (b : ℤ) - 1 by omega,
    show ((b : ℤ) - (1 : ℕ) + (1 : ℕ)) = (b : ℤ) by omega,
    completeHomogEvalInt_natCast, completeHomogEvalInt_natCast, completeHomogEvalInt_natCast]

private lemma completeToElemToeplitz_entry {n k : ℕ} (α : Fin n → R) (i j : Fin k) :
    completeToElemToeplitz k α i j = completeHomogEvalInt (1 + (j : ℤ) - (i : ℕ)) α := rfl

private lemma det_submatrix_completeToElemToeplitz {n : ℕ} (α : Fin n → R) :
    ∀ (r : ℕ) (j : Fin (r + 1)),
      ((completeToElemToeplitz (r + 1) α).submatrix Fin.succ j.succAbove).det =
        (completeToElemToeplitz (r - (j : ℕ)) α).det := by
  intro r j
  induction r with
  | zero =>
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    change _ = (completeToElemToeplitz 0 α).det
    simp only [Matrix.det_isEmpty]
  | succ r ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove, completeToElemToeplitz_entry,
        Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      exact congrArg (fun d ↦ completeHomogEvalInt d α) (by omega)
    · let M := (completeToElemToeplitz (r + 2) α).submatrix Fin.succ j'.succ.succAbove
      change M.det = (completeToElemToeplitz (r + 1 - (j'.succ : ℕ)) α).det
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
        Fin.succAbove_zero]
      have h00 : M 0 0 = 1 := by
        simp only [M, Matrix.submatrix_apply, Fin.succ_succAbove_zero, completeToElemToeplitz_entry,
          Fin.val_succ, Fin.val_zero]
        exact (congrArg (fun d ↦ completeHomogEvalInt d α)
          (by omega : _ = ((0 : ℕ) : ℤ))).trans (completeHomogEval_zero α)
      have hsub : M.submatrix Fin.succ Fin.succ =
          (completeToElemToeplitz (r + 1) α).submatrix Fin.succ j'.succAbove := by
        ext a b
        simp only [M, Matrix.submatrix_apply, completeToElemToeplitz_entry,
          Fin.succ_succAbove_succ, Fin.val_succ]
        exact congrArg (fun d ↦ completeHomogEvalInt d α) (by omega)
      have htail : ∑ i : Fin r,
          (-1 : R) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det =
            0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hz : M i.succ 0 = 0 := by
          simp only [M, Matrix.submatrix_apply, Fin.succ_succAbove_zero,
            completeToElemToeplitz_entry, Fin.val_succ, Fin.val_zero]
          exact completeHomogEvalInt_of_neg (by omega) α
        rw [hz, mul_zero, zero_mul]
      rw [h00, one_mul, hsub, htail, add_zero, ih j', Fin.val_succ, Nat.add_sub_add_right]

/-- Hook Schur formula (Macdonald, Ch. I, §3, Ex. 9): for $1 \le k$ and $r \ge 0$,
$s_{(k, 1^r)}(\alpha) = \sum_{j=0}^r (-1)^j h_{k + j}(\alpha) e_{r - j}(\alpha)$. -/
theorem schurDiagramEval_hook_eq {n : ℕ} (k r : ℕ) (hk : 1 ≤ k) (α : Fin n → R) :
    schurDiagramEval (hookDiagram k r hk) α =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : R) ^ j * completeHomogEval (k + j) α * elemSymmEval (r - j) α := by
  rw [hookDiagram, schurEval_eq_jacobiTrudiDet, Matrix.det_succ_row_zero,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (Matrix.of fun a b : Fin (r + 1) ↦
        completeHomogEvalInt
          (((if (a : ℕ) = 0 then k else 1 : ℕ) : ℤ) - (a : ℕ) + (b : ℕ)) α).submatrix
        Fin.succ j.succAbove =
      (completeToElemToeplitz (r + 1) α).submatrix Fin.succ j.succAbove := by
    ext a b
    simp only [Matrix.submatrix_apply, completeToElemToeplitz_entry, Matrix.of_apply, Fin.val_succ,
      Nat.succ_ne_zero, ↓reduceIte, Nat.cast_one]
    exact congrArg (fun d ↦ completeHomogEvalInt d α) (by omega)
  rw [hsub, det_submatrix_completeToElemToeplitz α r j, det_completeToElemToeplitz]
  simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte]
  rw [show ((k : ℤ) - (0 : ℕ) + (j : ℕ)) = ((k + (j : ℕ) : ℕ) : ℤ) by omega,
    completeHomogEvalInt_natCast]

end JacobiTrudiRing

/-! ### 2. Pieri Multiplication Rules and Universal Polynomiality in Complete Generators -/

section PieriAndUniversalPoly

/-- $\lambda / \mu$ is a horizontal $m$-strip if $\mu$ interlaces $\lambda$ on all active rows and
$|\lambda| = |\mu| + m$. -/
abbrev IsHorizStrip (m : ℕ) (μ lam : YoungDiagram) : Prop :=
  (∀ i < max (lam.colLen 0) (μ.colLen 0),
    lam.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ lam.rowLen i) ∧
    lam.card = μ.card + m

/-- $\lambda / \mu$ is a vertical $m$-strip if $\lambda / \mu$ has at most one box per row and
$|\lambda| = |\mu| + m$. -/
abbrev IsVertStrip (m : ℕ) (μ lam : YoungDiagram) : Prop :=
  (∀ i < max (lam.colLen 0) (μ.colLen 0),
    μ.rowLen i ≤ lam.rowLen i ∧ lam.rowLen i ≤ μ.rowLen i + 1) ∧
    lam.card = μ.card + m

private lemma isHorizStrip_iff_interlacedBy (m : ℕ) (μ lam : YoungDiagram) :
    IsHorizStrip m μ lam ↔ lam.InterlacedBy μ ∧ lam.card = μ.card + m := by
  rw [IsHorizStrip, YoungDiagram.interlacedBy_iff]
  refine and_congr ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩ Iff.rfl
  rcases lt_or_ge i (max (lam.colLen 0) (μ.colLen 0)) with hi | hi
  · exact h i hi
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((le_max_left _ _).trans (hi.trans (Nat.le_succ i))),
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans hi)]
    exact ⟨le_rfl, le_rfl⟩

private lemma isVertStrip_iff_isVerticalStrip (m : ℕ) (μ lam : YoungDiagram) :
    IsVertStrip m μ lam ↔ lam.IsVerticalStrip μ ∧ lam.card = μ.card + m := by
  rw [IsVertStrip, YoungDiagram.isVerticalStrip_iff]
  refine and_congr ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩ Iff.rfl
  rcases lt_or_ge i (max (lam.colLen 0) (μ.colLen 0)) with hi | hi
  · exact h i hi
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans hi)]
    exact ⟨le_rfl, Nat.zero_le 1⟩

/-- Row-length characterization of horizontal $m$-strips: $\lambda_{i+1} \le \mu_i \le \lambda_i$
for all $i \in \mathbb{N}$ and $|\lambda| = |\mu| + m$. -/
theorem isHorizStrip_iff_rowLen {m : ℕ} {μ lam : YoungDiagram} :
    IsHorizStrip m μ lam ↔
      (∀ i : ℕ, lam.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ lam.rowLen i) ∧
        lam.card = μ.card + m :=
  (isHorizStrip_iff_interlacedBy m μ lam).trans (and_congr YoungDiagram.interlacedBy_iff Iff.rfl)

/-- Row-length characterization of vertical $m$-strips: $\mu_i \le \lambda_i \le \mu_i + 1$ for
all $i \in \mathbb{N}$ and $|\lambda| = |\mu| + m$. -/
theorem isVertStrip_iff_rowLen {m : ℕ} {μ lam : YoungDiagram} :
    IsVertStrip m μ lam ↔
      (∀ i : ℕ, μ.rowLen i ≤ lam.rowLen i ∧ lam.rowLen i ≤ μ.rowLen i + 1) ∧
        lam.card = μ.card + m := by
  rw [isVertStrip_iff_isVerticalStrip, YoungDiagram.isVerticalStrip_iff]

/-- **Horizontal-strip Pieri rule** for Young diagrams (Macdonald, Ch. I, (5.16)):
$s_\mu(\alpha) \cdot h_m(\alpha) = \sum_{\lambda} s_\lambda(\alpha)$ over horizontal $m$-strips. -/
theorem schurDiagramEval_mul_completeHomogEval {R : Type u} [CommSemiring R] {n : ℕ}
    (μ : YoungDiagram) (m : ℕ) (α : Fin n → R) :
    schurDiagramEval μ α * completeHomogEval m α =
      ∑ lam : (μ.card + m).Partition with IsHorizStrip m μ (YoungDiagram.ofPartition lam),
        schurPartitionEval lam α := by
  classical
  rw [mul_comm, completeHomogEval_eq_eval_hsymm, schurDiagramEval_eq_eval_diagramSchurPoly,
    ← map_mul, TauCeti.hsymm_mul_diagramSchurPoly, map_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hiff : (YoungDiagram.ofPartition lam).InterlacedBy μ ↔
      IsHorizStrip m μ (YoungDiagram.ofPartition lam) :=
    ⟨fun h ↦ (isHorizStrip_iff_interlacedBy m μ _).mpr ⟨h, YoungDiagram.card_ofPartition lam⟩,
      fun h ↦ ((isHorizStrip_iff_interlacedBy m μ _).mp h).1⟩
  exact if_congr hiff (schurDiagramEval_eq_eval_diagramSchurPoly _ α).symm rfl

/-- Partition-indexed **horizontal-strip Pieri rule**:
$s_\nu(\alpha) \cdot h_m(\alpha) = \sum_{\lambda \vdash d + m} s_\lambda(\alpha)$ over horizontal
$m$-strips. -/
theorem schurPartitionEval_mul_completeHomogEval {R : Type u} [CommSemiring R] {n d : ℕ}
    (ν : d.Partition) (m : ℕ) (α : Fin n → R) :
    schurPartitionEval ν α * completeHomogEval m α =
      ∑ lam : (d + m).Partition with
          IsHorizStrip m (YoungDiagram.ofPartition ν) (YoungDiagram.ofPartition lam),
        schurPartitionEval lam α := by
  rw [schurPartitionEval]
  have hcard : (YoungDiagram.ofPartition ν).card = d := YoungDiagram.card_ofPartition ν
  generalize YoungDiagram.ofPartition ν = μ at hcard ⊢
  clear ν
  subst hcard
  exact schurDiagramEval_mul_completeHomogEval μ m α

/-- **Dual vertical-strip Pieri rule** for Young diagrams (Macdonald, Ch. I, (5.17)):
$s_\mu(\alpha) \cdot e_m(\alpha) = \sum_{\lambda} s_\lambda(\alpha)$ over vertical $m$-strips. -/
theorem schurDiagramEval_mul_elemSymmEval {R : Type u} [CommSemiring R] {n : ℕ}
    (μ : YoungDiagram) (m : ℕ) (α : Fin n → R) :
    schurDiagramEval μ α * elemSymmEval m α =
      ∑ lam : (μ.card + m).Partition with IsVertStrip m μ (YoungDiagram.ofPartition lam),
        schurPartitionEval lam α := by
  classical
  rw [mul_comm, elemSymmEval_eq_eval_esymm, schurDiagramEval_eq_eval_diagramSchurPoly,
    ← map_mul, TauCeti.esymm_mul_diagramSchurPoly, map_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hiff : (YoungDiagram.ofPartition lam).IsVerticalStrip μ ↔
      IsVertStrip m μ (YoungDiagram.ofPartition lam) :=
    ⟨fun h ↦ (isVertStrip_iff_isVerticalStrip m μ _).mpr ⟨h, YoungDiagram.card_ofPartition lam⟩,
      fun h ↦ ((isVertStrip_iff_isVerticalStrip m μ _).mp h).1⟩
  exact if_congr hiff (schurDiagramEval_eq_eval_diagramSchurPoly _ α).symm rfl

/-- Partition-indexed **dual vertical-strip Pieri rule**:
$s_\nu(\alpha) \cdot e_m(\alpha) = \sum_{\lambda \vdash d + m} s_\lambda(\alpha)$ over vertical
$m$-strips. -/
theorem schurPartitionEval_mul_elemSymmEval {R : Type u} [CommSemiring R] {n d : ℕ}
    (ν : d.Partition) (m : ℕ) (α : Fin n → R) :
    schurPartitionEval ν α * elemSymmEval m α =
      ∑ lam : (d + m).Partition with
          IsVertStrip m (YoungDiagram.ofPartition ν) (YoungDiagram.ofPartition lam),
        schurPartitionEval lam α := by
  rw [schurPartitionEval]
  have hcard : (YoungDiagram.ofPartition ν).card = d := YoungDiagram.card_ofPartition ν
  generalize YoungDiagram.ofPartition ν = μ at hcard ⊢
  clear ν
  subst hcard
  exact schurDiagramEval_mul_elemSymmEval μ m α

/-- Iterated Pieri / Young--Kostka expansion $\prod_{j=0}^{k-1} h_{c(j)}(\alpha) =
\sum_{\lambda \vdash N} K_{\lambda, c} s_\lambda(\alpha)$. -/
theorem prod_completeHomogEval_eq_sum_kostka {R : Type u} [CommSemiring R] {n k N : ℕ}
    (c : Fin k →₀ ℕ) (hc : c.degree = N) (α : Fin n → R) :
    ∏ j : Fin k, completeHomogEval (c j) α =
      ∑ lam : N.Partition,
        (TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition lam)
          (Finsupp.mapDomain Fin.val c) : R) * schurPartitionEval lam α := by
  have hmv := congrArg (MvPolynomial.eval α)
    (TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly (σ := Fin n) (R := R) c hc)
  rw [map_prod, map_sum] at hmv
  refine (Finset.prod_congr rfl fun j _ ↦ completeHomogEval_eq_eval_hsymm (c j) α).trans
    (hmv.trans (Finset.sum_congr rfl fun lam _ ↦ ?_))
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    ← schurPartitionEval_eq_eval_schurPoly]

/-- Universal integral Jacobi--Trudi polynomial $P_\mu \in \mathbb{Z}[Y_0, \dots, Y_{|\mu|-1}]$
expressing $s_\mu$ as a polynomial in $(h_1, \dots, h_{|\mu|})$. -/
noncomputable def universalSchurInCompletePoly (μ : YoungDiagram) : MvPolynomial (Fin μ.card) ℤ :=
  (Matrix.of fun i j : Fin (μ.colLen 0) ↦
    match (μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ) with
    | Int.ofNat 0 => 1
    | Int.ofNat (r + 1) => if hr : r < μ.card then MvPolynomial.X ⟨r, hr⟩ else 0
    | Int.negSucc _ => 0).det

private noncomputable def univGenEntry (d : ℕ) : ℤ → MvPolynomial (Fin d) ℤ
  | Int.ofNat 0 => 1
  | Int.ofNat (r + 1) => if hr : r < d then MvPolynomial.X ⟨r, hr⟩ else 0
  | Int.negSucc _ => 0

private lemma rowLen_step_le_card (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) :
    (μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ) ≤ (μ.card : ℤ) := by
  have hpos : 0 < μ.colLen 0 := j.pos
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hcard : μ.card = (∑ k ∈ Finset.range s, μ.rowLen (k + 1)) + μ.rowLen 0 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, hs, Finset.sum_range_succ']
  have hones : s ≤ ∑ k ∈ Finset.range s, μ.rowLen (k + 1) := by
    simpa only [Finset.card_range, smul_eq_mul, mul_one] using
      Finset.card_nsmul_le_sum (Finset.range s) (fun k ↦ μ.rowLen (k + 1)) 1 fun k hk ↦ by
        have hklt : k + 1 < μ.colLen 0 := by
          have hmem := Finset.mem_range.mp hk
          omega
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hklt)
  have hi0 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le _)
  have hjlt := j.isLt
  omega

private lemma aeval_univGenEntry {R : Type u} [CommRing R] {d : ℕ} (v : ℤ → R) (hv0 : v 0 = 1)
    (hvneg : ∀ m < 0, v m = 0) {m : ℤ} (hm : m ≤ (d : ℤ)) :
    MvPolynomial.aeval (fun r : Fin d ↦ v ((r : ℕ) + 1)) (univGenEntry d m) = v m := by
  cases m with
  | negSucc c =>
    simp only [univGenEntry, map_zero]
    exact (hvneg _ (Int.negSucc_lt_zero c)).symm
  | ofNat k =>
    cases k with
    | zero =>
      simp only [univGenEntry, map_one]
      exact hv0.symm
    | succ r =>
      have hrd : r < d := by
        change (((r + 1 : ℕ) : ℤ) ≤ (d : ℤ)) at hm
        omega
      simp only [univGenEntry, dite_eq_left hrd, MvPolynomial.aeval_X]
      rfl

/-- Evaluating `universalSchurInCompletePoly μ` at $Y_r \mapsto h_{r+1}(\alpha)$ recovers
$s_\mu(\alpha)$ over every commutative ring $R$ and every rank $n$. -/
theorem aeval_universalSchurInCompletePoly {R : Type u} [CommRing R] {n : ℕ} (μ : YoungDiagram)
    (α : Fin n → R) :
    MvPolynomial.aeval (fun r : Fin μ.card ↦ completeHomogEval ((r : ℕ) + 1) α)
        (universalSchurInCompletePoly μ) =
      schurDiagramEval μ α := by
  have heq : universalSchurInCompletePoly μ =
      (Matrix.of fun i j : Fin (μ.colLen 0) ↦
        univGenEntry μ.card ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := rfl
  rw [heq, AlgHom.map_det, schurDiagramEval_eq_det_jacobiTrudi le_rfl α]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, jacobiTrudiDiagramMatrix,
    jacobiTrudiMatrix]
  exact aeval_univGenEntry (fun m ↦ completeHomogEvalInt m α) (completeHomogEval_zero α)
    (fun _ hm ↦ completeHomogEvalInt_of_neg hm α) (rowLen_step_le_card μ i j)

private lemma elemSymmEval_X (d k : ℕ) :
    elemSymmEval k (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) =
      MvPolynomial.esymm (Fin d) ℤ k :=
  elemSymmEval_def k _

/-- **Uniqueness of the universal integral polynomial** in $(h_1, \dots, h_{|\mu|})$: any
$Q \in \mathbb{Z}[Y_0, \dots, Y_{|\mu|-1}]$ evaluating to $s_\mu(\alpha)$ on all rank-$|\mu|$
tuples over commutative rings equals `universalSchurInCompletePoly μ`. -/
theorem eq_universalSchurInCompletePoly_of_forall_eval (μ : YoungDiagram)
    (Q : MvPolynomial (Fin μ.card) ℤ)
    (hQ : ∀ (S : Type) [CommRing S] (α : Fin μ.card → S),
      MvPolynomial.aeval (fun r : Fin μ.card ↦ completeHomogEval ((r : ℕ) + 1) α) Q =
        schurDiagramEval μ α) :
    Q = universalSchurInCompletePoly μ := by
  let d := μ.card
  let Xv : Fin d → MvPolynomial (Fin d) ℤ := MvPolynomial.X
  let Θ : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
    MvPolynomial.aeval fun r : Fin d ↦ completeHomogEval ((r : ℕ) + 1) Xv
  let Φ : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
    MvPolynomial.aeval fun r : Fin d ↦ elemSymmEval ((r : ℕ) + 1) Xv
  let Ω : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
    MvPolynomial.aeval fun r : Fin d ↦
      (Matrix.of fun a b : Fin ((r : ℕ) + 1) ↦ univGenEntry d (1 + (b : ℤ) - (a : ℕ))).det
  have hΘΩ : Θ.comp Ω = Φ := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    simp only [AlgHom.comp_apply, Ω, Φ, MvPolynomial.aeval_X]
    rw [AlgHom.map_det, ← det_completeToElemToeplitz ((r : ℕ) + 1) Xv]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    have he : completeToElemToeplitz ((r : ℕ) + 1) Xv a b =
        completeHomogEvalInt (1 + (b : ℤ) - (a : ℕ)) Xv := rfl
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, he]
    have hb : 1 + (b : ℤ) - (a : ℕ) ≤ (d : ℤ) := by
      have := b.isLt
      have := r.isLt
      omega
    exact aeval_univGenEntry (fun m ↦ completeHomogEvalInt m Xv) (completeHomogEval_zero Xv)
      (fun _ hm ↦ completeHomogEvalInt_of_neg hm Xv) hb
  have hΦΩ : Φ.comp Ω = Θ := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    simp only [AlgHom.comp_apply, Ω, Θ, MvPolynomial.aeval_X]
    rw [AlgHom.map_det, ← det_elemToCompleteToeplitz ((r : ℕ) + 1) Xv]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    have he : elemToCompleteToeplitz ((r : ℕ) + 1) Xv a b =
        elemSymmEvalInt (1 + (b : ℤ) - (a : ℕ)) Xv := rfl
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, he]
    have hb : 1 + (b : ℤ) - (a : ℕ) ≤ (d : ℤ) := by
      have := b.isLt
      have := r.isLt
      omega
    exact aeval_univGenEntry (fun m ↦ elemSymmEvalInt m Xv) (elemSymmEval_zero Xv)
      (fun _ hm ↦ elemSymmEvalInt_of_neg hm Xv) hb
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ hp
    have heq : MvPolynomial.esymmAlgHom (Fin d) ℤ d p₁ =
        MvPolynomial.esymmAlgHom (Fin d) ℤ d p₂ := by
      refine Subtype.ext ?_
      rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
      have hfun : (fun i : Fin d ↦ MvPolynomial.esymm (Fin d) ℤ ((i : ℕ) + 1)) =
          fun i : Fin d ↦ elemSymmEval ((i : ℕ) + 1) Xv :=
        funext fun i ↦ (elemSymmEval_X d ((i : ℕ) + 1)).symm
      rwa [hfun]
    exact (MvPolynomial.esymmAlgHom_fin_bijective (R := ℤ) d).injective heq
  have hΩΩ : ∀ p : MvPolynomial (Fin d) ℤ, Ω (Ω p) = p := fun p ↦ by
    refine hΦ_inj ?_
    calc
      Φ (Ω (Ω p)) = (Φ.comp Ω) (Ω p) := rfl
      _ = Θ (Ω p) := by rw [hΦΩ]
      _ = (Θ.comp Ω) p := rfl
      _ = Φ p := by rw [hΘΩ]
  have hΘeq : Θ Q = Θ (universalSchurInCompletePoly μ) :=
    (hQ (MvPolynomial (Fin d) ℤ) Xv).trans (aeval_universalSchurInCompletePoly μ Xv).symm
  have hΩeq : Ω Q = Ω (universalSchurInCompletePoly μ) := by
    refine hΦ_inj ?_
    calc
      Φ (Ω Q) = (Φ.comp Ω) Q := rfl
      _ = Θ Q := by rw [hΦΩ]
      _ = Θ (universalSchurInCompletePoly μ) := hΘeq
      _ = (Φ.comp Ω) (universalSchurInCompletePoly μ) := by rw [hΦΩ]
      _ = Φ (Ω (universalSchurInCompletePoly μ)) := rfl
  rw [← hΩΩ Q, hΩeq, hΩΩ]

end PieriAndUniversalPoly

/-! ### 3. Casselman--Shalika Unramified Spherical Whittaker Tables and Euler Determination -/

section CasselmanShalikaWhittaker

/-- Dominance predicate on $\mathrm{GL}_n$ coweights $\lambda \in \mathbb{Z}^n$:
$\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{n-1}$. -/
abbrev IsDominantCoweight {n : ℕ} (lam : Fin n → ℤ) : Prop := Antitone lam

/-- Integral Weyl $2\rho$-pairing $\langle 2\rho, \lambda \rangle =
\sum_{i=0}^{n-1} (n - 1 - 2i) \lambda_i \in \mathbb{Z}$. -/
def twoRhoPairing {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- Rational $\mathrm{GL}_n$ Schur character evaluation
$s_\lambda(A) := \det(A)^{\lambda_{n-1}} s_{\mu(\lambda - \lambda_{n-1}\mathbf{1})}(\alpha)$ on a
dominant coweight $\lambda$. -/
noncomputable def rationalSchurEval {R : Type u} [CommRing R] {n : ℕ}
    (A : UnramifiedSatakeParameter R n) (lam : TauCeti.DominantWeight n) : R :=
  ↑(A.detUnit ^ TauCeti.DominantWeight.detShift lam) *
    schurDiagramEval (TauCeti.DominantWeight.detShiftShape lam) A.eigenval

/-- Normalized unramified Casselman--Shalika spherical Whittaker evaluation
$W^\circ(\varpi^\lambda, A) = q_{\mathrm{half}}^{-\langle 2\rho, \lambda \rangle} s_\lambda(A)$ on
dominant coweights and $0$ outside the dominant cone (Casselman--Shalika 1980, Theorem 5.4). -/
noncomputable def casselmanShalikaWhittaker {R : Type u} [CommRing R] {n : ℕ} (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) (lam : Fin n → ℤ) : R :=
  if h : IsDominantCoweight lam then
    ↑(qHalf ^ (-twoRhoPairing lam)) * rationalSchurEval A ⟨lam, h⟩
  else 0

/-- Single-row coweight $\omega_{(k)} = (k, 0, \dots, 0) \in \mathbb{Z}^n$. -/
def singleRowCoweight (n k : ℕ) : Fin n → ℤ :=
  fun i ↦ if (i : ℕ) = 0 then (k : ℤ) else 0

/-- Finite set of dominant coweights in $\mathbb{Z}^n$ obtained from $\lambda$ by adding a
horizontal $m$-strip in at most $n$ rows. -/
noncomputable def dominantHorizStripFinset {n : ℕ} (m : ℕ) (lam : TauCeti.DominantWeight n) :
    Finset (TauCeti.DominantWeight n) := by
  classical
  exact
    ((Finset.univ : Finset ((TauCeti.DominantWeight.detShiftShape lam).card + m).Partition).filter
      fun κ ↦
        (YoungDiagram.ofPartition κ).InterlacedBy (TauCeti.DominantWeight.detShiftShape lam) ∧
          (YoungDiagram.ofPartition κ).colLen 0 ≤ n).image
      fun κ ↦
        TauCeti.DominantWeight.shift (TauCeti.weightOfShape n (YoungDiagram.ofPartition κ))
          (TauCeti.DominantWeight.detShift lam)

section WhittakerProperties

variable {R : Type u} [CommRing R]

private lemma sum_twoRho_weights_eq_zero (n : ℕ) :
    ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 := by
  have hrev : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.revPerm i : Fin n) : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm fun i : Fin n ↦ ((n : ℤ) - 1 - 2 * (i : ℤ))).symm
  have h2 : (2 : ℤ) * ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 := by
    calc
      (2 : ℤ) * ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))
          = (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) +
              ∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.revPerm i : Fin n) : ℤ)) := by
            rw [two_mul]
            exact congrArg (fun x ↦ _ + x) hrev
      _ = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp only [Fin.revPerm_apply, Fin.val_rev]
            have hilt := i.isLt
            omega
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

private lemma twoRhoPairing_add_const {n : ℕ} (lam : Fin n → ℤ) (d : ℤ) :
    twoRhoPairing (fun i ↦ lam i + d) = twoRhoPairing lam := by
  simp only [twoRhoPairing, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_twoRho_weights_eq_zero, zero_mul, add_zero]

private lemma twoRhoPairing_sub {n : ℕ} (ν lam : Fin n → ℤ) :
    twoRhoPairing (fun i ↦ ν i - lam i) = twoRhoPairing ν - twoRhoPairing lam := by
  simp only [twoRhoPairing, mul_sub, Finset.sum_sub_distrib]

/-- Spherical normalization $W^\circ(\varpi^0, A) = 1$ at the zero coweight. -/
theorem casselmanShalikaWhittaker_zero {n : ℕ} (qHalf : Rˣ) (A : UnramifiedSatakeParameter R n) :
    casselmanShalikaWhittaker qHalf A (fun _ ↦ 0) = 1 := by
  have hdom : IsDominantCoweight (fun _ : Fin n ↦ (0 : ℤ)) := fun _ _ _ ↦ le_rfl
  let z : TauCeti.DominantWeight n := ⟨fun _ : Fin n ↦ 0, hdom⟩
  have hrho : twoRhoPairing (fun _ : Fin n ↦ (0 : ℤ)) = 0 := by simp [twoRhoPairing]
  have hdet : TauCeti.DominantWeight.detShift z = 0 := by
    cases n with | zero => rfl | succ _ => rfl
  have hbot : TauCeti.DominantWeight.detShiftShape z = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rcases lt_or_ge i n with hi | hi
    · simpa [z, hdet] using TauCeti.DominantWeight.rowLen_detShiftShape z ⟨i, hi⟩
    · simpa using TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le z hi
  have heval : casselmanShalikaWhittaker qHalf A (fun _ ↦ 0) =
      ↑(qHalf ^ (-twoRhoPairing (fun _ : Fin n ↦ 0))) * rationalSchurEval A z := by
    simp [casselmanShalikaWhittaker, hdom, z]
  rw [heval, hrho, neg_zero, zpow_zero, Units.val_one, one_mul, rationalSchurEval, hdet, hbot,
    zpow_zero, Units.val_one, one_mul, schurDiagramEval_bot]

/-- Vanishing of $W^\circ(\varpi^\lambda, A) = 0$ outside the dominant Weyl chamber. -/
theorem casselmanShalikaWhittaker_of_not_dominant {n : ℕ} (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) {lam : Fin n → ℤ} (h : ¬ IsDominantCoweight lam) :
    casselmanShalikaWhittaker qHalf A lam = 0 := by
  simp [casselmanShalikaWhittaker, h]

/-- Explicit Casselman--Shalika formula $W^\circ(\varpi^\lambda, A) =
q_{\mathrm{half}}^{-\langle 2\rho, \lambda \rangle} s_\lambda(A)$ on dominant coweights. -/
theorem casselmanShalikaWhittaker_of_dominant {n : ℕ} (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) {lam : Fin n → ℤ} (h : IsDominantCoweight lam) :
    casselmanShalikaWhittaker qHalf A lam =
      ↑(qHalf ^ (-twoRhoPairing lam)) * rationalSchurEval A ⟨lam, h⟩ := by
  simp [casselmanShalikaWhittaker, h]

/-- On polynomial dominant coweights ($\lambda_i \ge 0$), `rationalSchurEval` agrees with the
combinatorial Schur evaluation $s_{\mu(\lambda)}(\alpha)$. -/
theorem rationalSchurEval_of_isPolynomial {n : ℕ} (A : UnramifiedSatakeParameter R n)
    {lam : TauCeti.DominantWeight n} (hpoly : TauCeti.DominantWeight.IsPolynomial lam) :
    rationalSchurEval A lam =
      schurDiagramEval (TauCeti.DominantWeight.shape lam) A.eigenval := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
    ((TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift lam).mp hpoly)
  rw [rationalSchurEval, hd, zpow_natCast, Units.val_pow_eq_pow_val, A.val_detUnit]
  refine (schurDiagramEval_prependFullColumns
    (TauCeti.DominantWeight.colLen_zero_detShiftShape_le lam)
    (TauCeti.DominantWeight.colLen_zero_shape_le lam) (fun j hj ↦ ?_) A.eigenval).symm
  have h1 := TauCeti.DominantWeight.natCast_rowLen_shape hpoly ⟨j, hj⟩
  have h2 := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift lam ⟨j, hj⟩
  simp only at h1 h2
  rw [hd] at h2
  omega

private lemma isDominant_singleRowCoweight (n k : ℕ) :
    IsDominantCoweight (singleRowCoweight n k) := fun a b hab ↦ by
  simp only [singleRowCoweight]
  by_cases ha : (a : ℕ) = 0
  · rw [ite_eq_left ha]
    by_cases hb : (b : ℕ) = 0
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb]
      exact Int.natCast_nonneg k
  · have : (a : ℕ) ≤ (b : ℕ) := hab
    rw [ite_eq_right ha, ite_eq_right (by omega : (b : ℕ) ≠ 0)]

/-- Evaluation of $W^\circ(\varpi^{\omega_{(k)}}, A) = q_{\mathrm{half}}^{-(n - 1)k} a(p^k, A)$
for $n \ge 1$. -/
theorem casselmanShalikaWhittaker_singleRowCoweight {n : ℕ} (hn : 1 ≤ n) (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) (k : ℕ) :
    casselmanShalikaWhittaker qHalf A (singleRowCoweight n k) =
      ↑(qHalf ^ (-(((n : ℤ) - 1) * (k : ℤ)))) * A.primePowerCoeff k := by
  have hdom := isDominant_singleRowCoweight n k
  rw [casselmanShalikaWhittaker_of_dominant qHalf A hdom]
  have hrho : twoRhoPairing (singleRowCoweight n k) = ((n : ℤ) - 1) * (k : ℤ) := by
    rw [twoRhoPairing, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [singleRowCoweight]
    · intro i _ hne
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [singleRowCoweight, hi0]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  let wt : TauCeti.DominantWeight n := ⟨singleRowCoweight n k, hdom⟩
  have hpoly : TauCeti.DominantWeight.IsPolynomial wt :=
    (TauCeti.DominantWeight.isPolynomial_def wt).mpr fun i ↦ by
      change 0 ≤ singleRowCoweight n k i
      simp only [singleRowCoweight]
      split_ifs
      · exact Int.natCast_nonneg k
      · exact le_rfl
  have hcol : (TauCeti.DominantWeight.shape wt).colLen 0 ≤ 1 := by
    by_contra hlt
    have hmem : ((1, 0) : ℕ × ℕ) ∈ TauCeti.DominantWeight.shape wt :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
    have hpos : 0 < (TauCeti.DominantWeight.shape wt).rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rcases lt_or_ge 1 n with h1n | hn1
    · have hr := TauCeti.DominantWeight.natCast_rowLen_shape hpoly ⟨1, h1n⟩
      change ((TauCeti.DominantWeight.shape wt).rowLen 1 : ℤ) = singleRowCoweight n k ⟨1, h1n⟩ at hr
      simp [singleRowCoweight] at hr
      omega
    · have hr := TauCeti.DominantWeight.rowLen_shape_eq_zero_of_le wt hn1
      omega
  have hcard : (TauCeti.DominantWeight.shape wt).card = k := by
    have hc := TauCeti.DominantWeight.natCast_card_shape hpoly
    rw [Finset.sum_eq_single ⟨0, hn⟩] at hc
    · change ((TauCeti.DominantWeight.shape wt).card : ℤ) = singleRowCoweight n k ⟨0, hn⟩ at hc
      simpa [singleRowCoweight] using hc
    · intro i _ hne
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
      change singleRowCoweight n k i = 0
      simp [singleRowCoweight, hi0]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [hrho, rationalSchurEval_of_isPolynomial A hpoly,
    schurDiagramEval_singleRow_eq_completeHomogEval hcol, hcard,
    A.primePowerCoeff_eq_completeHomogEval]

private lemma rationalSchurEval_shift {n : ℕ} (hn : 1 ≤ n) (A : UnramifiedSatakeParameter R n)
    (lam : TauCeti.DominantWeight n) (d : ℤ) :
    rationalSchurEval A (TauCeti.DominantWeight.shift lam d) =
      ↑(A.detUnit ^ d) * rationalSchurEval A lam := by
  rcases n with _ | m
  · omega
  · rw [rationalSchurEval, rationalSchurEval, TauCeti.DominantWeight.detShift_shift,
      TauCeti.DominantWeight.detShiftShape_shift, zpow_add, Units.val_mul]
    ring

/-- Central determinant-twist equivariance $W^\circ(\varpi^{\lambda + d\mathbf{1}}, A) =
\det(A)^d W^\circ(\varpi^\lambda, A)$ for $n \ge 1$. -/
theorem casselmanShalikaWhittaker_shift {n : ℕ} (hn : 1 ≤ n) (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) (lam : Fin n → ℤ) (d : ℤ) :
    casselmanShalikaWhittaker qHalf A (fun i ↦ lam i + d) =
      ↑(A.detUnit ^ d) * casselmanShalikaWhittaker qHalf A lam := by
  have hiff : IsDominantCoweight (fun i ↦ lam i + d) ↔ IsDominantCoweight lam :=
    ⟨fun h a b hab ↦ by simpa using h hab, fun h a b hab ↦ by simpa using h hab⟩
  by_cases hdom : IsDominantCoweight lam
  · have hdom' : IsDominantCoweight (fun i ↦ lam i + d) := hiff.mpr hdom
    rw [casselmanShalikaWhittaker_of_dominant qHalf A hdom',
      casselmanShalikaWhittaker_of_dominant qHalf A hdom, twoRhoPairing_add_const]
    have hsh : (⟨fun i ↦ lam i + d, hdom'⟩ : TauCeti.DominantWeight n) =
        TauCeti.DominantWeight.shift ⟨lam, hdom⟩ d := rfl
    rw [hsh, rationalSchurEval_shift hn A ⟨lam, hdom⟩ d]
    ring
  · rw [casselmanShalikaWhittaker_of_not_dominant qHalf A (mt hiff.mp hdom),
      casselmanShalikaWhittaker_of_not_dominant qHalf A hdom, mul_zero]

/-- Rational Schur Pieri recursion $s_\lambda(A) \cdot a(p^m, A) =
\sum_{\nu \in \mathrm{DomHorizStrip}_m(\lambda)} s_\nu(A)$. -/
theorem rationalSchurEval_mul_primePowerCoeff_eq_sum {n : ℕ} (A : UnramifiedSatakeParameter R n)
    (lam : TauCeti.DominantWeight n) (m : ℕ) :
    rationalSchurEval A lam * A.primePowerCoeff m =
      ∑ ν ∈ dominantHorizStripFinset m lam, rationalSchurEval A ν := by
  classical
  let μ := TauCeti.DominantWeight.detShiftShape lam
  let S := (Finset.univ : Finset (μ.card + m).Partition).filter fun κ ↦
    (YoungDiagram.ofPartition κ).InterlacedBy μ ∧ (YoungDiagram.ofPartition κ).colLen 0 ≤ n
  let emb : (μ.card + m).Partition → TauCeti.DominantWeight n :=
    fun κ ↦ TauCeti.DominantWeight.shift (TauCeti.weightOfShape n (YoungDiagram.ofPartition κ))
      (TauCeti.DominantWeight.detShift lam)
  have hinj : Set.InjOn emb ↑S := by
    intro κ₁ h₁ κ₂ h₂ heq
    have h₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.2
    have h₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.2
    have hw : TauCeti.weightOfShape n (YoungDiagram.ofPartition κ₁) =
        TauCeti.weightOfShape n (YoungDiagram.ofPartition κ₂) := by
      simpa [emb, TauCeti.DominantWeight.shift_shift] using
        congrArg (fun w ↦ TauCeti.DominantWeight.shift w (-TauCeti.DominantWeight.detShift lam)) heq
    have hsh := congrArg TauCeti.DominantWeight.shape hw
    rw [TauCeti.shape_weightOfShape h₁', TauCeti.shape_weightOfShape h₂'] at hsh
    exact YoungDiagram.ofPartition_injective hsh
  rw [dominantHorizStripFinset, Finset.sum_image hinj]
  rw [rationalSchurEval, A.primePowerCoeff_eq_completeHomogEval, mul_assoc,
    schurDiagramEval_mul_completeHomogEval μ m A.eigenval]
  have htrunc : (∑ κ : (μ.card + m).Partition with IsHorizStrip m μ (YoungDiagram.ofPartition κ),
        schurPartitionEval κ A.eigenval) =
      ∑ κ ∈ S, schurPartitionEval κ A.eigenval := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hcardκ : (YoungDiagram.ofPartition κ).card = μ.card + m := YoungDiagram.card_ofPartition κ
    by_cases hInt : (YoungDiagram.ofPartition κ).InterlacedBy μ
    · have hHS : IsHorizStrip m μ (YoungDiagram.ofPartition κ) :=
        (isHorizStrip_iff_interlacedBy m μ _).mpr ⟨hInt, hcardκ⟩
      rw [ite_eq_left hHS]
      by_cases hle : (YoungDiagram.ofPartition κ).colLen 0 ≤ n
      · rw [ite_eq_left ⟨hInt, hle⟩]
      · rw [ite_eq_right (fun h ↦ hle h.2)]
        exact schurDiagramEval_eq_zero_of_lt_colLen (Nat.lt_of_not_le hle) A.eigenval
    · rw [ite_eq_right
          (fun h : IsHorizStrip m μ _ ↦ hInt ((isHorizStrip_iff_interlacedBy m μ _).mp h).1),
        ite_eq_right (fun h ↦ hInt h.1)]
  rw [htrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hle : (YoungDiagram.ofPartition κ).colLen 0 ≤ n := (Finset.mem_filter.mp hκ).2.2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdet0 : TauCeti.DominantWeight.detShift lam = 0 := rfl
    have hbot : YoungDiagram.ofPartition κ = ⊥ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      simpa using YoungDiagram.rowLen_eq_zero_of_colLen_le (hle.trans (Nat.zero_le i))
    have hemb0 : TauCeti.DominantWeight.detShift (emb κ) = 0 := rfl
    have hembShape : TauCeti.DominantWeight.detShiftShape (emb κ) = ⊥ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      simp [TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le (emb κ) (Nat.zero_le i)]
    rw [rationalSchurEval, schurPartitionEval, hdet0, hbot, hemb0, hembShape, zpow_zero,
      Units.val_one, one_mul]
  · rw [rationalSchurEval_shift hn A _ (TauCeti.DominantWeight.detShift lam),
      rationalSchurEval_of_isPolynomial A (TauCeti.isPolynomial_weightOfShape n _),
      TauCeti.shape_weightOfShape hle, schurPartitionEval]

/-- **Casselman--Shalika Pieri--Hecke recursion** on spherical Whittaker values:
$W^\circ(\varpi^\lambda, A) \cdot a(p^m, A) = \sum_{\nu \in \mathrm{DomHorizStrip}_m(\lambda)}
q_{\mathrm{half}}^{\langle 2\rho, \nu - \lambda \rangle} W^\circ(\varpi^\nu, A)$. -/
theorem casselmanShalikaWhittaker_mul_primePowerCoeff_eq_sum {n : ℕ} (qHalf : Rˣ)
    (A : UnramifiedSatakeParameter R n) (lam : TauCeti.DominantWeight n) (m : ℕ) :
    casselmanShalikaWhittaker qHalf A lam.1 * A.primePowerCoeff m =
      ∑ ν ∈ dominantHorizStripFinset m lam,
        ↑(qHalf ^ twoRhoPairing (fun i ↦ ν.1 i - lam.1 i)) *
          casselmanShalikaWhittaker qHalf A ν.1 := by
  rw [casselmanShalikaWhittaker_of_dominant qHalf A lam.2, mul_assoc,
    rationalSchurEval_mul_primePowerCoeff_eq_sum A lam m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [casselmanShalikaWhittaker_of_dominant qHalf A ν.2, twoRhoPairing_sub, ← mul_assoc,
    ← Units.val_mul, ← zpow_add]
  exact congrArg (fun e : ℤ ↦ (↑(qHalf ^ e) : R) * rationalSchurEval A ν) (by omega)

/-- Equality of local Euler factors iff equality of rational Schur characters on all dominant
coweights. -/
theorem localEulerSeries_eq_iff_forall_rationalSchurEval {n : ℕ}
    (A B : UnramifiedSatakeParameter R n) :
    A.localEulerSeries = B.localEulerSeries ↔
      ∀ lam : TauCeti.DominantWeight n, rationalSchurEval A lam = rationalSchurEval B lam := by
  rw [A.localEulerSeries_eq_iff_forall_primePowerCoeff_le B]
  refine ⟨fun h lam ↦ ?_, fun h k hk1 hkn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hAB : A = B := UnramifiedSatakeParameter.ext (Subsingleton.elim _ _)
      rw [hAB]
    · have hh : ∀ k : ℕ, completeHomogEval k A.eigenval = completeHomogEval k B.eigenval := by
        rw [forall_completeHomogEval_iff_forall_completeHomogEval_le]
        intro k hk1 hkn
        simpa [UnramifiedSatakeParameter.primePowerCoeff_eq_completeHomogEval] using h k hk1 hkn
      have he := (forall_elemSymmEval_le_iff_forall_completeHomogEval_le A.eigenval B.eigenval).mpr
        fun k _ _ ↦ hh k
      have hdet : A.detUnit = B.detUnit := by
        refine Units.ext ?_
        rw [A.val_detUnit, B.val_detUnit, ← elemSymmEval_top, ← elemSymmEval_top]
        exact he n hn le_rfl
      have hschur : ∀ μ : YoungDiagram,
          schurDiagramEval μ A.eigenval = schurDiagramEval μ B.eigenval := fun μ ↦ by
        rw [← aeval_universalSchurInCompletePoly μ A.eigenval,
          ← aeval_universalSchurInCompletePoly μ B.eigenval]
        exact congrArg (fun f ↦ MvPolynomial.aeval f _) (funext fun r ↦ hh ((r : ℕ) + 1))
      rw [rationalSchurEval, rationalSchurEval, hdet, hschur]
  · have hn : 1 ≤ n := hk1.trans hkn
    let wt : TauCeti.DominantWeight n := ⟨singleRowCoweight n k, isDominant_singleRowCoweight n k⟩
    have h1 := casselmanShalikaWhittaker_singleRowCoweight hn (1 : Rˣ) A k
    have h2 := casselmanShalikaWhittaker_singleRowCoweight hn (1 : Rˣ) B k
    rw [casselmanShalikaWhittaker_of_dominant (1 : Rˣ) A wt.2] at h1
    rw [casselmanShalikaWhittaker_of_dominant (1 : Rˣ) B wt.2] at h2
    simp only [one_zpow, Units.val_one, one_mul] at h1 h2
    exact h1.symm.trans ((h wt).trans h2)

/-- Agreement of $a(p^k, \cdot)$ for $1 \le k \le n$ iff agreement of the entire
Casselman--Shalika spherical Whittaker table on $\mathbb{Z}^n$. -/
theorem forall_primePowerCoeff_le_iff_forall_casselmanShalikaWhittaker {n : ℕ} (qHalf : Rˣ)
    (A B : UnramifiedSatakeParameter R n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → A.primePowerCoeff k = B.primePowerCoeff k) ↔
      (∀ lam : Fin n → ℤ,
        casselmanShalikaWhittaker qHalf A lam = casselmanShalikaWhittaker qHalf B lam) := by
  rw [← A.localEulerSeries_eq_iff_forall_primePowerCoeff_le B,
    localEulerSeries_eq_iff_forall_rationalSchurEval]
  refine ⟨fun h lam ↦ ?_, fun h lam ↦ ?_⟩
  · by_cases hdom : IsDominantCoweight lam
    · rw [casselmanShalikaWhittaker_of_dominant qHalf A hdom,
        casselmanShalikaWhittaker_of_dominant qHalf B hdom, h ⟨lam, hdom⟩]
    · rw [casselmanShalikaWhittaker_of_not_dominant qHalf A hdom,
        casselmanShalikaWhittaker_of_not_dominant qHalf B hdom]
  · have hw := h lam.1
    rw [casselmanShalikaWhittaker_of_dominant qHalf A lam.2,
      casselmanShalikaWhittaker_of_dominant qHalf B lam.2] at hw
    exact (Units.mul_right_inj (qHalf ^ (-twoRhoPairing lam.1))).mp hw

/-- **Casselman--Shalika Whittaker table determination from the local Euler factor**:
$L_{\mathrm{loc}}(X, A) = L_{\mathrm{loc}}(X, B)$ iff $W^\circ(\varpi^\lambda, A) =
W^\circ(\varpi^\lambda, B)$ for all $\lambda \in \mathbb{Z}^n$. -/
theorem localEulerSeries_eq_iff_forall_casselmanShalikaWhittaker {n : ℕ} (qHalf : Rˣ)
    (A B : UnramifiedSatakeParameter R n) :
    A.localEulerSeries = B.localEulerSeries ↔
      ∀ lam : Fin n → ℤ,
        casselmanShalikaWhittaker qHalf A lam = casselmanShalikaWhittaker qHalf B lam :=
  (A.localEulerSeries_eq_iff_forall_primePowerCoeff_le B).trans
    (forall_primePowerCoeff_le_iff_forall_casselmanShalikaWhittaker qHalf A B)

end WhittakerProperties

/-- Concrete mixed-sign rank-$2$ dominant coweight $(2, -1) \in \mathbb{Z}^2$. -/
def dominantCoweightTwoMixed : Fin 2 → ℤ := ![2, -1]

/-- Concrete mixed-sign rank-$3$ adjoint dominant coweight $(1, 0, -1) \in \mathbb{Z}^3$. -/
def dominantCoweightThreeAdjoint : Fin 3 → ℤ := ![1, 0, -1]

/-- Dominance of the concrete mixed-sign rank-$2$ coweight $(2, -1) \in \mathbb{Z}^2$. -/
theorem isDominantCoweight_twoMixed : IsDominantCoweight dominantCoweightTwoMixed := by
  unfold IsDominantCoweight
  decide

/-- Dominance of the concrete rank-$3$ adjoint coweight $(1, 0, -1) \in \mathbb{Z}^3$. -/
theorem isDominantCoweight_threeAdjoint : IsDominantCoweight dominantCoweightThreeAdjoint := by
  unfold IsDominantCoweight
  decide

/-- Concrete evaluation $W^\circ(\varpi^{(2, -1)}, (2, 3)) = 65 / 48$ at $q_{\mathrm{half}} = 2$. -/
theorem casselmanShalikaWhittaker_rankTwoMixed_eval :
    IsDominantCoweight dominantCoweightTwoMixed ∧
      casselmanShalikaWhittaker (Units.mk0 (2 : ℚ) (by norm_num)) diagonalRankTwoQ
          dominantCoweightTwoMixed = 65 / 48 := by
  refine ⟨isDominantCoweight_twoMixed, ?_⟩
  rw [casselmanShalikaWhittaker_of_dominant _ _ isDominantCoweight_twoMixed]
  have hrho : twoRhoPairing dominantCoweightTwoMixed = 3 := by
    rw [twoRhoPairing, Fin.sum_univ_two]
    simp [dominantCoweightTwoMixed]
  let wt : TauCeti.DominantWeight 2 := ⟨dominantCoweightTwoMixed, isDominantCoweight_twoMixed⟩
  have hdet : TauCeti.DominantWeight.detShift wt = -1 := rfl
  have hcol : (TauCeti.DominantWeight.detShiftShape wt).colLen 0 ≤ 1 := by
    have h := TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred wt
    omega
  have h0 : (TauCeti.DominantWeight.detShiftShape wt).rowLen 0 = 3 := by
    simpa [wt, dominantCoweightTwoMixed, hdet] using
      TauCeti.DominantWeight.rowLen_detShiftShape wt 0
  have h1 : (TauCeti.DominantWeight.detShiftShape wt).rowLen 1 = 0 := by
    simpa [wt, dominantCoweightTwoMixed, hdet] using
      TauCeti.DominantWeight.rowLen_detShiftShape wt 1
  have hcard : (TauCeti.DominantWeight.detShiftShape wt).card = 3 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _
      (TauCeti.DominantWeight.colLen_zero_detShiftShape_le wt)]
    simp [Finset.sum_range_succ, h0, h1]
  have heig2 : diagonalRankTwoQ.eigenval = ![(2 : ℚ), 3] := rfl
  have hh3 : completeHomogEval 3 diagonalRankTwoQ.eigenval = 65 := by
    rw [heig2, completeHomogEval_fin_two]
    norm_num [Finset.sum_range_succ]
  have hdetU : (diagonalRankTwoQ.detUnit : ℚ) = 6 := rfl
  rw [hrho, rationalSchurEval, hdet, schurDiagramEval_singleRow_eq_completeHomogEval hcol,
    hcard, hh3, zpow_neg_one, Units.val_inv_eq_inv_val, hdetU]
  norm_num

/-- Concrete evaluation $W^\circ(\varpi^{(1, 0, -1)}, (1, 2, 3)) = 10 / 81$ at
$q_{\mathrm{half}} = 3$. -/
theorem casselmanShalikaWhittaker_rankThreeAdjoint_eval :
    IsDominantCoweight dominantCoweightThreeAdjoint ∧
      casselmanShalikaWhittaker (Units.mk0 (3 : ℚ) (by norm_num)) diagonalRankThreeQ
          dominantCoweightThreeAdjoint = 10 / 81 := by
  refine ⟨isDominantCoweight_threeAdjoint, ?_⟩
  rw [casselmanShalikaWhittaker_of_dominant _ _ isDominantCoweight_threeAdjoint]
  have hrho : twoRhoPairing dominantCoweightThreeAdjoint = 4 := by
    rw [twoRhoPairing, Fin.sum_univ_three]
    simp [dominantCoweightThreeAdjoint]
  let wt : TauCeti.DominantWeight 3 :=
    ⟨dominantCoweightThreeAdjoint, isDominantCoweight_threeAdjoint⟩
  have hdet : TauCeti.DominantWeight.detShift wt = -1 := rfl
  have hab21 : (1 : ℕ) ≤ 2 := by decide
  have hshape : TauCeti.DominantWeight.detShiftShape wt = twoRowDiagram 2 1 hab21 := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rcases i with _ | _ | _ | i
    · rw [rowLen_twoRowDiagram_zero]
      simpa [wt, dominantCoweightThreeAdjoint, hdet] using
        TauCeti.DominantWeight.rowLen_detShiftShape wt 0
    · rw [rowLen_twoRowDiagram_one]
      simpa [wt, dominantCoweightThreeAdjoint, hdet] using
        TauCeti.DominantWeight.rowLen_detShiftShape wt 1
    · rw [rowLen_twoRowDiagram_of_le hab21 (by omega)]
      simpa [wt, dominantCoweightThreeAdjoint, hdet] using
        TauCeti.DominantWeight.rowLen_detShiftShape wt 2
    · rw [TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le wt (by omega),
        rowLen_twoRowDiagram_of_le hab21 (by omega)]
  have heig3 : diagonalRankThreeQ.eigenval = Fin.cons (1 : ℚ) ![2, 3] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hschur : schurDiagramEval (twoRowDiagram 2 1 hab21) diagonalRankThreeQ.eigenval = 60 := by
    rw [schurDiagramEval_twoRow_eq, show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega,
      completeHomogEvalInt_natCast, completeHomogEval_zero, heig3]
    simp only [completeHomogEval_cons_succ, completeHomogEval_zero, completeHomogEval_fin_two]
    norm_num [Finset.sum_range_succ]
  have hdetU : (diagonalRankThreeQ.detUnit : ℚ) = 6 := rfl
  rw [hrho, rationalSchurEval, hdet, hshape, hschur, zpow_neg_one, Units.val_inv_eq_inv_val, hdetU]
  norm_num

/-- Sharpness of dominant-cone support: $(-1, 2)$ lies in the Weyl orbit of $(2, -1)$, yet
$W^\circ(\varpi^{(-1, 2)}, (2, 3)) = 0 \ne W^\circ(\varpi^{(2, -1)}, (2, 3))$. -/
theorem whittaker_nondominant_vanishing_sharpness :
    (![(-1 : ℤ), 2] = dominantCoweightTwoMixed ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) ∧
    casselmanShalikaWhittaker (Units.mk0 (2 : ℚ) (by norm_num)) diagonalRankTwoQ ![(-1 : ℤ), 2] =
      0 ∧
    casselmanShalikaWhittaker (Units.mk0 (2 : ℚ) (by norm_num)) diagonalRankTwoQ ![(-1 : ℤ), 2] ≠
      casselmanShalikaWhittaker (Units.mk0 (2 : ℚ) (by norm_num)) diagonalRankTwoQ
        dominantCoweightTwoMixed := by
  have hnot : ¬ IsDominantCoweight ![(-1 : ℤ), 2] := fun h ↦ by
    have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
    simp at h01
  have hz := casselmanShalikaWhittaker_of_not_dominant
    (Units.mk0 (2 : ℚ) (by norm_num)) diagonalRankTwoQ hnot
  have horb : ![(-1 : ℤ), 2] = dominantCoweightTwoMixed ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
    ext i
    fin_cases i
    · rfl
    · rfl
  refine ⟨horb, hz, ?_⟩
  rw [hz, casselmanShalikaWhittaker_rankTwoMixed_eval.2]
  norm_num

/-- Sharpness of non-dominant Jacobi--Trudi straightening: $\beta = (0, 3)$ straightens to
$\gamma = (2, 1)$ with sign reversal $\det \mathrm{JT}_2(\beta, (2, 3)) = -30 =
-s_{(2, 1)}(2, 3)$. -/
theorem jacobiTrudi_straightening_sign_reversal_rankTwo :
    let β : ℕ → ℤ := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else 0
    (jacobiTrudiMatrix 2 β diagonalRankTwoQ.eigenval).det = -30 ∧
    (jacobiTrudiMatrix 2 β diagonalRankTwoQ.eigenval).det =
      -schurDiagramEval (twoRowDiagram 2 1 (by decide)) diagonalRankTwoQ.eigenval := by
  intro β
  have hab21 : (1 : ℕ) ≤ 2 := by decide
  let γ : ℕ → ℤ := fun i ↦ ((twoRowDiagram 2 1 hab21).rowLen i : ℤ)
  have hswap : ∀ i : Fin 2,
      β (Equiv.swap (0 : Fin 2) 1 i) - (Equiv.swap (0 : Fin 2) 1 i : ℕ) = γ i - (i : ℕ) := by
    intro i
    fin_cases i
    · simp [β, γ, rowLen_twoRowDiagram_zero]
    · simp [β, γ, rowLen_twoRowDiagram_one]
  have hdet := det_jacobiTrudi_swap_rows (a := (0 : Fin 2)) (b := 1) (by decide) hswap
    diagonalRankTwoQ.eigenval
  have hcol2 : (twoRowDiagram 2 1 hab21).colLen 0 ≤ 2 := by
    rw [twoRowDiagram]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hjt : schurDiagramEval (twoRowDiagram 2 1 hab21) diagonalRankTwoQ.eigenval =
      (jacobiTrudiMatrix 2 γ diagonalRankTwoQ.eigenval).det :=
    schurDiagramEval_eq_det_jacobiTrudi hcol2 diagonalRankTwoQ.eigenval
  have heig2 : diagonalRankTwoQ.eigenval = ![(2 : ℚ), 3] := rfl
  have hval : schurDiagramEval (twoRowDiagram 2 1 hab21) diagonalRankTwoQ.eigenval = 30 := by
    rw [schurDiagramEval_twoRow_eq, show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega,
      completeHomogEvalInt_natCast, completeHomogEval_zero, heig2]
    simp only [completeHomogEval_fin_two]
    norm_num [Finset.sum_range_succ]
  rw [hdet, ← hjt]
  refine ⟨?_, rfl⟩
  rw [hval]

/-- Rank-$3$ Whittaker non-uniqueness under $h_1, h_2$ agreement: `satakeRankThreePairOneQ` and
`satakeRankThreePairTwoQ` agree on $a(p^1, \cdot), a(p^2, \cdot)$ and on
$W^\circ(\varpi^{(2, 0, 0)}, \cdot)$, yet disagree on $W^\circ(\varpi^{(3, 0, 0)}, \cdot)$ and
$W^\circ(\varpi^{(1, 1, 1)}, \cdot)$. -/
theorem rank_three_whittaker_table_not_determined_by_h1_h2 :
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      satakeRankThreePairOneQ.primePowerCoeff k = satakeRankThreePairTwoQ.primePowerCoeff k) ∧
    casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairOneQ (singleRowCoweight 3 2) =
      casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairTwoQ (singleRowCoweight 3 2) ∧
    casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairOneQ (singleRowCoweight 3 3) ≠
      casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairTwoQ (singleRowCoweight 3 3) ∧
    casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairOneQ ![1, 1, 1] ≠
      casselmanShalikaWhittaker (1 : ℚˣ) satakeRankThreePairTwoQ ![1, 1, 1] := by
  obtain ⟨h12, hne3, _⟩ := rank_three_satake_eq_h1_h2_ne_localEulerSeries
  refine ⟨h12, ?_, ?_, ?_⟩
  · rw [casselmanShalikaWhittaker_singleRowCoweight (by omega) 1 satakeRankThreePairOneQ 2,
      casselmanShalikaWhittaker_singleRowCoweight (by omega) 1 satakeRankThreePairTwoQ 2,
      h12 2 (by omega) (by omega)]
  · rw [casselmanShalikaWhittaker_singleRowCoweight (by omega) 1 satakeRankThreePairOneQ 3,
      casselmanShalikaWhittaker_singleRowCoweight (by omega) 1 satakeRankThreePairTwoQ 3]
    simpa using hne3
  · have h111 : (![1, 1, 1] : Fin 3 → ℤ) = fun _ ↦ (0 : ℤ) + 1 := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · rfl
    have hd1 : (satakeRankThreePairOneQ.detUnit : ℚ) = 400 := rfl
    have hd2 : (satakeRankThreePairTwoQ.detUnit : ℚ) = 972 := rfl
    rw [h111, casselmanShalikaWhittaker_shift (by omega) 1 satakeRankThreePairOneQ (fun _ ↦ 0) 1,
      casselmanShalikaWhittaker_shift (by omega) 1 satakeRankThreePairTwoQ (fun _ ↦ 0) 1,
      casselmanShalikaWhittaker_zero, casselmanShalikaWhittaker_zero, zpow_one, zpow_one,
      mul_one, mul_one, hd1, hd2]
    norm_num

end CasselmanShalikaWhittaker

end PaperLib.Algebra.SymmetricFunctions
