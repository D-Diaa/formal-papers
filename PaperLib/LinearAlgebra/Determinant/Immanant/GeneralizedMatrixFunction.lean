module

public import PaperLib.RepresentationTheory.Character.Support
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.RankOneProjection
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.Hall.Basic

/-!
# Schur's Generalized Matrix Functions, Generalized Cauchy--Binet, and Lieb's Permanent Dominance

This module develops Schur's generalized matrix functions $d_\chi^G(A)$ and normalized variants
$\bar{d}_\chi^G(A) = \chi(1)^{-1} d_\chi^G(A)$ on top of
`PaperLib.RepresentationTheory.Character.Support` and
`PaperLib.RepresentationTheory.SymmetricGroup.Immanant`, together with Merris's sequence support
$\Gamma(\chi)$, the Generalized Cauchy--Binet theorem and $L L^{\mathsf{H}}$ sum-of-squares
expansion, Schur nonnegativity on positive-semidefinite matrices, the full Frobenius--König
theorem via Hall's marriage theorem, and Lieb's permanent dominance predicate
`PaperLib.Matrix.IsPermanentDominant` and canonical open conjecture
`PaperLib.Matrix.PermanentDominantConjecture`.

## Main declarations

* `PaperLib.Matrix.diagProd`, `PaperLib.Matrix.diagProd_def`, `PaperLib.Matrix.diagProd_one`,
  `PaperLib.Matrix.diagProd_transpose`, `PaperLib.Matrix.diagProd_conjTranspose`,
  `PaperLib.Matrix.diagProd_submatrix_equiv`, `PaperLib.Matrix.diagProd_diagonal_mul_mul_diagonal`:
  generalized permutation-diagonal products.
* `PaperLib.Matrix.generalizedMatrixFunction`,
  `PaperLib.Matrix.normalizedGeneralizedMatrixFunction`,
  `PaperLib.Matrix.generalizedMatrixFunction_bot`,
  `PaperLib.Matrix.normalizedGeneralizedMatrixFunction_bot`,
  `PaperLib.Matrix.generalizedMatrixFunction_top_eq_immanant_transpose`,
  `PaperLib.Matrix.generalizedMatrixFunction_top_one`,
  `PaperLib.Matrix.generalizedMatrixFunction_top_sign`,
  `PaperLib.Matrix.generalizedMatrixFunction_transpose`,
  `PaperLib.Matrix.generalizedMatrixFunction_conjTranspose`,
  `PaperLib.Matrix.IsHermitian.generalizedMatrixFunction_im_eq_zero`,
  `PaperLib.Matrix.IsHermitian.permanent_im_eq_zero`, `PaperLib.Matrix.IsHermitian.permanent_eq_re`,
  `PaperLib.Matrix.PosSemidef.permanent_eq_re`: Schur's generalized matrix functions,
  immanant/permanent/det specializations, algebraic laws, and Hermitian reality.
* `PaperLib.Matrix.sequenceStabilizer`, `PaperLib.Matrix.sequenceSupport`,
  `PaperLib.Matrix.comp_mem_sequenceSupport_iff`,
  `PaperLib.Matrix.generalizedMatrixFunction_submatrix_right_eq_zero_of_not_mem_sequenceSupport`,
  `PaperLib.Matrix.generalizedMatrixFunction_submatrix_left_eq_zero_of_not_mem_sequenceSupport`,
  `PaperLib.Matrix.generalizedMatrixFunction_mul_submatrix`,
  `PaperLib.Matrix.generalizedMatrixFunction_mul_submatrix_eq_sum`,
  `PaperLib.Matrix.generalizedMatrixFunction_mul_submatrix_finsum_sequenceSupport`,
  `PaperLib.Matrix.normalizedGeneralizedMatrixFunction_mul_conjTranspose_self_re`,
  `PaperLib.Matrix.PosSemidef.normalizedGeneralizedMatrixFunction_nonneg`,
  `PaperLib.Matrix.PosSemidef.generalizedMatrixFunction_nonneg`,
  `PaperLib.Matrix.PosSemidef.complex_permanent_nonneg`:
  Merris support, Generalized Cauchy--Binet, $L L^{\mathsf{H}}$ sum of squares, and Schur PSD
  nonnegativity.
* `PaperLib.Matrix.diagProd_eq_zero_of_zero_block`,
  `PaperLib.Matrix.generalizedMatrixFunction_eq_zero_of_zero_block`,
  `PaperLib.Matrix.permanent_eq_zero_of_zero_block`, `PaperLib.Matrix.det_eq_zero_of_zero_block`,
  `PaperLib.Matrix.forall_diagProd_eq_zero_iff_exists_zero_block`,
  `PaperLib.Matrix.forall_diagProd_eq_zero_iff_exists_zero_block_card_eq`: zero-block vanishing and
  Frobenius--König theorem.
* `PaperLib.Matrix.IsPermanentDominant`, `PaperLib.Matrix.isPermanentDominant_def`,
  `PaperLib.Matrix.isPermanentDominant_iff`,
  `PaperLib.Matrix.IsHermitian.isPermanentDominant_iff_le`,
  `PaperLib.Matrix.PermanentDominantConjecture`, `PaperLib.Matrix.permanentDominantConjecture_def`,
  `PaperLib.Matrix.permanentDominantConjecture_iff`,
  `PaperLib.Matrix.isPermanentDominant_submatrix_equiv`,
  `PaperLib.Matrix.PosSemidef.isPermanentDominant_of_conjecture`,
  `PaperLib.Matrix.IsHermitian.isPermanentDominant_of_card_le_two`,
  `PaperLib.Matrix.PosSemidef.isPermanentDominant_of_card_le_two`,
  `PaperLib.Matrix.hermitianNonDominantWitness3`,
  `PaperLib.Matrix.exists_isHermitian_not_isPermanentDominant`: Lieb's permanent dominance
  predicate, conjecture, $\le 2$ theorem, and $3 \times 3$ Hermitian sharpness witness.

## References

* I. Schur, *Über endliche Gruppen und Hermitesche Formen*, Math. Z. **1** (1918), 184–207,
  `doi:10.1007/bf01203611`.
* E. H. Lieb, *Proofs of some conjectures on permanents*, J. Math. Mech. **16** (1966), 127–134,
  `doi:10.1512/iumj.1967.16.16008`.
* M. Marcus, *Finite dimensional multilinear algebra*, Marcel Dekker, 1973.
* R. Merris, *Multilinear Algebra*, CRC Press, 1997, `doi:10.1201/9781498714907`.
* D. E. Littlewood, *The Theory of Group Characters and Matrix Representations of Groups*, 2nd ed.,
  American Mathematical Society, 2006, `doi:10.1090/chel/357`.
-/

public section

open scoped ComplexOrder _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Schur's generalized matrix functions and Hermitian symmetry -/

section DiagProd

variable {ι R : Type*} [Fintype ι]

/-- The generalized diagonal product $\prod_{i \in \iota} A_{i, \sigma(i)}$ of a square matrix
$A \in M_\iota(R)$ along a permutation $\sigma \in \mathrm{Perm}(\iota)$. -/
def diagProd [CommMonoid R] (A : Matrix ι ι R) (σ : Equiv.Perm ι) : R :=
  ∏ i : ι, A i (σ i)

/-- Definitional unfolding of `PaperLib.Matrix.diagProd`. -/
theorem diagProd_def [CommMonoid R] (A : Matrix ι ι R) (σ : Equiv.Perm ι) :
    diagProd A σ = ∏ i : ι, A i (σ i) := (rfl)

/-- The diagonal product along the identity permutation is the main-diagonal product. -/
@[simp, grind =]
theorem diagProd_one [CommMonoid R] (A : Matrix ι ι R) : diagProd A 1 = ∏ i : ι, A i i := by
  simp [diagProd_def]

/-- Transpose flips the permutation in `PaperLib.Matrix.diagProd`:
`diagProd Aᵀ σ = diagProd A σ⁻¹`. -/
@[simp, grind =]
theorem diagProd_transpose [CommMonoid R] (A : Matrix ι ι R) (σ : Equiv.Perm ι) :
    diagProd Aᵀ σ = diagProd A σ⁻¹ := by
  rw [diagProd_def, diagProd_def]
  exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
    (Equiv.prod_comp σ (fun i ↦ A i (σ⁻¹ i)))

/-- Conjugate-transpose flips and conjugates `PaperLib.Matrix.diagProd`. -/
@[simp, grind =]
theorem diagProd_conjTranspose [CommSemiring R] [StarRing R] (A : Matrix ι ι R)
    (σ : Equiv.Perm ι) :
    diagProd Aᴴ σ = star (diagProd A σ⁻¹) := by
  rw [diagProd_def, diagProd_def, star_prod]
  exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
    (Equiv.prod_comp σ (fun i ↦ star (A i (σ⁻¹ i))))

/-- Scalar homogeneity of `PaperLib.Matrix.diagProd`. -/
@[simp, grind =]
theorem diagProd_smul [CommSemiring R] (c : R) (A : Matrix ι ι R) (σ : Equiv.Perm ι) :
    diagProd (c • A) σ = c ^ Fintype.card ι * diagProd A σ := by
  simp [diagProd_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Diagonal evaluation of `PaperLib.Matrix.diagProd`. -/
@[simp]
theorem diagProd_diagonal [CommSemiring R] [DecidableEq ι] (d : ι → R) (σ : Equiv.Perm ι) :
    diagProd (_root_.Matrix.diagonal d) σ = if σ = 1 then ∏ i : ι, d i else 0 := by
  by_cases hσ : σ = 1
  · subst hσ; simp [diagProd_def]
  · rw [ite_eq_right hσ, diagProd_def]
    have hex : ∃ i₀ : ι, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (_root_.Matrix.diagonal_apply_ne d hi₀.symm)

/-- Identity-matrix evaluation of `PaperLib.Matrix.diagProd`. -/
@[simp]
theorem diagProd_one_matrix [CommSemiring R] [DecidableEq ι] (σ : Equiv.Perm ι) :
    diagProd (1 : Matrix ι ι R) σ = if σ = 1 then 1 else 0 := by
  rw [← _root_.Matrix.diagonal_one, diagProd_diagonal, Finset.prod_const_one]

/-- Simultaneous row-and-column reindexing transforms `PaperLib.Matrix.diagProd` by conjugation. -/
theorem diagProd_submatrix_equiv [CommMonoid R] {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (A : Matrix ι ι R) (σ : Equiv.Perm κ) :
    diagProd (A.submatrix e e) σ = diagProd A (e.permCongr σ) := by
  rw [diagProd_def, diagProd_def]
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans
    (Equiv.prod_comp e (fun i ↦ A i (e.permCongr σ i)))
  simp [Equiv.permCongr_apply]

/-- Two-sided diagonal scaling factors out of `PaperLib.Matrix.diagProd`. -/
theorem diagProd_diagonal_mul_mul_diagonal [CommSemiring R] [DecidableEq ι]
    (d₁ d₂ : ι → R) (A : Matrix ι ι R) (σ : Equiv.Perm ι) :
    diagProd (_root_.Matrix.diagonal d₁ * A * _root_.Matrix.diagonal d₂) σ =
      (∏ i : ι, d₁ i) * diagProd A σ * (∏ i : ι, d₂ i) := by
  rw [diagProd_def, diagProd_def]
  have hterm : ∀ i : ι,
      (_root_.Matrix.diagonal d₁ * A * _root_.Matrix.diagonal d₂) i (σ i) =
        d₁ i * A i (σ i) * d₂ (σ i) :=
    fun i ↦ by rw [_root_.Matrix.mul_diagonal, _root_.Matrix.diagonal_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ d₂]

end DiagProd

section GeneralizedMatrixFunctionDefs

variable {ι R : Type*} [Fintype ι]

/-- **Schur's generalized matrix function** associated to a subgroup $G \le \mathrm{Perm}(\iota)$
and weight $\chi \colon G \to R$:
$d_\chi^G(A) = \sum_{g \in G} \chi(g) \prod_{i \in \iota} A_{i, g(i)}$. -/
noncomputable def generalizedMatrixFunction [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (A : Matrix ι ι R) : R :=
  ∑ᶠ g : G, χ g * ∏ i : ι, A i (g.1 i)

/-- Definitional unfolding of `PaperLib.Matrix.generalizedMatrixFunction`. -/
theorem generalizedMatrixFunction_def [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ A = ∑ᶠ g : G, χ g * ∏ i : ι, A i (g.1 i) :=
  (rfl)

/-- Finite-sum form of `PaperLib.Matrix.generalizedMatrixFunction` using
`PaperLib.Matrix.diagProd`. -/
theorem generalizedMatrixFunction_eq_sum [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    [Fintype G] (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ A = ∑ g : G, χ g * diagProd A g.1 := by
  rw [generalizedMatrixFunction_def, finsum_eq_sum_of_fintype]
  rfl

/-- **Normalized generalized matrix function** $\bar{d}_\chi^G(A) = \chi(1)^{-1} d_\chi^G(A)$. -/
noncomputable def normalizedGeneralizedMatrixFunction [Semifield R]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (A : Matrix ι ι R) : R :=
  (χ 1)⁻¹ * generalizedMatrixFunction G χ A

/-- Definitional unfolding of `PaperLib.Matrix.normalizedGeneralizedMatrixFunction`. -/
theorem normalizedGeneralizedMatrixFunction_def [Semifield R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction G χ A = (χ 1)⁻¹ * generalizedMatrixFunction G χ A :=
  (rfl)

/-- Quotient form of `PaperLib.Matrix.normalizedGeneralizedMatrixFunction`. -/
theorem normalizedGeneralizedMatrixFunction_eq_div [Semifield R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction G χ A = generalizedMatrixFunction G χ A / χ 1 := by
  rw [normalizedGeneralizedMatrixFunction_def, inv_mul_eq_div]

/-- Clearing the normalization factor when $\chi(1) \neq 0$. -/
theorem mul_normalizedGeneralizedMatrixFunction [Semifield R] {G : Subgroup (Equiv.Perm ι)}
    {χ : G → R} (hχ : χ 1 ≠ 0) (A : Matrix ι ι R) :
    χ 1 * normalizedGeneralizedMatrixFunction G χ A = generalizedMatrixFunction G χ A := by
  rw [normalizedGeneralizedMatrixFunction_def, mul_inv_cancel_left₀ hχ]

end GeneralizedMatrixFunctionDefs

section GeneralizedMatrixFunctionLaws

variable {ι R : Type*} [Fintype ι]

/-- At the trivial subgroup $\perp$, $d_\chi^\perp(A) = \chi(1) \prod_{i \in \iota} A_{i, i}$. -/
@[simp]
theorem generalizedMatrixFunction_bot [CommSemiring R] (χ : (⊥ : Subgroup (Equiv.Perm ι)) → R)
    (A : Matrix ι ι R) :
    generalizedMatrixFunction ⊥ χ A = χ 1 * ∏ i : ι, A i i := by
  classical
  let _ : Fintype (⊥ : Subgroup (Equiv.Perm ι)) := Fintype.ofFinite _
  rw [generalizedMatrixFunction_eq_sum, Fintype.sum_subsingleton _ 1]
  simp

/-- At $\perp$ with $\chi(1) \neq 0$, $\bar{d}_\chi^\perp(A) = \prod_{i \in \iota} A_{i, i}$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_bot [Semifield R]
    {χ : (⊥ : Subgroup (Equiv.Perm ι)) → R} (hχ : χ 1 ≠ 0) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction ⊥ χ A = ∏ i : ι, A i i := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_bot,
    inv_mul_cancel_left₀ hχ]

/-- At $\top$, $d_\psi^\top(A) = \mathrm{Imm}_\psi(A^{\mathsf{T}})$. -/
theorem generalizedMatrixFunction_top_eq_immanant_transpose [CommSemiring R]
    (ψ : Equiv.Perm ι → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction ⊤ (fun g ↦ ψ g.1) A = _root_.Matrix.immanant ψ Aᵀ := by
  classical
  let _ : Fintype (⊤ : Subgroup (Equiv.Perm ι)) := Fintype.ofFinite _
  rw [generalizedMatrixFunction_eq_sum, _root_.Matrix.immanant_eq_sum]
  exact (Equiv.sum_comp Subgroup.topEquiv.toEquiv (fun σ ↦ ψ σ * ∏ i : ι, Aᵀ (σ i) i)).trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- If $\psi(\sigma^{-1}) = \psi(\sigma)$ for all $\sigma$, then
$d_\psi^\top(A) = \mathrm{Imm}_\psi(A)$. -/
theorem generalizedMatrixFunction_top_of_inv_eq [CommSemiring R] {ψ : Equiv.Perm ι → R}
    (hψ : ∀ σ : Equiv.Perm ι, ψ σ⁻¹ = ψ σ) (A : Matrix ι ι R) :
    generalizedMatrixFunction ⊤ (fun g ↦ ψ g.1) A = _root_.Matrix.immanant ψ A := by
  rw [generalizedMatrixFunction_top_eq_immanant_transpose, _root_.Matrix.immanant_transpose]
  congr 1
  exact funext hψ

/-- At $G = \top$ and $\chi = 1$, $d_1^\top(A) = \mathrm{perm}(A)$. -/
@[simp]
theorem generalizedMatrixFunction_top_one [CommSemiring R] [DecidableEq ι] (A : Matrix ι ι R) :
    generalizedMatrixFunction ⊤ (fun _ ↦ (1 : R)) A = A.permanent := by
  rw [generalizedMatrixFunction_top_of_inv_eq (ψ := fun _ ↦ (1 : R)) (fun _ ↦ rfl),
    _root_.Matrix.immanant_const_one_eq_permanent]

/-- At $G = \top$ and $\chi = 1$, $\bar{d}_1^\top(A) = \mathrm{perm}(A)$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_top_one [Semifield R] [DecidableEq ι]
    (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction ⊤ (fun _ ↦ (1 : R)) A = A.permanent := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_top_one, inv_one, one_mul]

/-- At $G = \top$ and $\chi = \mathrm{sgn}$, $d_{\mathrm{sgn}}^\top(A) = \det(A)$. -/
@[simp]
theorem generalizedMatrixFunction_top_sign [CommRing R] [DecidableEq ι] (A : Matrix ι ι R) :
    generalizedMatrixFunction ⊤ (fun g ↦ (Equiv.Perm.sign g.1 : R)) A = A.det := by
  rw [generalizedMatrixFunction_top_of_inv_eq (ψ := fun σ ↦ (Equiv.Perm.sign σ : R))
      (fun σ ↦ by simp), _root_.Matrix.immanant_sign_eq_det]

/-- At $G = \top$ and $\chi = \mathrm{sgn}$, $\bar{d}_{\mathrm{sgn}}^\top(A) = \det(A)$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_top_sign [Field R] [DecidableEq ι]
    (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction ⊤ (fun g ↦ (Equiv.Perm.sign g.1 : R)) A = A.det := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_top_sign]
  simp

/-- Linearity in weight: zero weight gives zero. -/
@[simp]
theorem generalizedMatrixFunction_zero_left [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (A : Matrix ι ι R) :
    generalizedMatrixFunction G (0 : G → R) A = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp [generalizedMatrixFunction_eq_sum]

/-- Linearity in weight: addition of weights. -/
theorem generalizedMatrixFunction_add_left [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (χ₁ χ₂ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G (χ₁ + χ₂) A =
      generalizedMatrixFunction G χ₁ A + generalizedMatrixFunction G χ₂ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp [generalizedMatrixFunction_eq_sum, add_mul, Finset.sum_add_distrib]

/-- Linearity in weight: scalar multiplication of weights. -/
theorem generalizedMatrixFunction_smul_left [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (c : R) (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G (c • χ) A = c * generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp [generalizedMatrixFunction_eq_sum, mul_assoc, Finset.mul_sum]

/-- Linearity in weight: negation of weights. -/
theorem generalizedMatrixFunction_neg_left [CommRing R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G (-χ) A = -generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp [generalizedMatrixFunction_eq_sum]

/-- Linearity in weight: subtraction of weights. -/
theorem generalizedMatrixFunction_sub_left [CommRing R] (G : Subgroup (Equiv.Perm ι))
    (χ₁ χ₂ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G (χ₁ - χ₂) A =
      generalizedMatrixFunction G χ₁ A - generalizedMatrixFunction G χ₂ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp [generalizedMatrixFunction_eq_sum, sub_mul]

/-- Linearity in weight: finite sums of weights. -/
theorem generalizedMatrixFunction_sum_left [CommSemiring R] {κ : Type*} (s : Finset κ)
    (G : Subgroup (Equiv.Perm ι)) (w : κ → G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G (∑ j ∈ s, w j) A =
      ∑ j ∈ s, generalizedMatrixFunction G (w j) A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp only [generalizedMatrixFunction_eq_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Scalar homogeneity in the matrix: $d_\chi^G(c A) = c^{|\iota|} d_\chi^G(A)$. -/
@[simp]
theorem generalizedMatrixFunction_smul_right [CommSemiring R] (G : Subgroup (Equiv.Perm ι))
    (χ : G → R) (c : R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ (c • A) =
      c ^ Fintype.card ι * generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp only [generalizedMatrixFunction_eq_sum, diagProd_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/-- Scalar homogeneity of the normalized generalized matrix function. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_smul_right [Semifield R]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (c : R) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction G χ (c • A) =
      c ^ Fintype.card ι * normalizedGeneralizedMatrixFunction G χ A := by
  simp only [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_smul_right]
  ring

/-- On an empty index type, $d_\chi^G(A) = \chi(1)$. -/
@[simp]
theorem generalizedMatrixFunction_isEmpty [CommSemiring R] [IsEmpty ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ A = χ 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [generalizedMatrixFunction_eq_sum, Fintype.sum_subsingleton _ 1]
  simp [diagProd_def]

/-- On an empty index type with $\chi(1) \neq 0$, $\bar{d}_\chi^G(A) = 1$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_isEmpty [Semifield R] [IsEmpty ι]
    (G : Subgroup (Equiv.Perm ι)) {χ : G → R} (hχ : χ 1 ≠ 0) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction G χ A = 1 := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_isEmpty,
    inv_mul_cancel₀ hχ]

/-- On a nonempty index type, $d_\chi^G(0) = 0$. -/
@[simp]
theorem generalizedMatrixFunction_zero_right [CommSemiring R] [Nonempty ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) :
    generalizedMatrixFunction G χ (0 : Matrix ι ι R) = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [generalizedMatrixFunction_eq_sum]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [diagProd_def, Finset.prod_eq_zero (Finset.mem_univ i₀) rfl, mul_zero]

/-- On a nonempty index type, $\bar{d}_\chi^G(0) = 0$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_zero_right [Semifield R] [Nonempty ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) :
    normalizedGeneralizedMatrixFunction G χ (0 : Matrix ι ι R) = 0 := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_zero_right, mul_zero]

/-- Diagonal evaluation: $d_\chi^G(\mathrm{diag}(d)) = \chi(1) \prod_{i \in \iota} d_i$. -/
@[simp]
theorem generalizedMatrixFunction_diagonal [CommSemiring R] [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (d : ι → R) :
    generalizedMatrixFunction G χ (_root_.Matrix.diagonal d) = χ 1 * ∏ i : ι, d i := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [generalizedMatrixFunction_eq_sum, Finset.sum_eq_single 1]
  · simp
  · intro g _ hg
    have hg1 : g.1 ≠ 1 := fun h ↦ hg (Subtype.ext h)
    simp [diagProd_diagonal, hg1]
  · exact fun h1 ↦ False.elim (h1 (Finset.mem_univ 1))

/-- Normalized diagonal evaluation when $\chi(1) \neq 0$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_diagonal [Semifield R] [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) {χ : G → R} (hχ : χ 1 ≠ 0) (d : ι → R) :
    normalizedGeneralizedMatrixFunction G χ (_root_.Matrix.diagonal d) = ∏ i : ι, d i := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_diagonal,
    inv_mul_cancel_left₀ hχ]

/-- Identity-matrix evaluation: $d_\chi^G(I) = \chi(1)$. -/
@[simp]
theorem generalizedMatrixFunction_one [CommSemiring R] [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) :
    generalizedMatrixFunction G χ (1 : Matrix ι ι R) = χ 1 := by
  rw [← _root_.Matrix.diagonal_one, generalizedMatrixFunction_diagonal, Finset.prod_const_one,
    mul_one]

/-- Normalized identity-matrix evaluation when $\chi(1) \neq 0$. -/
@[simp]
theorem normalizedGeneralizedMatrixFunction_one [Semifield R] [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) {χ : G → R} (hχ : χ 1 ≠ 0) :
    normalizedGeneralizedMatrixFunction G χ (1 : Matrix ι ι R) = 1 := by
  rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_one, inv_mul_cancel₀ hχ]

/-- Vanishing on a matrix with an identically zero row. -/
theorem generalizedMatrixFunction_eq_zero_of_row_eq_zero [CommSemiring R]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) {A : Matrix ι ι R}
    (hrow : ∃ i : ι, ∀ j : ι, A i j = 0) :
    generalizedMatrixFunction G χ A = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨i₀, hi₀⟩ := hrow
  rw [generalizedMatrixFunction_eq_sum]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [diagProd_def, Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀ (g.1 i₀)), mul_zero]

/-- Vanishing on a matrix with an identically zero column. -/
theorem generalizedMatrixFunction_eq_zero_of_col_eq_zero [CommSemiring R]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) {A : Matrix ι ι R}
    (hcol : ∃ j : ι, ∀ i : ι, A i j = 0) :
    generalizedMatrixFunction G χ A = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨j₀, hj₀⟩ := hcol
  rw [generalizedMatrixFunction_eq_sum]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [diagProd_def, Finset.prod_eq_zero (Finset.mem_univ (g.1⁻¹ j₀))
      (by simpa using hj₀ (g.1⁻¹ j₀)), mul_zero]

/-- Two-sided diagonal multiplication law for `PaperLib.Matrix.generalizedMatrixFunction`. -/
theorem generalizedMatrixFunction_diagonal_mul_mul_diagonal [CommSemiring R] [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (d₁ d₂ : ι → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ (_root_.Matrix.diagonal d₁ * A * _root_.Matrix.diagonal d₂) =
      (∏ i : ι, d₁ i) * (∏ i : ι, d₂ i) * generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  simp only [generalizedMatrixFunction_eq_sum, diagProd_diagonal_mul_mul_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/-- Diagonal congruence scaling over `ℂ`:
$d_\chi^G(\mathrm{diag}(c) A \mathrm{diag}(c)^{\mathsf{H}}) =
(\prod_i \|c_i\|^2) d_\chi^G(A)$. -/
theorem generalizedMatrixFunction_diagonal_mul_conjTranspose_diagonal [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → ℂ) (c : ι → ℂ) (A : Matrix ι ι ℂ) :
    generalizedMatrixFunction G χ (_root_.Matrix.diagonal c * A * (_root_.Matrix.diagonal c)ᴴ) =
      ((∏ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) * generalizedMatrixFunction G χ A := by
  rw [_root_.Matrix.diagonal_conjTranspose, generalizedMatrixFunction_diagonal_mul_mul_diagonal]
  congr 1
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Normalized diagonal congruence scaling over `ℂ`. -/
theorem normalizedGeneralizedMatrixFunction_diagonal_mul_conjTranspose_diagonal [DecidableEq ι]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → ℂ) (c : ι → ℂ) (A : Matrix ι ι ℂ) :
    normalizedGeneralizedMatrixFunction G χ
        (_root_.Matrix.diagonal c * A * (_root_.Matrix.diagonal c)ᴴ) =
      ((∏ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) * normalizedGeneralizedMatrixFunction G χ A := by
  simp only [normalizedGeneralizedMatrixFunction_def,
    generalizedMatrixFunction_diagonal_mul_conjTranspose_diagonal]
  ring

/-- Reindexing invariance of `PaperLib.Matrix.generalizedMatrixFunction` along a bijection
$e : \kappa \simeq \iota$. -/
theorem generalizedMatrixFunction_submatrix_equiv [CommSemiring R] {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction (G.comap e.permCongrHom.toMonoidHom)
        (fun g ↦ χ ⟨e.permCongr g.1, g.2⟩) (A.submatrix e e) =
      generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G.comap e.permCongrHom.toMonoidHom) := Fintype.ofFinite _
  rw [generalizedMatrixFunction_eq_sum, generalizedMatrixFunction_eq_sum]
  let eG : G.comap e.permCongrHom.toMonoidHom ≃ G :=
    { toFun g := ⟨e.permCongr g.1, g.2⟩
      invFun g := ⟨e.symm.permCongr g.1, by
        change e.permCongrHom (e.symm.permCongrHom g.1) ∈ G
        rw [← Equiv.permCongrHom_symm, MulEquiv.apply_symm_apply]
        exact g.2⟩
      left_inv g := Subtype.ext <| by
        change e.symm.permCongrHom (e.permCongrHom g.1) = g.1
        rw [← Equiv.permCongrHom_symm, MulEquiv.symm_apply_apply]
      right_inv g := Subtype.ext <| by
        change e.permCongrHom (e.symm.permCongrHom g.1) = g.1
        rw [← Equiv.permCongrHom_symm, MulEquiv.apply_symm_apply] }
  refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans
    (Equiv.sum_comp eG (fun g : G ↦ χ g * diagProd A g.1))
  rw [diagProd_submatrix_equiv]
  rfl

/-- Reindexing invariance of `PaperLib.Matrix.normalizedGeneralizedMatrixFunction` along a bijection
$e : \kappa \simeq \iota$. -/
theorem normalizedGeneralizedMatrixFunction_submatrix_equiv [Semifield R] {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (A : Matrix ι ι R) :
    normalizedGeneralizedMatrixFunction (G.comap e.permCongrHom.toMonoidHom)
        (fun g ↦ χ ⟨e.permCongr g.1, g.2⟩) (A.submatrix e e) =
      normalizedGeneralizedMatrixFunction G χ A := by
  rw [normalizedGeneralizedMatrixFunction_def, normalizedGeneralizedMatrixFunction_def,
    generalizedMatrixFunction_submatrix_equiv]
  congr 2
  exact congrArg χ (Subtype.ext e.permCongrHom.map_one)

end GeneralizedMatrixFunctionLaws

section HermitianReality

variable {ι : Type*} [Fintype ι]

/-- Transpose duality for generalized matrix functions:
$d_\chi^G(A^{\mathsf{T}}) = d_{g \mapsto \chi(g^{-1})}^G(A)$. -/
theorem generalizedMatrixFunction_transpose {R : Type*} [CommSemiring R]
    (G : Subgroup (Equiv.Perm ι)) (χ : G → R) (A : Matrix ι ι R) :
    generalizedMatrixFunction G χ Aᵀ = generalizedMatrixFunction G (fun g ↦ χ g⁻¹) A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [generalizedMatrixFunction_eq_sum, generalizedMatrixFunction_eq_sum]
  exact (Finset.sum_congr rfl fun g _ ↦ by simp).trans
    (Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ χ g⁻¹ * diagProd A g.1))

/-- Conjugate-transpose duality for complex generalized matrix functions when
$\overline{\chi(g)} = \chi(g^{-1})$. -/
theorem generalizedMatrixFunction_conjTranspose (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ}
    (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) (A : Matrix ι ι ℂ) :
    generalizedMatrixFunction G χ Aᴴ = starRingEnd ℂ (generalizedMatrixFunction G χ A) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [generalizedMatrixFunction_eq_sum, generalizedMatrixFunction_eq_sum, map_sum]
  refine (Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ χ g * diagProd Aᴴ g.1)).symm.trans ?_
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Equiv.inv_apply, Subgroup.coe_inv, diagProd_conjTranspose, inv_inv, map_mul,
    Complex.star_def]
  rw [← hχ g]

/-- Conjugate-transpose duality for complex normalized generalized matrix functions when
$\overline{\chi(g)} = \chi(g^{-1})$. -/
theorem normalizedGeneralizedMatrixFunction_conjTranspose (G : Subgroup (Equiv.Perm ι))
    {χ : G → ℂ} (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) (A : Matrix ι ι ℂ) :
    normalizedGeneralizedMatrixFunction G χ Aᴴ =
      starRingEnd ℂ (normalizedGeneralizedMatrixFunction G χ A) := by
  have h1 : starRingEnd ℂ (χ 1) = χ 1 := by simpa using hχ 1
  rw [normalizedGeneralizedMatrixFunction_def, normalizedGeneralizedMatrixFunction_def,
    generalizedMatrixFunction_conjTranspose G hχ A, map_mul, map_inv₀, h1]

/-- For a Hermitian complex matrix $A$ and $\chi$ with $\overline{\chi(g)} = \chi(g^{-1})$,
$d_\chi^G(A)$ is real. -/
theorem IsHermitian.generalizedMatrixFunction_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ} (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) :
    (generalizedMatrixFunction G χ A).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← generalizedMatrixFunction_conjTranspose G hχ A, hA.eq]

/-- For a Hermitian complex matrix $A$ and $\chi$ with $\overline{\chi(g)} = \chi(g^{-1})$,
$d_\chi^G(A) = (\mathrm{Re}\,d_\chi^G(A) : \mathbb{C})$. -/
theorem IsHermitian.generalizedMatrixFunction_eq_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ} (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) :
    generalizedMatrixFunction G χ A = ((generalizedMatrixFunction G χ A).re : ℂ) :=
  Complex.ext rfl (IsHermitian.generalizedMatrixFunction_im_eq_zero hA G hχ)

/-- For a Hermitian complex matrix $A$ and $\chi$ with $\overline{\chi(g)} = \chi(g^{-1})$,
$\bar{d}_\chi^G(A)$ is real. -/
theorem IsHermitian.normalizedGeneralizedMatrixFunction_im_eq_zero {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ}
    (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) :
    (normalizedGeneralizedMatrixFunction G χ A).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← normalizedGeneralizedMatrixFunction_conjTranspose G hχ A, hA.eq]

/-- For a Hermitian complex matrix $A$ and $\chi$ with $\overline{\chi(g)} = \chi(g^{-1})$,
$\bar{d}_\chi^G(A) = (\mathrm{Re}\,\bar{d}_\chi^G(A) : \mathbb{C})$. -/
theorem IsHermitian.normalizedGeneralizedMatrixFunction_eq_re {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ}
    (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹) :
    normalizedGeneralizedMatrixFunction G χ A =
      ((normalizedGeneralizedMatrixFunction G χ A).re : ℂ) :=
  Complex.ext rfl (IsHermitian.normalizedGeneralizedMatrixFunction_im_eq_zero hA G hχ)

/-- Reality of $d_\chi^G(A)$ for positive-semidefinite matrices and representation characters. -/
theorem PosSemidef.generalizedMatrixFunction_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ} (hχ : Representation.IsRepCharacter ℂ χ) :
    (generalizedMatrixFunction G χ A).im = 0 :=
  IsHermitian.generalizedMatrixFunction_im_eq_zero hA.isHermitian G hχ.conj_apply

/-- Reality of $\bar{d}_\chi^G(A)$ for positive-semidefinite matrices and representation
characters. -/
theorem PosSemidef.normalizedGeneralizedMatrixFunction_im_eq_zero {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (G : Subgroup (Equiv.Perm ι)) {χ : G → ℂ}
    (hχ : Representation.IsRepCharacter ℂ χ) :
    (normalizedGeneralizedMatrixFunction G χ A).im = 0 :=
  IsHermitian.normalizedGeneralizedMatrixFunction_im_eq_zero hA.isHermitian G hχ.conj_apply

/-- The permanent of any Hermitian complex matrix has zero imaginary part. -/
theorem IsHermitian.permanent_im_eq_zero [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A.permanent.im = 0 := by
  rw [← generalizedMatrixFunction_top_one A]
  exact IsHermitian.generalizedMatrixFunction_im_eq_zero hA ⊤ (fun _ ↦ by simp)

/-- The permanent of any Hermitian complex matrix equals its real part cast to `ℂ`. -/
theorem IsHermitian.permanent_eq_re [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.permanent = (A.permanent.re : ℂ) :=
  Complex.ext rfl (IsHermitian.permanent_im_eq_zero hA)

/-- The permanent of any positive-semidefinite complex matrix has zero imaginary part. -/
theorem PosSemidef.permanent_im_eq_zero [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : A.permanent.im = 0 :=
  IsHermitian.permanent_im_eq_zero hA.isHermitian

/-- The permanent of any positive-semidefinite complex matrix equals its real part cast to `ℂ`. -/
theorem PosSemidef.permanent_eq_re [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.permanent = (A.permanent.re : ℂ) :=
  IsHermitian.permanent_eq_re hA.isHermitian

end HermitianReality

/-! ### 2. Sequence actions, Merris support, Generalized Cauchy--Binet, and Schur nonnegativity -/

section SequenceAction

variable {m n : Type*}

/-- Stabilizer subgroup $G_\gamma = \{g \in G \mid \gamma \circ g = \gamma\}$ of a sequence
$\gamma : m \to n$ under the right action of $G \le \mathrm{Perm}(m)$. -/
def sequenceStabilizer (G : Subgroup (Equiv.Perm m)) (γ : m → n) : Subgroup G where
  carrier := {g : G | γ ∘ g.1 = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change γ ∘ (a.1 * b.1) = γ
    ext i
    have ha' : ∀ j, γ (a.1 j) = γ j := congrFun ha
    have hb' : ∀ j, γ (b.1 j) = γ j := congrFun hb
    simp [ha', hb']
  inv_mem' {a} ha := by
    change γ ∘ ⇑(a.1⁻¹) = γ
    ext i
    have ha' : ∀ j, γ (a.1 j) = γ j := congrFun ha
    calc γ (a.1⁻¹ i) = γ (a.1 (a.1⁻¹ i)) := (ha' (a.1⁻¹ i)).symm
      _ = γ i := by simp

/-- Membership characterization for `PaperLib.Matrix.sequenceStabilizer`. -/
@[simp, grind =]
theorem mem_sequenceStabilizer_iff (G : Subgroup (Equiv.Perm m)) (γ : m → n) (h : G) :
    h ∈ sequenceStabilizer G γ ↔ γ ∘ h.1 = γ :=
  Iff.rfl

/-- Merris support set $\Gamma(\chi) = \{\gamma : m \to n \mid \sum_{h \in G_\gamma} \chi(h)
\neq 0\}$. -/
def sequenceSupport (G : Subgroup (Equiv.Perm m)) (χ : G → ℂ) : Set (m → n) :=
  {γ : m → n | ∑ᶠ h : sequenceStabilizer G γ, χ h.1 ≠ 0}

/-- Definitional membership characterization for `PaperLib.Matrix.sequenceSupport`. -/
theorem mem_sequenceSupport_iff (G : Subgroup (Equiv.Perm m)) (χ : G → ℂ) (γ : m → n) :
    γ ∈ sequenceSupport G χ ↔ ∑ᶠ h : sequenceStabilizer G γ, χ h.1 ≠ 0 :=
  Iff.rfl

/-- Finite-sum membership characterization for `PaperLib.Matrix.sequenceSupport`. -/
theorem mem_sequenceSupport_iff_sum (G : Subgroup (Equiv.Perm m)) (χ : G → ℂ) (γ : m → n)
    [Fintype (sequenceStabilizer G γ)] :
    γ ∈ sequenceSupport G χ ↔ ∑ h : sequenceStabilizer G γ, χ h.1 ≠ 0 := by
  rw [mem_sequenceSupport_iff, finsum_eq_sum_of_fintype]

/-- Normalized average membership characterization for `PaperLib.Matrix.sequenceSupport`,
matching $|G_\gamma|^{-1} \sum_{h \in G_\gamma} \chi(h) \neq 0$. -/
theorem mem_sequenceSupport_iff_div_ne_zero (G : Subgroup (Equiv.Perm m)) (χ : G → ℂ) (γ : m → n)
    [Fintype (sequenceStabilizer G γ)] :
    γ ∈ sequenceSupport G χ ↔
      (Fintype.card (sequenceStabilizer G γ) : ℂ)⁻¹ *
        ∑ h : sequenceStabilizer G γ, χ h.1 ≠ 0 := by
  have hcard : ((Fintype.card (sequenceStabilizer G γ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [mem_sequenceSupport_iff_sum, mul_ne_zero_iff, and_iff_right hcard]

/-- Orbit invariance of `PaperLib.Matrix.sequenceSupport` under $G$ whenever $\chi$ is a
representation character. -/
theorem comp_mem_sequenceSupport_iff {G : Subgroup (Equiv.Perm m)} {χ : G → ℂ}
    (hχ : Representation.IsRepCharacter ℂ χ) (γ : m → n) (g : G) :
    γ ∘ g.1 ∈ sequenceSupport G χ ↔ γ ∈ sequenceSupport G χ := by
  classical
  let hequiv : sequenceStabilizer G (γ ∘ g.1) ≃ sequenceStabilizer G γ :=
    { toFun h := ⟨g * h.1 * g⁻¹, by
        rw [mem_sequenceStabilizer_iff]
        ext i
        have hmem := congrFun (mem_sequenceStabilizer_iff G (γ ∘ g.1) h.1 |>.mp h.2) (g.1⁻¹ i)
        simpa [Equiv.Perm.mul_apply] using hmem⟩
      invFun h := ⟨g⁻¹ * h.1 * g, by
        rw [mem_sequenceStabilizer_iff]
        ext i
        have hmem := congrFun (mem_sequenceStabilizer_iff G γ h.1 |>.mp h.2) (g.1 i)
        simpa [Equiv.Perm.mul_apply] using hmem⟩
      left_inv h := Subtype.ext (by group)
      right_inv h := Subtype.ext (by group) }
  have hsum : ∑ᶠ h : sequenceStabilizer G (γ ∘ g.1), χ h.1 =
      ∑ᶠ h : sequenceStabilizer G γ, χ h.1 := by
    rw [← finsum_comp_equiv hequiv.symm]
    refine finsum_congr fun h ↦ ?_
    change χ (g⁻¹ * h.1 * g) = χ h.1
    have hc := hχ.map_conj h.1 g⁻¹
    simpa [mul_assoc] using hc
  rw [mem_sequenceSupport_iff, mem_sequenceSupport_iff, hsum]

end SequenceAction

section CauchyBinet

variable {m n p q : Type*} [Fintype m]

private lemma eq_zero_of_stabilizer_avg {G H : Type*} [Fintype G] [Fintype H] [Nonempty H]
    (χ : G → ℂ) (M : Matrix m m ℂ) (g_of : G → Equiv.Perm m) (φ : H → G ≃ G)
    (hinv : ∀ h g, diagProd M (g_of (φ h g)) = diagProd M (g_of g))
    (hvan : ∀ g : G, ∑ h : H, χ (φ h g) = 0)
    (val : ℂ) (heq : val = ∑ g : G, χ g * diagProd M (g_of g)) :
    val = 0 := by
  have hmul : (Fintype.card H : ℂ) * val = 0 := by
    calc (Fintype.card H : ℂ) * val
        = ∑ _ : H, ∑ g : G, χ g * diagProd M (g_of g) := by
          rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ h : H, ∑ g : G, χ (φ h g) * diagProd M (g_of g) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          refine (Equiv.sum_comp (φ h) (fun g : G ↦ χ g * diagProd M (g_of g))).symm.trans ?_
          exact Finset.sum_congr rfl fun g _ ↦ by rw [hinv h g]
      _ = ∑ g : G, (∑ h : H, χ (φ h g)) * diagProd M (g_of g) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun g _ ↦ by rw [hvan g, zero_mul]
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact (mul_eq_zero.mp hmul).resolve_left hcard

/-- **Merris support vanishing (right submatrix)**: if $\chi$ is a representation character and
$\gamma \notin \Gamma(\chi)$, then $d_\chi^G(A[\alpha \mid \gamma]) = 0$. -/
theorem generalizedMatrixFunction_submatrix_right_eq_zero_of_not_mem_sequenceSupport
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : Representation.IsRepCharacter ℂ χ)
    (A : Matrix p n ℂ) (α : m → p) {γ : m → n} (hγ : γ ∉ sequenceSupport G χ) :
    generalizedMatrixFunction G χ (A.submatrix α γ) = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let H := sequenceStabilizer G γ
  let _ : Fintype H := Fintype.ofFinite H
  have hsum0 : ∑ h : H, χ h.1 = 0 := by
    by_contra hne
    exact hγ ((mem_sequenceSupport_iff_sum G χ γ).mpr hne)
  refine eq_zero_of_stabilizer_avg χ (A.submatrix α γ) Subtype.val (fun h : H ↦ Equiv.mulLeft h.1)
    (fun h g ↦ ?_) (Representation.sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero hχ hsum0)
    (generalizedMatrixFunction G χ (A.submatrix α γ))
    (generalizedMatrixFunction_eq_sum G χ (A.submatrix α γ))
  rw [diagProd_def, diagProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmem := congrFun ((mem_sequenceStabilizer_iff G γ h.1).mp h.2) (g.1 i)
  simpa [Function.comp_apply] using congrArg (A (α i)) hmem

/-- **Merris support vanishing (left submatrix)**: if $\chi$ is a representation character and
$\gamma \notin \Gamma(\chi)$, then $d_\chi^G(B[\gamma \mid \beta]) = 0$. -/
theorem generalizedMatrixFunction_submatrix_left_eq_zero_of_not_mem_sequenceSupport
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : Representation.IsRepCharacter ℂ χ)
    (B : Matrix n q ℂ) {γ : m → n} (β : m → q) (hγ : γ ∉ sequenceSupport G χ) :
    generalizedMatrixFunction G χ (B.submatrix γ β) = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let H := sequenceStabilizer G γ
  let _ : Fintype H := Fintype.ofFinite H
  have hsum0 : ∑ h : H, χ h.1 = 0 := by
    by_contra hne
    exact hγ ((mem_sequenceSupport_iff_sum G χ γ).mpr hne)
  refine eq_zero_of_stabilizer_avg χ (B.submatrix γ β) Subtype.val
    (fun h : H ↦ Equiv.mulRight h.1) (fun h g ↦ ?_)
    (Representation.mul_sum_eq_zero_of_isRepCharacter_of_sum_eq_zero hχ hsum0)
    (generalizedMatrixFunction G χ (B.submatrix γ β))
    (generalizedMatrixFunction_eq_sum G χ (B.submatrix γ β))
  rw [diagProd_def, diagProd_def]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
    (Equiv.prod_comp h.1.1 (fun j ↦ (B.submatrix γ β) j (g.1 j)))
  have hmem := congrFun ((mem_sequenceStabilizer_iff G γ h.1).mp h.2) i
  dsimp only [Function.comp_apply] at hmem
  change B (γ i) (β ((g * h.1).1 i)) = B (γ (h.1.1 i)) (β (g.1 (h.1.1 i)))
  rw [hmem, Subgroup.coe_mul, Equiv.Perm.mul_apply]

/-- **Generalized Cauchy--Binet Theorem** (finite sum over $\gamma : m \to n$): for an irreducible
complex character $\chi$ of $G \le \mathrm{Perm}(m)$ and $A \in M_{p, n}(\mathbb{C})$,
$B \in M_{n, q}(\mathbb{C})$,
$$d_\chi^G\bigl((A B)[\alpha \mid \beta]\bigr) =
  \frac{\chi(1)}{|G|} \sum_{\gamma : m \to n}
    d_\chi^G(A[\alpha \mid \gamma])\, d_\chi^G(B[\gamma \mid \beta]).$$ -/
theorem generalizedMatrixFunction_mul_submatrix_eq_sum [DecidableEq m] [Fintype n]
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G)
    (A : Matrix p n ℂ) (B : Matrix n q ℂ) (α : m → p) (β : m → q) :
    generalizedMatrixFunction G χ ((A * B).submatrix α β) =
      (χ 1 / (Nat.card G : ℂ)) * ∑ γ : m → n,
        generalizedMatrixFunction G χ (A.submatrix α γ) *
          generalizedMatrixFunction G χ (B.submatrix γ β) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 : χ 1 ≠ 0 := Representation.apply_one_ne_zero_of_mem_irreducibleCharacters hχ
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hinner : ∀ g₁ g₂ : G,
      ∑ γ : m → n, diagProd (A.submatrix α γ) g₁.1 * diagProd (B.submatrix γ β) g₂.1 =
        diagProd ((A * B).submatrix α β) (g₂.1 * g₁.1) := fun g₁ g₂ ↦ by
    have hreprod : ∀ γ : m → n,
        diagProd (A.submatrix α γ) g₁.1 * diagProd (B.submatrix γ β) g₂.1 =
          ∏ i : m, A (α i) (γ (g₁.1 i)) * B (γ (g₁.1 i)) (β (g₂.1 (g₁.1 i))) := fun γ ↦ by
      rw [diagProd_def, diagProd_def,
        ← Equiv.prod_comp g₁.1 (fun j ↦ (B.submatrix γ β) j (g₂.1 j)), ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hreprod]
    let eγ : (m → n) ≃ (m → n) :=
      { toFun γ := γ ∘ g₁.1
        invFun δ := fun i ↦ δ (g₁.1⁻¹ i)
        left_inv γ := by ext i; simp
        right_inv δ := by ext i; simp }
    calc ∑ γ : m → n, ∏ i : m, A (α i) (γ (g₁.1 i)) * B (γ (g₁.1 i)) (β (g₂.1 (g₁.1 i)))
        = ∑ δ : m → n, ∏ i : m, A (α i) (δ i) * B (δ i) (β ((g₂.1 * g₁.1) i)) :=
          Equiv.sum_comp eγ (fun δ ↦ ∏ i : m, A (α i) (δ i) * B (δ i) (β ((g₂.1 * g₁.1) i)))
      _ = ∏ i : m, ∑ k : n, A (α i) k * B k (β ((g₂.1 * g₁.1) i)) :=
          (Fintype.prod_sum (fun i k ↦ A (α i) k * B k (β ((g₂.1 * g₁.1) i)))).symm
      _ = diagProd ((A * B).submatrix α β) (g₂.1 * g₁.1) := by
          rw [diagProd_def]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [_root_.Matrix.mul_apply]
  have hsum : ∑ γ : m → n, generalizedMatrixFunction G χ (A.submatrix α γ) *
      generalizedMatrixFunction G χ (B.submatrix γ β) =
      ((Nat.card G : ℂ) / χ 1) * generalizedMatrixFunction G χ ((A * B).submatrix α β) := by
    simp_rw [generalizedMatrixFunction_eq_sum]
    calc ∑ γ : m → n, (∑ g₁ : G, χ g₁ * diagProd (A.submatrix α γ) g₁.1) *
          (∑ g₂ : G, χ g₂ * diagProd (B.submatrix γ β) g₂.1)
        = ∑ γ : m → n, ∑ g₁ : G, ∑ g₂ : G,
            (χ g₁ * χ g₂) *
              (diagProd (A.submatrix α γ) g₁.1 * diagProd (B.submatrix γ β) g₂.1) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g₂ _ ↦ by ring
      _ = ∑ g₁ : G, ∑ g₂ : G, (χ g₁ * χ g₂) *
            ∑ γ : m → n, diagProd (A.submatrix α γ) g₁.1 * diagProd (B.submatrix γ β) g₂.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g₂ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ g₁ : G, ∑ g₂ : G,
            (χ g₁ * χ g₂) * diagProd ((A * B).submatrix α β) (g₂.1 * g₁.1) := by
          exact Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ by rw [hinner]
      _ = ∑ g₁ : G, ∑ σ : G,
            (χ g₁ * χ (σ * g₁⁻¹)) * diagProd ((A * B).submatrix α β) σ.1 := by
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          exact (Finset.sum_congr rfl fun g₂ _ ↦ by simp).trans
            (Equiv.sum_comp (Equiv.mulRight g₁)
              (fun σ : G ↦ (χ g₁ * χ (σ * g₁⁻¹)) * diagProd ((A * B).submatrix α β) σ.1))
      _ = ∑ σ : G, (∑ g₁ : G, χ g₁ * χ (σ * g₁⁻¹)) * diagProd ((A * B).submatrix α β) σ.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.sum_mul]
      _ = ((Nat.card G : ℂ) / χ 1) *
            ∑ σ : G, χ σ * diagProd ((A * B).submatrix α β) σ.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Representation.sum_mul_inv_of_mem_irreducibleCharacters hχ σ]
          ring
  rw [hsum, ← mul_assoc]
  have hcancel : χ 1 / (Nat.card G : ℂ) * ((Nat.card G : ℂ) / χ 1) = 1 := by
    field_simp [h1, hG]
  rw [hcancel, one_mul]

/-- **Generalized Cauchy--Binet Theorem** (`finsum` over all $\gamma : m \to n$, requiring no
`DecidableEq m`). -/
theorem generalizedMatrixFunction_mul_submatrix [Fintype n] (G : Subgroup (Equiv.Perm m))
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) (A : Matrix p n ℂ)
    (B : Matrix n q ℂ) (α : m → p) (β : m → q) :
    generalizedMatrixFunction G χ ((A * B).submatrix α β) =
      (χ 1 / (Nat.card G : ℂ)) * ∑ᶠ γ : m → n,
        generalizedMatrixFunction G χ (A.submatrix α γ) *
          generalizedMatrixFunction G χ (B.submatrix γ β) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  exact generalizedMatrixFunction_mul_submatrix_eq_sum G hχ A B α β

/-- **Generalized Cauchy--Binet Theorem** (restricted to Merris support $\Gamma(\chi)$). -/
theorem generalizedMatrixFunction_mul_submatrix_finsum_sequenceSupport [Fintype n]
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G)
    (A : Matrix p n ℂ) (B : Matrix n q ℂ) (α : m → p) (β : m → q) :
    generalizedMatrixFunction G χ ((A * B).submatrix α β) =
      (χ 1 / (Nat.card G : ℂ)) * ∑ᶠ γ ∈ sequenceSupport G χ,
        generalizedMatrixFunction G χ (A.submatrix α γ) *
          generalizedMatrixFunction G χ (B.submatrix γ β) := by
  classical
  have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
  rw [generalizedMatrixFunction_mul_submatrix_eq_sum G hχ A B α β]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine (Finset.sum_subset (Set.Finite.toFinset _).subset_univ fun γ _ hγ ↦ ?_).symm
  rw [Set.Finite.mem_toFinset] at hγ
  rw [generalizedMatrixFunction_submatrix_right_eq_zero_of_not_mem_sequenceSupport G hrep A α hγ,
    zero_mul]

/-- Conjugate-transpose submatrix duality:
$d_\chi^G(L^{\mathsf{H}}[\gamma \mid \mathrm{id}]) =
\overline{d_\chi^G(L[\mathrm{id} \mid \gamma])}$. -/
theorem generalizedMatrixFunction_mul_conjTranspose_submatrix_right
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : ∀ g : G, starRingEnd ℂ (χ g) = χ g⁻¹)
    (L : Matrix m n ℂ) (γ : m → n) :
    generalizedMatrixFunction G χ (Lᴴ.submatrix γ id) =
      starRingEnd ℂ (generalizedMatrixFunction G χ (L.submatrix id γ)) := by
  have heq : Lᴴ.submatrix γ id = (L.submatrix id γ)ᴴ := by ext i j; simp
  rw [heq]
  exact generalizedMatrixFunction_conjTranspose G hχ (L.submatrix id γ)

/-- Sum-of-squares expansion for $\bar{d}_\chi^G(L L^{\mathsf{H}})$ over $\Gamma(\chi)$. -/
theorem normalizedGeneralizedMatrixFunction_mul_conjTranspose_self [Fintype n]
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G)
    (L : Matrix m n ℂ) :
    normalizedGeneralizedMatrixFunction G χ (L * Lᴴ) =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ ∈ sequenceSupport G χ,
        ((‖generalizedMatrixFunction G χ (L.submatrix id γ)‖ ^ 2 : ℝ) : ℂ) := by
  have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
  have h1 : χ 1 ≠ 0 := Representation.apply_one_ne_zero_of_mem_irreducibleCharacters hχ
  have hcb := generalizedMatrixFunction_mul_submatrix_finsum_sequenceSupport G hχ L Lᴴ id id
  rw [_root_.Matrix.submatrix_id_id] at hcb
  rw [normalizedGeneralizedMatrixFunction_def, hcb]
  have hcon :
      (∑ᶠ γ ∈ sequenceSupport G χ,
        generalizedMatrixFunction G χ (L.submatrix id γ) *
          generalizedMatrixFunction G χ (Lᴴ.submatrix γ id)) =
      ∑ᶠ γ ∈ sequenceSupport G χ,
        ((‖generalizedMatrixFunction G χ (L.submatrix id γ)‖ ^ 2 : ℝ) : ℂ) := by
    refine finsum_congr fun γ ↦ finsum_congr fun _ ↦ ?_
    rw [generalizedMatrixFunction_mul_conjTranspose_submatrix_right G hrep.conj_apply L γ,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hcon, ← mul_assoc]
  congr 1
  field_simp [h1]

/-- Real sum-of-squares expansion for $\mathrm{Re}\,\bar{d}_\chi^G(L L^{\mathsf{H}})$. -/
theorem normalizedGeneralizedMatrixFunction_mul_conjTranspose_self_re [Fintype n]
    (G : Subgroup (Equiv.Perm m)) {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G)
    (L : Matrix m n ℂ) :
    (normalizedGeneralizedMatrixFunction G χ (L * Lᴴ)).re =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ γ ∈ sequenceSupport G χ,
        ‖generalizedMatrixFunction G χ (L.submatrix id γ)‖ ^ 2 := by
  classical
  have hc := normalizedGeneralizedMatrixFunction_mul_conjTranspose_self G hχ L
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← Complex.ofReal_sum,
    ← Complex.ofReal_mul] at hc
  rw [hc, Complex.ofReal_re, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]

end CauchyBinet

section SchurNonnegativity

variable {n : Type*} [Fintype n]

/-- **Schur's PSD Nonnegativity Theorem (normalized irreducible case)**:
for $A \succeq 0$ and $\chi$ irreducible, $0 \le \bar{d}_\chi^G(A)$ in `ComplexOrder`. -/
theorem PosSemidef.normalizedGeneralizedMatrixFunction_nonneg {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (G : Subgroup (Equiv.Perm n)) {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    0 ≤ normalizedGeneralizedMatrixFunction G χ A := by
  classical
  obtain ⟨L, rfl⟩ := hA.exists_eq_mul_conjTranspose
  have hre : 0 ≤ (normalizedGeneralizedMatrixFunction G χ (L * Lᴴ)).re := by
    rw [normalizedGeneralizedMatrixFunction_mul_conjTranspose_self_re G hχ L]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    exact Finset.sum_nonneg fun γ _ ↦ sq_nonneg _
  have him : (normalizedGeneralizedMatrixFunction G χ (L * Lᴴ)).im = 0 :=
    PosSemidef.normalizedGeneralizedMatrixFunction_im_eq_zero hA G
      (Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ)
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- **Schur's PSD Nonnegativity Theorem (representation character)**:
for $A \succeq 0$ and any representation character $\chi$, $0 \le d_\chi^G(A)$. -/
theorem PosSemidef.generalizedMatrixFunction_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (G : Subgroup (Equiv.Perm n)) {χ : G → ℂ} (hχ : Representation.IsRepCharacter ℂ χ) :
    0 ≤ generalizedMatrixFunction G χ A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨c, -, rfl⟩ := hχ.eq_sum_nsmul_irreducibleCharacter
  rw [show (∑ i, c i • TauCeti.irreducibleCharacter ℂ i) =
      ∑ i : Fin (Nat.card (ConjClasses G)), fun g ↦ (c i : ℂ) * TauCeti.irreducibleCharacter ℂ i g
      from funext fun g ↦ by simp [nsmul_eq_mul],
    generalizedMatrixFunction_sum_left]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsmul : (fun g ↦ (c i : ℂ) * TauCeti.irreducibleCharacter ℂ i g) =
      (c i : ℂ) • TauCeti.irreducibleCharacter ℂ i := rfl
  rw [hsmul, generalizedMatrixFunction_smul_left]
  have hirr := TauCeti.irreducibleCharacter_mem (k := ℂ) (G := G) i
  have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hirr
  rw [← mul_normalizedGeneralizedMatrixFunction hrep.apply_one_ne_zero A]
  refine mul_nonneg (Nat.cast_nonneg (c i)) ?_
  exact mul_nonneg
    (Complex.nonneg_iff.mpr ⟨hrep.apply_one_re_pos.le, hrep.apply_one_im_eq_zero.symm⟩)
    (PosSemidef.normalizedGeneralizedMatrixFunction_nonneg hA G hirr)

/-- Nonnegativity of the permanent of any complex positive-semidefinite matrix. -/
theorem PosSemidef.complex_permanent_nonneg [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.permanent := by
  rw [← generalizedMatrixFunction_top_one A]
  exact PosSemidef.generalizedMatrixFunction_nonneg hA ⊤ (Representation.IsRepCharacter.one ℂ _)

end SchurNonnegativity

/-! ### 3. Zero-submatrix vanishing and the Frobenius--König theorem -/

section FrobeniusKonig

variable {n R : Type*} [Fintype n]

/-- **Pigeonhole zero-submatrix vanishing for `PaperLib.Matrix.diagProd`**: if $A$ vanishes on
$S \times T$ with $|S| + |T| > |n|$, then `diagProd A σ = 0` for every $\sigma \in
\mathrm{Perm}(n)$. -/
theorem diagProd_eq_zero_of_zero_block [CommSemiring R] {A : Matrix n n R} {S T : Finset n}
    (hcard : Fintype.card n < S.card + T.card) (hzero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0)
    (σ : Equiv.Perm n) :
    diagProd A σ = 0 := by
  classical
  let S' : Finset n := S.image σ
  have hS' : S'.card = S.card := Finset.card_image_of_injective S σ.injective
  have hunion : (S' ∪ T).card ≤ Fintype.card n := Finset.card_le_univ _
  have hinter : 0 < (S' ∩ T).card := by
    have hadd := Finset.card_union_add_card_inter S' T
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hinter
  obtain ⟨hyS', hyT⟩ := Finset.mem_inter.mp hy
  obtain ⟨i, hiS, hiσ⟩ := Finset.mem_image.mp hyS'
  rw [diagProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hiS y hyT |> fun h ↦ hiσ.symm ▸ h)

/-- Vanishing of `PaperLib.Matrix.generalizedMatrixFunction` on a matrix with a zero block of size
$|S| + |T| > |n|$. -/
theorem generalizedMatrixFunction_eq_zero_of_zero_block [CommSemiring R]
    (G : Subgroup (Equiv.Perm n)) (χ : G → R) {A : Matrix n n R} {S T : Finset n}
    (hcard : Fintype.card n < S.card + T.card) (hzero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0) :
    generalizedMatrixFunction G χ A = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [generalizedMatrixFunction_eq_sum]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [diagProd_eq_zero_of_zero_block hcard hzero g.1, mul_zero]

/-- Vanishing of `PaperLib.Matrix.normalizedGeneralizedMatrixFunction` on a matrix with a zero
block of size $|S| + |T| > |n|$. -/
theorem normalizedGeneralizedMatrixFunction_eq_zero_of_zero_block [Semifield R]
    (G : Subgroup (Equiv.Perm n)) (χ : G → R) {A : Matrix n n R} {S T : Finset n}
    (hcard : Fintype.card n < S.card + T.card) (hzero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0) :
    normalizedGeneralizedMatrixFunction G χ A = 0 := by
  rw [normalizedGeneralizedMatrixFunction_def,
    generalizedMatrixFunction_eq_zero_of_zero_block G χ hcard hzero, mul_zero]

/-- Vanishing of `Matrix.permanent` on a matrix with a zero block of size $|S| + |T| > |n|$. -/
theorem permanent_eq_zero_of_zero_block [CommSemiring R] [DecidableEq n] {A : Matrix n n R}
    {S T : Finset n} (hcard : Fintype.card n < S.card + T.card)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0) :
    A.permanent = 0 := by
  rw [← generalizedMatrixFunction_top_one A]
  exact generalizedMatrixFunction_eq_zero_of_zero_block ⊤ _ hcard hzero

/-- Vanishing of `Matrix.det` on a matrix with a zero block of size $|S| + |T| > |n|$. -/
theorem det_eq_zero_of_zero_block [CommRing R] [DecidableEq n] {A : Matrix n n R}
    {S T : Finset n} (hcard : Fintype.card n < S.card + T.card)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0) :
    A.det = 0 := by
  rw [← generalizedMatrixFunction_top_sign A]
  exact generalizedMatrixFunction_eq_zero_of_zero_block ⊤ _ hcard hzero

/-- **Frobenius--König Theorem** (domain equivalence): over a commutative semiring without zero
divisors and $1 \neq 0$, every diagonal product `diagProd A σ` vanishes if and only if $A$ has a
zero $S \times T$ submatrix with $|S| + |T| > |n|$. -/
theorem forall_diagProd_eq_zero_iff_exists_zero_block [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (A : Matrix n n R) :
    (∀ σ : Equiv.Perm n, diagProd A σ = 0) ↔
      ∃ S T : Finset n, Fintype.card n < S.card + T.card ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := by
  refine ⟨fun hdiag ↦ ?_, fun ⟨S, T, hcard, hzero⟩ ↦ diagProd_eq_zero_of_zero_block hcard hzero⟩
  classical
  let t : n → Finset n := fun i ↦ Finset.univ.filter (fun j ↦ A i j ≠ 0)
  have hnot : ¬ ∀ S : Finset n, S.card ≤ (S.biUnion t).card := by
    intro hall
    obtain ⟨f, hfinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
    have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, rfl⟩
    let σ : Equiv.Perm n := Equiv.ofBijective f hfbij
    have hne : diagProd A σ ≠ 0 := by
      rw [diagProd_def, Finset.prod_ne_zero_iff]
      intro i _
      have hi := Finset.mem_filter.mp (hmem i)
      simpa [σ] using hi.2
    exact hne (hdiag σ)
  push Not at hnot
  obtain ⟨S, hS⟩ := hnot
  refine ⟨S, (S.biUnion t)ᶜ, ?_, fun i hi j hj ↦ ?_⟩
  · have hle : (S.biUnion t).card ≤ Fintype.card n := Finset.card_le_univ _
    rw [Finset.card_compl]
    omega
  · by_contra hne
    have hjmem : j ∈ S.biUnion t := Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hne⟩⟩
    exact (Finset.mem_compl.mp hj) hjmem

/-- **Frobenius--König Theorem** (exact boundary size $|S| + |T| = |n| + 1$). -/
theorem forall_diagProd_eq_zero_iff_exists_zero_block_card_eq [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (A : Matrix n n R) :
    (∀ σ : Equiv.Perm n, diagProd A σ = 0) ↔
      ∃ S T : Finset n, S.card + T.card = Fintype.card n + 1 ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := by
  rw [forall_diagProd_eq_zero_iff_exists_zero_block]
  refine ⟨fun ⟨S, T₀, hcard, hzero⟩ ↦ ?_, fun ⟨S, T, hcard, hzero⟩ ↦ ⟨S, T, by omega, hzero⟩⟩
  have hSle : S.card ≤ Fintype.card n := Finset.card_le_univ S
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := T₀)
    (show Fintype.card n + 1 - S.card ≤ T₀.card by omega)
  exact ⟨S, T, by omega, fun i hi j hj ↦ hzero i hi j (hTsub hj)⟩

end FrobeniusKonig

/-! ### 4. Lieb's Permanent Dominant Conjecture -/

section PermanentDominantConjecture

/-- A square complex matrix $A \in M_n(\mathbb{C})$ satisfies **Lieb's permanental dominance**
(`PaperLib.Matrix.IsPermanentDominant`) if for every subgroup $G \le \mathrm{Perm}(n)$ and every
irreducible complex character $\chi$ of $G$,
$\mathrm{Re}\,\bar{d}_\chi^G(A) \le \mathrm{Re}\,\mathrm{perm}(A)$ (expressed via
`generalizedMatrixFunction ⊤ (fun _ ↦ 1)` to avoid a `[DecidableEq n]` dependency).
See E. H. Lieb, *Proof of some conjectures on permanents*, J. Math. Mech. 16 (1966), 127--134. -/
def IsPermanentDominant {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  ∀ (G : Subgroup (Equiv.Perm n)) (χ : G → ℂ),
    χ ∈ TauCeti.irreducibleCharacters ℂ G →
      (normalizedGeneralizedMatrixFunction G χ A).re ≤
        (generalizedMatrixFunction ⊤ (fun _ ↦ (1 : ℂ)) A).re

/-- Definitional unfolding of `PaperLib.Matrix.IsPermanentDominant`. -/
theorem isPermanentDominant_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    IsPermanentDominant A =
      (∀ (G : Subgroup (Equiv.Perm n)) (χ : G → ℂ),
        χ ∈ TauCeti.irreducibleCharacters ℂ G →
          (normalizedGeneralizedMatrixFunction G χ A).re ≤
            (generalizedMatrixFunction ⊤ (fun _ ↦ (1 : ℂ)) A).re) := (rfl)

/-- Equivalence unfolding `PaperLib.Matrix.IsPermanentDominant` in terms of `Matrix.permanent`
whenever `[DecidableEq n]` is available. -/
theorem isPermanentDominant_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsPermanentDominant A ↔
      ∀ (G : Subgroup (Equiv.Perm n)) (χ : G → ℂ),
        χ ∈ TauCeti.irreducibleCharacters ℂ G →
          (normalizedGeneralizedMatrixFunction G χ A).re ≤ A.permanent.re := by
  simp only [isPermanentDominant_def, generalizedMatrixFunction_top_one]

/-- For a Hermitian complex matrix, `PaperLib.Matrix.IsPermanentDominant` is equivalent to the
`ComplexOrder` inequality $\bar{d}_\chi^G(A) \le \mathrm{perm}(A)$ across all
$G \le \mathrm{Perm}(n)$ and irreducible characters $\chi$ of $G$. -/
theorem IsHermitian.isPermanentDominant_iff_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsPermanentDominant A ↔
      ∀ (G : Subgroup (Equiv.Perm n)) (χ : G → ℂ),
        χ ∈ TauCeti.irreducibleCharacters ℂ G →
          normalizedGeneralizedMatrixFunction G χ A ≤ A.permanent := by
  rw [isPermanentDominant_iff]
  refine forall₃_congr fun G χ hχ ↦ ?_
  have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
  have him₁ : (normalizedGeneralizedMatrixFunction G χ A).im = 0 :=
    IsHermitian.normalizedGeneralizedMatrixFunction_im_eq_zero hA G hrep.conj_apply
  have him₂ : A.permanent.im = 0 := IsHermitian.permanent_im_eq_zero hA
  rw [Complex.le_def, him₁, him₂, and_iff_left rfl]

/-- **Lieb's Permanent Dominant Conjecture** (E. H. Lieb, *Proof of some conjectures on
permanents*, J. Math. Mech. 16 (1966), 127--134; see also I. M. Wanless, *Lieb's permanental
dominance conjecture*, in *The Physics and Mathematics of Elliott Lieb*, Vol. 2, EMS Press, 2022,
pp. 501--516): every complex positive-semidefinite square matrix satisfies
`PaperLib.Matrix.IsPermanentDominant`. -/
def PermanentDominantConjecture : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → IsPermanentDominant A

/-- Definitional unfolding of `PaperLib.Matrix.PermanentDominantConjecture`. -/
theorem permanentDominantConjecture_def :
    PermanentDominantConjecture =
      (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → IsPermanentDominant A) := (rfl)

/-- Equivalence unfolding `PaperLib.Matrix.PermanentDominantConjecture`. -/
theorem permanentDominantConjecture_iff :
    PermanentDominantConjecture ↔
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → IsPermanentDominant A := Iff.rfl

private theorem isPermanentDominant_submatrix_equiv_aux {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) {A : Matrix n n ℂ} (hA : IsPermanentDominant (A.submatrix e e)) :
    IsPermanentDominant A := by
  intro G χ hχ
  let G' : Subgroup (Equiv.Perm m) := G.comap e.permCongrHom.toMonoidHom
  let eG : G' →* G :=
    { toFun g := ⟨e.permCongr g.1, g.2⟩
      map_one' := Subtype.ext (e.permCongrHom.map_one)
      map_mul' a b := Subtype.ext (e.permCongr_mul a.1 b.1) }
  have heG_surj : Function.Surjective eG := fun g ↦
    ⟨⟨e.symm.permCongr g.1, by
      change e.permCongrHom (e.symm.permCongrHom g.1) ∈ G
      rw [← Equiv.permCongrHom_symm, MulEquiv.apply_symm_apply]
      exact g.2⟩, Subtype.ext <| by
        change e.permCongrHom (e.symm.permCongrHom g.1) = g.1
        rw [← Equiv.permCongrHom_symm, MulEquiv.apply_symm_apply]⟩
  let χ' : G' → ℂ := fun g ↦ χ (eG g)
  have hχ' : χ' ∈ TauCeti.irreducibleCharacters ℂ G' := by
    obtain ⟨d, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
    let ρ' : Representation ℂ G' (Fin d → ℂ) := ρ.comp eG
    have : Nontrivial (Fin d → ℂ) := hρ.nontrivial
    have : Nontrivial (Subrepresentation ρ') :=
      ⟨⟨⊥, ⊤, fun h ↦ absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
    have hρ' : ρ'.IsIrreducible := by
      refine ⟨fun W ↦ ?_⟩
      let W₀ : Subrepresentation ρ :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule g v hv := by
            obtain ⟨g', rfl⟩ := heG_surj g
            exact W.apply_mem_toSubmodule g' hv }
      rcases hρ.eq_bot_or_eq_top W₀ with hW | hW
      · exact Or.inl (Subrepresentation.toSubmodule_injective
          (by simpa using congrArg Subrepresentation.toSubmodule hW))
      · exact Or.inr (Subrepresentation.toSubmodule_injective
          (by simpa using congrArg Subrepresentation.toSubmodule hW))
    have hchar : ρ'.character = χ' := funext fun g' ↦ rfl
    exact hchar ▸ TauCeti.character_mem_irreducibleCharacters ρ'
  have hbd := hA G' χ' hχ'
  have hrew : normalizedGeneralizedMatrixFunction G' χ' (A.submatrix e e) =
      normalizedGeneralizedMatrixFunction G χ A :=
    normalizedGeneralizedMatrixFunction_submatrix_equiv e G χ A
  have hperm : generalizedMatrixFunction ⊤ (fun _ ↦ (1 : ℂ)) (A.submatrix e e) =
      generalizedMatrixFunction ⊤ (fun _ ↦ (1 : ℂ)) A := by
    have htop : (⊤ : Subgroup (Equiv.Perm n)).comap e.permCongrHom.toMonoidHom = ⊤ :=
      Subgroup.comap_top _
    have h1 := generalizedMatrixFunction_submatrix_equiv e ⊤ (fun _ ↦ (1 : ℂ)) A
    rwa [htop] at h1
  rwa [hrew, hperm] at hbd

/-- Simultaneous row-and-column reindexing along a bijection $e : m \simeq n$ preserves
`PaperLib.Matrix.IsPermanentDominant`. -/
theorem isPermanentDominant_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix n n ℂ) :
    IsPermanentDominant (A.submatrix e e) ↔ IsPermanentDominant A :=
  ⟨fun h ↦ isPermanentDominant_submatrix_equiv_aux e h,
   fun h ↦ isPermanentDominant_submatrix_equiv_aux e.symm (by simpa using h)⟩

/-- Conditional consequence of `PaperLib.Matrix.PermanentDominantConjecture` for arbitrary finite
index types. -/
theorem PosSemidef.isPermanentDominant_of_conjecture (hconj : PermanentDominantConjecture)
    {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    IsPermanentDominant A := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← isPermanentDominant_submatrix_equiv e A]
  exact hconj (Fintype.card ι) (A.submatrix e e) (hA.submatrix e)

private theorem isPermanentDominant_fin_two_of_isHermitian {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.IsHermitian) : IsPermanentDominant B := by
  classical
  rw [isPermanentDominant_iff]
  intro G χ hχ
  let _ : Fintype G := Fintype.ofFinite G
  have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
  have h1 : χ 1 ≠ 0 := hrep.apply_one_ne_zero
  have hB10 : B 1 0 = starRingEnd ℂ (B 0 1) := by simpa using (hB.apply 1 0).symm
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hperm_elt : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  have hperm_re : B.permanent.re = (B 0 0 * B 1 1).re + Complex.normSq (B 0 1) := by
    have hperm : B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
      rw [_root_.Matrix.permanent, huniv, Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two, mul_comm]
    rw [hperm, Complex.add_re, hB10, Complex.mul_conj, Complex.ofReal_re]
  by_cases hswap : Equiv.swap (0 : Fin 2) 1 ∈ G
  · let s : G := ⟨Equiv.swap 0 1, hswap⟩
    have h1s : (1 : G) ≠ s := by
      have h0 : (1 : Equiv.Perm (Fin 2)) 0 ≠ Equiv.swap 0 1 0 := by decide
      exact fun h ↦ h0 (congrArg (fun g : G ↦ g.1 0) h)
    have hunivG : (Finset.univ : Finset G) = {1, s} := by
      ext g
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ (hperm_elt g.1).imp Subtype.ext Subtype.ext, fun _ ↦ Finset.mem_univ g⟩
    have hgen : normalizedGeneralizedMatrixFunction G χ B =
        B 0 0 * B 1 1 + (χ 1)⁻¹ * χ s * (B 0 1 * B 1 0) := by
      rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_eq_sum,
        hunivG, Finset.sum_pair h1s, mul_add]
      congr 1
      · simp [diagProd_def, Fin.prod_univ_two, inv_mul_cancel_left₀ h1]
      · simp [s, diagProd_def, Fin.prod_univ_two, mul_assoc]
    have hnorm : ‖(χ 1)⁻¹ * χ s‖ ≤ 1 := by
      rw [norm_mul, norm_inv]
      obtain ⟨d, hd, h1d⟩ := hrep.apply_one_eq_natCast
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hle_s : ‖χ s‖ ≤ d := by
        have := hrep.norm_apply_le s
        rwa [h1d, Complex.natCast_re] at this
      rw [h1d, Complex.norm_natCast]
      calc (d : ℝ)⁻¹ * ‖χ s‖
          ≤ (d : ℝ)⁻¹ * d := mul_le_mul_of_nonneg_left hle_s (inv_nonneg.mpr hdpos.le)
        _ = 1 := inv_mul_cancel₀ hdpos.ne'
    have hre_le : ((χ 1)⁻¹ * χ s).re ≤ 1 := (Complex.re_le_norm _).trans hnorm
    have hterm : ((χ 1)⁻¹ * χ s * (B 0 1 * B 1 0)).re =
        ((χ 1)⁻¹ * χ s).re * Complex.normSq (B 0 1) := by
      rw [hB10, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [hgen, Complex.add_re, hterm, hperm_re]
    linarith [mul_le_of_le_one_left (Complex.normSq_nonneg (B 0 1)) hre_le]
  · have hunivG : (Finset.univ : Finset G) = {1} := by
      ext g
      simp only [Finset.mem_singleton]
      refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ g⟩
      rcases hperm_elt g.1 with hg | hg
      · exact Subtype.ext hg
      · exact False.elim (hswap (hg ▸ g.2))
    have hgen : normalizedGeneralizedMatrixFunction G χ B = B 0 0 * B 1 1 := by
      rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_eq_sum,
        hunivG, Finset.sum_singleton, Subgroup.coe_one, diagProd_one, Fin.prod_univ_two,
        inv_mul_cancel_left₀ h1]
    rw [hgen, hperm_re]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

/-- **Unconditional permanent dominance in dimension $\le 2$ (Hermitian case)**: every Hermitian
complex matrix of dimension at most $2$ satisfies `PaperLib.Matrix.IsPermanentDominant`. -/
theorem IsHermitian.isPermanentDominant_of_card_le_two {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hcard : Fintype.card ι ≤ 2) :
    IsPermanentDominant A := by
  classical
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    intro G χ hχ
    have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
    rw [normalizedGeneralizedMatrixFunction_isEmpty G hrep.apply_one_ne_zero A,
      generalizedMatrixFunction_isEmpty]
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.le
    intro G χ hχ
    let _ : Fintype G := Fintype.ofFinite G
    have hrep := Representation.IsRepCharacter.of_mem_irreducibleCharacters hχ
    rw [normalizedGeneralizedMatrixFunction_def, generalizedMatrixFunction_eq_sum,
      generalizedMatrixFunction_eq_sum, Fintype.sum_subsingleton _ 1,
      Fintype.sum_subsingleton _ 1, one_mul, inv_mul_cancel_left₀ hrep.apply_one_ne_zero]
    exact le_rfl
  · let e : Fin 2 ≃ ι := (finCongr h2).symm.trans (Fintype.equivFin ι).symm
    rw [← isPermanentDominant_submatrix_equiv e A]
    exact isPermanentDominant_fin_two_of_isHermitian (hA.submatrix e)

/-- **Unconditional permanent dominance in dimension $\le 2$ (positive-semidefinite case)**:
Lieb's permanent dominant conjecture holds unconditionally for all matrices of order $\le 2$. -/
theorem PosSemidef.isPermanentDominant_of_card_le_two {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hcard : Fintype.card ι ≤ 2) :
    IsPermanentDominant A :=
  IsHermitian.isPermanentDominant_of_card_le_two hA.isHermitian hcard

/-- Explicit $3 \times 3$ real symmetric (hence Hermitian) indefinite matrix with zero diagonal
and $-1$ off-diagonal entries, separating `IsHermitian` from
`PaperLib.Matrix.IsPermanentDominant`. -/
@[expose] def hermitianNonDominantWitness3 : Matrix (Fin 3) (Fin 3) ℂ :=
  _root_.Matrix.of fun i j ↦ if i = j then 0 else -1

/-- `PaperLib.Matrix.hermitianNonDominantWitness3` is Hermitian. -/
theorem isHermitian_hermitianNonDominantWitness3 :
    hermitianNonDominantWitness3.IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [hermitianNonDominantWitness3, hij, eq_comm]

/-- `PaperLib.Matrix.hermitianNonDominantWitness3` is not positive semidefinite. -/
theorem not_posSemidef_hermitianNonDominantWitness3 :
    ¬ hermitianNonDominantWitness3.PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 3 ↦ (1 : ℂ))
  have hval : star (fun _ : Fin 3 ↦ (1 : ℂ)) ⬝ᵥ
      (hermitianNonDominantWitness3 *ᵥ fun _ : Fin 3 ↦ (1 : ℂ)) = (-6 : ℂ) := by
    simp [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_three, hermitianNonDominantWitness3]
    norm_num
  rw [hval, Complex.nonneg_iff] at hnonneg
  norm_num at hnonneg

/-- `hermitianNonDominantWitness3.permanent = -2`. -/
theorem permanent_hermitianNonDominantWitness3 :
    hermitianNonDominantWitness3.permanent = -2 := by
  rw [_root_.Matrix.permanent]
  have hprod : ∀ σ : Equiv.Perm (Fin 3),
      (∏ i : Fin 3, hermitianNonDominantWitness3 (σ i) i) =
        if σ 0 ≠ 0 ∧ σ 1 ≠ 1 ∧ σ 2 ≠ 2 then (-1 : ℂ) else 0 := fun σ ↦ by
    rw [Fin.prod_univ_three]
    by_cases h0 : σ 0 = 0 <;> by_cases h1 : σ 1 = 1 <;> by_cases h2 : σ 2 = 2 <;>
      simp [hermitianNonDominantWitness3, h0, h1, h2]
  have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
      (fun σ ↦ σ 0 ≠ 0 ∧ σ 1 ≠ 1 ∧ σ 2 ≠ 2) =
      {Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  simp_rw [hprod]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair (by decide)]
  norm_num

/-- `normalizedGeneralizedMatrixFunction ⊥ (fun _ ↦ 1) hermitianNonDominantWitness3 = 0`. -/
theorem normalizedGeneralizedMatrixFunction_bot_hermitianNonDominantWitness3 :
    normalizedGeneralizedMatrixFunction ⊥ (fun _ ↦ 1) hermitianNonDominantWitness3 = 0 := by
  rw [normalizedGeneralizedMatrixFunction_bot (by simp), Fin.prod_univ_three]
  simp [hermitianNonDominantWitness3]

/-- `PaperLib.Matrix.hermitianNonDominantWitness3` fails `PaperLib.Matrix.IsPermanentDominant`. -/
theorem not_isPermanentDominant_hermitianNonDominantWitness3 :
    ¬ IsPermanentDominant hermitianNonDominantWitness3 := by
  rw [isPermanentDominant_iff]
  intro hdom
  have hle := hdom ⊥ (fun _ ↦ 1)
    (Representation.IsLinearCharacter.one ℂ _).mem_irreducibleCharacters
  rw [normalizedGeneralizedMatrixFunction_bot_hermitianNonDominantWitness3,
    permanent_hermitianNonDominantWitness3] at hle
  norm_num at hle

/-- Sharpness witness: positive semidefiniteness in `PaperLib.Matrix.PermanentDominantConjecture`
cannot be weakened to Hermitian symmetry in dimension $3$. -/
theorem exists_isHermitian_not_isPermanentDominant :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsHermitian ∧ ¬ IsPermanentDominant A :=
  ⟨hermitianNonDominantWitness3, isHermitian_hermitianNonDominantWitness3,
    not_isPermanentDominant_hermitianNonDominantWitness3⟩

end PermanentDominantConjecture

end PaperLib.Matrix
