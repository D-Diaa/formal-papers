module

public import PaperLib.LinearAlgebra.Matrix.SymplecticEigenvalue.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson

/-!
# Williamson's Matrix Normal Form for Real Symmetric Positive-Definite Matrices

This module bridges the abstract symplectic vector-space Williamson theorem in
`TauCeti.Geometry.Symplectic.Hamiltonian.Williamson` to real symmetric positive-definite matrices
`M : Matrix (n ⊕ n) (n ⊕ n) ℝ` (`M.PosDef`) and Mathlib's symplectic group
`Matrix.symplecticGroup n ℝ`. All results are proved under standard Lean axioms.

1. **Unsorted and sorted matrix Williamson diagonalization**
   (`PaperLib.Matrix.exists_symplecticGroup_diagonal_of_posDef`,
   `PaperLib.Matrix.exists_symplecticGroup_monotone_diagonal_of_posDef`): every real symmetric
   positive-definite matrix $M \in M_{(n \oplus n) \times (n \oplus n)}(\mathbb{R})$ admits a
   symplectic matrix $S \in \mathrm{Sp}(2n)$ and positive symplectic eigenvalues
   $d : n \to \mathbb{R}$ (which may be taken monotone when `n` is linearly ordered) such that
   $S^\top M S = \mathrm{diag}(d, d)$.
2. **Uniqueness of sorted symplectic eigenvalues**
   (`PaperLib.Matrix.symplecticEigenvalues_unique_of_monotone`): any two monotone families of
   positive symplectic eigenvalues of $M$ coincide, proved via similarity invariance of the
   characteristic polynomial of $(J_{2n} M)^2$.
3. **Symplectic eigenvector submatrix extension**
   (`PaperLib.Matrix.exists_symplecticGroup_diagonal_submatrix_eq_of_mem_symplecticStiefel`):
   any symplectic Stiefel matrix $X \in \mathrm{Sp}(2k, 2n)$ satisfying
   $M X = J_{2n} X \begin{psmallmatrix} 0 & -D \\ D & 0 \end{psmallmatrix}$
   with $D = \mathrm{diag}(\mu) > 0$ extends to a full symplectic Williamson diagonalizer
   $S \in \mathrm{Sp}(2n)$ of $M$.

## Main results

- `PaperLib.Matrix.exists_symplecticGroup_diagonal_of_posDef`
- `PaperLib.Matrix.exists_symplecticGroup_monotone_diagonal_of_posDef`
- `PaperLib.Matrix.symplecticEigenvalues_unique_of_monotone`
- `PaperLib.Matrix.exists_symplecticGroup_diagonal_submatrix_eq_of_mem_symplecticStiefel`

## References

- J. Williamson, *On the Algebraic Problem Concerning the Normal Forms of Linear Dynamical
  Systems*, American Journal of Mathematics **58** (1936), no. 1, 141–163,
  `doi:10.2307/2371062`.
- M. A. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, Basel, 2006,
  `doi:10.1007/3-7643-7575-2`.
- R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*, Journal of
  Mathematical Physics **56** (2015), 112201, `doi:10.1063/1.4935852`.

## Tags

Williamson theorem, symplectic eigenvalues, symplectic diagonalization, positive-definite matrix
-/

public section

open Module Polynomial _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Matrix Williamson Diagonalization -/

section MatrixWilliamson

private lemma posDef_reindex {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m m ℝ} (hM : M.PosDef) (e : m ≃ n) :
    (M.submatrix e.symm e.symm).PosDef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  rw [posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hM.1 (e.symm i)) (e.symm j)
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using hij
  · have hx' : x ∘ e ≠ 0 := fun h ↦ hx (funext fun i ↦ by simpa using congr_fun h (e.symm i))
    have hmul : (M.submatrix e.symm e.symm) *ᵥ x = (M *ᵥ (x ∘ e)) ∘ e.symm := by
      ext i
      simp only [Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply, dotProduct]
      simpa using (e.sum_comp fun (j : n) ↦ M (e.symm i) (e.symm j) * x j).symm
    have hdot : star x ⬝ᵥ (M.submatrix e.symm e.symm) *ᵥ x =
        star (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
      rw [hmul]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Function.comp_apply]
      simpa using (e.sum_comp fun (j : n) ↦ x j * (M *ᵥ (x ∘ e)) (e.symm j)).symm
    rw [hdot]
    exact hM.2 hx'

private lemma quadraticForm_toBilin_posDef {m : ℕ}
    {M₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hM₀ : M₀.PosDef) :
    (Matrix.toBilin (TauCeti.stdSymplecticBasis (Fin m)) M₀).toQuadraticMap.PosDef := by
  let b₀ := TauCeti.stdSymplecticBasis (Fin m)
  rw [QuadraticMap.posDef_iff_nonneg]
  rw [posDef_iff_dotProduct_mulVec] at hM₀
  have hval (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
      (Matrix.toBilin b₀ M₀).toQuadraticMap v =
        (⇑(b₀.repr v)) ⬝ᵥ (M₀ *ᵥ ⇑(b₀.repr v)) := by
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hv0 : (⇑(b₀.repr v) : Fin m ⊕ Fin m → ℝ) = 0
    · rw [hval, hv0]
      simp
    · rw [hval]
      simpa using (hM₀.2 hv0).le
  · by_contra hv0
    have hrep : (⇑(b₀.repr v) : Fin m ⊕ Fin m → ℝ) ≠ 0 := fun h ↦
      hv0 (b₀.repr.injective (DFunLike.coe_injective (by simp [h])))
    rw [hval] at hv
    have hpos := hM₀.2 hrep
    simp only [star_trivial] at hpos
    linarith

private lemma toMatrix_associated_sum_smul_elliptic {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin m × Fin 2) ℝ V) (ν : Fin m → ℝ) :
    LinearMap.BilinForm.toMatrix (b.reindex (TauCeti.SymplecticForm.darbouxIndexEquiv m))
        (QuadraticMap.associated (∑ k, ν k • TauCeti.SymplecticForm.elliptic b k)) =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ ν k / 2) 0 0
        (Matrix.diagonal fun k ↦ ν k / 2) := by
  have hassoc (u v : V) :
      QuadraticMap.associated (∑ k, ν k • TauCeti.SymplecticForm.elliptic b k) u v =
        ∑ k, (ν k / 2) *
          (b.repr u (k, 0) * b.repr v (k, 0) + b.repr u (k, 1) * b.repr v (k, 1)) := by
    simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp := LinearMap.congr_fun (LinearMap.congr_fun
      (QuadraticMap.two_nsmul_associated ℝ (TauCeti.SymplecticForm.elliptic b k)) u) v
    simp only [two_smul, LinearMap.add_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, TauCeti.SymplecticForm.elliptic_apply, map_add, Finsupp.add_apply] at hp
    have hval : QuadraticMap.associated (TauCeti.SymplecticForm.elliptic b k) u v =
        (b.repr u (k, 0) * b.repr v (k, 0) + b.repr u (k, 1) * b.repr v (k, 1)) / 2 := by
      linarith [show QuadraticMap.associated (TauCeti.SymplecticForm.elliptic b k) u v +
          QuadraticMap.associated (TauCeti.SymplecticForm.elliptic b k) u v =
          b.repr u (k, 0) * b.repr v (k, 0) + b.repr u (k, 1) * b.repr v (k, 1) by
        linear_combination hp]
    rw [hval]
    ring
  ext (i | i) (j | j)
  · simp only [LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl, hassoc, Basis.repr_self,
      Finsupp.single_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hki : k = i
        · simp [hki, hij.symm]
        · simp [Ne.symm hki]
  · simp only [LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr, hassoc, Basis.repr_self,
      Finsupp.single_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  · simp only [LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl, hassoc, Basis.repr_self,
      Finsupp.single_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  · simp only [LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
      TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr, hassoc, Basis.repr_self,
      Finsupp.single_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hki : k = i
        · simp [hki, hij.symm]
        · simp [Ne.symm hki]

private lemma exists_symplecticGroup_diagonal_fin {m : ℕ}
    {M₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hM₀ : M₀.PosDef) :
    ∃ (S₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (ν : Fin m → ℝ),
      S₀ ∈ Matrix.symplecticGroup (Fin m) ℝ ∧
      (∀ k, 0 < ν k) ∧
      S₀ᵀ * M₀ * S₀ = Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))
  let b₀ := TauCeti.stdSymplecticBasis (Fin m)
  let B := Matrix.toBilin b₀ M₀
  have hB_symm : B.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_iff_basis b₀]
    intro i j
    have hij : M₀ i j = M₀ j i := by
      have h := congr_fun (congr_fun hM₀.1 j) i
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using h
    simp [B, Matrix.toBilin_apply, Basis.repr_self, Finsupp.single_apply, hij]
  obtain ⟨m', b, ν, hb, hν, hQ⟩ :=
    ω.exists_isDarbouxBasis_eq_sum_smul_elliptic_of_posDef (quadraticForm_toBilin_posDef hM₀)
  have hm' : m' = m := by
    have h1 := finrank_eq_card_basis b
    have h2 := finrank_eq_card_basis b₀
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h1 h2
    omega
  subst m'
  let d := b.reindex (TauCeti.SymplecticForm.darbouxIndexEquiv m)
  let S₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := b₀.toMatrix d
  have hS₀_id : LinearMap.toMatrix d b₀ LinearMap.id = S₀ := by
    ext i j
    simp [S₀, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hω_d : LinearMap.BilinForm.toMatrix d ω.toBilinForm = Matrix.J (Fin m) ℝ :=
    TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex.1 hb
  have hω_b₀ : LinearMap.BilinForm.toMatrix b₀ ω.toBilinForm = Matrix.J (Fin m) ℝ :=
    TauCeti.toMatrix_stdSymplecticBasis
  have hS₀_sp : S₀ ∈ Matrix.symplecticGroup (Fin m) ℝ := by
    rw [SymplecticGroup.mem_iff']
    have hcomp := LinearMap.BilinForm.toMatrix_comp (b := b₀) (c := d) ω.toBilinForm
      LinearMap.id LinearMap.id
    have hBcomp : ω.toBilinForm.comp LinearMap.id LinearMap.id = ω.toBilinForm :=
      LinearMap.BilinForm.ext fun _ _ ↦ rfl
    rw [hBcomp, hS₀_id, hω_d, hω_b₀] at hcomp
    exact hcomp.symm
  have hB_assoc : B = QuadraticMap.associated B.toQuadraticMap := by
    refine LinearMap.BilinForm.ext fun x y ↦ ?_
    simp only [QuadraticMap.associated_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    have hxy := hB_symm.eq y x
    have h1 : (2 : ℝ) * B x y = B (x + y) (x + y) - B x x - B y y := by
      have hadd : B (x + y) (x + y) = B x x + B x y + (B y x + B y y) := by
        simp only [map_add, LinearMap.add_apply]
        abel
      linarith
    calc
      B x y = ⅟(2 : ℝ) * ((2 : ℝ) * B x y) := (invOf_mul_cancel_left (2 : ℝ) (B x y)).symm
      _ = ⅟(2 : ℝ) • (B (x + y) (x + y) - B x x - B y y) := by rw [h1]; rfl
  have hS₀_M₀ : S₀ᵀ * M₀ * S₀ =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ ν k / 2) 0 0
        (Matrix.diagonal fun k ↦ ν k / 2) := by
    have hcomp := LinearMap.BilinForm.toMatrix_comp (b := b₀) (c := d) B LinearMap.id LinearMap.id
    have hBcomp : B.comp LinearMap.id LinearMap.id = B :=
      LinearMap.BilinForm.ext fun _ _ ↦ rfl
    have hBb₀ : LinearMap.BilinForm.toMatrix b₀ B = M₀ :=
      LinearMap.BilinForm.toMatrix_toBilin b₀ M₀
    rw [hBcomp, hS₀_id, hBb₀] at hcomp
    rw [← hcomp, hB_assoc, hQ, toMatrix_associated_sum_smul_elliptic]
  exact ⟨S₀, fun k ↦ ν k / 2, hS₀_sp, fun k ↦ half_pos (hν k), hS₀_M₀⟩

/-- **Williamson's matrix diagonalization theorem.** For any real symmetric positive-definite
matrix $M \in M_{(n \oplus n) \times (n \oplus n)}(\mathbb{R})$, there exist a symplectic matrix
$S \in \mathrm{Sp}(2n)$ and positive symplectic eigenvalues $d : n \to \mathbb{R}$ such that
$S^\top M S = \mathrm{diag}(d, d)$. -/
theorem exists_symplecticGroup_diagonal_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M.PosDef) :
    ∃ (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) (d : n → ℝ),
      S ∈ Matrix.symplecticGroup n ℝ ∧
      (∀ i, 0 < d i) ∧
      Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
  let m := Fintype.card n
  let e : n ≃ Fin m := Fintype.equivFin n
  let ee : n ⊕ n ≃ Fin m ⊕ Fin m := e.sumCongr e
  let M₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := M.submatrix ee.symm ee.symm
  obtain ⟨S₀, ν, hS₀_sp, hν, hS₀_M₀⟩ :=
    exists_symplecticGroup_diagonal_fin (posDef_reindex hM ee)
  let S : Matrix (n ⊕ n) (n ⊕ n) ℝ := S₀.submatrix ee ee
  let d : n → ℝ := ν ∘ e
  have hmul_sub (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
      (A.submatrix ee ee) * (B.submatrix ee ee) = (A * B).submatrix ee ee := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact ee.sum_comp fun z ↦ A (ee x) z * B z (ee y)
  have hS_sp : S ∈ Matrix.symplecticGroup n ℝ := by
    rw [← mem_symplecticStiefel_self_iff, mem_symplecticStiefel_iff] at hS₀_sp ⊢
    have hJ : stdSymplecticJ n ℝ = (stdSymplecticJ (Fin m) ℝ).submatrix ee ee := by
      ext (i | i) (j | j)
      · simp [ee]
      · simp [ee, stdSymplecticJ_def, Matrix.one_apply, e.injective.eq_iff]
      · simp only [stdSymplecticJ_inr_inl, submatrix_apply, ee, Equiv.sumCongr_apply,
          Sum.map_inr, Sum.map_inl, e.injective.eq_iff]
      · simp [ee]
    rw [hJ, Matrix.transpose_submatrix, hmul_sub, hmul_sub, hS₀_sp]
  have hS_M : Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
    have hM_eq : M = M₀.submatrix ee ee := by
      ext x y
      simp [M₀]
    rw [hM_eq, Matrix.transpose_submatrix, hmul_sub, hmul_sub, hS₀_M₀]
    ext (i | i) (j | j) <;> simp [ee, d, Matrix.diagonal_apply, e.injective.eq_iff]
  exact ⟨S, d, hS_sp, fun i ↦ hν (e i), hS_M⟩

/-- **Sorted matrix Williamson diagonalization theorem.** When `n` carries a linear order, the
symplectic eigenvalues $d : n \to \mathbb{R}$ in Williamson's diagonalization of $M$ may be
arranged in nondecreasing order (`Monotone d`). -/
theorem exists_symplecticGroup_monotone_diagonal_of_posDef
    {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M.PosDef) :
    ∃ (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) (d : n → ℝ),
      S ∈ Matrix.symplecticGroup n ℝ ∧
      Monotone d ∧
      (∀ i, 0 < d i) ∧
      Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
  obtain ⟨S₀, d₀, hS₀_sp, hd₀, hS₀_M⟩ := exists_symplecticGroup_diagonal_of_posDef hM
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  let σ₀ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sort (d₀ ∘ e)
  let σ : Equiv.Perm n := e.symm.toEquiv.trans (σ₀.trans e.toEquiv)
  let P : Matrix (n ⊕ n) (n ⊕ n) ℝ := symplecticBlockPerm σ ℝ
  refine ⟨S₀ * P, d₀ ∘ σ,
    Submonoid.mul_mem _ hS₀_sp (symplecticBlockPerm_mem_symplecticGroup σ), ?_,
    fun i ↦ hd₀ (σ i), ?_⟩
  · intro i j hij
    have hmono : Monotone ((d₀ ∘ e) ∘ σ₀) := Tuple.monotone_sort (d₀ ∘ e)
    have heij : e.symm i ≤ e.symm j := e.symm.monotone hij
    simpa [σ, Function.comp_apply] using hmono heij
  · calc
      (S₀ * P)ᵀ * M * (S₀ * P) = Pᵀ * (S₀ᵀ * M * S₀) * P := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * Matrix.fromBlocks (Matrix.diagonal d₀) 0 0 (Matrix.diagonal d₀) * P := by
        rw [hS₀_M]
      _ = Matrix.fromBlocks (Matrix.diagonal (d₀ ∘ σ)) 0 0 (Matrix.diagonal (d₀ ∘ σ)) :=
        transpose_symplecticBlockPerm_mul_fromBlocks_diagonal_mul σ d₀ d₀

end MatrixWilliamson

/-! ### 2. Uniqueness of Sorted Symplectic Eigenvalues -/

section SymplecticEigenvalueUniqueness

private lemma neg_diagonal_eq_diagonal_neg {ι : Type*} [DecidableEq ι] (u : ι → ℝ) :
    -Matrix.diagonal u = Matrix.diagonal (-u) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma symplectic_hamiltonian_sq_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M S : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hS : S ∈ Matrix.symplecticGroup n ℝ) {d : n → ℝ}
    (hdiag : Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)) :
    ((stdSymplecticJ n ℝ * M) * (stdSymplecticJ n ℝ * M)).charpoly =
      (∏ j : n, (X + C (d j ^ 2))) ^ 2 := by
  have hS_st : S ∈ symplecticStiefel n n ℝ := mem_symplecticStiefel_self_iff.2 hS
  let Sinv := symplecticLeftInv S
  have hSinv_mul : Sinv * S = 1 := symplecticLeftInv_mul_self hS_st
  have hmul_Sinv : S * Sinv = 1 := self_mul_symplecticLeftInv hS_st
  let H := Sinv * (stdSymplecticJ n ℝ * M) * S
  have hH_eq : H = Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0 := by
    calc
      H = (stdSymplecticJ n ℝ)ᵀ * (Sᵀ * stdSymplecticJ n ℝ) * (stdSymplecticJ n ℝ * M) * S := by
        simp only [H, Sinv, symplecticLeftInv_def, Matrix.mul_assoc]
      _ = (stdSymplecticJ n ℝ)ᵀ * Sᵀ * (stdSymplecticJ n ℝ * stdSymplecticJ n ℝ) * M * S := by
        simp only [Matrix.mul_assoc]
      _ = (stdSymplecticJ n ℝ)ᵀ * Sᵀ * (-1) * M * S := by rw [stdSymplecticJ_mul_stdSymplecticJ]
      _ = (-(stdSymplecticJ n ℝ)ᵀ) * (Sᵀ * M * S) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = stdSymplecticJ n ℝ * Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
        rw [transpose_stdSymplecticJ, neg_neg, hdiag]
      _ = Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0 := by
        rw [stdSymplecticJ_mul_fromBlocks, neg_zero]
  have hH_sq : H * H =
      -Matrix.diagonal (Sum.elim (fun j ↦ d j ^ 2) (fun j ↦ d j ^ 2)) := by
    rw [hH_eq, fromBlocks_multiply]
    ext (i | i) (j | j)
    · rcases eq_or_ne i j with rfl | hij
      · simp [sq]
      · simp [sq, hij]
    · simp [fromBlocks_apply₁₂]
    · simp [fromBlocks_apply₂₁]
    · rcases eq_or_ne i j with rfl | hij
      · simp [sq]
      · simp [sq, hij]
  have hconj : (stdSymplecticJ n ℝ * M) * (stdSymplecticJ n ℝ * M) = S * (H * H) * Sinv := by
    have h1 : S * H * Sinv = stdSymplecticJ n ℝ * M := by
      calc
        S * H * Sinv = (S * Sinv) * (stdSymplecticJ n ℝ * M) * (S * Sinv) := by
          simp only [H, Matrix.mul_assoc]
        _ = stdSymplecticJ n ℝ * M := by rw [hmul_Sinv, Matrix.one_mul, Matrix.mul_one]
    calc
      (stdSymplecticJ n ℝ * M) * (stdSymplecticJ n ℝ * M) =
          (S * H * Sinv) * (S * H * Sinv) := by rw [h1]
      _ = (S * H) * (Sinv * S) * (H * Sinv) := by simp only [Matrix.mul_assoc]
      _ = S * (H * H) * Sinv := by
        rw [hSinv_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have hcp : ((stdSymplecticJ n ℝ * M) * (stdSymplecticJ n ℝ * M)).charpoly = (H * H).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm]
    have hmul1 : Sinv * (S * (H * H)) = H * H := by
      rw [← Matrix.mul_assoc, hSinv_mul, Matrix.one_mul]
    exact congrArg Matrix.charpoly hmul1
  rw [hcp, hH_sq, neg_diagonal_eq_diagonal_neg, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, C_neg, sub_neg_eq_add, sq]

private lemma monotone_fin_eq_of_multiset_eq :
    ∀ {m : ℕ} {f g : Fin m → ℝ}, Monotone f → Monotone g →
      Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val → f = g
  | 0, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, f, g, hf, hg, hset => by
    have hmin_le (u : Fin (k + 1) → ℝ) (hu : Monotone u) (x : ℝ)
        (hx : x ∈ Multiset.map u Finset.univ.val) : u 0 ≤ x := by
      rcases Multiset.mem_map.1 hx with ⟨i, _, rfl⟩
      exact hu (Fin.zero_le i)
    have hf0_mem : f 0 ∈ Multiset.map g Finset.univ.val :=
      hset ▸ Multiset.mem_map_of_mem f (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (k + 1))))
    have hg0_mem : g 0 ∈ Multiset.map f Finset.univ.val :=
      hset.symm ▸ Multiset.mem_map_of_mem g (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (k + 1))))
    have h0 : f 0 = g 0 := le_antisymm (hmin_le f hf (g 0) hg0_mem) (hmin_le g hg (f 0) hf0_mem)
    have huniv : (Finset.univ : Finset (Fin (k + 1))).val =
        (0 : Fin (k + 1)) ::ₘ Multiset.map Fin.succ Finset.univ.val := by
      have hset_eq : (Finset.univ : Finset (Fin (k + 1))) =
          insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext x
        refine Fin.cases ?_ ?_ x <;> simp
      rw [hset_eq, Finset.insert_val_of_notMem (by simp), Finset.map_val]
      rfl
    rw [huniv, Multiset.map_cons, Multiset.map_cons, h0, Multiset.map_map, Multiset.map_map]
      at hset
    have htail : f ∘ Fin.succ = g ∘ Fin.succ :=
      monotone_fin_eq_of_multiset_eq (hf.comp (Fin.strictMono_succ (n := k)).monotone)
        (hg.comp (Fin.strictMono_succ (n := k)).monotone) ((Multiset.cons_inj_right _).1 hset)
    ext i
    refine Fin.cases h0 (fun j ↦ congr_fun htail j) i

private lemma monotone_eq_of_multiset_eq {n : Type*} [Fintype n] [LinearOrder n]
    {f g : n → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hset : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  have hset_fin :
      Multiset.map (f ∘ e) Finset.univ.val = Multiset.map (g ∘ e) Finset.univ.val := by
    have he_map : Multiset.map e Finset.univ.val = Finset.univ.val := by
      rw [← Finset.map_univ_equiv e.toEquiv]
      rfl
    rw [← Multiset.map_map, ← Multiset.map_map, he_map, hset]
  have hfe : f ∘ e = g ∘ e :=
    monotone_fin_eq_of_multiset_eq (hf.comp e.monotone) (hg.comp e.monotone) hset_fin
  ext i
  simpa using congr_fun hfe (e.symm i)

private lemma roots_prod_X_add_C_sq {n : Type*} [Fintype n] (d : n → ℝ) :
    ((∏ j : n, (X + C (d j ^ 2))) ^ 2).roots =
      2 • Multiset.map (fun j ↦ -(d j ^ 2)) Finset.univ.val := by
  rw [Polynomial.roots_pow, Polynomial.roots_prod]
  · congr 1
    have hbind : (Finset.univ.val.bind fun j : n ↦ (X + C (d j ^ 2)).roots) =
        Finset.univ.val.bind fun j : n ↦ ({-(d j ^ 2)} : Multiset ℝ) :=
      Multiset.bind_congr fun j _ ↦ Polynomial.roots_X_add_C (d j ^ 2)
    rw [hbind]
    ext r
    simp [Multiset.count_map]
  · exact Finset.prod_ne_zero_iff.2 fun j _ ↦ Polynomial.X_add_C_ne_zero _

/-- **Uniqueness of sorted symplectic eigenvalues.** Any two monotone families `d₁, d₂ : n → ℝ`
of positive symplectic eigenvalues in Williamson diagonalizations of `M` are identical. -/
theorem symplecticEigenvalues_unique_of_monotone
    {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    {M S₁ S₂ : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hS₁ : S₁ ∈ Matrix.symplecticGroup n ℝ) (hS₂ : S₂ ∈ Matrix.symplecticGroup n ℝ)
    {d₁ d₂ : n → ℝ} (hd₁_mono : Monotone d₁) (hd₂_mono : Monotone d₂)
    (hd₁_pos : ∀ i, 0 < d₁ i) (hd₂_pos : ∀ i, 0 < d₂ i)
    (hdiag₁ : S₁ᵀ * M * S₁ = Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₁))
    (hdiag₂ : S₂ᵀ * M * S₂ = Matrix.fromBlocks (Matrix.diagonal d₂) 0 0 (Matrix.diagonal d₂)) :
    d₁ = d₂ := by
  have hcp1 := symplectic_hamiltonian_sq_charpoly hS₁ hdiag₁
  have hcp2 := symplectic_hamiltonian_sq_charpoly hS₂ hdiag₂
  rw [hcp1] at hcp2
  have hroots :
      2 • Multiset.map (fun j ↦ -(d₁ j ^ 2)) Finset.univ.val =
        2 • Multiset.map (fun j ↦ -(d₂ j ^ 2)) Finset.univ.val := by
    rw [← roots_prod_X_add_C_sq d₁, hcp2, roots_prod_X_add_C_sq d₂]
  have hmap_neg :
      Multiset.map (fun j ↦ -(d₁ j ^ 2)) Finset.univ.val =
        Multiset.map (fun j ↦ -(d₂ j ^ 2)) Finset.univ.val :=
    nsmul_right_injective (show 2 ≠ 0 by decide) hroots
  have hmap_val :
      Multiset.map d₁ Finset.univ.val = Multiset.map d₂ Finset.univ.val := by
    have h1 : Multiset.map (fun x : ℝ ↦ Real.sqrt (-x))
        (Multiset.map (fun j ↦ -(d₁ j ^ 2)) Finset.univ.val) =
        Multiset.map d₁ Finset.univ.val := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      simp [Real.sqrt_sq (hd₁_pos j).le]
    have h2 : Multiset.map (fun x : ℝ ↦ Real.sqrt (-x))
        (Multiset.map (fun j ↦ -(d₂ j ^ 2)) Finset.univ.val) =
        Multiset.map d₂ Finset.univ.val := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      simp [Real.sqrt_sq (hd₂_pos j).le]
    rw [← h1, ← h2, hmap_neg]
  exact monotone_eq_of_multiset_eq hd₁_mono hd₂_mono hmap_val

end SymplecticEigenvalueUniqueness

/-! ### 3. Symplectic Eigenvector Submatrix Extension -/

section SymplecticEigenvectorExtension

private lemma posDef_of_mulVec_injective {p q : Type*} [Fintype p]
    [Fintype q] {M : Matrix p p ℝ} (hM : M.PosDef)
    {Y : Matrix p q ℝ} (hY : Function.Injective Y.mulVec) :
    (Yᵀ * M * Y).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have hsymm : Mᵀ = M := by
      ext a b
      have hab := congr_fun (congr_fun hM.1 a) b
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using hab
    have ht : (Yᵀ * M * Y)ᵀ = Yᵀ * M * Y := by
      simp only [transpose_mul, transpose_transpose, hsymm, Matrix.mul_assoc]
    have hij := congr_fun (congr_fun ht j) i
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using hij.symm
  · have hYx : Y *ᵥ x ≠ 0 := fun h ↦ hx (hY (by simpa using h))
    have hdot : star x ⬝ᵥ (Yᵀ * M * Y) *ᵥ x = star (Y *ᵥ x) ⬝ᵥ (M *ᵥ (Y *ᵥ x)) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hdot]
    exact hM.2 hYx

private lemma exists_symplectic_extension_fin {r m : ℕ} (hrm : r ≤ m)
    {X₀ : Matrix (Fin m ⊕ Fin m) (Fin r ⊕ Fin r) ℝ}
    (hX₀ : X₀ ∈ symplecticStiefel (Fin r) (Fin m) ℝ) :
    ∃ (S₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (ι₀ : Fin r ↪ Fin m),
      S₀ ∈ Matrix.symplecticGroup (Fin m) ℝ ∧
      S₀.submatrix id (Sum.map ι₀ ι₀) = X₀ := by
  let V := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))
  let b₀ := TauCeti.stdSymplecticBasis (Fin m)
  have hω_b₀ : LinearMap.BilinForm.toMatrix b₀ ω.toBilinForm = Matrix.J (Fin m) ℝ :=
    TauCeti.toMatrix_stdSymplecticBasis
  have hω_eval (u v : V) :
      ω u v = (⇑(b₀.repr u)) ⬝ᵥ (Matrix.J (Fin m) ℝ *ᵥ ⇑(b₀.repr v)) := by
    have hu := (b₀.sum_repr u).symm
    have hv := (b₀.sum_repr v).symm
    have hbilin : ω u v = ω.toBilinForm (∑ x, b₀.repr u x • b₀ x) (∑ y, b₀.repr v y • b₀ y) := by
      conv_lhs => rw [hu, hv]
    rw [hbilin]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy : ω.toBilinForm (b₀ x) (b₀ y) = Matrix.J (Fin m) ℝ x y := by
      rw [← hω_b₀, LinearMap.BilinForm.toMatrix_apply]
    rw [hxy]
    ring
  let qX (j : Fin r) : V := b₀.repr.symm (Finsupp.equivFunOnFinite.symm fun x ↦ X₀ x (Sum.inr j))
  let pX (j : Fin r) : V := b₀.repr.symm (Finsupp.equivFunOnFinite.symm fun x ↦ X₀ x (Sum.inl j))
  have hqX_repr (j : Fin r) :
      (⇑(b₀.repr (qX j)) : Fin m ⊕ Fin m → ℝ) = fun x ↦ X₀ x (Sum.inr j) := by
    ext x; simp [qX]
  have hpX_repr (j : Fin r) :
      (⇑(b₀.repr (pX j)) : Fin m ⊕ Fin m → ℝ) = fun x ↦ X₀ x (Sum.inl j) := by
    ext x; simp [pX]
  have hX₀_J : X₀ᵀ * Matrix.J (Fin m) ℝ * X₀ = Matrix.J (Fin r) ℝ :=
    mem_symplecticStiefel_iff_J.1 hX₀
  have hω_qq (i j : Fin r) : ω (qX i) (qX j) = 0 := by
    rw [hω_eval, hqX_repr, hqX_repr]
    have h := congr_fun (congr_fun hX₀_J (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J,
      Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul] at h ⊢
    rw [add_comm] at h
    exact h
  have hω_pp (i j : Fin r) : ω (pX i) (pX j) = 0 := by
    rw [hω_eval, hpX_repr, hpX_repr]
    have h := congr_fun (congr_fun hX₀_J (Sum.inl i)) (Sum.inl j)
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J,
      Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul] at h ⊢
    rw [add_comm] at h
    exact h
  have hω_qp (i j : Fin r) : ω (qX i) (pX j) = if i = j then 1 else 0 := by
    rw [hω_eval, hqX_repr, hpX_repr]
    have h := congr_fun (congr_fun hX₀_J (Sum.inr i)) (Sum.inl j)
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J,
      Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul] at h ⊢
    rw [add_comm] at h
    split_ifs at h ⊢ <;> simp_all
  have hω_pq (i j : Fin r) : ω (pX i) (qX j) = if i = j then -1 else 0 := by
    rw [← ω.neg_eq, hω_qp j i]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact neg_zero
  let Φ : V →ₗ[ℝ] (Fin r × Fin 2 → ℝ) :=
    { toFun := fun v p ↦ if p.2 = 0 then ω (qX p.1) v else ω (pX p.1) v
      map_add' := fun u v ↦ by
        ext ⟨j, a⟩
        fin_cases a <;> simp
      map_smul' := fun c u ↦ by
        ext ⟨j, a⟩
        fin_cases a <;> simp }
  have hΦ_right_inv (y : Fin r × Fin 2 → ℝ) :
      Φ (∑ j : Fin r, (y (j, 0)) • pX j - ∑ j : Fin r, (y (j, 1)) • qX j) = y := by
    ext ⟨i, a⟩
    fin_cases a
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul, hω_qp, hω_qq]
      simp
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul, hω_pp, hω_pq]
      simp
  have hΦ_surj : Function.Surjective Φ := fun y ↦ ⟨_, hΦ_right_inv y⟩
  let Wperp : Submodule ℝ V := LinearMap.ker Φ
  have hfinrank_perp : finrank ℝ Wperp = (m - r) * 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 hΦ_surj
    rw [hrange, finrank_top] at h1
    have hV : finrank ℝ V = m + m := by
      have hb := Module.finrank_eq_card_basis b₀
      simp only [Fintype.card_sum, Fintype.card_fin] at hb
      exact hb
    have hcod : finrank ℝ (Fin r × Fin 2 → ℝ) = r * 2 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcod, hV] at h1
    change r * 2 + finrank ℝ Wperp = m + m at h1
    rw [Nat.mul_sub_right_distrib]
    omega
  let ωperp : TauCeti.SymplecticForm Wperp :=
    { toBilinForm := ω.toBilinForm.comp Wperp.subtype Wperp.subtype
      isAlt := fun ⟨v, _⟩ ↦ ω.isAlt v
      nondegenerate := by
        rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨w, hw⟩ hw0
        have h0 (v : Wperp) : ω w v.1 = 0 :=
          DFunLike.congr_fun (LinearMap.mem_ker.1 hw0) v
        apply Subtype.ext
        refine (Submodule.eq_bot_iff _).1 ω.nondegenerate.ker_eq_bot w (LinearMap.ext fun v ↦ ?_)
        let vW : V := ∑ j : Fin r, (Φ v (j, 0)) • pX j - ∑ j : Fin r, (Φ v (j, 1)) • qX j
        have hv_perp : v - vW ∈ Wperp := by
          rw [LinearMap.mem_ker, map_sub, hΦ_right_inv, sub_self]
        have hw_q (j : Fin r) : ω w (qX j) = 0 := by
          rw [← ω.neg_eq]
          have h := congr_fun (LinearMap.mem_ker.1 hw) (j, 0)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h
          linarith
        have hw_p (j : Fin r) : ω w (pX j) = 0 := by
          rw [← ω.neg_eq]
          have h := congr_fun (LinearMap.mem_ker.1 hw) (j, 1)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.reduceEq, ↓reduceIte,
            Pi.zero_apply] at h
          linarith
        have hw_vW : ω w vW = 0 := by
          simp [vW, map_sub, map_sum, map_smul, hw_p, hw_q]
        have hw_sub : ω w (v - vW) = 0 := h0 ⟨v - vW, hv_perp⟩
        have hv_eq : v = vW + (v - vW) := (add_sub_cancel vW v).symm
        have hadd := map_add (ω.toBilinForm w) vW (v - vW)
        change (ω.toBilinForm w) vW = 0 at hw_vW
        change (ω.toBilinForm w) (v - vW) = 0 at hw_sub
        rw [hv_eq]
        change (ω.toBilinForm w) (vW + (v - vW)) = 0
        rw [hadd, hw_vW, hw_sub, add_zero] }
  obtain ⟨bperp, hbperp⟩ := ωperp.exists_isDarbouxBasis_of_finrank_eq hfinrank_perp
  let esum : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrm))
  let vAll : Fin m × Fin 2 → V := fun ⟨i, a⟩ ↦
    match esum.symm i with
    | Sum.inl j => if a = 0 then qX j else pX j
    | Sum.inr j => (bperp (j, a)).1
  have hvAll_darboux : ∀ (i j : Fin m) (a b : Fin 2),
      ω (vAll (i, a)) (vAll (j, b)) =
        if i = j then (if a = b then 0 else if a = 0 then 1 else -1) else 0 := by
    intro i j a b
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rcases hi : esum.symm i with i₁ | i₂
      · simp only [vAll, hi]
        fin_cases a <;> fin_cases b
        · simp [hω_qq]
        · simp [hω_qp]
        · simp [hω_pq]
        · simp [hω_pp]
      · simp only [vAll, hi]
        fin_cases a <;> fin_cases b
        · exact hbperp.apply_fst_fst i₂ i₂
        · have h := hbperp.apply_fst_snd i₂ i₂
          simpa [ωperp] using h
        · have h := hbperp.apply_snd_fst i₂ i₂
          simpa [ωperp] using h
        · exact hbperp.apply_snd_snd i₂ i₂
    · simp only [hij, ↓reduceIte]
      have hne : esum.symm i ≠ esum.symm j := esum.symm.injective.ne hij
      rcases hi : esum.symm i with i₁ | i₂ <;> rcases hj : esum.symm j with j₁ | j₂
      · have hij₁ : i₁ ≠ j₁ := fun h ↦ hne (by simp [hi, hj, h])
        simp only [vAll, hi, hj]
        fin_cases a <;> fin_cases b <;> simp [hω_qq, hω_qp, hω_pq, hω_pp, hij₁]
      · simp only [vAll, hi, hj]
        fin_cases a
        · have hmem := (bperp (j₂, b)).2
          have h := congr_fun (LinearMap.mem_ker.1 hmem) (i₁, 0)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h
          exact h
        · have hmem := (bperp (j₂, b)).2
          have h := congr_fun (LinearMap.mem_ker.1 hmem) (i₁, 1)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.reduceEq, ↓reduceIte,
            Pi.zero_apply] at h
          exact h
      · simp only [vAll, hi, hj]
        fin_cases b
        · simp only [Fin.zero_eta, ↓reduceIte]
          change ω (bperp (i₂, a)).1 (qX j₁) = 0
          rw [← ω.neg_eq]
          have hmem := (bperp (i₂, a)).2
          have h := congr_fun (LinearMap.mem_ker.1 hmem) (j₁, 0)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h
          linarith
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]
          change ω (bperp (i₂, a)).1 (pX j₁) = 0
          rw [← ω.neg_eq]
          have hmem := (bperp (i₂, a)).2
          have h := congr_fun (LinearMap.mem_ker.1 hmem) (j₁, 1)
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.reduceEq, ↓reduceIte,
            Pi.zero_apply] at h
          linarith
      · have hij₂ : i₂ ≠ j₂ := fun h ↦ hne (by simp [hi, hj, h])
        simp only [vAll, hi, hj]
        fin_cases a <;> fin_cases b
        · exact hbperp.apply_fst_fst i₂ j₂
        · have h := hbperp.apply_fst_snd i₂ j₂
          split_ifs at h
          · exact absurd ‹i₂ = j₂› hij₂
          · exact h
        · have h := hbperp.apply_snd_fst i₂ j₂
          split_ifs at h
          · exact absurd ‹i₂ = j₂› hij₂
          · exact h
        · exact hbperp.apply_snd_snd i₂ j₂
  let dAll : Fin m ⊕ Fin m → V := fun x ↦ vAll ((TauCeti.SymplecticForm.darbouxIndexEquiv m).symm x)
  let S₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun x y ↦ b₀.repr (dAll y) x
  have hS₀_sp : S₀ ∈ Matrix.symplecticGroup (Fin m) ℝ := by
    rw [SymplecticGroup.mem_iff']
    ext (i | i) (j | j)
    · have h := hvAll_darboux i j 1 1
      rw [hω_eval] at h
      simp only [S₀, dAll, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
        Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul, ite_self,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl] at h ⊢
      rw [add_comm] at h
      exact h
    · have h := hvAll_darboux i j 1 0
      rw [hω_eval] at h
      simp only [S₀, dAll, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
        Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr, Fin.one_eq_zero_iff,
        Nat.succ_ne_self] at h ⊢
      rw [add_comm] at h
      split_ifs at h ⊢ <;> simp_all
    · have h := hvAll_darboux i j 0 1
      rw [hω_eval] at h
      simp only [S₀, dAll, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
        Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr] at h ⊢
      rw [add_comm] at h
      split_ifs at h ⊢ <;> simp_all
    · have h := hvAll_darboux i j 0 0
      rw [hω_eval] at h
      simp only [S₀, dAll, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.J, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
        Matrix.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        Fintype.sum_sum_type, ite_mul, mul_ite, neg_ite, neg_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul, mul_one, mul_neg, neg_mul, ite_self,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr] at h ⊢
      rw [add_comm] at h
      exact h
  let ι₀ : Fin r ↪ Fin m := ⟨fun j ↦ esum (Sum.inl j), fun a b hab ↦
    Sum.inl.inj (esum.injective hab)⟩
  have hι₀_coe (j : Fin r) : ι₀ j = esum (Sum.inl j) := rfl
  have hS₀_sub : S₀.submatrix id (Sum.map ι₀ ι₀) = X₀ := by
    ext x (j | j)
    · simp only [S₀, dAll, vAll, Matrix.submatrix_apply, id_eq, Sum.map_inl, Matrix.of_apply,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inl, hι₀_coe, Equiv.symm_apply_apply,
        Fin.reduceEq, ↓reduceIte, hpX_repr]
    · simp only [S₀, dAll, vAll, Matrix.submatrix_apply, id_eq, Sum.map_inr, Matrix.of_apply,
        TauCeti.SymplecticForm.darbouxIndexEquiv_symm_inr, hι₀_coe, Equiv.symm_apply_apply,
        ↓reduceIte, hqX_repr]
  exact ⟨S₀, ι₀, hS₀_sp, hS₀_sub⟩

/-- **Symplectic eigenvector submatrix extension.** Any symplectic Stiefel matrix
`X ∈ PaperLib.Matrix.symplecticStiefel k n ℝ` satisfying
`M * X = stdSymplecticJ n ℝ * X * fromBlocks 0 (-diagonal μ) (diagonal μ) 0` with `0 < μ j`
extends to a full symplectic Williamson diagonalizer `S ∈ Matrix.symplecticGroup n ℝ` of `M`. -/
theorem exists_symplecticGroup_diagonal_submatrix_eq_of_mem_symplecticStiefel
    {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M.PosDef)
    {X : Matrix (n ⊕ n) (k ⊕ k) ℝ} (hX : X ∈ symplecticStiefel k n ℝ)
    {μ : k → ℝ} (hμ_pos : ∀ j, 0 < μ j)
    (heig : M * X = stdSymplecticJ n ℝ * X *
      Matrix.fromBlocks 0 (-Matrix.diagonal μ) (Matrix.diagonal μ) 0) :
    ∃ (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) (d : n → ℝ) (ι : k ↪ n),
      S ∈ Matrix.symplecticGroup n ℝ ∧
      (∀ i, 0 < d i) ∧
      Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) ∧
      X = S.submatrix id (Sum.map ι ι) := by
  let r := Fintype.card k
  let m := Fintype.card n
  have hrm : r ≤ m := card_le_of_mem_symplecticStiefel hX
  let ek : k ≃ Fin r := Fintype.equivFin k
  let en : n ≃ Fin m := Fintype.equivFin n
  let eek : k ⊕ k ≃ Fin r ⊕ Fin r := ek.sumCongr ek
  let een : n ⊕ n ≃ Fin m ⊕ Fin m := en.sumCongr en
  let M₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := M.submatrix een.symm een.symm
  let X₀ : Matrix (Fin m ⊕ Fin m) (Fin r ⊕ Fin r) ℝ := X.submatrix een.symm eek.symm
  let μ₀ : Fin r → ℝ := μ ∘ ek.symm
  have hM₀ : M₀.PosDef := posDef_reindex hM een
  have hmul_nm (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix (n ⊕ n) (k ⊕ k) ℝ) :
      (A.submatrix een.symm een.symm) * (B.submatrix een.symm eek.symm) =
        (A * B).submatrix een.symm eek.symm := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact een.symm.sum_comp fun z ↦ A (een.symm x) z * B z (eek.symm y)
  have hmul_knn (A : Matrix (k ⊕ k) (n ⊕ n) ℝ) (B : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
      (A.submatrix eek.symm een.symm) * (B.submatrix een.symm een.symm) =
        (A * B).submatrix eek.symm een.symm := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact een.symm.sum_comp fun z ↦ A (eek.symm x) z * B z (een.symm y)
  have hmul_kn (A : Matrix (k ⊕ k) (n ⊕ n) ℝ) (B : Matrix (n ⊕ n) (k ⊕ k) ℝ) :
      (A.submatrix eek.symm een.symm) * (B.submatrix een.symm eek.symm) =
        (A * B).submatrix eek.symm eek.symm := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact een.symm.sum_comp fun z ↦ A (eek.symm x) z * B z (eek.symm y)
  have hmul_kk (A : Matrix (n ⊕ n) (k ⊕ k) ℝ) (B : Matrix (k ⊕ k) (k ⊕ k) ℝ) :
      (A.submatrix een.symm eek.symm) * (B.submatrix eek.symm eek.symm) =
        (A * B).submatrix een.symm eek.symm := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact eek.symm.sum_comp fun z ↦ A (een.symm x) z * B z (eek.symm y)
  have hJn : stdSymplecticJ (Fin m) ℝ = (stdSymplecticJ n ℝ).submatrix een.symm een.symm := by
    ext (i | i) (j | j)
    · simp [een]
    · simp [een, stdSymplecticJ_def, Matrix.one_apply, en.symm.injective.eq_iff]
    · simp only [stdSymplecticJ_inr_inl, submatrix_apply, een, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, en.symm.injective.eq_iff]
    · simp [een]
  have hJk : stdSymplecticJ (Fin r) ℝ = (stdSymplecticJ k ℝ).submatrix eek.symm eek.symm := by
    ext (i | i) (j | j)
    · simp [eek]
    · simp [eek, stdSymplecticJ_def, Matrix.one_apply, ek.symm.injective.eq_iff]
    · simp only [stdSymplecticJ_inr_inl, submatrix_apply, eek, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, ek.symm.injective.eq_iff]
    · simp [eek]
  have hX₀_sp : X₀ ∈ symplecticStiefel (Fin r) (Fin m) ℝ := by
    rw [mem_symplecticStiefel_iff] at hX ⊢
    rw [hJn, hJk, Matrix.transpose_submatrix, hmul_knn, hmul_kn, hX]
  have hX₀_eig : M₀ * X₀ = stdSymplecticJ (Fin m) ℝ * X₀ *
      Matrix.fromBlocks 0 (-Matrix.diagonal μ₀) (Matrix.diagonal μ₀) 0 := by
    have hD : Matrix.fromBlocks 0 (-Matrix.diagonal μ₀) (Matrix.diagonal μ₀) 0 =
        (Matrix.fromBlocks 0 (-Matrix.diagonal μ) (Matrix.diagonal μ) 0).submatrix
          eek.symm eek.symm := by
      ext (i | i) (j | j) <;> simp [eek, μ₀, Matrix.diagonal_apply, ek.symm.injective.eq_iff]
    rw [hJn, hD, hmul_nm, hmul_nm, hmul_kk, heig]
  obtain ⟨S₀, ι₀, hS₀_sp, hS₀_sub⟩ := exists_symplectic_extension_fin hrm hX₀_sp
  -- Extend ι₀ : Fin r ↪ Fin m to an equivalence esum : Fin r ⊕ Fin (m - r) ≃ Fin m
  let S_comp : Finset (Fin m) := Finset.univ \ Finset.univ.map ι₀
  have hS_comp_card : S_comp.card = m - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let ecomp : Fin (m - r) ≃ S_comp := (S_comp.equivFinOfCardEq hS_comp_card).symm
  let esum : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    Equiv.ofBijective (Sum.elim ι₀ (fun j ↦ (ecomp j).1))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
        rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (ι₀.injective hab)
        · exfalso
          have hmem : (ecomp b).1 ∈ S_comp := (ecomp b).2
          simp only [S_comp, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and,
            not_exists] at hmem
          exact hmem a hab
        · exfalso
          have hmem : (ecomp a).1 ∈ S_comp := (ecomp a).2
          simp only [S_comp, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and,
            not_exists] at hmem
          exact hmem b hab.symm
        · exact congrArg Sum.inr (ecomp.injective (Subtype.ext hab)), by
        simp [Nat.add_sub_of_le hrm]⟩)
  have hι₀_eq : ∀ j : Fin r, ι₀ j = esum (Sum.inl j) := fun _ ↦ rfl
  -- Complementary columns Y₀ of S₀
  let κ₀ : Fin (m - r) ↪ Fin m := ⟨fun j ↦ esum (Sum.inr j), fun a b hab ↦
    Sum.inr.inj (esum.injective hab)⟩
  let Y₀ : Matrix (Fin m ⊕ Fin m) (Fin (m - r) ⊕ Fin (m - r)) ℝ :=
    S₀.submatrix id (Sum.map κ₀ κ₀)
  have hY₀_sp : Y₀ ∈ symplecticStiefel (Fin (m - r)) (Fin m) ℝ :=
    submatrix_sumMap_mem_symplecticStiefel κ₀.injective (mem_symplecticStiefel_self_iff.2 hS₀_sp)
  have hY₀_J_X₀ : Y₀ᵀ * stdSymplecticJ (Fin m) ℝ * X₀ = 0 := by
    have hS₀_J : S₀ᵀ * stdSymplecticJ (Fin m) ℝ * S₀ = stdSymplecticJ (Fin m) ℝ :=
      mem_symplecticStiefel_iff.1 (mem_symplecticStiefel_self_iff.2 hS₀_sp)
    rw [← hS₀_sub]
    ext (a | a) (b | b)
    · have h := congr_fun (congr_fun hS₀_J (Sum.inl (κ₀ a))) (Sum.inl (ι₀ b))
      simpa [Y₀, Matrix.mul_apply, stdSymplecticJ_def] using h
    · have h := congr_fun (congr_fun hS₀_J (Sum.inl (κ₀ a))) (Sum.inr (ι₀ b))
      have hne : κ₀ a ≠ ι₀ b := fun heq ↦ by
        have h' : esum (Sum.inr a) = esum (Sum.inl b) := heq
        cases esum.injective h'
      simpa [Y₀, Matrix.mul_apply, stdSymplecticJ_def, Matrix.one_apply, hne] using h
    · have h := congr_fun (congr_fun hS₀_J (Sum.inr (κ₀ a))) (Sum.inl (ι₀ b))
      have hne : κ₀ a ≠ ι₀ b := fun heq ↦ by
        have h' : esum (Sum.inr a) = esum (Sum.inl b) := heq
        cases esum.injective h'
      simpa [Y₀, Matrix.mul_apply, stdSymplecticJ_def, Matrix.one_apply, hne] using h
    · have h := congr_fun (congr_fun hS₀_J (Sum.inr (κ₀ a))) (Sum.inr (ι₀ b))
      simpa [Y₀, Matrix.mul_apply, stdSymplecticJ_def] using h
  have hY₀_M₀_X₀ : Y₀ᵀ * M₀ * X₀ = 0 := by
    calc
      Y₀ᵀ * M₀ * X₀ = Y₀ᵀ * (M₀ * X₀) := by simp only [Matrix.mul_assoc]
      _ = (Y₀ᵀ * stdSymplecticJ (Fin m) ℝ * X₀) *
            Matrix.fromBlocks 0 (-Matrix.diagonal μ₀) (Matrix.diagonal μ₀) 0 := by
          rw [hX₀_eig]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hY₀_J_X₀, Matrix.zero_mul]
  have hX₀_M₀_X₀ : X₀ᵀ * M₀ * X₀ =
      Matrix.fromBlocks (Matrix.diagonal μ₀) 0 0 (Matrix.diagonal μ₀) := by
    calc
      X₀ᵀ * M₀ * X₀ = X₀ᵀ * (M₀ * X₀) := by simp only [Matrix.mul_assoc]
      _ = (X₀ᵀ * stdSymplecticJ (Fin m) ℝ * X₀) *
            Matrix.fromBlocks 0 (-Matrix.diagonal μ₀) (Matrix.diagonal μ₀) 0 := by
          rw [hX₀_eig]
          simp only [Matrix.mul_assoc]
      _ = stdSymplecticJ (Fin r) ℝ *
            Matrix.fromBlocks 0 (-Matrix.diagonal μ₀) (Matrix.diagonal μ₀) 0 := by
          rw [mem_symplecticStiefel_iff.1 hX₀_sp]
      _ = Matrix.fromBlocks (Matrix.diagonal μ₀) 0 0 (Matrix.diagonal μ₀) := by
          rw [stdSymplecticJ_mul_fromBlocks]
          simp
  obtain ⟨S₂, ν₂, hS₂_sp, hν₂_pos, hS₂_diag⟩ :=
    exists_symplecticGroup_diagonal_fin
      (posDef_of_mulVec_injective hM₀ (mulVec_injective_of_mem_symplecticStiefel hY₀_sp))
  -- Assemble the full symplectic matrix S₁ ∈ Sp(2m) combining X₀ and Y₀ * S₂
  let blockEmb : (Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r)) ≃ Fin m ⊕ Fin m :=
    esum.sumCongr esum
  let R₂_unperm :
      Matrix ((Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r)))
        ((Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r))) ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 S₂.toBlocks₁₁)
      (Matrix.fromBlocks 0 0 0 S₂.toBlocks₁₂)
      (Matrix.fromBlocks 0 0 0 S₂.toBlocks₂₁)
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 S₂.toBlocks₂₂)
  let R₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    R₂_unperm.submatrix blockEmb.symm blockEmb.symm
  have hR₂_sp : R₂ ∈ Matrix.symplecticGroup (Fin m) ℝ := by
    rw [← mem_symplecticStiefel_self_iff, ← S₂.fromBlocks_toBlocks,
      fromBlocks_mem_symplecticStiefel_iff] at hS₂_sp
    have hR₂_unperm :
        R₂_unperm ∈ symplecticStiefel (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) ℝ := by
      rw [fromBlocks_mem_symplecticStiefel_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hS₂_sp.1]
      · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hS₂_sp.2.1]
      · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        ext (a | a) (b | b)
        · simp [Matrix.one_apply]
        · simp
        · simp
        · have h := congr_fun (congr_fun hS₂_sp.2.2 a) b
          simpa [Matrix.one_apply] using h
    rw [mem_symplecticStiefel_iff] at hR₂_unperm
    rw [← mem_symplecticStiefel_self_iff, mem_symplecticStiefel_iff]
    have hmul_b (A B : Matrix ((Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r)))
        ((Fin r ⊕ Fin (m - r)) ⊕ (Fin r ⊕ Fin (m - r))) ℝ) :
        (A.submatrix blockEmb.symm blockEmb.symm) * (B.submatrix blockEmb.symm blockEmb.symm) =
          (A * B).submatrix blockEmb.symm blockEmb.symm := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact blockEmb.symm.sum_comp fun z ↦ A (blockEmb.symm x) z * B z (blockEmb.symm y)
    have hJb : stdSymplecticJ (Fin m) ℝ =
        (stdSymplecticJ (Fin r ⊕ Fin (m - r)) ℝ).submatrix blockEmb.symm blockEmb.symm := by
      ext (i | i) (j | j)
      · simp [blockEmb]
      · simp [blockEmb, stdSymplecticJ_def, Matrix.one_apply, esum.symm.injective.eq_iff]
      · simp only [stdSymplecticJ_inr_inl, submatrix_apply, blockEmb, Equiv.sumCongr_symm,
          Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, esum.symm.injective.eq_iff]
      · simp [blockEmb]
    rw [hJb, Matrix.transpose_submatrix, hmul_b, hmul_b, hR₂_unperm]
  let S₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := S₀ * R₂
  let ν₁ : Fin m → ℝ := fun i ↦ (Sum.elim μ₀ ν₂) (esum.symm i)
  have hS₁_sub : S₁.submatrix id (Sum.map ι₀ ι₀) = X₀ := by
    rw [← hS₀_sub]
    have hsym_inl (j : Fin r) : esum.symm (ι₀ j) = Sum.inl j :=
      esum.symm_apply_eq.2 (hι₀_eq j)
    ext x (j | j)
    · simp only [S₁, R₂, blockEmb, hsym_inl, Matrix.submatrix_apply, id_eq, Sum.map_inl,
        Matrix.mul_apply, Fintype.sum_sum_type, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
      rw [← esum.sum_comp, ← esum.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [R₂_unperm, hι₀_eq, Matrix.one_apply]
    · simp only [S₁, R₂, blockEmb, hsym_inl, Matrix.submatrix_apply, id_eq, Sum.map_inr,
        Matrix.mul_apply, Fintype.sum_sum_type, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
      rw [← esum.sum_comp, ← esum.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [R₂_unperm, hι₀_eq, Matrix.one_apply]
  have hS₁_M₀ :
      S₁ᵀ * M₀ * S₁ = Matrix.fromBlocks (Matrix.diagonal ν₁) 0 0 (Matrix.diagonal ν₁) := by
    have hM₀_symm : M₀ᵀ = M₀ := by
      ext a b
      have hab := congr_fun (congr_fun hM₀.1 a) b
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using hab
    have hX₀_M₀_Y₀ : X₀ᵀ * M₀ * Y₀ = 0 := by
      have ht : (Y₀ᵀ * M₀ * X₀)ᵀ = 0 := by rw [hY₀_M₀_X₀, transpose_zero]
      simpa only [transpose_mul, transpose_transpose, hM₀_symm, Matrix.mul_assoc] using ht
    -- Express S₁ in terms of X₀ and Y₀ * S₂
    have hS₁_col_inl (x : Fin m ⊕ Fin m) (i : Fin m) :
        S₁ x (Sum.inl i) =
          match esum.symm i with
          | Sum.inl j => X₀ x (Sum.inl j)
          | Sum.inr j => (Y₀ * S₂) x (Sum.inl j) := by
      rcases hi : esum.symm i with j | j
      · have hi' : i = ι₀ j := by rw [hι₀_eq, ← hi, esum.apply_symm_apply]
        have h := congr_fun (congr_fun hS₁_sub x) (Sum.inl j)
        simpa [hi'] using h
      · simp only [S₁, R₂, blockEmb, Y₀, κ₀, hi, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, id_eq]
        rw [← esum.sum_comp, ← esum.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [R₂_unperm, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁]
        rfl
    have hS₁_col_inr (x : Fin m ⊕ Fin m) (i : Fin m) :
        S₁ x (Sum.inr i) =
          match esum.symm i with
          | Sum.inl j => X₀ x (Sum.inr j)
          | Sum.inr j => (Y₀ * S₂) x (Sum.inr j) := by
      rcases hi : esum.symm i with j | j
      · have hi' : i = ι₀ j := by rw [hι₀_eq, ← hi, esum.apply_symm_apply]
        have h := congr_fun (congr_fun hS₁_sub x) (Sum.inr j)
        simpa [hi'] using h
      · simp only [S₁, R₂, blockEmb, Y₀, κ₀, hi, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, id_eq]
        rw [← esum.sum_comp, ← esum.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [R₂_unperm, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
        rfl
    have hYS₂_M₀_X₀ : (Y₀ * S₂)ᵀ * M₀ * X₀ = 0 := by
      calc
        (Y₀ * S₂)ᵀ * M₀ * X₀ = S₂ᵀ * (Y₀ᵀ * M₀ * X₀) := by
          simp only [transpose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hY₀_M₀_X₀, Matrix.mul_zero]
    have hX₀_M₀_YS₂ : X₀ᵀ * M₀ * (Y₀ * S₂) = 0 := by
      calc
        X₀ᵀ * M₀ * (Y₀ * S₂) = (X₀ᵀ * M₀ * Y₀) * S₂ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hX₀_M₀_Y₀, Matrix.zero_mul]
    have hYS₂_M₀_YS₂ : (Y₀ * S₂)ᵀ * M₀ * (Y₀ * S₂) =
        Matrix.fromBlocks (Matrix.diagonal ν₂) 0 0 (Matrix.diagonal ν₂) := by
      calc
        (Y₀ * S₂)ᵀ * M₀ * (Y₀ * S₂) = S₂ᵀ * (Y₀ᵀ * M₀ * Y₀) * S₂ := by
          simp only [transpose_mul, Matrix.mul_assoc]
        _ = Matrix.fromBlocks (Matrix.diagonal ν₂) 0 0 (Matrix.diagonal ν₂) := hS₂_diag
    have entry_eq {α β : Type} (A : Matrix (Fin m ⊕ Fin m) α ℝ)
        (B : Matrix (Fin m ⊕ Fin m) β ℝ) (p : α) (q : β) :
        (Aᵀ * M₀ * B) p q = (fun x ↦ A x p) ⬝ᵥ (M₀ *ᵥ (fun x ↦ B x q)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    ext (i | i) (j | j)
    · rw [entry_eq S₁ S₁]
      rcases hi : esum.symm i with i₁ | i₂ <;> rcases hj : esum.symm j with j₁ | j₂
      · have hij : (i = j) ↔ (i₁ = j₁) := by rw [← esum.symm.injective.eq_iff, hi, hj]; simp
        simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hX₀_M₀_X₀, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, ν₁, Sum.elim_inl, hij]
      · have hne : i ≠ j := fun heq ↦ by rw [heq, hj] at hi; cases hi
        simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hX₀_M₀_YS₂, Matrix.zero_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hne,
          ↓reduceIte]
      · have hne : i ≠ j := fun heq ↦ by rw [heq, hj] at hi; cases hi
        simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hYS₂_M₀_X₀, Matrix.zero_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, hne,
          ↓reduceIte]
      · have hij : (i = j) ↔ (i₂ = j₂) := by rw [← esum.symm.injective.eq_iff, hi, hj]; simp
        simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hYS₂_M₀_YS₂, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, ν₁, Sum.elim_inr, hij]
    · rw [entry_eq S₁ S₁]
      rcases hi : esum.symm i with i₁ | i₂ <;> rcases hj : esum.symm j with j₁ | j₂
      · simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hX₀_M₀_X₀, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hX₀_M₀_YS₂, Matrix.zero_apply, Matrix.fromBlocks_apply₁₂]
      · simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hYS₂_M₀_X₀, Matrix.zero_apply, Matrix.fromBlocks_apply₁₂]
      · simp only [funext (hS₁_col_inl · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hYS₂_M₀_YS₂, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [entry_eq S₁ S₁]
      rcases hi : esum.symm i with i₁ | i₂ <;> rcases hj : esum.symm j with j₁ | j₂
      · simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hX₀_M₀_X₀, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hX₀_M₀_YS₂, Matrix.zero_apply, Matrix.fromBlocks_apply₂₁]
      · simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hYS₂_M₀_X₀, Matrix.zero_apply, Matrix.fromBlocks_apply₂₁]
      · simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inl · j), hi, hj, ← entry_eq,
          hYS₂_M₀_YS₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [entry_eq S₁ S₁]
      rcases hi : esum.symm i with i₁ | i₂ <;> rcases hj : esum.symm j with j₁ | j₂
      · have hij : (i = j) ↔ (i₁ = j₁) := by rw [← esum.symm.injective.eq_iff, hi, hj]; simp
        simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hX₀_M₀_X₀, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, ν₁, Sum.elim_inl, hij]
      · have hne : i ≠ j := fun heq ↦ by rw [heq, hj] at hi; cases hi
        simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hX₀_M₀_YS₂, Matrix.zero_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hne,
          ↓reduceIte]
      · have hne : i ≠ j := fun heq ↦ by rw [heq, hj] at hi; cases hi
        simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hYS₂_M₀_X₀, Matrix.zero_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, hne,
          ↓reduceIte]
      · have hij : (i = j) ↔ (i₂ = j₂) := by rw [← esum.symm.injective.eq_iff, hi, hj]; simp
        simp only [funext (hS₁_col_inr · i), funext (hS₁_col_inr · j), hi, hj, ← entry_eq,
          hYS₂_M₀_YS₂, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, ν₁, Sum.elim_inr, hij]
  -- Pull back S₁, ν₁, ι₀ along ek and en
  let S : Matrix (n ⊕ n) (n ⊕ n) ℝ := S₁.submatrix een een
  let d : n → ℝ := ν₁ ∘ en
  let ι : k ↪ n := ek.toEmbedding.trans (ι₀.trans en.symm.toEmbedding)
  have hmul_sub (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) :
      (A.submatrix een een) * (B.submatrix een een) = (A * B).submatrix een een := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact een.sum_comp fun z ↦ A (een x) z * B z (een y)
  have hS_sp : S ∈ Matrix.symplecticGroup n ℝ := by
    have hS₁_sp := Submonoid.mul_mem _ hS₀_sp hR₂_sp
    rw [← mem_symplecticStiefel_self_iff, mem_symplecticStiefel_iff] at hS₁_sp ⊢
    have hJn' : stdSymplecticJ n ℝ = (stdSymplecticJ (Fin m) ℝ).submatrix een een := by
      ext (i | i) (j | j)
      · simp [een]
      · simp [een, stdSymplecticJ_def, Matrix.one_apply, en.injective.eq_iff]
      · simp only [stdSymplecticJ_inr_inl, submatrix_apply, een, Equiv.sumCongr_apply,
          Sum.map_inr, Sum.map_inl, en.injective.eq_iff]
      · simp [een]
    rw [hJn', Matrix.transpose_submatrix, hmul_sub, hmul_sub, hS₁_sp]
  have hS_M : Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
    have hM_eq : M = M₀.submatrix een een := by
      ext x y
      simp [M₀, een]
    rw [hM_eq, Matrix.transpose_submatrix, hmul_sub, hmul_sub, hS₁_M₀]
    ext (i | i) (j | j)
    · simp only [een, d, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, Function.comp_apply,
        en.injective.eq_iff]
    · simp only [een, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp only [een, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp only [een, d, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Function.comp_apply,
        en.injective.eq_iff]
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    simp only [d, Function.comp_apply, ν₁]
    rcases esum.symm (en i) with j | j
    · exact hμ_pos (ek.symm j)
    · exact hν₂_pos j
  have hS_sub : X = S.submatrix id (Sum.map ι ι) := by
    have hX_eq : X = X₀.submatrix een eek := by
      ext x y
      simp [X₀, een, eek]
    rw [hX_eq, ← hS₁_sub]
    ext (i | i) (j | j) <;> simp [S, een, eek, ι]
  exact ⟨S, d, ι, hS_sp, hd_pos, hS_M, hS_sub⟩

end SymplecticEigenvectorExtension

end PaperLib.Matrix
