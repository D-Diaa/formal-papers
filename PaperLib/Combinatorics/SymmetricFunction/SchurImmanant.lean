/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic

/-!
# Schur's Immanant Inequality and the Okounkov--Olshanski Immanant Expansion

This module builds on the canonical Specht-character matrix immanant `Matrix.spechtImmanant` and
central Specht idempotents `TauCeti.spechtCentralIdempotent` from
`PaperLib.RepresentationTheory.SymmetricGroup.Immanant` to establish:

1. Conjugate-transpose, ring-homomorphism functoriality, and Hermitian reality properties of
   `Matrix.spechtImmanant`.
2. The symmetric-group character convolution identity and Schur's immanant inequality for complex
   Hermitian and real symmetric positive semidefinite matrices.
3. The Okounkov--Olshanski immanant expansion of Schur polynomials over diagonal, diagonalizable,
   and Hermitian matrices.
4. Local Schur positivity from principal positive semidefiniteness of submatrices of size at
   most $m$.

## Main declarations

* `Matrix.spechtImmanant_conjTranspose`, `Matrix.spechtImmanant_im_eq_zero_of_isHermitian`,
  `Matrix.spechtImmanant_im_eq_zero_of_posSemidef`, `Matrix.spechtImmanant_map`: star-ring,
  Hermitian-reality, and ring-homomorphism API for `Matrix.spechtImmanant`.
* `TauCeti.sum_spechtChar_convolution`: the character convolution identity
  $\sum_{\sigma \in S_m} \chi^\mu(\sigma)\chi^\mu(\rho\sigma) =
  \frac{m!}{\chi^\mu(1)}\chi^\mu(\rho)$.
* `Matrix.spechtImmanant_re_ge_spechtChar_one_mul_det_of_posSemidef`,
  `Matrix.spechtImmanant_re_nonneg_of_posSemidef`,
  `Matrix.spechtImmanant_ge_spechtChar_one_mul_det_of_posSemidef`,
  `Matrix.spechtImmanant_nonneg_of_posSemidef`: Schur's immanant inequality for complex Hermitian
  and real symmetric positive semidefinite matrices.
* `TauCeti.sum_prod_conj_eq`, `TauCeti.sum_prod_diagonal_eq_eval_psumPart`,
  `TauCeti.sum_spechtImmanant_submatrix_diagonal`, `TauCeti.sum_spechtImmanant_submatrix_conj`,
  `TauCeti.sum_spechtImmanant_submatrix_of_isHermitian`,
  `TauCeti.sum_spechtImmanant_submatrix_of_isHermitian_real`: the Okounkov--Olshanski immanant
  expansion of Schur polynomials.
* `TauCeti.eval_schurPoly_nonneg_of_principal_posSemidef_complex`,
  `TauCeti.eval_schurPoly_nonneg_of_principal_posSemidef`,
  `TauCeti.eval_schurPoly_nonneg_of_conj_diagonal_principal_posSemidef`: local Schur positivity
  from principal positive semidefiniteness of submatrices of size at most $m$.
* `TauCeti.schurImmanant_witness_fin2`: concrete positive semidefinite $2 \times 2$ witness
  verifying Schur's immanant inequality and strict positivity.
-/

public section

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

/-! ### Additional API for `Matrix.spechtImmanant` -/

namespace Matrix

section SpechtImmanantExtra

variable {R : Type*} [CommRing R]

/-- Row-indexed sum expansion of `Matrix.spechtImmanant`:
$\mathrm{Imm}^\mu(A) = \sum_{\sigma \in S_m} \chi^\mu(\sigma) \prod_i A_{i, \sigma(i)}$. -/
private theorem spechtImmanant_eq_sum_row {m : ℕ} (μ : m.Partition)
    (A : Matrix (Fin m) (Fin m) R) :
    Matrix.spechtImmanant μ A =
      ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : R) * ∏ i : Fin m, A i (σ i) := by
  rw [← Matrix.spechtImmanant_transpose, Matrix.spechtImmanant_eq_sum]
  rfl

/-- Conjugate-transpose identity for `Matrix.spechtImmanant` over any commutative star ring:
$\mathrm{Imm}^\mu(A^*) = \mathrm{star}(\mathrm{Imm}^\mu(A))$. -/
@[simp, grind =]
theorem spechtImmanant_conjTranspose [StarRing R] {m : ℕ} (μ : m.Partition)
    (A : Matrix (Fin m) (Fin m) R) :
    Matrix.spechtImmanant μ Aᴴ = star (Matrix.spechtImmanant μ A) := by
  rw [← Matrix.spechtImmanant_transpose μ A, Matrix.spechtImmanant_eq_sum,
    Matrix.spechtImmanant_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [star_mul', star_prod, star_intCast]
  rfl

/-- The Specht immanant of a complex Hermitian matrix has zero imaginary part. -/
theorem spechtImmanant_im_eq_zero_of_isHermitian {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    (Matrix.spechtImmanant μ A).im = 0 := by
  have hstar : star (Matrix.spechtImmanant μ A) = Matrix.spechtImmanant μ A := by
    rw [← Matrix.spechtImmanant_conjTranspose, hA.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The Specht immanant of a complex positive semidefinite matrix has zero imaginary part. -/
theorem spechtImmanant_im_eq_zero_of_posSemidef {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    (Matrix.spechtImmanant μ A).im = 0 :=
  Matrix.spechtImmanant_im_eq_zero_of_isHermitian μ hA.isHermitian

/-- Functoriality of `Matrix.spechtImmanant` under commutative ring homomorphisms. -/
@[simp, grind =]
theorem spechtImmanant_map {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} (μ : m.Partition)
    (A : Matrix (Fin m) (Fin m) R) :
    Matrix.spechtImmanant μ (A.map f) = f (Matrix.spechtImmanant μ A) := by
  simp only [Matrix.spechtImmanant_eq_sum, map_sum, map_mul, map_intCast, map_prod,
    Matrix.map_apply]

end SpechtImmanantExtra

end Matrix

/-! ### Character Convolution and Upper-Triangular Factorization -/

namespace TauCeti

/-- Character convolution identity on $S_m$ over $\mathbb{C}$:
$\sum_{\sigma \in S_m} \chi^\mu(\sigma) \chi^\mu(\rho \sigma) =
\frac{m!}{\chi^\mu(1)} \chi^\mu(\rho)$. -/
theorem sum_spechtChar_convolution {m : ℕ} (μ : m.Partition) (ρ : Equiv.Perm (Fin m)) :
    ∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * (spechtChar μ (ρ * σ) : ℂ) =
      ((m.factorial : ℂ) / (spechtChar μ 1 : ℂ)) * (spechtChar μ ρ : ℂ) := by
  have hidem := congrArg (fun x ↦ x.coeff ρ) (isIdempotentElem_spechtCentralIdempotent ℂ μ)
  set c : ℂ := ((spechtChar μ 1 : ℂ) / (m.factorial : ℂ))
  have hc_eq : algebraMap ℚ ℂ
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (m.factorial : ℚ)) = c := by
    simp [c, spechtChar_one]
  have hmul_coeff : (spechtCentralIdempotent ℂ μ * spechtCentralIdempotent ℂ μ).coeff ρ =
      c * c * ∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * (spechtChar μ (ρ * σ) : ℂ) := by
    rw [spechtCentralIdempotent_def, hc_eq, smul_mul_smul_comm,
      MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_single, smul_eq_mul]
    have hinner : ∀ σ : Equiv.Perm (Fin m),
        ∑ τ : Equiv.Perm (Fin m),
          (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) * Finsupp.single (σ * τ) (1 : ℂ) ρ =
        (spechtChar μ σ : ℂ) * (spechtChar μ (σ⁻¹ * ρ) : ℂ) := fun σ ↦ by
      rw [Finset.sum_eq_single (σ⁻¹ * ρ)]
      · simp
      · intro τ _ hτ
        have hne : σ * τ ≠ ρ := fun h ↦ hτ (eq_inv_mul_of_mul_eq h)
        simp [hne]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
      (fun σ ↦ (spechtChar μ σ : ℂ) * (spechtChar μ (σ⁻¹ * ρ) : ℂ))).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (spechtChar μ σ⁻¹ : ℂ) * (spechtChar μ (σ⁻¹⁻¹ * ρ) : ℂ) = _
    rw [spechtChar_inv, inv_inv]
    have hconj : spechtChar μ (σ * ρ) = spechtChar μ (ρ * σ) := by
      simpa [mul_assoc] using (spechtChar_conj μ (σ * ρ) ρ).symm
    rw [hconj]
  rw [hmul_coeff, spechtCentralIdempotent_coeff, hc_eq] at hidem
  have hc_ne : c ≠ 0 := by
    have hdeg : (spechtChar μ 1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne'
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    exact div_ne_zero hdeg hfac
  have hcancel : c * ∑ σ : Equiv.Perm (Fin m),
      (spechtChar μ σ : ℂ) * (spechtChar μ (ρ * σ) : ℂ) = (spechtChar μ ρ : ℂ) := by
    apply mul_left_cancel₀ hc_ne
    simpa [mul_assoc] using hidem
  have hdeg : (spechtChar μ 1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne'
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  calc
    ∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * (spechtChar μ (ρ * σ) : ℂ)
        = c⁻¹ * (c * ∑ σ : Equiv.Perm (Fin m),
            (spechtChar μ σ : ℂ) * (spechtChar μ (ρ * σ) : ℂ)) := by
          rw [inv_mul_cancel_left₀ hc_ne]
    _ = c⁻¹ * (spechtChar μ ρ : ℂ) := by rw [hcancel]
    _ = ((m.factorial : ℂ) / (spechtChar μ 1 : ℂ)) * (spechtChar μ ρ : ℂ) := by
          simp [c, inv_div]

/-- Spectral square-root factorization $A = B^* B$ for any positive semidefinite matrix over
`RCLike 𝕜`. -/
private theorem exists_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef) :
    ∃ B : Matrix (Fin m) (Fin m) 𝕜, Bᴴ * B = A := by
  let U : Matrix (Fin m) (Fin m) 𝕜 := hA.isHermitian.eigenvectorUnitary
  let d : Fin m → 𝕜 := fun k ↦ RCLike.ofReal (Real.sqrt (hA.isHermitian.eigenvalues k))
  refine ⟨Matrix.diagonal d * Uᴴ, ?_⟩
  have hdiag : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    simp [d, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg k)]
  calc
    (Matrix.diagonal d * Uᴴ)ᴴ * (Matrix.diagonal d * Uᴴ)
        = U * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) * Uᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by rw [hdiag]
    _ = A := by
          conv_rhs => rw [hA.isHermitian.spectral_theorem]
          simp [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]

/-- Every complex positive semidefinite matrix admits an upper-triangular Gram factorization
$A = R^* R$ with $R_{i, j} = 0$ for $j < i$. -/
private theorem exists_upperTriangular_conjTranspose_mul_self {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix (Fin m) (Fin m) ℂ, R.IsUpperTriangular ∧ Rᴴ * R = A := by
  obtain ⟨B, hB⟩ := exists_conjTranspose_mul_self hA
  let v : Fin m → EuclideanSpace ℂ (Fin m) := fun j ↦ WithLp.toLp 2 (fun k ↦ B k j)
  have hinner_v : ∀ a b : Fin m, ⟪v a, v b⟫_ℂ = A a b := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← hB, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [v, Matrix.conjTranspose_apply, mul_comm]
  set u : Fin m → EuclideanSpace ℂ (Fin m) := InnerProductSpace.gramSchmidt ℂ v
  let e : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun i ↦ if u i = 0 then 0 else ((‖u i‖ : ℂ)⁻¹) • u i
  let R : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j ↦ if j < i then 0 else if i = j then (‖u i‖ : ℂ) else ⟪e i, v j⟫_ℂ
  have hR_upper : R.IsUpperTriangular := fun i j hji ↦ by
    dsimp only [id_eq] at hji
    simp [R, hji]
  have hR_zero_of_u : ∀ i j : Fin m, u i = 0 → R i j = 0 := fun i j hui ↦ by
    simp only [R, Matrix.of_apply]
    split_ifs
    · rfl
    · simp [hui]
    · simp [e, hui]
  have hv_eq : ∀ j : Fin m, v j = ∑ i : Fin m, R i j • e i := fun j ↦ by
    have hgs := InnerProductSpace.gramSchmidt_def'' ℂ v j
    change v j = u j + ∑ i ∈ Finset.Iio j, (⟪u i, v j⟫_ℂ / (‖u i‖ : ℂ) ^ 2) • u i at hgs
    rw [hgs]
    have hsplit : ∑ i : Fin m, R i j • e i =
        R j j • e j + ∑ i ∈ Finset.Iio j, R i j • e i := by
      have hsub : ∀ i ∈ Finset.univ, i ∉ insert j (Finset.Iio j) → R i j • e i = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_Iio, not_or, not_lt] at hi
        simp [R, lt_of_le_of_ne hi.2 (Ne.symm hi.1)]
      rw [← Finset.sum_subset (Finset.subset_univ (insert j (Finset.Iio j))) hsub,
        Finset.sum_insert (by simp)]
    rw [hsplit]
    congr 1
    · simp only [R, Matrix.of_apply, lt_irrefl, ↓reduceIte, e]
      by_cases huj : u j = 0
      · simp [huj]
      · have hnorm : (‖u j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huj)
        rw [ite_eq_right huj, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_Iio.mp hi
      simp only [R, Matrix.of_apply, not_lt.mpr hij.le, hij.ne, ↓reduceIte, e]
      by_cases hui : u i = 0
      · simp [hui]
      · rw [ite_eq_right hui, inner_smul_left, RCLike.conj_inv, Complex.conj_ofReal, smul_smul]
        congr 1
        ring
  have he_ortho : ∀ i k : Fin m, i ≠ k → ⟪e i, e k⟫_ℂ = 0 := fun i k hik ↦ by
    simp only [e]
    split_ifs <;>
      simp [inner_smul_left, inner_smul_right, u, InnerProductSpace.gramSchmidt_orthogonal ℂ v hik]
  have he_self : ∀ i : Fin m, u i ≠ 0 → ⟪e i, e i⟫_ℂ = 1 := fun i hui ↦ by
    have hnorm : (‖u i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hui)
    simp only [e, ite_eq_right hui]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_inv, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    field_simp
    rfl
  refine ⟨R, hR_upper, ?_⟩
  ext a b
  rw [← hinner_v a b, hv_eq a, hv_eq b, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.conjTranspose_apply]
    by_cases hui : u i = 0
    · simp [hR_zero_of_u i a hui]
    · rw [he_self i hui, mul_one, RCLike.star_def, mul_comm]
  · intro k _ hki
    rw [he_ortho i k (Ne.symm hki), mul_zero, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- A permutation of `Fin m` with $\rho(i) \le i$ for all $i$ is the identity. -/
private theorem perm_eq_one_of_forall_le {m : ℕ} {ρ : Equiv.Perm (Fin m)}
    (h : ∀ i : Fin m, ρ i ≤ i) : ρ = 1 := by
  have hsum : ∑ i : Fin m, (ρ i).val = ∑ i : Fin m, i.val :=
    Equiv.sum_comp ρ (fun i : Fin m ↦ i.val)
  have heq := (Finset.sum_eq_sum_iff_of_le
    (f := fun i : Fin m ↦ (ρ i).val) (g := fun i : Fin m ↦ i.val)
    (fun i _ ↦ h i)).mp hsum
  exact Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i))

/-- Core norm-square identity for the symmetrized tensor vector of a Gram factorization $A = B^* B$:
$\sum_{\alpha} |e_\mu(w)(\alpha)|^2 = \frac{m!}{\chi^\mu(1)} \mathrm{Imm}^\mu(B^* B)$. -/
private theorem sum_normSq_symmetrized_eq {m : ℕ} (μ : m.Partition)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    let w : (Fin m → Fin m) → ℂ := fun α ↦ ∏ i : Fin m, B (α i) i
    let eμw : (Fin m → Fin m) → ℂ :=
      fun α ↦ ∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * w (α ∘ σ)
    ∑ α : Fin m → Fin m, star (eμw α) * eμw α =
      ((m.factorial : ℂ) / (spechtChar μ 1 : ℂ)) * Matrix.spechtImmanant μ (Bᴴ * B) := by
  intro w eμw
  have hinner : ∀ σ τ : Equiv.Perm (Fin m),
      ∑ α : Fin m → Fin m, star (w (α ∘ ⇑σ)) * w (α ∘ ⇑τ) =
        ∏ j : Fin m, (Bᴴ * B) j ((σ⁻¹ * τ)⁻¹ j) := fun σ τ ↦ by
    let eσ : (Fin m → Fin m) ≃ (Fin m → Fin m) :=
      { toFun := fun α ↦ α ∘ ⇑σ
        invFun := fun α ↦ α ∘ ⇑(σ⁻¹)
        left_inv := fun α ↦ by ext i; simp
        right_inv := fun α ↦ by ext i; simp }
    have hreidx : ∑ α : Fin m → Fin m, star (w (α ∘ ⇑σ)) * w (α ∘ ⇑τ) =
        ∑ α : Fin m → Fin m, star (w α) * w (α ∘ ⇑(σ⁻¹ * τ)) := by
      refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans
        (Equiv.sum_comp eσ (fun α ↦ star (w α) * w (α ∘ ⇑(σ⁻¹ * τ))))
      congr 2
      ext i
      simp [eσ]
    rw [hreidx]
    set ρ : Equiv.Perm (Fin m) := σ⁻¹ * τ
    have hterm : ∀ α : Fin m → Fin m,
        star (w α) * w (α ∘ ⇑ρ) = ∏ j : Fin m, (star (B (α j) j) * B (α j) (ρ⁻¹ j)) := fun α ↦ by
      simp only [w, star_prod, Function.comp_apply]
      have hprod : ∏ i : Fin m, B (α (ρ i)) i = ∏ j : Fin m, B (α j) (ρ⁻¹ j) :=
        (Finset.prod_congr rfl fun i _ ↦ by simp).trans
          (Equiv.prod_comp ρ (fun j ↦ B (α j) (ρ⁻¹ j)))
      rw [hprod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun j k ↦ star (B k j) * B k (ρ⁻¹ j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_apply]
  have hexpand : ∑ α : Fin m → Fin m, star (eμw α) * eμw α =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) *
          (∑ α : Fin m → Fin m, star (w (α ∘ ⇑σ)) * w (α ∘ ⇑τ)) := by
    calc
      ∑ α : Fin m → Fin m, star (eμw α) * eμw α
          = ∑ α : Fin m → Fin m,
              (∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * star (w (α ∘ ⇑σ))) *
              (∑ τ : Equiv.Perm (Fin m), (spechtChar μ τ : ℂ) * w (α ∘ ⇑τ)) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            congr 1
            simp only [eμw, star_sum, star_mul', RCLike.star_def, map_intCast]
      _ = ∑ α : Fin m → Fin m, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) * (star (w (α ∘ ⇑σ)) * w (α ∘ ⇑τ)) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ ↦ by ring
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            ∑ α : Fin m → Fin m,
              (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) * (star (w (α ∘ ⇑σ)) * w (α ∘ ⇑τ)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
      _ = _ := by
            exact Finset.sum_congr rfl fun σ _ ↦
              Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.mul_sum]
  rw [hexpand]
  simp_rw [hinner]
  have hshift : ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) *
          ∏ j : Fin m, (Bᴴ * B) j ((σ⁻¹ * τ)⁻¹ j) =
      ∑ ρ : Equiv.Perm (Fin m),
        (∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * (spechtChar μ (σ * ρ) : ℂ)) *
          ∏ j : Fin m, (Bᴴ * B) j (ρ⁻¹ j) := by
    have h1 : ∀ σ : Equiv.Perm (Fin m),
        ∑ τ : Equiv.Perm (Fin m),
          (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) *
            ∏ j : Fin m, (Bᴴ * B) j ((σ⁻¹ * τ)⁻¹ j) =
        ∑ ρ : Equiv.Perm (Fin m),
          (spechtChar μ σ : ℂ) * (spechtChar μ (σ * ρ) : ℂ) *
            ∏ j : Fin m, (Bᴴ * B) j (ρ⁻¹ j) := fun σ ↦
      (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ ↦ (spechtChar μ σ : ℂ) * (spechtChar μ τ : ℂ) *
        ∏ j : Fin m, (Bᴴ * B) j ((σ⁻¹ * τ)⁻¹ j))).symm.trans
        (Finset.sum_congr rfl fun ρ _ ↦ by simp)
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [Finset.sum_mul]
  rw [hshift]
  have hconv : ∀ ρ : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin m), (spechtChar μ σ : ℂ) * (spechtChar μ (σ * ρ) : ℂ) =
        ((m.factorial : ℂ) / (spechtChar μ 1 : ℂ)) * (spechtChar μ ρ⁻¹ : ℂ) := fun ρ ↦ by
    have hconj : ∀ σ : Equiv.Perm (Fin m), spechtChar μ (σ * ρ) = spechtChar μ (ρ * σ) := fun σ ↦
      by simpa [mul_assoc] using (spechtChar_conj μ (σ * ρ) ρ).symm
    simp_rw [hconj]
    rw [sum_spechtChar_convolution, spechtChar_inv]
  simp_rw [hconv, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Matrix.spechtImmanant_eq_sum_row]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
    (fun ρ ↦ (spechtChar μ ρ : ℂ) * ∏ j : Fin m, (Bᴴ * B) j (ρ j))

/-- Lifting a real positive semidefinite matrix to $\mathbb{C}$ preserves positive
semidefiniteness. -/
private theorem posSemidef_map_ofReal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B, hB⟩ := exists_conjTranspose_mul_self hA
  have hmap : A.map Complex.ofRealHom =
      (B.map Complex.ofRealHom)ᴴ * (B.map Complex.ofRealHom) := by
    rw [← hB, Matrix.map_mul]
    congr 1
    ext i j
    simp
  rw [hmap]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end TauCeti

/-! ### Schur's Immanant Inequality -/

namespace Matrix

/-- Schur's immanant inequality for complex positive semidefinite matrices:
$\chi^\mu(1) \mathrm{Re}(\det A) \le \mathrm{Re}(\mathrm{Imm}^\mu(A))$. -/
theorem spechtImmanant_re_ge_spechtChar_one_mul_det_of_posSemidef {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    (TauCeti.spechtChar μ 1 : ℝ) * A.det.re ≤ (Matrix.spechtImmanant μ A).re := by
  obtain ⟨R, hR_upper, hR⟩ := TauCeti.exists_upperTriangular_conjTranspose_mul_self hA
  let w : (Fin m → Fin m) → ℂ := fun α ↦ ∏ i : Fin m, R (α i) i
  let eμw : (Fin m → Fin m) → ℂ :=
    fun α ↦ ∑ σ : Equiv.Perm (Fin m), (TauCeti.spechtChar μ σ : ℂ) * w (α ∘ ⇑σ)
  have hsum := TauCeti.sum_normSq_symmetrized_eq μ R
  dsimp only at hsum
  rw [hR] at hsum
  have hw_perm : ∀ τ : Equiv.Perm (Fin m), τ ≠ 1 → w ⇑τ = 0 := fun τ hτ ↦ by
    by_contra hne
    have hle : ∀ i : Fin m, τ i ≤ i := fun i ↦ by
      by_contra hgt
      push Not at hgt
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hR_upper hgt))
    exact hτ (TauCeti.perm_eq_one_of_forall_le hle)
  have heμw_perm : ∀ ρ : Equiv.Perm (Fin m),
      eμw ⇑ρ = (TauCeti.spechtChar μ ρ : ℂ) * R.det := fun ρ ↦ by
    simp only [eμw]
    rw [Finset.sum_eq_single ρ⁻¹]
    · rw [TauCeti.spechtChar_inv]
      congr 1
      have hcomp : (⇑ρ : Fin m → Fin m) ∘ ⇑(ρ⁻¹) = id := by ext i; simp
      rw [hcomp, Matrix.det_of_isUpperTriangular hR_upper]
      rfl
    · intro σ _ hσ
      have hne : ρ * σ ≠ 1 := fun h1 ↦ hσ (eq_inv_of_mul_eq_one_right h1)
      have hcomp : (⇑ρ : Fin m → Fin m) ∘ ⇑σ = ⇑(ρ * σ) := rfl
      rw [hcomp, hw_perm (ρ * σ) hne, mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ρ⁻¹))
  have hdetA : (starRingEnd ℂ) R.det * R.det = A.det := by
    rw [← hR, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def]
  have hterm_nonneg : ∀ α : Fin m → Fin m, 0 ≤ (star (eμw α) * eμw α).re := fun α ↦ by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  let emb : Equiv.Perm (Fin m) ↪ (Fin m → Fin m) :=
    ⟨DFunLike.coe, DFunLike.coe_injective⟩
  have hle_sum : ∑ ρ : Equiv.Perm (Fin m), (star (eμw ⇑ρ) * eμw ⇑ρ).re ≤
      ∑ α : Fin m → Fin m, (star (eμw α) * eμw α).re := by
    have hmap : ∑ ρ : Equiv.Perm (Fin m), (star (eμw ⇑ρ) * eμw ⇑ρ).re =
        ∑ α ∈ Finset.univ.map emb, (star (eμw α) * eμw α).re := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun α _ _ ↦ hterm_nonneg α)
  have hlhs : ∑ ρ : Equiv.Perm (Fin m), (star (eμw ⇑ρ) * eμw ⇑ρ).re =
      (m.factorial : ℝ) * A.det.re := by
    have hterm : ∀ ρ : Equiv.Perm (Fin m),
        (star (eμw ⇑ρ) * eμw ⇑ρ).re =
          ((TauCeti.spechtChar μ ρ : ℝ) * (TauCeti.spechtChar μ ρ : ℝ)) * A.det.re := fun ρ ↦ by
      rw [heμw_perm ρ, star_mul', RCLike.star_def, map_intCast]
      have hmul : (TauCeti.spechtChar μ ρ : ℂ) * (starRingEnd ℂ) R.det *
          ((TauCeti.spechtChar μ ρ : ℂ) * R.det) =
          (((TauCeti.spechtChar μ ρ : ℝ) * (TauCeti.spechtChar μ ρ : ℝ) : ℝ) : ℂ) * A.det := by
        rw [← hdetA]
        push_cast
        ring
      rw [hmul, Complex.re_ofReal_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hsq := congrArg (Int.cast : ℤ → ℝ) (TauCeti.sum_mul_spechtChar μ μ)
    rw [ite_eq_left rfl] at hsq
    push_cast at hsq
    exact hsq
  have hrhs : ∑ α : Fin m → Fin m, (star (eμw α) * eμw α).re =
      ((m.factorial : ℝ) / (TauCeti.spechtChar μ 1 : ℝ)) * (Matrix.spechtImmanant μ A).re := by
    rw [← Complex.re_sum, hsum]
    have hreal : ((m.factorial : ℂ) / (TauCeti.spechtChar μ 1 : ℂ)) =
        (((m.factorial : ℝ) / (TauCeti.spechtChar μ 1 : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hreal, Complex.re_ofReal_mul]
  rw [hlhs, hrhs] at hle_sum
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdeg_pos : (0 : ℝ) < (TauCeti.spechtChar μ 1 : ℝ) :=
    Int.cast_pos.mpr (TauCeti.spechtChar_one_pos μ)
  have h1 : A.det.re ≤ (Matrix.spechtImmanant μ A).re / (TauCeti.spechtChar μ 1 : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc] at hle_sum
    exact le_of_mul_le_mul_left hle_sum hfac_pos
  have h2 := (le_div_iff₀ hdeg_pos).mp h1
  linarith

/-- Nonnegativity of the real part of the Specht immanant of a complex positive semidefinite
matrix. -/
theorem spechtImmanant_re_nonneg_of_posSemidef {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    0 ≤ (Matrix.spechtImmanant μ A).re := by
  have hdet_nonneg : 0 ≤ A.det.re := (Complex.nonneg_iff.mp hA.det_nonneg).1
  have hdeg_nonneg : (0 : ℝ) ≤ (TauCeti.spechtChar μ 1 : ℝ) := by
    exact_mod_cast (TauCeti.spechtChar_one_pos μ).le
  exact le_trans (mul_nonneg hdeg_nonneg hdet_nonneg)
    (Matrix.spechtImmanant_re_ge_spechtChar_one_mul_det_of_posSemidef μ hA)

/-- Schur's immanant inequality for real symmetric positive semidefinite matrices:
$\chi^\mu(1) \det A \le \mathrm{Imm}^\mu(A)$. -/
theorem spechtImmanant_ge_spechtChar_one_mul_det_of_posSemidef {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    (TauCeti.spechtChar μ 1 : ℝ) * A.det ≤ Matrix.spechtImmanant μ A := by
  have h := Matrix.spechtImmanant_re_ge_spechtChar_one_mul_det_of_posSemidef μ
    (TauCeti.posSemidef_map_ofReal hA)
  have himm : (Matrix.spechtImmanant μ (A.map Complex.ofRealHom)).re =
      Matrix.spechtImmanant μ A := by
    rw [Matrix.spechtImmanant_map]
    exact Complex.ofReal_re _
  have hdet : (A.map Complex.ofRealHom).det.re = A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Complex.ofReal_re _
  rwa [himm, hdet] at h

/-- Nonnegativity of the Specht immanant of a real symmetric positive semidefinite matrix. -/
theorem spechtImmanant_nonneg_of_posSemidef {m : ℕ} (μ : m.Partition)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    0 ≤ Matrix.spechtImmanant μ A := by
  have hdeg_nonneg : (0 : ℝ) ≤ (TauCeti.spechtChar μ 1 : ℝ) := by
    exact_mod_cast (TauCeti.spechtChar_one_pos μ).le
  exact le_trans (mul_nonneg hdeg_nonneg hA.det_nonneg)
    (Matrix.spechtImmanant_ge_spechtChar_one_mul_det_of_posSemidef μ hA)

end Matrix

/-! ### Okounkov--Olshanski Immanant Expansion of Schur Polynomials -/

namespace TauCeti

section OkounkovOlshanski

/-- Cyclicity of permutation-indexed matrix product traces:
$\sum_I \prod_a (AB)_{I(a), I(\sigma(a))} = \sum_I \prod_a (BA)_{I(a), I(\sigma(a))}$. -/
private theorem sum_prod_mul_comm {R : Type*} [CommRing R] {N m : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (σ : Equiv.Perm (Fin m)) :
    ∑ I : Fin m → Fin N, ∏ a : Fin m, (A * B) (I a) (I (σ a)) =
      ∑ I : Fin m → Fin N, ∏ a : Fin m, (B * A) (I a) (I (σ a)) := by
  have hexpand : ∀ X Y : Matrix (Fin N) (Fin N) R,
      ∑ I : Fin m → Fin N, ∏ a : Fin m, (X * Y) (I a) (I (σ a)) =
        ∑ I : Fin m → Fin N, ∑ J : Fin m → Fin N,
          (∏ a : Fin m, X (I a) (J a)) * (∏ a : Fin m, Y (J a) (I (σ a))) := fun X Y ↦ by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun J _ ↦ Finset.prod_mul_distrib
  rw [hexpand A B, hexpand B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  let eσ : (Fin m → Fin N) ≃ (Fin m → Fin N) :=
    { toFun := fun I ↦ I ∘ ⇑σ
      invFun := fun I ↦ I ∘ ⇑(σ⁻¹)
      left_inv := fun I ↦ by ext a; simp
      right_inv := fun I ↦ by ext a; simp }
  refine (Finset.sum_congr rfl fun I _ ↦ ?_).trans
    (Equiv.sum_comp eσ (fun I ↦
      (∏ a : Fin m, B (J a) (I a)) * (∏ a : Fin m, A (I a) (J (σ a)))))
  rw [mul_comm]
  congr 1
  exact (Equiv.prod_comp σ (fun a ↦ A (I a) (J a))).symm

/-- Similarity invariance of permutation-indexed matrix product sums over any commutative ring:
$\sum_I \prod_a (U K U^{-1})_{I(a), I(\sigma(a))} = \sum_I \prod_a K_{I(a), I(\sigma(a))}$. -/
theorem sum_prod_conj_eq {R : Type*} [CommRing R] {N m : ℕ}
    (K : Matrix (Fin N) (Fin N) R) (U : (Matrix (Fin N) (Fin N) R)ˣ)
    (σ : Equiv.Perm (Fin m)) :
    ∑ I : Fin m → Fin N, ∏ a : Fin m, (U.val * K * U.inv) (I a) (I (σ a)) =
      ∑ I : Fin m → Fin N, ∏ a : Fin m, K (I a) (I (σ a)) := by
  rw [sum_prod_mul_comm (U.val * K) U.inv σ, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]

/-- For a diagonal matrix $\mathrm{diag}(\xi)$, the permutation-indexed product sum evaluates
the power-sum symmetric polynomial $p_{\rho(\sigma)}(\xi)$. -/
theorem sum_prod_diagonal_eq_eval_psumPart {R : Type*} [CommRing R] {N m : ℕ}
    (ξ : Fin N → R) (σ : Equiv.Perm (Fin m)) :
    ∑ I : Fin m → Fin N, ∏ a : Fin m, (Matrix.diagonal ξ) (I a) (I (σ a)) =
      MvPolynomial.eval ξ (MvPolynomial.psumPart (Fin N) R σ.partition) := by
  classical
  rw [psumPart_partition_eq_sum_prod_X, map_sum]
  have hterm : ∀ I : Fin m → Fin N,
      ∏ a : Fin m, (Matrix.diagonal ξ) (I a) (I (σ a)) =
        if I ∘ ⇑σ = I then ∏ a : Fin m, ξ (I a) else 0 := fun I ↦ by
    by_cases hI : I ∘ ⇑σ = I
    · rw [ite_eq_left hI]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have ha : I (σ a) = I a := congrFun hI a
      rw [ha, Matrix.diagonal_apply_eq]
    · rw [ite_eq_right hI]
      have hex : ∃ a : Fin m, I a ≠ I (σ a) := by
        by_contra hall
        push Not at hall
        exact hI (funext fun a ↦ (hall a).symm)
      obtain ⟨a₀, ha₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (Matrix.diagonal_apply_ne ξ ha₀)
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext I; simp) fun I _ ↦ ?_
  simp only [map_prod, MvPolynomial.eval_X]

/-- Okounkov--Olshanski immanant expansion on a diagonal matrix:
$\sum_I \mathrm{Imm}^\mu(\mathrm{diag}(\xi)_I) = m!\, s_\mu(\xi)$. -/
theorem sum_spechtImmanant_submatrix_diagonal {R : Type*} [CommRing R] {N m : ℕ}
    (μ : m.Partition) (ξ : Fin N → R) :
    ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ ((Matrix.diagonal ξ).submatrix I I) =
      (m.factorial : R) * MvPolynomial.eval ξ (schurPoly (Fin N) R μ) := by
  simp_rw [Matrix.spechtImmanant_eq_sum_row, Matrix.submatrix_apply, ← zsmul_eq_mul]
  rw [Finset.sum_comm]
  have hsmul : ∀ σ : Equiv.Perm (Fin m),
      ∑ I : Fin m → Fin N, spechtChar μ σ • ∏ a : Fin m, Matrix.diagonal ξ (I a) (I (σ a)) =
        spechtChar μ σ • MvPolynomial.eval ξ (MvPolynomial.psumPart (Fin N) R σ.partition) :=
    fun σ ↦ by rw [← Finset.smul_sum, sum_prod_diagonal_eq_eval_psumPart]
  simp_rw [hsmul, ← map_zsmul, ← map_sum, sum_spechtChar_smul_psumPart, map_nsmul, nsmul_eq_mul]

/-- Okounkov--Olshanski immanant expansion for any matrix conjugate to a diagonal matrix:
$\sum_I \mathrm{Imm}^\mu((U \mathrm{diag}(\xi) U^{-1})_I) = m!\, s_\mu(\xi)$. -/
theorem sum_spechtImmanant_submatrix_conj {R : Type*} [CommRing R] {N m : ℕ}
    (μ : m.Partition) (ξ : Fin N → R) (U : (Matrix (Fin N) (Fin N) R)ˣ) :
    ∑ I : Fin m → Fin N,
        Matrix.spechtImmanant μ ((U.val * Matrix.diagonal ξ * U.inv).submatrix I I) =
      (m.factorial : R) * MvPolynomial.eval ξ (schurPoly (Fin N) R μ) := by
  rw [← sum_spechtImmanant_submatrix_diagonal μ ξ]
  simp_rw [Matrix.spechtImmanant_eq_sum_row, Matrix.submatrix_apply, ← zsmul_eq_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.smul_sum, ← Finset.smul_sum, sum_prod_conj_eq]

/-- View a unitary matrix as a unit in the matrix ring. -/
private def unitaryToUnits {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) 𝕜) : (Matrix (Fin N) (Fin N) 𝕜)ˣ where
  val := U
  inv := star (U : Matrix (Fin N) (Fin N) 𝕜)
  val_inv := Unitary.coe_mul_star_self U
  inv_val := Unitary.coe_star_mul_self U

/-- Okounkov--Olshanski immanant expansion for a complex Hermitian matrix in terms of its
eigenvalues. -/
theorem sum_spechtImmanant_submatrix_of_isHermitian {N m : ℕ} (μ : m.Partition)
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (K.submatrix I I) =
      (m.factorial : ℂ) *
        ((MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) : ℝ) : ℂ) := by
  let U := unitaryToUnits hK.eigenvectorUnitary
  have hKeq : K = U.val * Matrix.diagonal (fun i ↦ (hK.eigenvalues i : ℂ)) * U.inv := by
    conv_lhs => rw [hK.spectral_theorem]
    simp [U, unitaryToUnits, Unitary.conjStarAlgAut_apply, Function.comp_def]
  conv_lhs => rw [hKeq]
  rw [sum_spechtImmanant_submatrix_conj μ (fun i ↦ (hK.eigenvalues i : ℂ)) U]
  congr 1
  rw [← map_schurPoly μ Complex.ofRealHom, MvPolynomial.eval_map]
  have heval := MvPolynomial.hom_eval₂ (schurPoly (Fin N) ℝ μ) (RingHom.id ℝ)
    Complex.ofRealHom hK.eigenvalues
  simpa [MvPolynomial.eval_eq', Function.comp_def] using heval.symm

/-- Okounkov--Olshanski immanant expansion for a real symmetric matrix in terms of its
eigenvalues. -/
theorem sum_spechtImmanant_submatrix_of_isHermitian_real {N m : ℕ} (μ : m.Partition)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian) :
    ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (K.submatrix I I) =
      (m.factorial : ℝ) * MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) := by
  let U := unitaryToUnits hK.eigenvectorUnitary
  have hKeq : K = U.val * Matrix.diagonal hK.eigenvalues * U.inv := by
    conv_lhs => rw [hK.spectral_theorem]
    simp [U, unitaryToUnits, Unitary.conjStarAlgAut_apply]
  conv_lhs => rw [hKeq]
  rw [sum_spechtImmanant_submatrix_conj μ hK.eigenvalues U]

end OkounkovOlshanski

/-! ### Local Schur Positivity -/

section LocalSchurPositivity

/-- If every principal submatrix of $K$ of size at most $m$ is positive semidefinite, then
$K_I = (K_{I(a), I(b)})_{a, b}$ is positive semidefinite for every tuple $I : \mathrm{Fin}\ m \to
\mathrm{Fin}\ N$ (allowing repetitions). -/
private theorem posSemidef_submatrix_of_principal {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] {N m : ℕ} {K : Matrix (Fin N) (Fin N) R}
    (hpos : ∀ J : Finset (Fin N), J.card ≤ m →
      (K.submatrix (Subtype.val : J → Fin N) Subtype.val).PosSemidef)
    (I : Fin m → Fin N) : (K.submatrix I I).PosSemidef := by
  let J : Finset (Fin N) := Finset.univ.image I
  have hJcard : J.card ≤ m := by
    simpa [J] using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := I)
  let f : Fin m → J := fun a ↦ ⟨I a, Finset.mem_image_of_mem I (Finset.mem_univ a)⟩
  have hsub : (K.submatrix (Subtype.val : J → Fin N) Subtype.val).submatrix f f =
      K.submatrix I I := by
    ext a b
    rfl
  rw [← hsub]
  exact (hpos J hJcard).submatrix f

/-- Local Schur positivity for complex Hermitian matrices: if every principal submatrix of $K$ of
size at most $m$ is positive semidefinite, then $s_\mu(\lambda_1, \dots, \lambda_N) \ge 0$ for
every partition $\mu \vdash m$. -/
theorem eval_schurPoly_nonneg_of_principal_posSemidef_complex {N m : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian)
    (hpos : ∀ J : Finset (Fin N), J.card ≤ m →
      (K.submatrix (Subtype.val : J → Fin N) Subtype.val).PosSemidef)
    (μ : m.Partition) :
    0 ≤ MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) := by
  have hsum_nonneg : 0 ≤ ∑ I : Fin m → Fin N, (Matrix.spechtImmanant μ (K.submatrix I I)).re :=
    Finset.sum_nonneg fun I _ ↦
      Matrix.spechtImmanant_re_nonneg_of_posSemidef μ (posSemidef_submatrix_of_principal hpos I)
  rw [← Complex.re_sum, sum_spechtImmanant_submatrix_of_isHermitian μ hK] at hsum_nonneg
  have hre : ((m.factorial : ℂ) *
      ((MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) : ℝ) : ℂ)).re =
      (m.factorial : ℝ) * MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) := by
    have hfac : (m.factorial : ℂ) = ((m.factorial : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hsum_nonneg
  exact nonneg_of_mul_nonneg_right hsum_nonneg (Nat.cast_pos.mpr (Nat.factorial_pos m))

/-- Local Schur positivity for real symmetric matrices: if every principal submatrix of $K$ of
size at most $m$ is positive semidefinite, then $s_\mu(\lambda_1, \dots, \lambda_N) \ge 0$ for
every partition $\mu \vdash m$. -/
theorem eval_schurPoly_nonneg_of_principal_posSemidef {N m : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsHermitian)
    (hpos : ∀ J : Finset (Fin N), J.card ≤ m →
      (K.submatrix (Subtype.val : J → Fin N) Subtype.val).PosSemidef)
    (μ : m.Partition) :
    0 ≤ MvPolynomial.eval hK.eigenvalues (schurPoly (Fin N) ℝ μ) := by
  have hsum_nonneg : 0 ≤ ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (K.submatrix I I) :=
    Finset.sum_nonneg fun I _ ↦
      Matrix.spechtImmanant_nonneg_of_posSemidef μ (posSemidef_submatrix_of_principal hpos I)
  rw [sum_spechtImmanant_submatrix_of_isHermitian_real μ hK] at hsum_nonneg
  exact nonneg_of_mul_nonneg_right hsum_nonneg (Nat.cast_pos.mpr (Nat.factorial_pos m))

/-- Local Schur positivity for a real matrix explicitly similar to $\mathrm{diag}(\xi)$: if
$K = U \mathrm{diag}(\xi) U^{-1}$ and every principal submatrix of $K$ of size at most $m$ is
positive semidefinite, then $s_\mu(\xi) \ge 0$ for every partition $\mu \vdash m$. -/
theorem eval_schurPoly_nonneg_of_conj_diagonal_principal_posSemidef {N m : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} {ξ : Fin N → ℝ} {U : (Matrix (Fin N) (Fin N) ℝ)ˣ}
    (hKU : K = U.val * Matrix.diagonal ξ * U.inv)
    (hpos : ∀ J : Finset (Fin N), J.card ≤ m →
      (K.submatrix (Subtype.val : J → Fin N) Subtype.val).PosSemidef)
    (μ : m.Partition) :
    0 ≤ MvPolynomial.eval ξ (schurPoly (Fin N) ℝ μ) := by
  have hsum_nonneg : 0 ≤ ∑ I : Fin m → Fin N, Matrix.spechtImmanant μ (K.submatrix I I) :=
    Finset.sum_nonneg fun I _ ↦
      Matrix.spechtImmanant_nonneg_of_posSemidef μ (posSemidef_submatrix_of_principal hpos I)
  rw [hKU, sum_spechtImmanant_submatrix_conj μ ξ U] at hsum_nonneg
  exact nonneg_of_mul_nonneg_right hsum_nonneg (Nat.cast_pos.mpr (Nat.factorial_pos m))

end LocalSchurPositivity

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive semidefinite witness on $\mathrm{Fin}\ 2$:
$A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ is positive semidefinite with $\det A = 3$,
$\mathrm{Imm}^{(2)}(A) = 5 > 1 \cdot 3$, and $\mathrm{Imm}^{(1, 1)}(A) = 3 = 1 \cdot 3$. -/
theorem schurImmanant_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    A.PosSemidef ∧
      A.det = 3 ∧
      Matrix.spechtImmanant (Nat.Partition.indiscrete 2) A = 5 ∧
      Matrix.spechtImmanant (TauCeti.Nat.Partition.ones 2) A = 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  change A.PosSemidef ∧ A.det = 3 ∧
    Matrix.spechtImmanant (Nat.Partition.indiscrete 2) A = 5 ∧
    Matrix.spechtImmanant (TauCeti.Nat.Partition.ones 2) A = 3
  have hA_psd : A.PosSemidef := by
    have hA_eq : A = (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    have hones : (Matrix.of fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) =
        (Matrix.of fun (i : Fin 2) (_ : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0)ᴴ *
          (Matrix.of fun (i : Fin 2) (_ : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [hA_eq, hones]
    exact Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self _)
  have hdet : A.det = 3 := by
    rw [Matrix.det_fin_two]
    simp [A]
    norm_num
  have hind : Matrix.spechtImmanant (Nat.Partition.indiscrete 2) A = 5 := by
    rw [Matrix.spechtImmanant_indiscrete, ← Matrix.immanant_const_one_eq_permanent,
      Matrix.immanant_eq_sum]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [A, Fin.prod_univ_two]
    norm_num
  have hones : Matrix.spechtImmanant (TauCeti.Nat.Partition.ones 2) A = 3 := by
    rw [Matrix.spechtImmanant_ones, hdet]
  exact ⟨hA_psd, hdet, hind, hones⟩

end Witnesses

end TauCeti
