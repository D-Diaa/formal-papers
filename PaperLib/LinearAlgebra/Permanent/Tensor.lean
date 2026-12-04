/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Permanent.Glynn
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone

/-!
# Determinant, Permanent, and Weighted Permanent Tensors and Glynn Tensor Rank

This module develops the canonical determinant, permanent, and weighted permanent tensors inside
`⨂[R] _ : Fin n, (Fin n → R)`, their coordinate evaluation API under `PiTensorProduct.piFunEquiv`,
their matrix-polynomial evaluation map `PiTensorProduct.evalMatrixPoly` into
`MvPolynomial (Fin n × Fin n) R`, diagonal `GL_n` / `SL_n` equivariance and invariance of the
determinant tensor, and Glynn's tensor decomposition and $2^{n-1}$ CP tensor-rank upper bound for
the weighted and unweighted permanent tensors.

## Main declarations

* `PiTensorProduct.detTensor`, `PiTensorProduct.permTensor`,
  `PiTensorProduct.permWeightedTensor`, `PiTensorProduct.detTensor_def`,
  `PiTensorProduct.permTensor_def`, `PiTensorProduct.permWeightedTensor_def`,
  `PiTensorProduct.permWeightedTensor_of_const_one`: canonical determinant, permanent, and
  matrix-weighted permanent tensors in `⨂[R] _ : Fin n, (Fin n → R)`.
* `PiTensorProduct.piFunEquiv_detTensor_apply`, `PiTensorProduct.piFunEquiv_detTensor_perm`,
  `PiTensorProduct.piFunEquiv_permTensor_apply`,
  `PiTensorProduct.piFunEquiv_permWeightedTensor_apply`,
  `PiTensorProduct.piFunEquiv_permWeightedTensor_perm`, `PiTensorProduct.detTensor_ne_zero`,
  `PiTensorProduct.permTensor_ne_zero`: coordinate evaluations under `PiTensorProduct.piFunEquiv`
  and nonvanishing over nontrivial rings.
* `PiTensorProduct.evalMatrixPoly`, `PiTensorProduct.evalMatrixPoly_def`,
  `PiTensorProduct.evalMatrixPoly_tprod`, `PiTensorProduct.isHomogeneous_evalMatrixPoly`,
  `PiTensorProduct.evalMatrixPoly_detTensor`, `PiTensorProduct.evalMatrixPoly_permTensor`,
  `PiTensorProduct.evalMatrixPoly_permWeightedTensor`: matrix-polynomial evaluation map and
  identification with `Matrix.detPoly`, `Matrix.permPoly`, and the weighted permanent polynomial.
* `PiTensorProduct.map_mulVecLin_detTensor`,
  `PiTensorProduct.map_mulVecLin_detTensor_of_det_eq_one`,
  `PiTensorProduct.map_sl_detTensor`: diagonal matrix equivariance and `SL_n`-invariance of
  `PiTensorProduct.detTensor`.
* `PiTensorProduct.two_pow_smul_permWeightedTensor_eq_glynn`,
  `PiTensorProduct.permWeightedTensor_eq_glynn`,
  `PiTensorProduct.hasTensorRankAtMost_permWeightedTensor`,
  `PiTensorProduct.tensorRank_permWeightedTensor_le`,
  `PiTensorProduct.permWeightedTensor_eq_glynn_of_isSymm`,
  `PiTensorProduct.two_pow_smul_permTensor_eq_glynn`, `PiTensorProduct.permTensor_eq_glynn`,
  `PiTensorProduct.hasTensorRankAtMost_permTensor`, `PiTensorProduct.tensorRank_permTensor_le`:
  Glynn's tensor decomposition and $2^{n-1}$ CP tensor-rank upper bound for weighted and
  unweighted permanent tensors.
* `PiTensorProduct.exists_nontrivial_detTensor_and_permTensor`,
  `PiTensorProduct.permWeightedTensor_transpose_sharpness`: non-vacuity and non-symmetric
  transpose sharpness witnesses.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace PiTensorProduct

/-! ### 1. Canonical determinant, permanent, and weighted permanent tensors -/

/-- The canonical $n$-th order determinant tensor
$\sum_{\sigma \in S_n} \mathrm{sgn}(\sigma)\, e_{\sigma(0)} \otimes \cdots \otimes e_{\sigma(n-1)}$
in `⨂[R] _ : Fin n, (Fin n → R)`. -/
noncomputable def detTensor (R : Type*) [CommRing R] (n : ℕ) :
    ⨂[R] _ : Fin n, (Fin n → R) :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : R) • ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R)

/-- The canonical $n$-th order permanent tensor
$\sum_{\sigma \in S_n} e_{\sigma(0)} \otimes \cdots \otimes e_{\sigma(n-1)}$
in `⨂[R] _ : Fin n, (Fin n → R)`. -/
noncomputable def permTensor (R : Type*) [CommSemiring R] (n : ℕ) :
    ⨂[R] _ : Fin n, (Fin n → R) :=
  ∑ σ : Equiv.Perm (Fin n), ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R)

/-- The $H$-weighted $n$-th order permanent tensor
$\sum_{\sigma \in S_n} (\prod_i H_{i,\sigma(i)})\,
e_{\sigma(0)} \otimes \cdots \otimes e_{\sigma(n-1)}$
in `⨂[R] _ : Fin n, (Fin n → R)`. -/
noncomputable def permWeightedTensor (R : Type*) [CommSemiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) : ⨂[R] _ : Fin n, (Fin n → R) :=
  ∑ σ : Equiv.Perm (Fin n),
    (∏ i : Fin n, H i (σ i)) • ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R)

/-- Definitional expansion of `PiTensorProduct.detTensor`. -/
theorem detTensor_def (R : Type*) [CommRing R] (n : ℕ) :
    detTensor R n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : R) • ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R) :=
  rfl

/-- Definitional expansion of `PiTensorProduct.permTensor`. -/
theorem permTensor_def (R : Type*) [CommSemiring R] (n : ℕ) :
    permTensor R n =
      ∑ σ : Equiv.Perm (Fin n), ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R) :=
  rfl

/-- Definitional expansion of `PiTensorProduct.permWeightedTensor`. -/
theorem permWeightedTensor_def (R : Type*) [CommSemiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    permWeightedTensor R H =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, H i (σ i)) • ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R) :=
  rfl

/-- Specializing `PiTensorProduct.permWeightedTensor` to the all-ones matrix recovers
`PiTensorProduct.permTensor`. -/
theorem permWeightedTensor_of_const_one (R : Type*) [CommSemiring R] (n : ℕ) :
    permWeightedTensor R (Matrix.of fun _ _ : Fin n ↦ (1 : R)) = permTensor R n := by
  simp [permWeightedTensor, permTensor]

/-! ### 2. Coordinate evaluations under `PiTensorProduct.piFunEquiv` -/

private lemma prod_pi_single_eq_ite {R : Type*} [CommSemiring R] {n : ℕ}
    (g f : Fin n → Fin n) :
    (∏ i : Fin n, (Pi.single (g i) (1 : R) : Fin n → R) (f i)) =
      if f = g then 1 else 0 := by
  classical
  split_ifs with hfg
  · subst hfg
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1)

private lemma piFunEquiv_sum_perm_smul_single {R : Type*} [CommSemiring R] {n : ℕ}
    (c : Equiv.Perm (Fin n) → R) (f : Fin n → Fin n) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n)
      (∑ σ : Equiv.Perm (Fin n),
        c σ • ⨂ₜ[R] i : Fin n, Pi.single (σ i) (1 : R)) f =
      if h : Function.Bijective f then c (Equiv.ofBijective f h) else 0 := by
  classical
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    piFunEquiv_tprod_apply, prod_pi_single_eq_ite]
  split_ifs with hf
  · let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf
    rw [Finset.sum_eq_single τ]
    · have hτ : f = ⇑τ := rfl
      simp [hτ]
    · intro σ _ hστ
      have hne : f ≠ ⇑σ := fun h ↦ hστ (Equiv.coe_fn_injective h.symm)
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ τ)).elim
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : f ≠ ⇑σ := fun h ↦ hf (h ▸ σ.bijective)
    simp [hne]

/-- Coordinate evaluation of `PiTensorProduct.detTensor` at an arbitrary multi-index `f`. -/
@[simp]
theorem piFunEquiv_detTensor_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Fin n) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) (detTensor R n) f =
      if h : Function.Bijective f then (Equiv.Perm.sign (Equiv.ofBijective f h) : R) else 0 :=
  piFunEquiv_sum_perm_smul_single (fun σ ↦ (Equiv.Perm.sign σ : R)) f

/-- Coordinate evaluation of `PiTensorProduct.detTensor` at a permutation `σ`. -/
theorem piFunEquiv_detTensor_perm {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) (detTensor R n) σ = (Equiv.Perm.sign σ : R) := by
  rw [piFunEquiv_detTensor_apply, dite_eq_left σ.bijective]
  have h : Equiv.ofBijective (⇑σ) σ.bijective = σ := Equiv.coe_fn_injective rfl
  rw [h]

/-- Coordinate evaluation of `PiTensorProduct.permTensor` at an arbitrary multi-index `f`. -/
@[simp]
theorem piFunEquiv_permTensor_apply {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → Fin n) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) (permTensor R n) f =
      if Function.Bijective f then 1 else 0 := by
  have h := piFunEquiv_sum_perm_smul_single (R := R) (fun _ : Equiv.Perm (Fin n) ↦ (1 : R)) f
  simpa [permTensor] using h

/-- Coordinate evaluation of `PiTensorProduct.permWeightedTensor` at an arbitrary multi-index
`f`. -/
@[simp]
theorem piFunEquiv_permWeightedTensor_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (f : Fin n → Fin n) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) (permWeightedTensor R H) f =
      if Function.Bijective f then ∏ i : Fin n, H i (f i) else 0 := by
  rw [permWeightedTensor_def, piFunEquiv_sum_perm_smul_single]
  split_ifs <;> rfl

/-- Coordinate evaluation of `PiTensorProduct.permWeightedTensor` at a permutation `σ`. -/
theorem piFunEquiv_permWeightedTensor_perm {R : Type*} [CommSemiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) (permWeightedTensor R H) σ =
      ∏ i : Fin n, H i (σ i) := by
  simp

/-- Over any nontrivial commutative ring `R`, `PiTensorProduct.detTensor R n` is nonzero. -/
theorem detTensor_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    detTensor R n ≠ 0 := by
  intro h
  have h1 := congrArg
    (fun T ↦ piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) T (1 : Equiv.Perm (Fin n))) h
  rw [piFunEquiv_detTensor_perm] at h1
  simp at h1

/-- Over any nontrivial commutative semiring `R`, `PiTensorProduct.permTensor R n` is nonzero. -/
theorem permTensor_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    permTensor R n ≠ 0 := by
  intro h
  have h1 := congrArg (fun T ↦ piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n) T id) h
  simp at h1

/-! ### 3. Matrix-polynomial evaluation map `PiTensorProduct.evalMatrixPoly` -/

/-- Canonical `R`-linear evaluation map from `⨂[R] _ : Fin n, (Fin n → R)` to
`MvPolynomial (Fin n × Fin n) R`, sending `⨂ₜ[R] i, v i` to
$\prod_{i \in [n]} \sum_{j \in [n]} v_{i,j} X_{i,j}$. -/
noncomputable def evalMatrixPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    (⨂[R] _ : Fin n, (Fin n → R)) →ₗ[R] MvPolynomial (Fin n × Fin n) R :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra R (Fin n) (MvPolynomial (Fin n × Fin n) R)).compLinearMap
      fun i ↦ Fintype.linearCombination R fun j : Fin n ↦ MvPolynomial.X (i, j))

/-- Definitional expansion of `PiTensorProduct.evalMatrixPoly`. -/
theorem evalMatrixPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    evalMatrixPoly R n =
      PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra R (Fin n) (MvPolynomial (Fin n × Fin n) R)).compLinearMap
          fun i ↦ Fintype.linearCombination R fun j : Fin n ↦ MvPolynomial.X (i, j)) :=
  rfl

/-- Evaluation of `PiTensorProduct.evalMatrixPoly` on a pure tensor `⨂ₜ[R] i, v i`. -/
@[simp, grind =]
theorem evalMatrixPoly_tprod {R : Type*} [CommSemiring R] {n : ℕ} (v : Fin n → Fin n → R) :
    evalMatrixPoly R n (⨂ₜ[R] i : Fin n, v i) =
      ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (v i j) * MvPolynomial.X (i, j) := by
  simp [evalMatrixPoly, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

private lemma evalMatrixPoly_tprod_single {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → Fin n) :
    evalMatrixPoly R n (⨂ₜ[R] i : Fin n, Pi.single (f i) (1 : R)) =
      ∏ i : Fin n, MvPolynomial.X (i, f i) := by
  rw [evalMatrixPoly_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact (h (Finset.mem_univ (f i))).elim

/-- The image of any tensor under `PiTensorProduct.evalMatrixPoly R n` is homogeneous of degree
`n`. -/
theorem isHomogeneous_evalMatrixPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (T : ⨂[R] _ : Fin n, (Fin n → R)) :
    (evalMatrixPoly R n T).IsHomogeneous n := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, evalMatrixPoly_tprod, MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ r
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin n ↦ ∑ j : Fin n, MvPolynomial.C (v i j) * MvPolynomial.X (i, j))
      (fun _ ↦ 1) fun i _ ↦
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
          MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R (i, j)) (v i j)
    simpa using hprod
  | add x y hx hy =>
    rw [map_add]
    exact hx.add hy

/-- `PiTensorProduct.evalMatrixPoly` sends `PiTensorProduct.detTensor` to `Matrix.detPoly`. -/
theorem evalMatrixPoly_detTensor (R : Type*) [CommRing R] (n : ℕ) :
    evalMatrixPoly R n (detTensor R n) = Matrix.detPoly R n := by
  rw [detTensor_def, map_sum, Matrix.detPoly_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, evalMatrixPoly_tprod_single]

/-- `PiTensorProduct.evalMatrixPoly` sends `PiTensorProduct.permTensor` to `Matrix.permPoly`. -/
theorem evalMatrixPoly_permTensor (R : Type*) [CommSemiring R] (n : ℕ) :
    evalMatrixPoly R n (permTensor R n) = Matrix.permPoly R n := by
  rw [permTensor_def, map_sum, Matrix.permPoly_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact evalMatrixPoly_tprod_single σ

/-- `PiTensorProduct.evalMatrixPoly` sends `PiTensorProduct.permWeightedTensor R H` to the
permanent of the `H`-weighted generic matrix `(H i j * X (i, j))`. -/
theorem evalMatrixPoly_permWeightedTensor {R : Type*} [CommSemiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    evalMatrixPoly R n (permWeightedTensor R H) =
      Matrix.permanent (Matrix.of fun i j ↦ MvPolynomial.C (H i j) * MvPolynomial.X (i, j)) := by
  rw [permWeightedTensor_def, map_sum, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, evalMatrixPoly_tprod_single, MvPolynomial.smul_eq_C_mul, map_prod,
    ← Finset.prod_mul_distrib]
  rfl

/-! ### 4. Diagonal `GL_n` / `SL_n` action on `PiTensorProduct.detTensor` -/

/-- The diagonal action of an $n \times n$ matrix `A` on `⨂[R] _ : Fin n, (Fin n → R)` scales
`PiTensorProduct.detTensor R n` by `A.det`. -/
theorem map_mulVecLin_detTensor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    PiTensorProduct.map (fun _ : Fin n ↦ A.mulVecLin) (detTensor R n) =
      A.det • detTensor R n := by
  apply (piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n)).injective
  funext f
  have hlhs :
      piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n)
        (PiTensorProduct.map (fun _ : Fin n ↦ A.mulVecLin) (detTensor R n)) f =
        (A.submatrix f id).det := by
    rw [detTensor_def, map_sum, map_sum, Finset.sum_apply, ← Matrix.det_transpose,
      Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, map_tprod, piFunEquiv_tprod_apply, smul_eq_mul,
      Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hlhs, map_smul, Pi.smul_apply, smul_eq_mul, piFunEquiv_detTensor_apply]
  split_ifs with hf
  · let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf
    have hsub : A.submatrix f id = A.submatrix τ id := rfl
    rw [hsub, Matrix.det_permute, mul_comm]
  · rw [mul_zero]
    have hnotinj : ¬ Function.Injective f := fun hinj ↦
      hf (Finite.injective_iff_bijective.mp hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hfeq, hij⟩ := hnotinj
    refine Matrix.det_zero_of_row_eq hij ?_
    funext k
    simp [Matrix.submatrix_apply, hfeq]

/-- Any matrix of determinant `1` fixes `PiTensorProduct.detTensor R n` under the diagonal tensor
action. -/
theorem map_mulVecLin_detTensor_of_det_eq_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : A.det = 1) :
    PiTensorProduct.map (fun _ : Fin n ↦ A.mulVecLin) (detTensor R n) = detTensor R n := by
  rw [map_mulVecLin_detTensor, hA, one_smul]

/-- `PiTensorProduct.detTensor R n` is invariant under the diagonal action of
`Matrix.SpecialLinearGroup (Fin n) R`. -/
theorem map_sl_detTensor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) R) :
    PiTensorProduct.map (fun _ : Fin n ↦ (A : Matrix (Fin n) (Fin n) R).mulVecLin)
      (detTensor R n) = detTensor R n :=
  map_mulVecLin_detTensor_of_det_eq_one (A : Matrix (Fin n) (Fin n) R) A.det_coe

/-! ### 5. Glynn's tensor decomposition and CP tensor-rank bound -/

/-- Characteristic-free ($2^{n-1}$-cleared) Glynn tensor decomposition for
`PiTensorProduct.permWeightedTensor R H` over any commutative ring `R` and `n ≥ 1`. -/
theorem two_pow_smul_permWeightedTensor_eq_glynn {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin n) (Fin n) R) :
    (2 ^ (n - 1) : R) • permWeightedTensor R H =
      ∑ δ ∈ Matrix.glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) •
          ⨂ₜ[R] j : Fin n, ∑ i : Fin n, (((δ i : ℤ) : R) * H j i) • Pi.single i (1 : R) := by
  apply (piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n)).injective
  funext f
  rw [map_smul, Pi.smul_apply, smul_eq_mul, piFunEquiv_permWeightedTensor_apply, map_sum,
    Finset.sum_apply]
  have hrhs :
      ∑ δ ∈ Matrix.glynnIndexSet n,
          piFunEquiv (R := R) (fun _ : Fin n ↦ Fin n)
            ((∏ k : Fin n, ((δ k : ℤ) : R)) •
              ⨂ₜ[R] j : Fin n, ∑ i : Fin n, (((δ i : ℤ) : R) * H j i) • Pi.single i (1 : R)) f =
        (∑ δ ∈ Matrix.glynnIndexSet n,
            (∏ k : Fin n, ((δ k : ℤ) : R)) * (∏ j : Fin n, ((δ (f j) : ℤ) : R))) *
          ∏ j : Fin n, H j (f j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, piFunEquiv_tprod_apply, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hif
      simp [Pi.single_eq_of_ne hif.symm]
    · intro h
      exact (h (Finset.mem_univ (f j))).elim
  rw [hrhs, Matrix.sum_glynnIndexSet_prod_eq hn f]
  split_ifs <;> simp

/-- Glynn's tensor decomposition for `PiTensorProduct.permWeightedTensor K H` over a field `K` of
characteristic not equal to `2` and `n ≥ 1`. -/
theorem permWeightedTensor_eq_glynn {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) K) :
    permWeightedTensor K H =
      ((2 ^ (n - 1) : K))⁻¹ •
        ∑ δ ∈ Matrix.glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : K)) •
            ⨂ₜ[K] j : Fin n, ∑ i : Fin n, (((δ i : ℤ) : K) * H j i) • Pi.single i (1 : K) := by
  rw [← two_pow_smul_permWeightedTensor_eq_glynn hn H, inv_smul_smul₀ (pow_ne_zero _ h2)]

/-- Over a field `K` with `2 ≠ 0` and `n ≥ 1`, every weighted permanent tensor
`PiTensorProduct.permWeightedTensor K H` admits a pure-tensor decomposition of length
`2 ^ (n - 1)`. -/
theorem hasTensorRankAtMost_permWeightedTensor {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) K) :
    HasTensorRankAtMost K (fun _ : Fin n ↦ Fin n → K) (2 ^ (n - 1))
      (permWeightedTensor K H) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let e : {δ // δ ∈ Matrix.glynnIndexSet n} ≃ Fin (2 ^ (n - 1)) :=
    (Matrix.glynnIndexSet n).equivFinOfCardEq (Matrix.card_glynnIndexSet n)
  let c : (Fin n → ℤˣ) → K := fun δ ↦
    ((2 ^ (n - 1) : K))⁻¹ * ∏ k : Fin n, ((δ k : ℤ) : K)
  let v : (Fin n → ℤˣ) → Fin n → Fin n → K := fun δ j ↦
    ∑ i : Fin n, (((δ i : ℤ) : K) * H j i) • Pi.single i (1 : K)
  let w : (Fin n → ℤˣ) → Fin n → Fin n → K := fun δ ↦
    Function.update (v δ) j₀ (c δ • v δ j₀)
  refine ⟨fun a ↦ w (e.symm a).1, ?_⟩
  have hwt : ∀ δ : Fin n → ℤˣ, (⨂ₜ[K] j : Fin n, w δ j) = c δ • ⨂ₜ[K] j : Fin n, v δ j := by
    intro δ
    change tprod K (Function.update (v δ) j₀ (c δ • v δ j₀)) = _
    rw [(tprod K).map_update_smul (v δ) j₀ (c δ) (v δ j₀), RingHom.id_apply,
      Function.update_eq_self]
  calc
    (∑ a : Fin (2 ^ (n - 1)), (⨂ₜ[K] j : Fin n, w (e.symm a).1 j))
      = ∑ δ : {δ // δ ∈ Matrix.glynnIndexSet n}, (⨂ₜ[K] j : Fin n, w δ.1 j) :=
        Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ δ ∈ Matrix.glynnIndexSet n, (⨂ₜ[K] j : Fin n, w δ j) :=
        Finset.sum_coe_sort (Matrix.glynnIndexSet n) (fun δ ↦ ⨂ₜ[K] j : Fin n, w δ j)
    _ = ∑ δ ∈ Matrix.glynnIndexSet n, c δ • (⨂ₜ[K] j : Fin n, v δ j) :=
        Finset.sum_congr rfl fun δ _ ↦ hwt δ
    _ = ((2 ^ (n - 1) : K))⁻¹ •
          ∑ δ ∈ Matrix.glynnIndexSet n,
            (∏ k : Fin n, ((δ k : ℤ) : K)) • (⨂ₜ[K] j : Fin n, v δ j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [smul_smul]
    _ = permWeightedTensor K H := (permWeightedTensor_eq_glynn h2 hn H).symm

/-- Over a field `K` with `2 ≠ 0` and `n ≥ 1`, the CP tensor rank of
`PiTensorProduct.permWeightedTensor K H` is at most `2 ^ (n - 1)`. -/
theorem tensorRank_permWeightedTensor_le {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) K) :
    tensorRank K (fun _ : Fin n ↦ Fin n → K) (permWeightedTensor K H) ≤ 2 ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact tensorRank_le_iff.mpr (hasTensorRankAtMost_permWeightedTensor h2 hn H)

/-- Specialization of Glynn's tensor decomposition to a symmetric weight matrix `H`, using the
column entries `H i j` in the `j`-th tensor factor. -/
theorem permWeightedTensor_eq_glynn_of_isSymm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) K} (hH : H.IsSymm) :
    permWeightedTensor K H =
      ((2 ^ (n - 1) : K))⁻¹ •
        ∑ δ ∈ Matrix.glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : K)) •
            ⨂ₜ[K] j : Fin n, ∑ i : Fin n, (((δ i : ℤ) : K) * H i j) • Pi.single i (1 : K) := by
  rw [permWeightedTensor_eq_glynn h2 hn H]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  refine congrArg (tprod K) (funext fun j ↦ ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hH.apply i j]

/-- Characteristic-free ($2^{n-1}$-cleared) Glynn tensor decomposition for the unweighted
permanent tensor `PiTensorProduct.permTensor R n` over any commutative ring `R` and `n ≥ 1`. -/
theorem two_pow_smul_permTensor_eq_glynn (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ (n - 1) : R) • permTensor R n =
      ∑ δ ∈ Matrix.glynnIndexSet n,
        (∏ k : Fin n, ((δ k : ℤ) : R)) •
          ⨂ₜ[R] _ : Fin n, ∑ i : Fin n, ((δ i : ℤ) : R) • Pi.single i (1 : R) := by
  have h := two_pow_smul_permWeightedTensor_eq_glynn hn (Matrix.of fun _ _ : Fin n ↦ (1 : R))
  simpa [permWeightedTensor_of_const_one] using h

/-- Glynn's tensor decomposition for the unweighted permanent tensor
`PiTensorProduct.permTensor K n` over a field `K` with `2 ≠ 0` and `n ≥ 1`. -/
theorem permTensor_eq_glynn (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    permTensor K n =
      ((2 ^ (n - 1) : K))⁻¹ •
        ∑ δ ∈ Matrix.glynnIndexSet n,
          (∏ k : Fin n, ((δ k : ℤ) : K)) •
            ⨂ₜ[K] _ : Fin n, ∑ i : Fin n, ((δ i : ℤ) : K) • Pi.single i (1 : K) := by
  have h := permWeightedTensor_eq_glynn h2 hn (Matrix.of fun _ _ : Fin n ↦ (1 : K))
  simpa [permWeightedTensor_of_const_one] using h

/-- Over a field `K` with `2 ≠ 0` and `n ≥ 1`, `PiTensorProduct.permTensor K n` has tensor rank at
most `2 ^ (n - 1)`. -/
theorem hasTensorRankAtMost_permTensor (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    HasTensorRankAtMost K (fun _ : Fin n ↦ Fin n → K) (2 ^ (n - 1)) (permTensor K n) := by
  rw [← permWeightedTensor_of_const_one K n]
  exact hasTensorRankAtMost_permWeightedTensor h2 hn (Matrix.of fun _ _ : Fin n ↦ (1 : K))

/-- Over a field `K` with `2 ≠ 0` and `n ≥ 1`, the CP tensor rank of
`PiTensorProduct.permTensor K n` is at most `2 ^ (n - 1)`. -/
theorem tensorRank_permTensor_le (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    tensorRank K (fun _ : Fin n ↦ Fin n → K) (permTensor K n) ≤ 2 ^ (n - 1) := by
  rw [← permWeightedTensor_of_const_one K n]
  exact tensorRank_permWeightedTensor_le h2 hn (Matrix.of fun _ _ : Fin n ↦ (1 : K))

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness on `⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)`: the space is nontrivial, both
`detTensor ℚ 2` and `permTensor ℚ 2` are nonzero, and `permTensor ℚ 2` has CP tensor rank at most
`2`. -/
theorem exists_nontrivial_detTensor_and_permTensor :
    Nontrivial (⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)) ∧
      detTensor ℚ 2 ≠ 0 ∧
      permTensor ℚ 2 ≠ 0 ∧
      tensorRank ℚ (fun _ : Fin 2 ↦ Fin 2 → ℚ) (permTensor ℚ 2) ≤ 2 := by
  have hdet : detTensor ℚ 2 ≠ 0 := detTensor_ne_zero ℚ 2
  have hperm : permTensor ℚ 2 ≠ 0 := permTensor_ne_zero ℚ 2
  have hrank : tensorRank ℚ (fun _ : Fin 2 ↦ Fin 2 → ℚ) (permTensor ℚ 2) ≤ 2 := by
    have h := tensorRank_permTensor_le ℚ (by norm_num : (2 : ℚ) ≠ 0) (by decide : 1 ≤ 2)
    simpa using h
  exact ⟨⟨⟨detTensor ℚ 2, 0, hdet⟩⟩, hdet, hperm, hrank⟩

/-- Transpose sharpness witness on `Fin 3` over `ℚ`: for the cyclic shift matrix
`H i j = if j = i + 1 then 1 else 0`, `permWeightedTensor ℚ H ≠ permWeightedTensor ℚ Hᵀ`,
demonstrating that the row-indexed entry `H j i` (rather than `H i j`) is essential in the general
Glynn tensor decomposition without symmetry of `H`. -/
theorem permWeightedTensor_transpose_sharpness :
    let H : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
    permWeightedTensor ℚ H ≠ permWeightedTensor ℚ Hᵀ := by
  intro H heq
  let σ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  have heval := congrArg (fun T ↦ piFunEquiv (R := ℚ) (fun _ : Fin 3 ↦ Fin 3) T σ) heq
  rw [piFunEquiv_permWeightedTensor_perm, piFunEquiv_permWeightedTensor_perm] at heval
  have hlhs : (∏ i : Fin 3, H i (σ i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [H, σ]
  have hrhs : (∏ i : Fin 3, Hᵀ i (σ i)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
    simp [H, σ]
  rw [hlhs, hrhs] at heval
  exact one_ne_zero heval

end PiTensorProduct
