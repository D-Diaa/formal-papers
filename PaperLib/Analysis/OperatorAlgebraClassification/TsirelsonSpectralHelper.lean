module

public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMicrostateHelper

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hermitian Spectral Compression for Matricial Microstates

This module provides Hermitian spectral compression constructions in `M_K(ℂ)` used in the
extraction of matricial microstates from Tsirelson's problem: projection rounding, spectral
sign-splitting with block transposition, and outlier-eigenvalue operator-norm cutoffs.

## Main declarations

* `VonNeumannAlgebra.spectral_proj_compress`: rounds an almost-projection `Q` (`0 ≤ Q ≤ 1`,
  `tr(Q - Q²)/K ≤ δ_q`, `tr(Q)/K ≥ 1/4`) to an exact spectral projection `P` of rank `K₀ ≥ 1`
  (`K / K₀ ≤ 8`) with compression map `M_K(ℂ) →ₗ[ℂ] M_{K₀}(ℂ)`.
* `VonNeumannAlgebra.spectral_sign_split_transpose`: splits a Hermitian symmetry `J` into
  complementary spectral projections `Pp, Pm` (`Pp + Pm = 1`) and defines a unital `*`-preserving,
  trace-preserving, norm-nonincreasing block-transpose map `flip` reversing multiplication on the
  `Pm` block.
* `VonNeumannAlgebra.spectral_norm_cut`: cuts outlier eigenvalues of `T = ∑ D_i²`
  (`D_i = X_iᴴ X_i + S_i² - r_i² · 1`) to achieve simultaneous operator-norm bounds
  `‖cut (X_i)‖ ≤ √(r_i² + √η)`.
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators

namespace VonNeumannAlgebra

section SpectralCompression

private lemma isHermitian_spectral_eq'' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma re_conj_mul_self'' (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma unitary_eigen_norm_and_val' {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    let UA : Matrix n n ℂ := hA.eigenvectorUnitary
    let u : n → ℂ := fun j ↦ UA j i
    (∑ j : n, ‖u j‖ ^ 2 = 1) ∧ star u ⬝ᵥ (A *ᵥ u) = (hA.eigenvalues i : ℂ) := by
  intro UA u
  have hUAl : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hu_norm : ∑ j : n, ‖u j‖ ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix _ _ ℂ ↦ (M i i).re) hUAl
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_apply, re_conj_mul_self'']
  have hu_eig : star u ⬝ᵥ (A *ᵥ u) = (hA.eigenvalues i : ℂ) := by
    have h1 : UAᴴ * A * UA = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      conv_lhs => rw [isHermitian_spectral_eq'' hA]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUAl, Matrix.one_mul,
        Matrix.mul_assoc, hUAl, Matrix.mul_one]
    have h2 := congrArg (fun M : Matrix _ _ ℂ ↦ M i i) h1
    rw [Matrix.diagonal_apply_eq] at h2
    change (UAᴴ * A * UA) i i = (hA.eigenvalues i : ℂ) at h2
    rw [← h2]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, u,
      Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  exact ⟨hu_norm, hu_eig⟩

private lemma cstarMatrix_norm_conj_unitary_symm {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (A : Matrix n n ℂ) :
    ‖CStarMatrix.ofMatrix (Uᴴ * A * U)‖ = ‖CStarMatrix.ofMatrix A‖ := by
  have h1 : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hUr
  have h2 : Uᴴ * (Uᴴ)ᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hUl
  have h := cstarMatrix_norm_conj_unitary h1 h2 A
  simpa [Matrix.conjTranspose_conjTranspose] using h

private lemma unitary_conj_diag {K : ℕ} {U : Matrix (Fin K) (Fin K) ℂ} (hUl : Uᴴ * U = 1)
    (d : Fin K → ℂ) : Uᴴ * (U * Matrix.diagonal d * Uᴴ) * U = Matrix.diagonal d := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
    Matrix.mul_assoc, hUl, Matrix.mul_one]

/-- Compress a `K × K` matrix by unitary conjugation `Uᴴ * M * U` followed by principal submatrix
restriction to a subset `S : Finset (Fin K)` of cardinality `S.card`. -/
private def unitarySubsetCompress {K : ℕ} (U : Matrix (Fin K) (Fin K) ℂ)
    (S : Finset (Fin K)) (e : Fin S.card ≃ S) :
    Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin S.card) (Fin S.card) ℂ where
  toFun M := (Uᴴ * M * U).submatrix (fun i ↦ (e i).1) (fun i ↦ (e i).1)
  map_add' M N := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by ext i j; simp

private lemma unitarySubsetCompress_props {K : ℕ} {U : Matrix (Fin K) (Fin K) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (S : Finset (Fin K)) (e : Fin S.card ≃ S) :
    let ind : Fin K → ℂ := fun r ↦ if r ∈ S then 1 else 0
    let P : Matrix (Fin K) (Fin K) ℂ := U * Matrix.diagonal ind * Uᴴ
    let comp := unitarySubsetCompress U S e
    P.IsHermitian ∧ P * P = P ∧
    P.trace.re = (S.card : ℝ) ∧
    comp P = 1 ∧
    (∀ M, comp (P * M * P) = comp M) ∧
    (∀ M, (comp M)ᴴ = comp Mᴴ) ∧
    (∀ M N, comp M * comp N = comp (P * M * P * N * P)) ∧
    (∀ M, (comp M).trace = (P * M * P).trace) ∧
    (∀ M, frobNormSq (comp M) = frobNormSq (P * M * P)) ∧
    (∀ M, ‖CStarMatrix.ofMatrix (comp M)‖ ≤ ‖CStarMatrix.ofMatrix M‖) := by
  classical
  intro ind P comp
  have hind_star (r : Fin K) : star (ind r) = ind r := by dsimp [ind]; split_ifs <;> simp
  have hPh : P.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [P]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [hind_star]
    · simp [hij, Ne.symm hij]
  have hP2 : P * P = P := by
    dsimp [P]
    calc U * Matrix.diagonal ind * Uᴴ * (U * Matrix.diagonal ind * Uᴴ)
        = U * (Matrix.diagonal ind * (Uᴴ * U) * Matrix.diagonal ind) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ind * Matrix.diagonal ind) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = U * Matrix.diagonal ind * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext r
          dsimp [ind]; split_ifs <;> simp
  have hPtr : P.trace.re = (S.card : ℝ) := by
    dsimp [P]
    have htr : (U * Matrix.diagonal ind * Uᴴ).trace = (Matrix.diagonal ind).trace := by
      rw [Matrix.trace_mul_comm (U * Matrix.diagonal ind), ← Matrix.mul_assoc Uᴴ U, hUl,
        Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    calc ∑ r : Fin K, (ind r).re = ∑ r : Fin K, if r ∈ S then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by dsimp [ind]; split_ifs <;> simp
      _ = (S.card : ℝ) := by simp
  have hUPU : Uᴴ * P * U = Matrix.diagonal ind := unitary_conj_diag hUl ind
  have hUPMP (M : Matrix (Fin K) (Fin K) ℂ) :
      Uᴴ * (P * M * P) * U = Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind := by
    calc Uᴴ * (P * M * P) * U
        = (Uᴴ * P * U) * (Uᴴ * M * U) * (Uᴴ * P * U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
            ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      _ = _ := by rw [hUPU]
  have hcomp_P : comp P = 1 := by
    ext i j; simp only [comp, unitarySubsetCompress, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, hUPU, Matrix.diagonal_apply, Matrix.one_apply]
    have hiff : (e i).1 = (e j).1 ↔ i = j := by rw [← Subtype.ext_iff, e.injective.eq_iff]
    by_cases hij : i = j
    · subst hij; simp [ind, (e i).2]
    · simp [hij, hiff.not.mpr hij]
  have hcomp_PMP (M : Matrix (Fin K) (Fin K) ℂ) : comp (P * M * P) = comp M := by
    ext i j; simp only [comp, unitarySubsetCompress, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, hUPMP, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp [ind, (e i).2, (e j).2]
  have hcomp_star (M : Matrix (Fin K) (Fin K) ℂ) : (comp M)ᴴ = comp Mᴴ := by
    ext i j
    simp only [comp, unitarySubsetCompress, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h1 : (Uᴴ * M * U)ᴴ = Uᴴ * Mᴴ * U := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun X : Matrix _ _ ℂ ↦ X (e i).1 (e j).1) h1
  have hsum_S {α : Type} [AddCommMonoid α] (g : Fin K → α) (hg : ∀ r ∉ S, g r = 0) :
      ∑ r : Fin K, g r = ∑ k : Fin S.card, g (e k).1 := by
    have he_inj : Function.Injective (fun k : Fin S.card ↦ (e k).1) :=
      fun _ _ h ↦ e.injective (Subtype.ext h)
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hg r fun hrS ↦ hr ?_
    exact Finset.mem_image.mpr ⟨e.symm ⟨r, hrS⟩, Finset.mem_univ _, by simp⟩
  have hcomp_mul (M N : Matrix (Fin K) (Fin K) ℂ) :
      comp M * comp N = comp (P * M * P * N * P) := by
    have h1 : Uᴴ * (P * M * P * N * P) * U =
        Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind *
          (Uᴴ * N * U) * Matrix.diagonal ind := by
      calc Uᴴ * (P * M * P * N * P) * U
          = (Uᴴ * P * U) * (Uᴴ * M * U) * (Uᴴ * P * U) * (Uᴴ * N * U) * (Uᴴ * P * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
        _ = _ := by rw [hUPU]
    ext i j
    simp only [comp, unitarySubsetCompress, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, h1]
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.mul_apply]
    have h2 : ∑ r : Fin K, (Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind) (e i).1 r *
        (Uᴴ * N * U) r (e j).1 * ind (e j).1 =
        ∑ r : Fin K, (Uᴴ * M * U) (e i).1 r * ind r * (Uᴴ * N * U) r (e j).1 :=
      Finset.sum_congr rfl fun r _ ↦ by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, ind, (e i).2, (e j).2]
    symm
    rw [Finset.sum_mul, h2, hsum_S
      (fun r ↦ (Uᴴ * M * U) (e i).1 r * ind r * (Uᴴ * N * U) r (e j).1)
      (fun r hr ↦ by simp [ind, hr])]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [Matrix.submatrix_apply, ind, (e k).2]
  have hcomp_tr (M : Matrix (Fin K) (Fin K) ℂ) : (comp M).trace = (P * M * P).trace := by
    have h1 : (P * M * P).trace = (Uᴴ * (P * M * P) * U).trace := by
      rw [Matrix.trace_mul_comm (Uᴴ * _), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    rw [h1, hUPMP, Matrix.trace, Matrix.trace]
    symm
    rw [hsum_S (fun r ↦ (Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind).diag r)
      (fun r hr ↦ by simp [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ind, hr])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [comp, unitarySubsetCompress, Matrix.diag_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, ind, (e i).2]
  have hcomp_frob (M : Matrix (Fin K) (Fin K) ℂ) :
      frobNormSq (comp M) = frobNormSq (P * M * P) := by
    rw [← frobNormSq_conj_unitary hUr (P * M * P), hUPMP, frobNormSq_def, frobNormSq_def]
    symm
    rw [hsum_S (fun r ↦ ∑ s : Fin K,
        ‖(Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind) r s‖ ^ 2)
      (fun r hr ↦ Finset.sum_eq_zero fun s _ ↦ by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, ind, hr])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_S (fun s ↦ ‖(Matrix.diagonal ind * (Uᴴ * M * U) * Matrix.diagonal ind) (e i).1 s‖ ^ 2)
      (fun s hs ↦ by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, ind, hs])]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [comp, unitarySubsetCompress, Matrix.diagonal_mul, Matrix.mul_diagonal,
        ind, (e i).2, (e j).2]
  have hcomp_norm (M : Matrix (Fin K) (Fin K) ℂ) :
      ‖CStarMatrix.ofMatrix (comp M)‖ ≤ ‖CStarMatrix.ofMatrix M‖ := by
    rw [cstarMatrix_opNorm_le_iff _ (norm_nonneg _)]; intro x
    let y : Fin K → ℂ := fun r ↦ if h : r ∈ S then x (e.symm ⟨r, h⟩) else 0
    have hnorm_y : ∑ r : Fin K, ‖y r‖ ^ 2 = ∑ i : Fin S.card, ‖x i‖ ^ 2 := by
      rw [hsum_S (fun r ↦ ‖y r‖ ^ 2) (fun r hr ↦ by simp [y, hr])]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [y, (e i).2]
    have hact (i : Fin S.card) : ((Uᴴ * M * U) *ᵥ y) (e i).1 = (comp M *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, comp, unitarySubsetCompress, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.submatrix_apply]
      rw [hsum_S (fun r ↦ (Uᴴ * M * U) (e i).1 r * y r) (fun r hr ↦ by simp [y, hr])]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [y, (e j).2]
    have hbound := (cstarMatrix_opNorm_le_iff (Uᴴ * M * U) (norm_nonneg _)).mp le_rfl y
    rw [cstarMatrix_norm_conj_unitary_symm hUl hUr M, hnorm_y] at hbound
    calc ∑ i : Fin S.card, ‖(comp M *ᵥ x) i‖ ^ 2
        = ∑ i : Fin S.card, ‖((Uᴴ * M * U) *ᵥ y) (e i).1‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hact]
      _ ≤ ∑ r : Fin K, ‖((Uᴴ * M * U) *ᵥ y) r‖ ^ 2 := by
          have he_inj : Function.Injective (fun i : Fin S.card ↦ (e i).1) :=
            fun _ _ h ↦ e.injective (Subtype.ext h)
          calc ∑ i : Fin S.card, ‖((Uᴴ * M * U) *ᵥ y) (e i).1‖ ^ 2
              = ∑ r ∈ Finset.univ.image (fun i : Fin S.card ↦ (e i).1),
                  ‖((Uᴴ * M * U) *ᵥ y) r‖ ^ 2 :=
                (Finset.sum_image (f := fun r ↦ ‖((Uᴴ * M * U) *ᵥ y) r‖ ^ 2)
                  (fun _ _ _ _ h ↦ he_inj h)).symm
            _ ≤ ∑ r : Fin K, ‖((Uᴴ * M * U) *ᵥ y) r‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ ‖CStarMatrix.ofMatrix M‖ ^ 2 * ∑ i : Fin S.card, ‖x i‖ ^ 2 := hbound
  exact ⟨hPh, hP2, hPtr, hcomp_P, hcomp_PMP, hcomp_star, hcomp_mul, hcomp_tr,
    hcomp_frob, hcomp_norm⟩

/-- Spectral rounding of an almost-projection `Q` (`0 ≤ Q ≤ 1`, `tr(Q - Q²)/K ≤ δ_q`,
`tr(Q)/K ≥ 1/4`) to an exact spectral projection `P` of rank `K₀ ≥ 1` (`K / K₀ ≤ 8`) together with
its compression map `M_K(ℂ) →ₗ[ℂ] M_{K₀}(ℂ)`. -/
lemma spectral_proj_compress {K : ℕ} (hK : 1 ≤ K) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQh : Q.IsHermitian)
    (hQ0 : ∀ v, 0 ≤ (star v ⬝ᵥ (Q *ᵥ v)).re)
    (hQ1 : ∀ v, (star v ⬝ᵥ (Q *ᵥ v)).re ≤ ∑ i, ‖v i‖ ^ 2)
    {δ_q : ℝ} (hδq_sm : δ_q ≤ 1 / 128)
    (hproj : (Q - Q * Q).trace.re / (K : ℝ) ≤ δ_q)
    (htr_lb : 1 / 4 ≤ Q.trace.re / (K : ℝ)) :
    ∃ (K₀ : ℕ) (_ : 1 ≤ K₀) (P : Matrix (Fin K) (Fin K) ℂ)
      (comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ),
      P.IsHermitian ∧ P * P = P ∧
      comp P = 1 ∧
      (∀ M, comp (P * M * P) = comp M) ∧
      (∀ M, (comp M)ᴴ = comp Mᴴ) ∧
      (∀ M N, comp M * comp N = comp (P * M * P * N * P)) ∧
      (∀ M, (comp M).trace = (P * M * P).trace) ∧
      (∀ M, frobNormSq (comp M) = frobNormSq (P * M * P)) ∧
      (∀ M, ‖CStarMatrix.ofMatrix (comp M)‖ ≤ ‖CStarMatrix.ofMatrix M‖) ∧
      frobNormSq (P - Q) / (K : ℝ) ≤ 2 * δ_q ∧
      (K₀ : ℝ) = P.trace.re ∧
      (K : ℝ) / (K₀ : ℝ) ≤ 8 := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let U : Matrix (Fin K) (Fin K) ℂ := hQh.eigenvectorUnitary
  let ev : Fin K → ℝ := hQh.eigenvalues
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hQh.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQh.eigenvectorUnitary.2
  have hev_bounds (r : Fin K) : 0 ≤ ev r ∧ ev r ≤ 1 := by
    obtain ⟨hn, he⟩ := unitary_eigen_norm_and_val' hQh r
    constructor
    · have := hQ0 (fun j ↦ U j r); rwa [he, Complex.ofReal_re] at this
    · have := hQ1 (fun j ↦ U j r); rwa [he, hn, Complex.ofReal_re] at this
  let S : Finset (Fin K) := Finset.univ.filter fun r ↦ (1 / 2 : ℝ) ≤ ev r
  let e : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
  obtain ⟨hPh, hP2, hPtr, hcomp_P, hcomp_PMP, hcomp_star, hcomp_mul, hcomp_tr,
      hcomp_frob, hcomp_norm⟩ := unitarySubsetCompress_props hUl hUr S e
  let ind : Fin K → ℂ := fun r ↦ if r ∈ S then 1 else 0
  let P : Matrix (Fin K) (Fin K) ℂ := U * Matrix.diagonal ind * Uᴴ
  have hfrob_PQ : frobNormSq (P - Q) / (K : ℝ) ≤ 2 * δ_q := by
    have hQspec : Uᴴ * Q * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [isHermitian_spectral_eq'' hQh]
      exact unitary_conj_diag hUl _
    have hdiag : Uᴴ * (P - Q) * U = Matrix.diagonal (fun r ↦ ind r - (ev r : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, unitary_conj_diag hUl ind, hQspec]
      ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    have htr_sub : (Q - Q * Q).trace.re = ∑ r : Fin K, (ev r - ev r ^ 2) := by
      have h1 : (Q - Q * Q).trace = (Uᴴ * (Q - Q * Q) * U).trace := by
        rw [Matrix.trace_mul_comm (Uᴴ * _), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      have h2 : Uᴴ * (Q - Q * Q) * U = Matrix.diagonal (fun r ↦ ((ev r - ev r ^ 2 : ℝ) : ℂ)) := by
        have hQ2spec : Uᴴ * (Q * Q) * U = (Uᴴ * Q * U) * (Uᴴ * Q * U) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
        rw [Matrix.mul_sub, Matrix.sub_mul, hQ2spec, hQspec, Matrix.diagonal_mul_diagonal]
        ext i j; simp [Matrix.diagonal_apply, sq]; split_ifs <;> simp
      rw [h1, h2, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Complex.ofReal_re]
    have hle : frobNormSq (P - Q) ≤ 2 * (Q - Q * Q).trace.re := by
      rw [← frobNormSq_conj_unitary hUr (P - Q), hdiag, frobNormSq_def, htr_sub, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp only [Matrix.diagonal_apply_eq]
        by_cases hr : (1 / 2 : ℝ) ≤ ev r
        · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
          simp only [ind, hrS, ↓reduceIte]
          rw [show (1 : ℂ) - (ev r : ℂ) = ((1 - ev r : ℝ) : ℂ) by simp, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
          nlinarith [hev_bounds r]
        · have hrS : r ∉ S := fun h ↦ hr (Finset.mem_filter.mp h).2
          simp only [ind, hrS, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
          nlinarith [hev_bounds r]
      · intro s _ hsr; simp [Ne.symm hsr]
      · simp
    calc frobNormSq (P - Q) / (K : ℝ)
        ≤ 2 * ((Q - Q * Q).trace.re / (K : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hK_pos.le
      _ ≤ 2 * δ_q := mul_le_mul_of_nonneg_left hproj zero_le_two
  have htr_diff : |(P.trace.re - Q.trace.re) / (K : ℝ)| ≤ Real.sqrt (2 * δ_q) := by
    have _ : NeZero K := ⟨by omega⟩
    have h1 := norm_normalizedTrace_le_sqrt_l2 hK (P - Q)
    rw [CStarMatrix.normalizedTrace_apply, CStarMatrix.ofMatrix.symm_apply_apply,
      matrixTracialL2NormSq_ofMatrix hK] at h1
    have h2 : |(P.trace.re - Q.trace.re) / (K : ℝ)| ≤ ‖(K : ℂ)⁻¹ * (P - Q).trace‖ := by
      have hre : ((K : ℂ)⁻¹ * (P - Q).trace).re = (P.trace.re - Q.trace.re) / (K : ℝ) := by
        rw [Matrix.trace_sub, show (K : ℂ)⁻¹ = (((K : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, inv_mul_eq_div]
      rw [← hre]; exact Complex.abs_re_le_norm _
    exact h2.trans (h1.trans (Real.sqrt_le_sqrt hfrob_PQ))
  have hsqrt_sm : Real.sqrt (2 * δ_q) ≤ 1 / 8 := by
    calc Real.sqrt (2 * δ_q) ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 8 := Real.sqrt_sq (by norm_num)
  have hP_lb : 1 / 8 ≤ (S.card : ℝ) / (K : ℝ) := by
    rw [← hPtr]; have := (abs_le.mp htr_diff).1
    rw [sub_div] at this; linarith
  have hK₀_pos : 1 ≤ S.card := by
    by_contra h0; push Not at h0
    have hcard0 : S.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, zero_div] at hP_lb; linarith
  have hratio : (K : ℝ) / (S.card : ℝ) ≤ 8 := by
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hK₀_pos
    rw [div_le_iff₀ hSpos]
    have := (le_div_iff₀ hK_pos).mp hP_lb; linarith
  exact ⟨S.card, hK₀_pos, P, unitarySubsetCompress U S e, hPh, hP2, hcomp_P, hcomp_PMP,
    hcomp_star, hcomp_mul, hcomp_tr, hcomp_frob, hcomp_norm, hfrob_PQ, hPtr.symm, hratio⟩

private lemma flipDiag_prod_err {K₀ : ℕ} {U : Matrix (Fin K₀) (Fin K₀) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (ev : Fin K₀ → ℝ)
    (A B C : Matrix (Fin K₀) (Fin K₀) ℂ) :
    let ip : Fin K₀ → ℂ := fun r ↦ if 0 ≤ ev r then 1 else 0
    let im : Fin K₀ → ℂ := fun r ↦ if 0 ≤ ev r then 0 else 1
    let Pp : Matrix (Fin K₀) (Fin K₀) ℂ := U * Matrix.diagonal ip * Uᴴ
    let Pm : Matrix (Fin K₀) (Fin K₀) ℂ := U * Matrix.diagonal im * Uᴴ
    let flip : Matrix (Fin K₀) (Fin K₀) ℂ → Matrix (Fin K₀) (Fin K₀) ℂ := fun M ↦
      U * (Matrix.diagonal ip * (Uᴴ * M * U) * Matrix.diagonal ip +
        (Matrix.diagonal im * (Uᴴ * M * U) * Matrix.diagonal im)ᵀ) * Uᴴ
    frobNormSq (flip C - flip A * flip B) =
      frobNormSq (Pp * C * Pp - Pp * A * Pp * B * Pp) +
      frobNormSq (Pm * C * Pm - Pm * B * Pm * A * Pm) := by
  intro ip im Pp Pm flip
  let A' := Uᴴ * A * U
  let B' := Uᴴ * B * U
  let C' := Uᴴ * C * U
  let Dp := Matrix.diagonal ip
  let Dm := Matrix.diagonal im
  have hDpDm : Dp * Dm = 0 := by
    ext i j; simp only [Dp, Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.zero_apply]; split_ifs <;> simp [ip, im]
  have hDmDp : Dm * Dp = 0 := by
    ext i j; simp only [Dp, Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.zero_apply]; split_ifs <;> simp [ip, im]
  have hDp2 : Dp * Dp = Dp := by
    ext i j; simp only [Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [ip]
  have hDm2 : Dm * Dm = Dm := by
    ext i j; simp only [Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [im]
  have hDmt : Dmᵀ = Dm := Matrix.diagonal_transpose im
  have hflip_mul : flip A * flip B =
      U * (Dp * A' * Dp * B' * Dp + (Dm * B' * Dm * A' * Dm)ᵀ) * Uᴴ := by
    dsimp [flip, A', B', Dp, Dm]
    have hmid : (U * (Dp * A' * Dp + (Dm * A' * Dm)ᵀ) * Uᴴ) *
        (U * (Dp * B' * Dp + (Dm * B' * Dm)ᵀ) * Uᴴ) =
        U * ((Dp * A' * Dp + (Dm * A' * Dm)ᵀ) * (Dp * B' * Dp + (Dm * B' * Dm)ᵀ)) * Uᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
    rw [hmid]; congr 2
    have hct1 : (Dp * A' * Dp) * (Dm * B' * Dm)ᵀ = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hDmt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dp Dm, hDpDm, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have hct2 : (Dm * A' * Dm)ᵀ * (Dp * B' * Dp) = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hDmt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dm Dp, hDmDp, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have ht1 : (Dp * A' * Dp) * (Dp * B' * Dp) = Dp * A' * Dp * B' * Dp := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Dp Dp, hDp2]
    have ht2 : (Dm * A' * Dm)ᵀ * (Dm * B' * Dm)ᵀ = (Dm * B' * Dm * A' * Dm)ᵀ := by
      rw [← Matrix.transpose_mul]; congr 1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Dm Dm, hDm2]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hct1, hct2, ht1, ht2, add_zero, zero_add]
  have hLHS : frobNormSq (flip C - flip A * flip B) =
      frobNormSq (Dp * C' * Dp - Dp * A' * Dp * B' * Dp) +
      frobNormSq (Dm * C' * Dm - Dm * B' * Dm * A' * Dm) := by
    have h1 : Uᴴ * (flip C - flip A * flip B) * U =
        (Dp * C' * Dp - Dp * A' * Dp * B' * Dp) + (Dm * C' * Dm - Dm * B' * Dm * A' * Dm)ᵀ := by
      rw [hflip_mul]; dsimp [flip, C', Dp, Dm]
      have hsub : U * (Dp * C' * Dp + (Dm * C' * Dm)ᵀ) * Uᴴ -
          U * (Dp * A' * Dp * B' * Dp + (Dm * B' * Dm * A' * Dm)ᵀ) * Uᴴ =
          U * ((Dp * C' * Dp - Dp * A' * Dp * B' * Dp) +
            (Dm * C' * Dm - Dm * B' * Dm * A' * Dm)ᵀ) * Uᴴ := by
        rw [Matrix.transpose_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; abel
      rw [hsub, ← Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul,
        Matrix.mul_assoc, hUl, Matrix.mul_one]
    rw [← frobNormSq_conj_unitary hUr (flip C - flip A * flip B), h1]
    have htr_frob (X : Matrix (Fin K₀) (Fin K₀) ℂ) : frobNormSq Xᵀ = frobNormSq X := by
      rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]; rfl
    rw [← htr_frob (Dm * C' * Dm - Dm * B' * Dm * A' * Dm), frobNormSq_def, frobNormSq_def,
      frobNormSq_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
    have hp (X : Matrix (Fin K₀) (Fin K₀) ℂ) : (Dp * X * Dp) i j = ip i * X i j * ip j := by
      simp [Dp, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hm (X : Matrix (Fin K₀) (Fin K₀) ℂ) : (Dm * X * Dm) j i = im j * X j i * im i := by
      simp [Dm, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hABp : Dp * A' * Dp * B' * Dp = Dp * (A' * Dp * B') * Dp := by simp [Matrix.mul_assoc]
    have hBAm : Dm * B' * Dm * A' * Dm = Dm * (B' * Dm * A') * Dm := by simp [Matrix.mul_assoc]
    rw [hABp, hBAm, hp, hp, hm, hm]
    by_cases hi : 0 ≤ ev i <;> by_cases hj : 0 ≤ ev j <;> simp [ip, im, hi, hj]
  have hconj3 (P D X : Matrix (Fin K₀) (Fin K₀) ℂ) (hP : Uᴴ * P * U = D) :
      Uᴴ * (P * X * P) * U = D * (Uᴴ * X * U) * D := by
    rw [← hP]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  have hconj5 (P D X Y : Matrix (Fin K₀) (Fin K₀) ℂ) (hP : Uᴴ * P * U = D) :
      Uᴴ * (P * X * P * Y * P) * U = D * (Uᴴ * X * U) * D * (Uᴴ * Y * U) * D := by
    rw [← hP]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul,
      ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  have hPp_eq : frobNormSq (Pp * C * Pp - Pp * A * Pp * B * Pp) =
      frobNormSq (Dp * C' * Dp - Dp * A' * Dp * B' * Dp) := by
    rw [← frobNormSq_conj_unitary hUr]; congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj3 Pp Dp C (unitary_conj_diag hUl ip),
      hconj5 Pp Dp A B (unitary_conj_diag hUl ip)]
  have hPm_eq : frobNormSq (Pm * C * Pm - Pm * B * Pm * A * Pm) =
      frobNormSq (Dm * C' * Dm - Dm * B' * Dm * A' * Dm) := by
    rw [← frobNormSq_conj_unitary hUr]; congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj3 Pm Dm C (unitary_conj_diag hUl im),
      hconj5 Pm Dm B A (unitary_conj_diag hUl im)]
  rw [hLHS, hPp_eq, hPm_eq]

/-- Spectral sign-splitting and block-transpose map for a Hermitian symmetry `J ∈ M_{K₀}(ℂ)`:
produces complementary exact projections `Pp, Pm` (`Pp + Pm = 1`) with
`frobNormSq (J - (Pp - Pm)) ≤ frobNormSq (J^2 - 1)` and a unital `*`-preserving, trace-preserving,
norm-nonincreasing `ℂ`-linear map `flip` that fixes the `Pp` block and transposes the `Pm` block. -/
lemma spectral_sign_split_transpose {K₀ : ℕ} {J : Matrix (Fin K₀) (Fin K₀) ℂ}
    (hJh : J.IsHermitian) :
    ∃ (Pp Pm : Matrix (Fin K₀) (Fin K₀) ℂ)
      (flip : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ),
      Pp.IsHermitian ∧ Pm.IsHermitian ∧
      Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp + Pm = 1 ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
      flip 1 = 1 ∧
      (∀ M, (flip M)ᴴ = flip Mᴴ) ∧
      (∀ M, (flip M).trace = M.trace) ∧
      (∀ M, ‖CStarMatrix.ofMatrix (flip M)‖ ≤ ‖CStarMatrix.ofMatrix M‖) ∧
      frobNormSq (J - (Pp - Pm)) ≤ frobNormSq (J * J - 1) ∧
      (∀ A B C : Matrix (Fin K₀) (Fin K₀) ℂ,
        frobNormSq (flip C - flip A * flip B) =
          frobNormSq (Pp * C * Pp - Pp * A * Pp * B * Pp) +
          frobNormSq (Pm * C * Pm - Pm * B * Pm * A * Pm)) := by
  classical
  let U : Matrix (Fin K₀) (Fin K₀) ℂ := hJh.eigenvectorUnitary
  let ev : Fin K₀ → ℝ := hJh.eigenvalues
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hJh.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hJh.eigenvectorUnitary.2
  let ip : Fin K₀ → ℂ := fun r ↦ if 0 ≤ ev r then 1 else 0
  let im : Fin K₀ → ℂ := fun r ↦ if 0 ≤ ev r then 0 else 1
  let Pp : Matrix (Fin K₀) (Fin K₀) ℂ := U * Matrix.diagonal ip * Uᴴ
  let Pm : Matrix (Fin K₀) (Fin K₀) ℂ := U * Matrix.diagonal im * Uᴴ
  have hip_s (r : Fin K₀) : star (ip r) = ip r := by dsimp [ip]; split_ifs <;> simp
  have him_s (r : Fin K₀) : star (im r) = im r := by dsimp [im]; split_ifs <;> simp
  have hdiag_h (f : Fin K₀ → ℂ) (hf : ∀ r, star (f r) = f r) :
      (Matrix.diagonal f)ᴴ = Matrix.diagonal f := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [hf]
    · simp [hij, Ne.symm hij]
  have hPph : Pp.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Pp]
    simp [Matrix.conjTranspose_mul, hdiag_h ip hip_s, Matrix.mul_assoc]
  have hPmh : Pm.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [Pm]
    simp [Matrix.conjTranspose_mul, hdiag_h im him_s, Matrix.mul_assoc]
  have hPp2 : Pp * Pp = Pp := by
    dsimp [Pp]
    calc U * Matrix.diagonal ip * Uᴴ * (U * Matrix.diagonal ip * Uᴴ)
        = U * (Matrix.diagonal ip * (Uᴴ * U) * Matrix.diagonal ip) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ip * Matrix.diagonal ip) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = U * Matrix.diagonal ip * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext r
          dsimp [ip]; split_ifs <;> simp
  have hPm2 : Pm * Pm = Pm := by
    dsimp [Pm]
    calc U * Matrix.diagonal im * Uᴴ * (U * Matrix.diagonal im * Uᴴ)
        = U * (Matrix.diagonal im * (Uᴴ * U) * Matrix.diagonal im) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal im * Matrix.diagonal im) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = U * Matrix.diagonal im * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext r
          dsimp [im]; split_ifs <;> simp
  have hPsum : Pp + Pm = 1 := by
    dsimp [Pp, Pm]; rw [← Matrix.add_mul, ← Matrix.mul_add]
    have hdiag : Matrix.diagonal ip + Matrix.diagonal im = 1 := by
      ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; dsimp [ip, im]; split_ifs <;> simp
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hUr]
  have hPpm : Pp * Pm = 0 := by
    dsimp [Pp, Pm]
    calc U * Matrix.diagonal ip * Uᴴ * (U * Matrix.diagonal im * Uᴴ)
        = U * (Matrix.diagonal ip * (Uᴴ * U) * Matrix.diagonal im) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ip * Matrix.diagonal im) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = 0 := by
          have hz : Matrix.diagonal ip * Matrix.diagonal im = 0 := by
            ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
              Matrix.zero_apply]; split_ifs <;> simp [ip, im]
          rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  have hPmp : Pm * Pp = 0 := by
    dsimp [Pp, Pm]
    calc U * Matrix.diagonal im * Uᴴ * (U * Matrix.diagonal ip * Uᴴ)
        = U * (Matrix.diagonal im * (Uᴴ * U) * Matrix.diagonal ip) * Uᴴ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal im * Matrix.diagonal ip) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = 0 := by
          have hz : Matrix.diagonal im * Matrix.diagonal ip = 0 := by
            ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
              Matrix.zero_apply]; split_ifs <;> simp [ip, im]
          rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  let flipDiag : Matrix (Fin K₀) (Fin K₀) ℂ → Matrix (Fin K₀) (Fin K₀) ℂ := fun N ↦
    Matrix.diagonal ip * N * Matrix.diagonal ip + (Matrix.diagonal im * N * Matrix.diagonal im)ᵀ
  let flip : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ :=
    { toFun := fun M ↦ U * flipDiag (Uᴴ * M * U) * Uᴴ
      map_add' := fun M N ↦ by
        dsimp [flipDiag]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add]
        abel
      map_smul' := fun c M ↦ by
        dsimp [flipDiag]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, ← smul_add,
          Matrix.mul_smul, Matrix.smul_mul] }
  have hflip1 : flip 1 = 1 := by
    dsimp [flip, flipDiag]; rw [Matrix.mul_one, hUl]
    have h1 : Matrix.diagonal ip * 1 * Matrix.diagonal ip +
        (Matrix.diagonal im * 1 * Matrix.diagonal im)ᵀ = 1 := by
      ext i j; simp only [Matrix.mul_one, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; dsimp [ip, im]; split_ifs <;> simp
      · simp [hij, Ne.symm hij]
    rw [h1, Matrix.mul_one, hUr]
  have hflip_star (M : Matrix (Fin K₀) (Fin K₀) ℂ) : (flip M)ᴴ = flip Mᴴ := by
    dsimp [flip]
    have hUconj : Uᴴ * Mᴴ * U = (Uᴴ * M * U)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hfd (N : Matrix (Fin K₀) (Fin K₀) ℂ) : (flipDiag N)ᴴ = flipDiag Nᴴ := by
      dsimp [flipDiag]; rw [Matrix.conjTranspose_add]; congr 1
      · simp [Matrix.conjTranspose_mul, hdiag_h ip hip_s, Matrix.mul_assoc]
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal]
        simp [him_s, mul_comm, mul_left_comm]
    rw [hUconj, ← hfd]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hflip_tr (M : Matrix (Fin K₀) (Fin K₀) ℂ) : (flip M).trace = M.trace := by
    dsimp [flip, flipDiag]
    have h1 : (U * (Matrix.diagonal ip * (Uᴴ * M * U) * Matrix.diagonal ip +
        (Matrix.diagonal im * (Uᴴ * M * U) * Matrix.diagonal im)ᵀ) * Uᴴ).trace =
        (Matrix.diagonal ip * (Uᴴ * M * U) * Matrix.diagonal ip +
        (Matrix.diagonal im * (Uᴴ * M * U) * Matrix.diagonal im)ᵀ).trace := by
      rw [Matrix.trace_mul_comm (U * _), ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
    rw [h1, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace, Matrix.trace]
    have hUtr : M.trace = (Uᴴ * M * U).trace := by
      rw [Matrix.trace_mul_comm (Uᴴ * M), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
    rw [hUtr, Matrix.trace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp [ip, im]; split_ifs <;> simp
  have hflip_norm (M : Matrix (Fin K₀) (Fin K₀) ℂ) :
      ‖CStarMatrix.ofMatrix (flip M)‖ ≤ ‖CStarMatrix.ofMatrix M‖ := by
    dsimp [flip]
    rw [cstarMatrix_norm_conj_unitary hUl hUr, ← cstarMatrix_norm_conj_unitary_symm hUl hUr M]
    let N := Uᴴ * M * U
    rw [cstarMatrix_opNorm_le_iff _ (norm_nonneg _)]; intro x
    let xp : Fin K₀ → ℂ := fun r ↦ ip r * x r
    let xm : Fin K₀ → ℂ := fun r ↦ im r * x r
    have hx_split : ∑ r : Fin K₀, ‖x r‖ ^ 2 =
        (∑ r : Fin K₀, ‖xp r‖ ^ 2) + (∑ r : Fin K₀, ‖xm r‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [xp, xm, ip, im]; split_ifs <;> simp
    have hvec_split : ∑ r : Fin K₀, ‖(flipDiag N *ᵥ x) r‖ ^ 2 =
        (∑ r : Fin K₀, ‖((Matrix.diagonal ip * N * Matrix.diagonal ip) *ᵥ xp) r‖ ^ 2) +
        (∑ r : Fin K₀, ‖((Matrix.diagonal im * N * Matrix.diagonal im)ᵀ *ᵥ xm) r‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hv1 : (flipDiag N *ᵥ x) r =
          ((Matrix.diagonal ip * N * Matrix.diagonal ip) *ᵥ xp) r +
          ((Matrix.diagonal im * N * Matrix.diagonal im)ᵀ *ᵥ xm) r := by
        dsimp [flipDiag]; rw [Matrix.add_mulVec, Pi.add_apply]; congr 1
        · simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.mul_diagonal, xp]
          exact Finset.sum_congr rfl fun s _ ↦ by dsimp [ip]; split_ifs <;> ring
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_mul,
            Matrix.mul_diagonal, xm]
          exact Finset.sum_congr rfl fun s _ ↦ by dsimp [im]; split_ifs <;> ring
      rw [hv1]
      by_cases hr : 0 ≤ ev r
      · have hz : ((Matrix.diagonal im * N * Matrix.diagonal im)ᵀ *ᵥ xm) r = 0 := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_mul,
            Matrix.mul_diagonal, im, hr]
        rw [hz, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      · have hz : ((Matrix.diagonal ip * N * Matrix.diagonal ip) *ᵥ xp) r = 0 := by
          simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.mul_diagonal, ip, hr]
        rw [hz, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
    have hNp : ‖CStarMatrix.ofMatrix (Matrix.diagonal ip * N * Matrix.diagonal ip)‖ ≤
        ‖CStarMatrix.ofMatrix N‖ := by
      have hdp : ‖CStarMatrix.ofMatrix (Matrix.diagonal ip)‖ ≤ 1 :=
        cstarMatrix_norm_diagonal_le ip zero_le_one fun r ↦ by dsimp [ip]; split_ifs <;> simp
      calc ‖CStarMatrix.ofMatrix (Matrix.diagonal ip * N * Matrix.diagonal ip)‖
          ≤ ‖CStarMatrix.ofMatrix (Matrix.diagonal ip)‖ * ‖CStarMatrix.ofMatrix N‖ *
            ‖CStarMatrix.ofMatrix (Matrix.diagonal ip)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖CStarMatrix.ofMatrix N‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdp (norm_nonneg _)) hdp (norm_nonneg _)
              (by positivity)
        _ = ‖CStarMatrix.ofMatrix N‖ := by ring
    have hNm : ‖CStarMatrix.ofMatrix (Matrix.diagonal im * N * Matrix.diagonal im)ᵀ‖ ≤
        ‖CStarMatrix.ofMatrix N‖ := by
      rw [cstarMatrix_norm_transpose]
      have hdm : ‖CStarMatrix.ofMatrix (Matrix.diagonal im)‖ ≤ 1 :=
        cstarMatrix_norm_diagonal_le im zero_le_one fun r ↦ by dsimp [im]; split_ifs <;> simp
      calc ‖CStarMatrix.ofMatrix (Matrix.diagonal im * N * Matrix.diagonal im)‖
          ≤ ‖CStarMatrix.ofMatrix (Matrix.diagonal im)‖ * ‖CStarMatrix.ofMatrix N‖ *
            ‖CStarMatrix.ofMatrix (Matrix.diagonal im)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖CStarMatrix.ofMatrix N‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdm (norm_nonneg _)) hdm (norm_nonneg _)
              (by positivity)
        _ = ‖CStarMatrix.ofMatrix N‖ := by ring
    rw [hvec_split, hx_split, mul_add]
    exact add_le_add ((cstarMatrix_opNorm_le_iff _ (norm_nonneg _)).mp hNp xp)
      ((cstarMatrix_opNorm_le_iff _ (norm_nonneg _)).mp hNm xm)
  have hfrob_J : frobNormSq (J - (Pp - Pm)) ≤ frobNormSq (J * J - 1) := by
    have hJdiag : Uᴴ * J * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      conv_lhs => rw [isHermitian_spectral_eq'' hJh]
      exact unitary_conj_diag hUl _
    have hD1 : Uᴴ * (J - (Pp - Pm)) * U =
        Matrix.diagonal (fun r ↦ ((ev r - (if 0 ≤ ev r then 1 else -1) : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hJdiag,
        unitary_conj_diag hUl ip, unitary_conj_diag hUl im]
      ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij; dsimp [ip, im]; split_ifs <;> simp
      · simp [hij]
    have hD2 : Uᴴ * (J * J - 1) * U = Matrix.diagonal (fun r ↦ ((ev r ^ 2 - 1 : ℝ) : ℂ)) := by
      have hJ2 : Uᴴ * (J * J) * U = (Uᴴ * J * U) * (Uᴴ * J * U) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, hJ2, hJdiag, Matrix.diagonal_mul_diagonal,
        Matrix.mul_one, hUl]
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, sq]; split_ifs <;> simp
    rw [← frobNormSq_conj_unitary hUr (J - (Pp - Pm)), ← frobNormSq_conj_unitary hUr (J * J - 1),
      hD1, hD2, frobNormSq_def, frobNormSq_def]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      split_ifs with h0
      · have h1 : |ev r - 1| ≤ |ev r ^ 2 - 1| := by
          rw [show ev r ^ 2 - 1 = (ev r - 1) * (ev r + 1) by ring, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
        rw [← sq_abs (ev r - 1), ← sq_abs (ev r ^ 2 - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · have hneg : ev r < 0 := lt_of_not_ge h0
        have h1 : |ev r - -1| ≤ |ev r ^ 2 - 1| := by
          rw [sub_neg_eq_add, show ev r ^ 2 - 1 = (ev r + 1) * (ev r - 1) by ring, abs_mul]
          exact le_mul_of_one_le_right (abs_nonneg _)
            (by rw [abs_of_neg (by linarith)]; linarith)
        rw [← sq_abs (ev r - -1), ← sq_abs (ev r ^ 2 - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · simp [hrs]
  exact ⟨Pp, Pm, flip, hPph, hPmh, hPp2, hPm2, hPsum, hPpm, hPmp, hflip1, hflip_star, hflip_tr,
    hflip_norm, hfrob_J, fun A B C ↦ flipDiag_prod_err hUl hUr ev A B C⟩

/-- Spectral outlier-eigenvalue cutoff: given matrices `X i` and Hermitian slacks `S i` in
`M_{K₀}(ℂ)` satisfying `frobNormSq ((X i)ᴴ * X i + S i * S i - r_i² · 1) / K₀ ≤ δ_d`, cuts by the
spectral projection `R` of `T = ∑ D_i^2` onto eigenvalues `≤ η` to obtain `K₁ ≥ 1` and a unital
`*`-preserving compression `cut : M_{K₀}(ℂ) →ₗ[ℂ] M_{K₁}(ℂ)` with operator-norm control
`‖cut (X i)‖ ≤ √(r_i² + √η)` for all `i` simultaneously. -/
lemma spectral_norm_cut {K₀ nF : ℕ} (hK₀ : 1 ≤ K₀)
    (X S : Fin nF → Matrix (Fin K₀) (Fin K₀) ℂ) (r : Fin nF → ℝ)
    (hSh : ∀ i, (S i).IsHermitian)
    {η δ_d : ℝ} (hη : 0 < η)
    (hD_err : ∀ i, frobNormSq ((X i)ᴴ * X i + S i * S i - ((r i ^ 2 : ℝ) : ℂ) • 1) /
      (K₀ : ℝ) ≤ δ_d)
    (hmarkov_sm : (nF : ℝ) * δ_d / η ≤ 1 / 2) :
    ∃ (K₁ : ℕ) (_ : 1 ≤ K₁) (R : Matrix (Fin K₀) (Fin K₀) ℂ)
      (cut : Matrix (Fin K₀) (Fin K₀) ℂ →ₗ[ℂ] Matrix (Fin K₁) (Fin K₁) ℂ),
      R.IsHermitian ∧ R * R = R ∧
      cut 1 = 1 ∧
      (∀ M, (cut M)ᴴ = cut Mᴴ) ∧
      (∀ M, (cut M).trace = (R * M * R).trace) ∧
      (∀ M, frobNormSq (cut M) = frobNormSq (R * M * R)) ∧
      (∀ M N, cut M * cut N = cut (R * M * R * N * R)) ∧
      (∀ M, ‖CStarMatrix.ofMatrix (cut M)‖ ≤ ‖CStarMatrix.ofMatrix M‖) ∧
      frobNormSq (1 - R) / (K₀ : ℝ) ≤ (nF : ℝ) * δ_d / η ∧
      (K₀ : ℝ) / (K₁ : ℝ) ≤ 2 ∧
      (∀ i, ‖CStarMatrix.ofMatrix (cut (X i))‖ ≤ Real.sqrt (r i ^ 2 + Real.sqrt η)) := by
  classical
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
  let D : Fin nF → Matrix (Fin K₀) (Fin K₀) ℂ := fun i ↦
    (X i)ᴴ * X i + S i * S i - ((r i ^ 2 : ℝ) : ℂ) • 1
  have hDh (i : Fin nF) : (D i).IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [D]
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, (hSh i).eq]
  let T : Matrix (Fin K₀) (Fin K₀) ℂ := ∑ i : Fin nF, D i * D i
  have hTh : T.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [T]; rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.conjTranspose_mul, (hDh i).eq]
  have hT_quad (u : Fin K₀ → ℂ) :
      (star u ⬝ᵥ (T *ᵥ u)).re = ∑ i : Fin nF, ∑ k : Fin K₀, ‖(D i *ᵥ u) k‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (T *ᵥ u) = ∑ i : Fin nF, star (D i *ᵥ u) ⬝ᵥ (D i *ᵥ u) := by
      dsimp [T]
      have hmv : (∑ i : Fin nF, D i * D i) *ᵥ u = ∑ i : Fin nF, (D i * D i) *ᵥ u := by
        ext k; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
          Finset.sum_mul]
        exact Finset.sum_comm
      rw [hmv, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : D i * D i = (D i)ᴴ * D i := by rw [(hDh i).eq]
      rw [hsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ re_conj_mul_self'' ((D i *ᵥ u) k)
  let U : Matrix (Fin K₀) (Fin K₀) ℂ := hTh.eigenvectorUnitary
  let ev : Fin K₀ → ℝ := hTh.eigenvalues
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hTh.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hTh.eigenvectorUnitary.2
  have hev_nn (k : Fin K₀) : 0 ≤ ev k := by
    obtain ⟨_, he⟩ := unitary_eigen_norm_and_val' hTh k
    have h := hT_quad (fun j ↦ U j k)
    rw [he, Complex.ofReal_re] at h
    dsimp [ev]; rw [h]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let S_good : Finset (Fin K₀) := Finset.univ.filter fun k ↦ ev k ≤ η
  let e : Fin S_good.card ≃ S_good := (S_good.equivFinOfCardEq rfl).symm
  obtain ⟨hRh, hR2, hRtr, hcut_R, hcut_RMR, hcut_star, hcut_mul, hcut_tr, hcut_frob, hcut_norm⟩ :=
    unitarySubsetCompress_props hUl hUr S_good e
  let ind : Fin K₀ → ℂ := fun k ↦ if k ∈ S_good then 1 else 0
  let R : Matrix (Fin K₀) (Fin K₀) ℂ := U * Matrix.diagonal ind * Uᴴ
  let cut := unitarySubsetCompress U S_good e
  have hcut_one : cut 1 = 1 := by rw [← hcut_RMR 1, Matrix.mul_one, hR2, hcut_R]
  have hT_tr : T.trace.re / (K₀ : ℝ) ≤ (nF : ℝ) * δ_d := by
    have htr : T.trace.re = ∑ i : Fin nF, frobNormSq (D i) := by
      dsimp [T]; rw [Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← frobNormSq_eq_trace_conjTranspose_mul, (hDh i).eq]
    rw [htr, Finset.sum_div]
    calc ∑ i : Fin nF, frobNormSq (D i) / (K₀ : ℝ) ≤ ∑ _i : Fin nF, δ_d :=
          Finset.sum_le_sum fun i _ ↦ hD_err i
      _ = (nF : ℝ) * δ_d := by simp
  have h1mR_frob : frobNormSq (1 - R) / (K₀ : ℝ) ≤ (nF : ℝ) * δ_d / η := by
    have h1mR_eq : frobNormSq (1 - R) = ∑ k : Fin K₀, if k ∈ S_good then (0 : ℝ) else 1 := by
      have hdiag : Uᴴ * (1 - R) * U = Matrix.diagonal (fun k ↦ 1 - ind k) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUl, unitary_conj_diag hUl ind]
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [← frobNormSq_conj_unitary hUr (1 - R), hdiag, frobNormSq_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [Matrix.diagonal_apply_eq]; dsimp [ind]; split_ifs <;> simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · simp
    have hT_ev : T.trace.re = ∑ k : Fin K₀, ev k := by
      have h1 : T.trace = (Uᴴ * T * U).trace := by
        rw [Matrix.trace_mul_comm (Uᴴ * T), ← Matrix.mul_assoc U, hUr, Matrix.one_mul]
      have h2 : Uᴴ * T * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
        conv_lhs => rw [isHermitian_spectral_eq'' hTh]
        exact unitary_conj_diag hUl _
      rw [h1, h2, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    have hmarkov : η * frobNormSq (1 - R) ≤ T.trace.re := by
      rw [h1mR_eq, hT_ev, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k ∈ S_good
      · simp [hk, hev_nn k]
      · simp only [hk, ↓reduceIte, mul_one]
        exact (lt_of_not_ge (by simpa [S_good] using hk)).le
    rw [le_div_iff₀ hη, mul_comm, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hmarkov hK₀_pos.le).trans hT_tr
  have hcard_lb : (1 / 2 : ℝ) * (K₀ : ℝ) ≤ (S_good.card : ℝ) := by
    have hsum : (S_good.card : ℝ) + frobNormSq (1 - R) = (K₀ : ℝ) := by
      have h1mR_tr : frobNormSq (1 - R) = (1 - R).trace.re := by
        rw [← frobNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, hRh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hR2]
        congr 2; abel
      rw [h1mR_tr, Matrix.trace_sub, Matrix.trace_one, Complex.sub_re,
        show ((Fintype.card (Fin K₀) : ℂ)).re = (K₀ : ℝ) by simp, hRtr]
      ring
    have hfrob_le : frobNormSq (1 - R) ≤ (1 / 2) * (K₀ : ℝ) :=
      (div_le_iff₀ hK₀_pos).mp (h1mR_frob.trans hmarkov_sm)
    linarith
  have hK₁_pos : 1 ≤ S_good.card := by
    by_contra h0; push Not at h0
    have hc0 : S_good.card = 0 := by omega
    rw [hc0, Nat.cast_zero] at hcard_lb; linarith
  have hratio : (K₀ : ℝ) / (S_good.card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hK₁_pos)]; linarith
  have hnorm_X (i : Fin nF) :
      ‖CStarMatrix.ofMatrix (cut (X i))‖ ≤ Real.sqrt (r i ^ 2 + Real.sqrt η) := by
    rw [cstarMatrix_opNorm_le_iff _ (Real.sqrt_nonneg _)]; intro v
    rw [Real.sq_sqrt (by positivity)]
    let w : Fin K₀ → ℂ := fun k ↦ if h : k ∈ S_good then v (e.symm ⟨k, h⟩) else 0
    let u : Fin K₀ → ℂ := U *ᵥ w
    have hsum_S {α : Type} [AddCommMonoid α] (g : Fin K₀ → α) (hg : ∀ k ∉ S_good, g k = 0) :
        ∑ k : Fin K₀, g k = ∑ j : Fin S_good.card, g (e j).1 := by
      have he_inj : Function.Injective (fun j : Fin S_good.card ↦ (e j).1) :=
        fun _ _ h ↦ e.injective (Subtype.ext h)
      rw [← Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hg k fun hkS ↦ hk ?_
      exact Finset.mem_image.mpr ⟨e.symm ⟨k, hkS⟩, Finset.mem_univ _, by simp⟩
    have hw_norm : ∑ k : Fin K₀, ‖w k‖ ^ 2 = ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
      rw [hsum_S (fun k ↦ ‖w k‖ ^ 2) (fun k hk ↦ by simp [w, hk])]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [w, (e j).2]
    have hu_norm : ∑ k : Fin K₀, ‖u k‖ ^ 2 = ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
      rw [← hw_norm, ← Complex.ofReal_inj]
      have hnorm (z : Fin K₀ → ℂ) : ((∑ k : Fin K₀, ‖z k‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
        simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
      rw [hnorm, hnorm]; dsimp [u]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUl,
        Matrix.vecMul_one]
    have hcut_le_Xu : ∑ j : Fin S_good.card, ‖(cut (X i) *ᵥ v) j‖ ^ 2 ≤
        ∑ k : Fin K₀, ‖(X i *ᵥ u) k‖ ^ 2 := by
      have hact (j : Fin S_good.card) :
          (cut (X i) *ᵥ v) j = ((Uᴴ * X i * U) *ᵥ w) (e j).1 := by
        simp only [Matrix.mulVec, dotProduct, cut, unitarySubsetCompress, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.submatrix_apply]
        rw [hsum_S (fun k ↦ (Uᴴ * X i * U) (e j).1 k * w k) (fun k hk ↦ by simp [w, hk])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [w, (e l).2]
      have hU_iso : ∑ k : Fin K₀, ‖((Uᴴ * X i * U) *ᵥ w) k‖ ^ 2 =
          ∑ k : Fin K₀, ‖(X i *ᵥ u) k‖ ^ 2 := by
        have hv : (Uᴴ * X i * U) *ᵥ w = Uᴴ *ᵥ (X i *ᵥ u) := by
          dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [hv, ← Complex.ofReal_inj]
        have hnorm (z : Fin K₀ → ℂ) : ((∑ k : Fin K₀, ‖z k‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
          simp [dotProduct, Complex.conj_mul', Complex.ofReal_sum]
        rw [hnorm, hnorm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.conjTranspose_conjTranspose, hUr, Matrix.vecMul_one]
      rw [← hU_iso]
      calc ∑ j : Fin S_good.card, ‖(cut (X i) *ᵥ v) j‖ ^ 2
          = ∑ j : Fin S_good.card, ‖((Uᴴ * X i * U) *ᵥ w) (e j).1‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hact]
        _ ≤ ∑ k : Fin K₀, ‖((Uᴴ * X i * U) *ᵥ w) k‖ ^ 2 := by
            have he_inj : Function.Injective (fun j : Fin S_good.card ↦ (e j).1) :=
              fun _ _ h ↦ e.injective (Subtype.ext h)
            calc ∑ j : Fin S_good.card, ‖((Uᴴ * X i * U) *ᵥ w) (e j).1‖ ^ 2
                = ∑ k ∈ Finset.univ.image (fun j : Fin S_good.card ↦ (e j).1),
                    ‖((Uᴴ * X i * U) *ᵥ w) k‖ ^ 2 :=
                  (Finset.sum_image (f := fun k ↦ ‖((Uᴴ * X i * U) *ᵥ w) k‖ ^ 2)
                    (fun _ _ _ _ h ↦ he_inj h)).symm
              _ ≤ ∑ k : Fin K₀, ‖((Uᴴ * X i * U) *ᵥ w) k‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ sq_nonneg _
    have hTu : (star u ⬝ᵥ (T *ᵥ u)).re ≤ η * ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
      have h1 : star u ⬝ᵥ (T *ᵥ u) = ∑ k : Fin K₀, (ev k : ℂ) * (star (w k) * w k) := by
        dsimp [u]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hTd : Uᴴ * T * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
          conv_lhs => rw [isHermitian_spectral_eq'' hTh]
          exact unitary_conj_diag hUl _
        rw [hTd]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.star_def]; ring
      rw [h1, Complex.re_sum, ← hw_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_conj_mul_self'']
      by_cases hk : k ∈ S_good
      · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hk).2 (sq_nonneg _)
      · simp [w, hk]
    have hDu_norm : ∑ k : Fin K₀, ‖(D i *ᵥ u) k‖ ^ 2 ≤ η * ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
      rw [hT_quad u] at hTu
      exact (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hTu
    have hDu_inner : |(star u ⬝ᵥ (D i *ᵥ u)).re| ≤
        Real.sqrt η * ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K₀))
        (fun k ↦ ‖u k‖) (fun k ↦ ‖(D i *ᵥ u) k‖)
      have htri : |(star u ⬝ᵥ (D i *ᵥ u)).re| ≤ ∑ k : Fin K₀, ‖u k‖ * ‖(D i *ᵥ u) k‖ := by
        rw [dotProduct, Complex.re_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        exact (Complex.abs_re_le_norm _).trans (by simp)
      have hsq : |(star u ⬝ᵥ (D i *ᵥ u)).re| ^ 2 ≤
          (Real.sqrt η * ∑ j : Fin S_good.card, ‖v j‖ ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hη.le]
        calc |(star u ⬝ᵥ (D i *ᵥ u)).re| ^ 2
            ≤ (∑ k : Fin K₀, ‖u k‖ * ‖(D i *ᵥ u) k‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 2
          _ ≤ (∑ k : Fin K₀, ‖u k‖ ^ 2) * (∑ k : Fin K₀, ‖(D i *ᵥ u) k‖ ^ 2) := hcs
          _ ≤ (∑ j : Fin S_good.card, ‖v j‖ ^ 2) *
              (η * ∑ j : Fin S_good.card, ‖v j‖ ^ 2) := by
              rw [hu_norm]
              exact mul_le_mul_of_nonneg_left hDu_norm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = η * (∑ j : Fin S_good.card, ‖v j‖ ^ 2) ^ 2 := by ring
      exact (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hsq
    have hX_id : (∑ k : Fin K₀, ‖(X i *ᵥ u) k‖ ^ 2) + (∑ k : Fin K₀, ‖(S i *ᵥ u) k‖ ^ 2) =
        r i ^ 2 * (∑ j : Fin S_good.card, ‖v j‖ ^ 2) + (star u ⬝ᵥ (D i *ᵥ u)).re := by
      have h1 : (star u ⬝ᵥ (((X i)ᴴ * X i) *ᵥ u)).re = ∑ k : Fin K₀, ‖(X i *ᵥ u) k‖ ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct,
          Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ re_conj_mul_self'' ((X i *ᵥ u) k)
      have h2 : (star u ⬝ᵥ ((S i * S i) *ᵥ u)).re = ∑ k : Fin K₀, ‖(S i *ᵥ u) k‖ ^ 2 := by
        have hsq : S i * S i = (S i)ᴴ * S i := by rw [(hSh i).eq]
        rw [hsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
          dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ re_conj_mul_self'' ((S i *ᵥ u) k)
      have h3 : (star u ⬝ᵥ ((((r i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin K₀) (Fin K₀) ℂ)) *ᵥ u)).re =
          r i ^ 2 * ∑ j : Fin S_good.card, ‖v j‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hu_norm]
        congr 1; rw [dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ re_conj_mul_self'' (u k)
      have hD_exp : (star u ⬝ᵥ (D i *ᵥ u)).re =
          (star u ⬝ᵥ (((X i)ᴴ * X i) *ᵥ u)).re + (star u ⬝ᵥ ((S i * S i) *ᵥ u)).re -
          (star u ⬝ᵥ ((((r i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin K₀) (Fin K₀) ℂ)) *ᵥ u)).re := by
        dsimp [D]; rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          Complex.sub_re, Complex.add_re]
      linarith
    have hS_nn : 0 ≤ ∑ k : Fin K₀, ‖(S i *ᵥ u) k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hDu_ub := (abs_le.mp hDu_inner).2
    linarith
  exact ⟨S_good.card, hK₁_pos, R, cut, hRh, hR2, hcut_one, hcut_star, hcut_tr, hcut_frob,
    hcut_mul, hcut_norm, h1mR_frob, hratio, hnorm_X⟩

end SpectralCompression

end VonNeumannAlgebra
