module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Hermitian Spectral Theorem and Singular Value Decomposition

Over Hamilton's division ring $\mathbb{H}$ of real quaternions, every Hermitian matrix
$H \in M_n(\mathbb{H})$ ($H^* = H$) corresponds under the symplectic complex adjoint
representation $\chi_n : M_n(\mathbb{H}) \hookrightarrow M_{n \sqcup n}(\mathbb{C})$ to a complex
Hermitian matrix. Pulling back a complex unit eigenvector of $\chi_n(H)$ along the column
coordinate equivalence $\Phi_n : \mathbb{H}^n \xrightarrow{\sim} \mathbb{C}^{n \sqcup n}$ produces
a unit right eigenvector of $H$ with a real eigenvalue. Combined with the transitivity of the
compact symplectic group $\mathrm{U}_n(\mathbb{H}) = \mathrm{Sp}(n)$ on the unit sphere of
$\mathbb{H}^n$, induction on dimension yields full $\mathrm{Sp}(n)$ unitary diagonalization of
every finite-dimensional quaternionic Hermitian matrix.

The same sphere-transitivity induction extends any $\mathbb{H}$-orthonormal $r$-tuple in
$\mathbb{H}^{n_1}$ ($r \le n_1$) to a unitary matrix $U \in \mathrm{U}_{n_1}(\mathbb{H})$.
Applying spectral diagonalization to the Hermitian Gram matrix $A^* A$ (or $A A^*$ when
$n_1 < n_2$), normalizing the nonzero columns of $A V$, extending to a unitary matrix, and
permuting columns into diagonal alignment establishes the **quaternionic singular value
decomposition (QSVD)** $A = U \Sigma V^*$ for every rectangular quaternionic matrix
$A \in M_{n_1 \times n_2}(\mathbb{H})$.

## Main declarations

* `Matrix.IsHermitian.exists_real_eigenpair_quaternion`: every quaternionic Hermitian matrix on a
  nonempty finite index set admits a real eigenvalue $\mu \in \mathbb{R}$ and a unit eigenvector
  $v \in \mathbb{H}^n$ with $v^* v = 1$ and $H v = \mu v$.
* `Matrix.IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal`,
  `Matrix.IsHermitian.exists_quatUnitary_mul_diagonal_mul_conjTranspose`: the **quaternionic
  Hermitian spectral theorem** — every quaternionic Hermitian matrix $H$ is unitarily diagonalizable
  as $U^* H U = \mathrm{diag}(d)$ (equivalently $H = U\,\mathrm{diag}(d)\,U^*$) with
  $U \in \mathrm{U}_n(\mathbb{H})$ and $d : n \to \mathbb{R}$.
* `Matrix.diag_nonneg_of_conjTranspose_mul_self_quat`,
  `Matrix.exists_quatUnitary_conjTranspose_mul_self_eq_diagonal`: every diagonalization of a
  quaternionic Gram matrix $A^* A$ has nonnegative real diagonal entries, and every rectangular
  quaternionic matrix $A$ admits a nonnegative real unitary diagonalization of $A^* A$.
* `Matrix.exists_quatUnitary_ext_orthonormal`: every $\mathbb{H}$-orthonormal $r$-tuple in
  $\mathbb{H}^n$ ($r \le n$) extends to the first $r$ columns of a quaternionic unitary matrix
  $U \in \mathrm{U}_n(\mathbb{H})$.
* `Matrix.exists_quatSVD`: the **quaternionic singular value decomposition (QSVD)** — every
  rectangular matrix $A \in M_{n_1 \times n_2}(\mathbb{H})$ factors as $A = U \Sigma V^*$ with
  $U \in \mathrm{U}_{n_1}(\mathbb{H})$, $V \in \mathrm{U}_{n_2}(\mathbb{H})$, and nonnegative real
  rectangular diagonal $\Sigma \in M_{n_1 \times n_2}(\mathbb{R})$.
* `Matrix.exists_isHermitian_nondiag_quat_fin_two`, `Matrix.exists_not_isHermitian_quat_fin_two`,
  `Matrix.exists_nonzero_quatSVD_rect`: explicit non-vacuity and sharpness witnesses on `Fin 2`
  and `Fin 2 × Fin 3`.
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### Private unitary, block-lifting, and inner-product helpers -/

private theorem conjTranspose_mul_self_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.1ᴴ * U.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.2.1

private theorem mul_conjTranspose_self_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.2.2

private theorem star_mulVec_dotProduct_mulVec_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) (x y : n → ℍ[ℝ]) :
    star (U.1 *ᵥ x) ⬝ᵥ (U.1 *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    conjTranspose_mul_self_of_unitary U, Matrix.vecMul_one]

private theorem star_conjTranspose_mulVec_dotProduct_of_unitary {n : Type*} [Fintype n]
    [DecidableEq n] (U : unitary (Matrix n n ℍ[ℝ])) (x y : n → ℍ[ℝ]) :
    star (U.1ᴴ *ᵥ x) ⬝ᵥ (U.1ᴴ *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, mul_conjTranspose_self_of_unitary U, Matrix.vecMul_one]

private theorem exists_quatUnitary_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (i : n) {v : n → ℍ[ℝ]} (hv : star v ⬝ᵥ v = 1) :
    ∃ U : unitary (Matrix n n ℍ[ℝ]), U.1 *ᵥ Pi.single i 1 = v := by
  let x : PiLp 2 (fun _ : n ↦ ℍ[ℝ]) := WithLp.toLp 2 v
  have hxsq : ‖x‖ ^ 2 = 1 := by
    have h := TauCeti.star_dotProduct_self_ofLp x
    rw [WithLp.ofLp_toLp, hv] at h
    exact Quaternion.coe_inj.mp h.symm
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  obtain ⟨U, hU⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq i hx
  refine ⟨U, ?_⟩
  have h := congrArg WithLp.ofLp hU
  simpa [TauCeti.quaternionUnitaryIsometry_apply, x] using h

private def liftFinSucc {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℍ[ℝ]) (fun j' ↦ A i' j') j) i

private theorem liftFinSucc_zero_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A 0 0 = 1 :=
  rfl

private theorem liftFinSucc_zero_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (j : Fin k) :
    liftFinSucc A 0 j.succ = 0 :=
  rfl

private theorem liftFinSucc_succ_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i : Fin k) :
    liftFinSucc A i.succ 0 = 0 :=
  rfl

private theorem liftFinSucc_succ_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i j : Fin k) :
    liftFinSucc A i.succ j.succ = A i j :=
  rfl

private theorem liftFinSucc_one {k : ℕ} :
    liftFinSucc (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftFinSucc_zero_zero]
  · simp [liftFinSucc_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [liftFinSucc_succ_zero]
  · simp [liftFinSucc_succ_succ, Matrix.one_apply]

private theorem liftFinSucc_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSucc A)ᴴ = liftFinSucc Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.conjTranspose_apply]

private theorem liftFinSucc_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A * liftFinSucc B = liftFinSucc (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_zero_zero, liftFinSucc_zero_succ,
      liftFinSucc_succ_zero, liftFinSucc_succ_succ]

private theorem liftFinSucc_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSucc U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [liftFinSucc_conjTranspose, liftFinSucc_mul, liftFinSucc_mul, hU.1, hU.2, liftFinSucc_one]
  exact ⟨rfl, rfl⟩

private theorem liftFinSucc_mulVec_cons {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ])
    (a : ℍ[ℝ]) (v : Fin k → ℍ[ℝ]) :
    liftFinSucc A *ᵥ Fin.cons a v = Fin.cons a (A *ᵥ v) := by
  funext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, liftFinSucc_zero_zero,
      liftFinSucc_zero_succ, liftFinSucc_succ_zero, liftFinSucc_succ_succ]

private theorem liftFinSucc_mulVec_single_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc A *ᵥ Pi.single (0 : Fin (k + 1)) 1 = Pi.single 0 1 := by
  have h0 : (Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ]) : Fin (k + 1) → ℍ[ℝ]) =
      Fin.cons 1 (0 : Fin k → ℍ[ℝ]) := by
    funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp
  rw [h0, liftFinSucc_mulVec_cons, Matrix.mulVec_zero]

private theorem liftFinSucc_mulVec_single_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ])
    (j : Fin k) :
    liftFinSucc A *ᵥ Pi.single j.succ (1 : ℍ[ℝ]) = Fin.cons 0 (A *ᵥ Pi.single j 1) := by
  have hs : (Pi.single j.succ (1 : ℍ[ℝ]) : Fin (k + 1) → ℍ[ℝ]) =
      Fin.cons 0 (Pi.single j 1) := by
    funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp
    · by_cases h : i' = j <;> simp [h]
  rw [hs, liftFinSucc_mulVec_cons]

private theorem reindex_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) :
    Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  constructor
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.2, Matrix.submatrix_one_equiv]

/-! ### Quaternionic Hermitian spectral theorem -/

section SpectralTheorem

/-- **Real unit eigenpair of a quaternionic Hermitian matrix**: every Hermitian matrix
$H \in M_n(\mathbb{H})$ on a nonempty finite index set admits a real eigenvalue $\mu \in \mathbb{R}$
and a unit eigenvector $v \in \mathbb{H}^n$ satisfying $v^* v = 1$ and $H v = \mu v$. -/
theorem IsHermitian.exists_real_eigenpair_quaternion {n : Type*} [Fintype n] [Nonempty n]
    {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (μ : ℝ) (v : n → ℍ[ℝ]), star v ⬝ᵥ v = 1 ∧ H *ᵥ v = μ • v := by
  classical
  have hC : (quatToComplex H).IsHermitian := isHermitian_quatToComplex_iff.mpr hH
  let i₀ : n := Classical.arbitrary n
  let μ : ℝ := hC.eigenvalues (Sum.inl i₀)
  let e : EuclideanSpace ℂ (n ⊕ n) := hC.eigenvectorBasis (Sum.inl i₀)
  let w : n ⊕ n → ℂ := ⇑e
  let v : n → ℍ[ℝ] := (Quaternion.vecToComplex n).symm w
  have hw_eig : quatToComplex H *ᵥ w = μ • w := hC.mulVec_eigenvectorBasis (Sum.inl i₀)
  have he_norm : ‖e‖ = 1 := hC.eigenvectorBasis.orthonormal.1 (Sum.inl i₀)
  have hw_re : (star w ⬝ᵥ w).re = 1 := by
    have hsq : ∑ s : n ⊕ n, ‖w s‖ ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : n ⊕ n ↦ ℂ) e
      rw [he_norm, one_pow] at h
      exact h.symm
    rw [dotProduct, Complex.re_sum]
    have hterm : ∀ s : n ⊕ n, (star (w s) * w s).re = ‖w s‖ ^ 2 := fun s ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp_rw [Pi.star_apply, hterm]
    exact hsq
  refine ⟨μ, v, ?_, ?_⟩
  · have hre : (star v ⬝ᵥ v).re = 1 := by
      rw [Quaternion.re_star_dotProduct, LinearEquiv.apply_symm_apply]
      exact hw_re
    rw [TauCeti.star_dotProduct_self_quaternion] at hre ⊢
    change (∑ k : n, Quaternion.normSq (v k)) = 1 at hre
    rw [hre, Quaternion.coe_one]
  · apply (Quaternion.vecToComplex n).injective
    rw [vecToComplex_mulVec, LinearEquiv.apply_symm_apply, hw_eig, map_smul,
      LinearEquiv.apply_symm_apply]

private theorem IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_fin :
    ∀ {k : ℕ} {H : Matrix (Fin k) (Fin k) ℍ[ℝ]}, H.IsHermitian →
      ∃ (U : unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) (d : Fin k → ℝ),
        U.1ᴴ * H * U.1 = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))
  | 0, H, _ => by
      refine ⟨1, Fin.elim0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  | k + 1, H, hH => by
      obtain ⟨μ, v, hv, hHv⟩ := hH.exists_real_eigenpair_quaternion
      obtain ⟨U₁, hU₁⟩ := exists_quatUnitary_mulVec_single (0 : Fin (k + 1)) hv
      let H₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := U₁.1ᴴ * H * U₁.1
      have hH₁ : H₁.IsHermitian := isHermitian_conjTranspose_mul_mul U₁.1 hH
      have hH₁0 : H₁ *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        calc
          H₁ *ᵥ Pi.single 0 1 = U₁.1ᴴ *ᵥ (H *ᵥ (U₁.1 *ᵥ Pi.single 0 1)) := by
            simp only [H₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = U₁.1ᴴ *ᵥ (μ • v) := by rw [hU₁, hHv]
          _ = μ • (U₁.1ᴴ *ᵥ (U₁.1 *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, ← hU₁]
          _ = μ • Pi.single 0 1 := by
            rw [Matrix.mulVec_mulVec, conjTranspose_mul_self_of_unitary U₁, Matrix.one_mulVec]
      have hH₁_col0 : ∀ i : Fin (k + 1), H₁ i 0 = if i = 0 then (μ : ℍ[ℝ]) else 0 := fun i ↦ by
        have hi := congr_fun hH₁0 i
        rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply] at hi
        by_cases h0 : i = 0
        · subst h0
          rw [Pi.single_eq_same, ← Quaternion.coe_mul_eq_smul, mul_one] at hi
          simpa using hi
        · simpa [h0] using hi
      have hH₁_row0 : ∀ j : Fin (k + 1), H₁ 0 j = if j = 0 then (μ : ℍ[ℝ]) else 0 := fun j ↦ by
        have hsym : H₁ 0 j = star (H₁ j 0) := by
          have := congr_fun₂ hH₁.eq 0 j
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hsym, hH₁_col0 j]
        split_ifs <;> simp
      let H' : Matrix (Fin k) (Fin k) ℍ[ℝ] := H₁.submatrix Fin.succ Fin.succ
      have hH' : H'.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hH₁.eq]
      obtain ⟨U', d', hU'⟩ :=
        IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_fin hH'
      let L : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) :=
        ⟨liftFinSucc U'.1, liftFinSucc_mem_unitary U'.2⟩
      refine ⟨U₁ * L, Fin.cons μ d', ?_⟩
      have hconj : (U₁ * L).1ᴴ * H * (U₁ * L).1 = L.1ᴴ * H₁ * L.1 := by
        simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, H₁, Matrix.mul_assoc]
      rw [hconj]
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
          liftFinSucc_zero_zero, liftFinSucc_zero_succ, liftFinSucc_succ_zero, hH₁_col0]
      · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
          liftFinSucc_zero_zero, liftFinSucc_zero_succ, hH₁_row0, (Fin.succ_ne_zero j').symm]
      · simp [L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
          liftFinSucc_zero_zero, liftFinSucc_succ_zero, hH₁_col0]
      · have hij := congr_fun₂ hU' i' j'
        simpa [L, H', Matrix.mul_apply, Fin.sum_univ_succ, liftFinSucc_conjTranspose,
          liftFinSucc_zero_zero, liftFinSucc_zero_succ, liftFinSucc_succ_zero,
          liftFinSucc_succ_succ, Matrix.diagonal_apply] using hij

/-- **Quaternionic Hermitian spectral theorem (conjugation form)**: for every finite index set `n`
and every Hermitian matrix $H \in M_n(\mathbb{H})$, there exist a quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$ and a real tuple $d : n \to \mathbb{R}$ such that
$U^* H U = \mathrm{diag}(d)$. -/
theorem IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      U.1ᴴ * H * U.1 = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let Hfin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] := Matrix.reindex e e H
  have hHfin : Hfin.IsHermitian := by
    change (Matrix.reindex e e H)ᴴ = Matrix.reindex e e H
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hH.eq]
  obtain ⟨Ufin, dfin, hdiag⟩ :=
    IsHermitian.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_fin hHfin
  refine ⟨⟨Matrix.reindex e.symm e.symm Ufin.1, reindex_mem_unitary e.symm Ufin.2⟩, dfin ∘ e, ?_⟩
  have hmul : (Matrix.reindex e.symm e.symm Ufin.1)ᴴ * H * Matrix.reindex e.symm e.symm Ufin.1 =
      Matrix.reindex e.symm e.symm (Ufin.1ᴴ * Hfin * Ufin.1) := by
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.reindex_apply]
    have hH' : H = Hfin.submatrix e e := Matrix.ext fun i j ↦ by simp [Hfin]
    conv_lhs => rw [hH']
    change (Ufin.1ᴴ.submatrix e e * Hfin.submatrix e e) * Ufin.1.submatrix e e =
      (Ufin.1ᴴ * Hfin * Ufin.1).submatrix e e
    rw [Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_mul_equiv _ _ _ e]
  rw [hmul, hdiag, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

/-- **Quaternionic Hermitian spectral theorem (factorization form)**: for every finite index set `n`
and every Hermitian matrix $H \in M_n(\mathbb{H})$, there exist a quaternionic unitary matrix
$U \in \mathrm{U}_n(\mathbb{H})$ and a real tuple $d : n \to \mathbb{R}$ such that
$H = U\,\mathrm{diag}(d)\,U^*$. -/
theorem IsHermitian.exists_quatUnitary_mul_diagonal_mul_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      H = U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.1ᴴ := by
  obtain ⟨U, d, hU⟩ := hH.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
  refine ⟨U, d, ?_⟩
  calc
    H = (U.1 * U.1ᴴ) * H * (U.1 * U.1ᴴ) := by
      rw [mul_conjTranspose_self_of_unitary U, Matrix.one_mul, Matrix.mul_one]
    _ = U.1 * (U.1ᴴ * H * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.1ᴴ := by rw [hU]

/-- Every unitary diagonalization $U^* (A^* A) U = \mathrm{diag}(d)$ of a quaternionic Gram matrix
$A^* A$ has nonnegative real diagonal entries $d_i \ge 0$. -/
theorem diag_nonneg_of_conjTranspose_mul_self_quat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℍ[ℝ]) (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ)
    (hU : U.1ᴴ * (Aᴴ * A) * U.1 = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) :
    ∀ i, 0 ≤ d i := by
  intro i
  let B : Matrix m n ℍ[ℝ] := A * U.1
  have hB : Bᴴ * B = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := by
    calc
      Bᴴ * B = U.1ᴴ * Aᴴ * (A * U.1) := by rw [Matrix.conjTranspose_mul]
      _ = U.1ᴴ * (Aᴴ * A) * U.1 := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := hU
  have hii : star (B.col i) ⬝ᵥ B.col i = (d i : ℍ[ℝ]) := by
    have h := congr_fun₂ hB i i
    simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply] using h
  rw [TauCeti.star_dotProduct_self_quaternion, Quaternion.coe_inj] at hii
  rw [← hii]
  exact Finset.sum_nonneg fun k _ ↦ Quaternion.normSq_nonneg

/-- **Nonnegative unitary diagonalization of a quaternionic Gram matrix**: for every rectangular
quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$, there exist $V \in \mathrm{U}_n(\mathbb{H})$
and $d : n \to \mathbb{R}$ with $d_i \ge 0$ such that $V^* (A^* A) V = \mathrm{diag}(d)$. -/
theorem exists_quatUnitary_conjTranspose_mul_self_eq_diagonal {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    ∃ (V : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧ V.1ᴴ * (Aᴴ * A) * V.1 = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
  obtain ⟨V, d, hV⟩ := (Matrix.isHermitian_conjTranspose_mul_self A)
    |>.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
  exact ⟨V, d, diag_nonneg_of_conjTranspose_mul_self_quat A V d hV, hV⟩

end SpectralTheorem

/-! ### Quaternionic orthonormal extension and rectangular SVD -/

section SingularValue

/-- **Extension of quaternionic orthonormal tuples**: every $\mathbb{H}$-orthonormal $r$-tuple
$v_0, \dots, v_{r-1} \in \mathbb{H}^n$ with $r \le n$ extends to the first $r$ columns of a
quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$. -/
theorem exists_quatUnitary_ext_orthonormal :
    ∀ {r n : ℕ} (hr : r ≤ n) (v : Fin r → Fin n → ℍ[ℝ]),
      (∀ a b, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) →
      ∃ U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
        ∀ a : Fin r, U.1 *ᵥ Pi.single (Fin.castLE hr a) 1 = v a
  | 0, n, _, _, _ => ⟨1, fun a ↦ Fin.elim0 a⟩
  | r + 1, 0, hr, _, _ => by omega
  | r + 1, m + 1, hr, v, hv => by
      have hv0 : star (v 0) ⬝ᵥ v 0 = 1 := by simpa using hv 0 0
      obtain ⟨U₁, hU₁⟩ := exists_quatUnitary_mulVec_single (0 : Fin (m + 1)) hv0
      let w : Fin r → Fin (m + 1) → ℍ[ℝ] := fun a ↦ U₁.1ᴴ *ᵥ v a.succ
      have hw0 : ∀ a : Fin r, w a 0 = 0 := fun a ↦ by
        have hdot : star (Pi.single (0 : Fin (m + 1)) (1 : ℍ[ℝ])) ⬝ᵥ w a = w a 0 := by
          rw [dotProduct, Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne hj]
          · intro h
            exact (h (Finset.mem_univ _)).elim
        have hU₁w : U₁.1 *ᵥ w a = v a.succ := by
          rw [Matrix.mulVec_mulVec, mul_conjTranspose_self_of_unitary U₁, Matrix.one_mulVec]
        rw [← hdot, ← star_mulVec_dotProduct_mulVec_of_unitary U₁, hU₁, hU₁w, hv 0 a.succ]
        simp [(Fin.succ_ne_zero a).symm]
      let w' : Fin r → Fin m → ℍ[ℝ] := fun a i ↦ w a i.succ
      have hw_cons : ∀ a : Fin r, Fin.cons 0 (w' a) = w a := fun a ↦ by
        funext i
        refine Fin.cases ?_ (fun i' ↦ rfl) i
        simp [hw0 a]
      have hw'_ortho : ∀ a b : Fin r, star (w' a) ⬝ᵥ w' b = if a = b then 1 else 0 := by
        intro a b
        have hsum : star (w a) ⬝ᵥ w b = star (w' a) ⬝ᵥ w' b := by
          simp [dotProduct, Fin.sum_univ_succ, hw0 a, w']
        rw [← hsum, star_conjTranspose_mulVec_dotProduct_of_unitary U₁, hv a.succ b.succ]
        simp
      have hr' : r ≤ m := Nat.le_of_succ_le_succ hr
      obtain ⟨U', hU'⟩ := exists_quatUnitary_ext_orthonormal hr' w' hw'_ortho
      let L : unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ]) :=
        ⟨liftFinSucc U'.1, liftFinSucc_mem_unitary U'.2⟩
      refine ⟨U₁ * L, fun a ↦ ?_⟩
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · change (U₁.1 * liftFinSucc U'.1) *ᵥ Pi.single (0 : Fin (m + 1)) 1 = v 0
        rw [← Matrix.mulVec_mulVec, liftFinSucc_mulVec_single_zero, hU₁]
      · have hcast : Fin.castLE hr a'.succ = (Fin.castLE hr' a').succ := rfl
        rw [hcast]
        change (U₁.1 * liftFinSucc U'.1) *ᵥ Pi.single (Fin.castLE hr' a').succ 1 = v a'.succ
        rw [← Matrix.mulVec_mulVec, liftFinSucc_mulVec_single_succ, hU' a', hw_cons a',
          Matrix.mulVec_mulVec, mul_conjTranspose_self_of_unitary U₁, Matrix.one_mulVec]

private theorem permMatrix_mem_unitary_quat {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : σ.permMatrix ℍ[ℝ] ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, mul_inv_cancel, inv_mul_cancel,
    Matrix.permMatrix_one]
  exact ⟨rfl, rfl⟩

private theorem permMatrix_mulVec_single_quat {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (x : n) :
    σ.permMatrix ℍ[ℝ] *ᵥ Pi.single (σ x) 1 = Pi.single x 1 := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ x)]
  · by_cases hi : i = x
    · subst hi
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · have hne : σ i ≠ σ x := fun h ↦ hi (σ.injective h)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hi, hne]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem exists_quatSVD_of_le {n₁ n₂ : ℕ} (h : n₂ ≤ n₁)
    (A : Matrix (Fin n₁) (Fin n₂) ℍ[ℝ]) :
    ∃ (U : unitary (Matrix (Fin n₁) (Fin n₁) ℍ[ℝ]))
      (V : unitary (Matrix (Fin n₂) (Fin n₂) ℍ[ℝ]))
      (S : Matrix (Fin n₁) (Fin n₂) ℝ),
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, 0 ≤ S i j) ∧
      A = U.1 * S.map Quaternion.coe * V.1ᴴ := by
  obtain ⟨V, d, hd, hV⟩ := exists_quatUnitary_conjTranspose_mul_self_eq_diagonal A
  let B : Matrix (Fin n₁) (Fin n₂) ℍ[ℝ] := A * V.1
  have hBB : Bᴴ * B = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := by
    calc
      Bᴴ * B = V.1ᴴ * Aᴴ * (A * V.1) := by rw [Matrix.conjTranspose_mul]
      _ = V.1ᴴ * (Aᴴ * A) * V.1 := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := hV
  have hBdot : ∀ j₁ j₂ : Fin n₂,
      star (B.col j₁) ⬝ᵥ B.col j₂ = if j₁ = j₂ then (d j₁ : ℍ[ℝ]) else 0 := fun j₁ j₂ ↦ by
    have hij := congr_fun₂ hBB j₁ j₂
    simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply,
      Matrix.diagonal_apply] using hij
  have hBcol_zero : ∀ j : Fin n₂, d j = 0 → B.col j = 0 := by
    intro j hj
    have hdot := hBdot j j
    simp only [↓reduceIte, hj, Quaternion.coe_zero, TauCeti.star_dotProduct_self_quaternion] at hdot
    have hsum : ∑ k : Fin n₁, Quaternion.normSq (B.col j k) = 0 := Quaternion.coe_inj.mp hdot
    funext k
    have hk : Quaternion.normSq (B.col j k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Quaternion.normSq_nonneg).mp hsum k
        (Finset.mem_univ k)
    exact Quaternion.normSq_eq_zero.mp hk
  let supp : Finset (Fin n₂) := Finset.univ.filter (fun j ↦ d j ≠ 0)
  let eS : Fin supp.card ≃ {j : Fin n₂ // j ∈ supp} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  have hS : supp.card ≤ n₁ := by
    calc
      supp.card ≤ (Finset.univ : Finset (Fin n₂)).card := Finset.card_le_univ supp
      _ = n₂ := by simp
      _ ≤ n₁ := h
  let u : Fin supp.card → Fin n₁ → ℍ[ℝ] :=
    fun a ↦ ((Real.sqrt (d (eS a).1))⁻¹ : ℝ) • B.col (eS a).1
  have hu : ∀ a b : Fin supp.card, star (u a) ⬝ᵥ u b = if a = b then 1 else 0 := by
    intro a b
    have hdot : star (u a) ⬝ᵥ u b =
        ((Real.sqrt (d (eS a).1))⁻¹ * (Real.sqrt (d (eS b).1))⁻¹ : ℝ) •
          (star (B.col (eS a).1) ⬝ᵥ B.col (eS b).1) := by
      have hstar : star (u a) = ((Real.sqrt (d (eS a).1))⁻¹ : ℝ) • star (B.col (eS a).1) := by
        funext k
        simp [u]
      rw [hstar, smul_dotProduct, dotProduct_smul, smul_smul, mul_comm]
    rw [hdot, hBdot]
    by_cases hab : a = b
    · subst hab
      have hne : d (eS a).1 ≠ 0 := (Finset.mem_filter.mp (eS a).2).2
      simp only [↓reduceIte]
      rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      have hcalc : (Real.sqrt (d (eS a).1))⁻¹ * (Real.sqrt (d (eS a).1))⁻¹ * d (eS a).1 = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hd _), inv_mul_cancel₀ hne]
      rw [hcalc, Quaternion.coe_one]
    · have hval : (eS a).1 ≠ (eS b).1 := fun heq ↦ hab (eS.injective (Subtype.ext heq))
      simp [hval, hab]
  obtain ⟨U₀, hU₀⟩ := exists_quatUnitary_ext_orthonormal hS u hu
  let f : Fin supp.card → Fin n₁ := Fin.castLE hS
  let g : Fin supp.card → Fin n₁ := fun a ↦ Fin.castLE h (eS a).1
  have hf : Function.Injective f := Fin.castLE_injective hS
  have hg : Function.Injective g :=
    (Fin.castLE_injective h).comp (Subtype.val_injective.comp eS.injective)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let P : unitary (Matrix (Fin n₁) (Fin n₁) ℍ[ℝ]) :=
    ⟨σ.permMatrix ℍ[ℝ], permMatrix_mem_unitary_quat σ⟩
  let U : unitary (Matrix (Fin n₁) (Fin n₁) ℍ[ℝ]) := U₀ * P
  have hU_col : ∀ j : Fin n₂, d j ≠ 0 →
      B.col j = Real.sqrt (d j) • U.1.col (Fin.castLE h j) := by
    intro j hj
    have hjS : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    let a : Fin supp.card := eS.symm ⟨j, hjS⟩
    have ha : (eS a).1 = j := by simp [a]
    have hcol : U.1.col (Fin.castLE h j) = u a := by
      rw [← Matrix.mulVec_single_one]
      have hga : Fin.castLE h j = σ (Fin.castLE hS a) := by
        rw [hσ a]
        simp [g, ha]
      rw [hga]
      change (U₀.1 * σ.permMatrix ℍ[ℝ]) *ᵥ Pi.single (σ (Fin.castLE hS a)) 1 = u a
      rw [← Matrix.mulVec_mulVec, permMatrix_mulVec_single_quat, hU₀ a]
    have hpos : 0 < d j := lt_of_le_of_ne (hd j) (Ne.symm hj)
    have hsq : Real.sqrt (d j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [hcol]
    simp only [u, ha, smul_smul, mul_inv_cancel₀ hsq, one_smul]
  let S : Matrix (Fin n₁) (Fin n₂) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then Real.sqrt (d j) else 0
  refine ⟨U, V, S, ?_, ?_, ?_⟩
  · intro i j hij
    simp [S, hij]
  · intro i j
    by_cases hij : i.val = j.val <;> simp [S, hij, Real.sqrt_nonneg]
  · have hUB : U.1ᴴ * B = S.map Quaternion.coe := by
      refine Matrix.ext fun i j ↦ ?_
      have hentry : (U.1ᴴ * B) i j = star (U.1.col i) ⬝ᵥ B.col j := by
        simp [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
      rw [hentry]
      by_cases hj : d j = 0
      · rw [hBcol_zero j hj, dotProduct_zero]
        by_cases hij : i.val = j.val <;> simp [S, hij, hj]
      · rw [hU_col j hj, dotProduct_smul]
        have hUU : star (U.1.col i) ⬝ᵥ U.1.col (Fin.castLE h j) =
            if i = Fin.castLE h j then 1 else 0 := by
          have h1 := congr_fun₂ (conjTranspose_mul_self_of_unitary U) i (Fin.castLE h j)
          simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply,
            Matrix.one_apply] using h1
        rw [hUU]
        have heq : i = Fin.castLE h j ↔ i.val = j.val := by
          simp [Fin.ext_iff]
        by_cases hij : i.val = j.val
        · have heq' : i = Fin.castLE h j := heq.mpr hij
          simp [S, heq', ← Quaternion.coe_mul_eq_smul]
        · have hne' : i ≠ Fin.castLE h j := mt heq.mp hij
          simp [S, hij, hne']
    calc
      A = (U.1 * U.1ᴴ) * A * (V.1 * V.1ᴴ) := by
        rw [mul_conjTranspose_self_of_unitary U, mul_conjTranspose_self_of_unitary V,
          Matrix.one_mul, Matrix.mul_one]
      _ = U.1 * (U.1ᴴ * B) * V.1ᴴ := by simp only [B, Matrix.mul_assoc]
      _ = U.1 * S.map Quaternion.coe * V.1ᴴ := by rw [hUB]

/-- **Quaternionic Singular Value Decomposition (QSVD)**: every rectangular quaternionic matrix
$A \in M_{n_1 \times n_2}(\mathbb{H})$ factors as $A = U \Sigma V^*$ with quaternionic unitary
matrices $U \in \mathrm{U}_{n_1}(\mathbb{H})$ and $V \in \mathrm{U}_{n_2}(\mathbb{H})$ and a
nonnegative real rectangular diagonal matrix $\Sigma \in M_{n_1 \times n_2}(\mathbb{R})$. -/
theorem exists_quatSVD {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) ℍ[ℝ]) :
    ∃ (U : unitary (Matrix (Fin n₁) (Fin n₁) ℍ[ℝ]))
      (V : unitary (Matrix (Fin n₂) (Fin n₂) ℍ[ℝ]))
      (S : Matrix (Fin n₁) (Fin n₂) ℝ),
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, 0 ≤ S i j) ∧
      A = U.1 * S.map Quaternion.coe * V.1ᴴ := by
  by_cases h : n₂ ≤ n₁
  · exact exists_quatSVD_of_le h A
  · have h' : n₁ ≤ n₂ := Nat.le_of_not_ge h
    obtain ⟨U', V', S', hdiag, hnonneg, hfac⟩ := exists_quatSVD_of_le h' Aᴴ
    refine ⟨V', U', S'ᵀ, ?_, ?_, ?_⟩
    · intro i j hij
      exact hdiag j i (Ne.symm hij)
    · intro i j
      exact hnonneg j i
    · have hS : (S'.map Quaternion.coe)ᴴ = S'ᵀ.map Quaternion.coe :=
        Matrix.ext fun i j ↦ by simp [Matrix.conjTranspose_apply]
      calc
        A = Aᴴᴴ := (Matrix.conjTranspose_conjTranspose A).symm
        _ = (U'.1 * S'.map Quaternion.coe * V'.1ᴴ)ᴴ := by rw [hfac]
        _ = V'.1 * (S'.map Quaternion.coe)ᴴ * U'.1ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = V'.1 * S'ᵀ.map Quaternion.coe * U'.1ᴴ := by rw [hS]

end SingularValue

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: there exists a non-diagonal $2 \times 2$ quaternionic
Hermitian matrix admitting a quaternionic unitary diagonalization. -/
theorem exists_isHermitian_nondiag_quat_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
      (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (d : Fin 2 → ℝ),
      H.IsHermitian ∧ H 0 1 ≠ 0 ∧
      H = U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.1ᴴ := by
  let jQ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = b then (1 : ℍ[ℝ]) else if a = 0 then jQ else -jQ
  have hH : H.IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> ext <;> simp [H, jQ, Matrix.conjTranspose_apply]
  obtain ⟨U, d, hfac⟩ := hH.exists_quatUnitary_mul_diagonal_mul_conjTranspose
  refine ⟨H, U, d, hH, ?_, hfac⟩
  intro h0
  have him := congrArg QuaternionAlgebra.imJ h0
  simp [H, jQ] at him

/-- Sharpness witness on `Fin 2`: there exists a non-Hermitian $2 \times 2$ quaternionic matrix
that is not unitarily similar to any real diagonal matrix. -/
theorem exists_not_isHermitian_quat_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      ¬ A.IsHermitian ∧
      ∀ (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (d : Fin 2 → ℝ),
        A ≠ U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.1ᴴ := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = 0 ∧ b = 1 then (1 : ℍ[ℝ]) else 0
  have hnotH : ¬ A.IsHermitian := by
    intro hH
    have h01 := congr_fun₂ hH.eq 0 1
    simp [A, Matrix.conjTranspose_apply] at h01
  refine ⟨A, hnotH, fun U d hEq ↦ hnotH ?_⟩
  rw [hEq]
  have hD : (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℍ[ℝ]))).IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
  exact isHermitian_mul_mul_conjTranspose U.1 hD

/-- Non-vacuity witness on `Fin 2 × Fin 3`: there exists a nonzero rectangular $2 \times 3$
quaternionic matrix admitting a quaternionic singular value decomposition. -/
theorem exists_nonzero_quatSVD_rect :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℍ[ℝ])
      (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
      (V : unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ]))
      (S : Matrix (Fin 2) (Fin 3) ℝ),
      A ≠ 0 ∧
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, 0 ≤ S i j) ∧
      A = U.1 * S.map Quaternion.coe * V.1ᴴ := by
  let kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let A : Matrix (Fin 2) (Fin 3) ℍ[ℝ] := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then kQ else 0
  obtain ⟨U, V, S, hdiag, hnonneg, hfac⟩ := exists_quatSVD A
  refine ⟨A, U, V, S, ?_, hdiag, hnonneg, hfac⟩
  intro h0
  have him := congrArg QuaternionAlgebra.imK (congr_fun₂ h0 0 2)
  simp [A, kQ] at him

end Witnesses

end Matrix

end
