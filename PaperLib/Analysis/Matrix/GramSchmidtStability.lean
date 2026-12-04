module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.Schmidt
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Column-Wise Gram–Schmidt Orthonormalization and Frobenius Stability

This module develops column-wise Gram–Schmidt orthonormalization `Matrix.gramSchmidtCols` for
rectangular and square matrices over any `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$),
together with its fixed-point property on isometric columns and its stability under small
Frobenius-norm perturbations. All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.gramSchmidtCols`, `Matrix.gramSchmidtCols_def`, `Matrix.gramSchmidtCols_apply`:
  column-wise normalized Gram–Schmidt orthonormalization in `EuclideanSpace 𝕜 (Fin M)`.
- `Matrix.conjTranspose_gramSchmidtCols_mul_self`: if `LinearIndependent 𝕜 A.col`, then
  `(Matrix.gramSchmidtCols A)ᴴ * Matrix.gramSchmidtCols A = 1`.
- `Matrix.gramSchmidtCols_mem_unitaryGroup`: for square `A` with linearly independent columns,
  `Matrix.gramSchmidtCols A ∈ Matrix.unitaryGroup (Fin M) 𝕜`.
- `Matrix.gramSchmidtCols_eq_self`: if `Vᴴ * V = 1`, then `Matrix.gramSchmidtCols V = V`.
- `Matrix.linearIndependent_cols_of_frobeniusNormSq_sub_lt_one`: if `Vᴴ * V = 1` and
  `PaperLib.Matrix.frobeniusNormSq (A - V) < 1`, then `LinearIndependent 𝕜 A.col`.
- `Matrix.conjTranspose_gramSchmidtCols_mul_self_of_frobeniusNormSq_sub_lt_one`: if `Vᴴ * V = 1`
  and `PaperLib.Matrix.frobeniusNormSq (A - V) < 1`, then
  `(Matrix.gramSchmidtCols A)ᴴ * Matrix.gramSchmidtCols A = 1`.
- `Matrix.exists_nontrivial_gramSchmidt_perturbation_fin32`: explicit complex `Fin 3 × Fin 2`
  perturbation witness with nonzero imaginary entries.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Column-Wise Gram–Schmidt Orthonormalization -/

/-- Column-wise normalized Gram–Schmidt orthonormalization of `A : Matrix (Fin M) (Fin N) 𝕜`,
obtained by applying `InnerProductSpace.gramSchmidtNormed 𝕜` to the columns of `A` viewed in
`EuclideanSpace 𝕜 (Fin M)`. -/
@[expose]
noncomputable def gramSchmidtCols {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) : Matrix (Fin M) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦
    InnerProductSpace.gramSchmidtNormed 𝕜
      (fun k : Fin N ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin M))) j i

/-- Definitional expansion of `Matrix.gramSchmidtCols`. -/
theorem gramSchmidtCols_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) :
    gramSchmidtCols A =
      Matrix.of fun i j ↦
        InnerProductSpace.gramSchmidtNormed 𝕜
          (fun k : Fin N ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin M))) j i :=
  rfl

/-- Entrywise formula for `Matrix.gramSchmidtCols`. -/
@[simp, grind =]
theorem gramSchmidtCols_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (i : Fin M) (j : Fin N) :
    gramSchmidtCols A i j =
      InnerProductSpace.gramSchmidtNormed 𝕜
        (fun k : Fin N ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin M))) j i :=
  rfl

private lemma toLp_col_gramSchmidtCols {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) 𝕜) (j : Fin N) :
    (WithLp.toLp 2 ((gramSchmidtCols A).col j) : EuclideanSpace 𝕜 (Fin M)) =
      InnerProductSpace.gramSchmidtNormed 𝕜
        (fun k : Fin N ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin M))) j := by
  ext i
  simp [Matrix.col_apply, gramSchmidtCols_apply]

private lemma orthonormal_col_iff_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (U : Matrix (Fin M) (Fin N) 𝕜) :
    Orthonormal 𝕜 (fun j : Fin N ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 (Fin M))) ↔
      Uᴴ * U = 1 := by
  have hgram :
      Matrix.gram 𝕜 (fun j : Fin N ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 (Fin M))) =
        Uᴴ * U := by
    ext j k
    simp [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
      conjTranspose_apply, RCLike.star_def, mul_comm]
  rw [← hgram, Matrix.gram_eq_one_iff_orthonormal]

/-- If the columns of `A` are `𝕜`-linearly independent, then `Matrix.gramSchmidtCols A` has
orthonormal columns: `(Matrix.gramSchmidtCols A)ᴴ * Matrix.gramSchmidtCols A = 1`. -/
theorem conjTranspose_gramSchmidtCols_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {A : Matrix (Fin M) (Fin N) 𝕜} (hA : LinearIndependent 𝕜 A.col) :
    (gramSchmidtCols A)ᴴ * gramSchmidtCols A = 1 := by
  have hli :
      LinearIndependent 𝕜
        (fun k : Fin N ↦ (WithLp.toLp 2 (A.col k) : EuclideanSpace 𝕜 (Fin M))) := by
    let e : (Fin M → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin M) :=
      (WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).symm
    exact hA.map' (e : (Fin M → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin M)) e.ker
  have horth :
      Orthonormal 𝕜
        (fun j : Fin N ↦
          (WithLp.toLp 2 ((gramSchmidtCols A).col j) : EuclideanSpace 𝕜 (Fin M))) := by
    simpa only [toLp_col_gramSchmidtCols] using
      InnerProductSpace.gramSchmidtNormed_orthonormal hli
  exact (orthonormal_col_iff_conjTranspose_mul_self (gramSchmidtCols A)).mp horth

/-- For a square matrix `A : Matrix (Fin M) (Fin M) 𝕜` with linearly independent columns,
`Matrix.gramSchmidtCols A` belongs to `Matrix.unitaryGroup (Fin M) 𝕜`. -/
theorem gramSchmidtCols_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {A : Matrix (Fin M) (Fin M) 𝕜} (hA : LinearIndependent 𝕜 A.col) :
    gramSchmidtCols A ∈ unitaryGroup (Fin M) 𝕜 :=
  (mem_unitaryGroup_iff').mpr (conjTranspose_gramSchmidtCols_mul_self hA)

/-- Column-wise Gram–Schmidt orthonormalization fixes any matrix `V` whose columns are already
orthonormal (`Vᴴ * V = 1`). -/
theorem gramSchmidtCols_eq_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) 𝕜} (hV : Vᴴ * V = 1) :
    gramSchmidtCols V = V := by
  have horth :
      Orthonormal 𝕜
        (fun k : Fin N ↦ (WithLp.toLp 2 (V.col k) : EuclideanSpace 𝕜 (Fin M))) :=
    (orthonormal_col_iff_conjTranspose_mul_self V).mpr hV
  ext i j
  have hfixed :
      InnerProductSpace.gramSchmidtNormed 𝕜
        (fun k : Fin N ↦ (WithLp.toLp 2 (V.col k) : EuclideanSpace 𝕜 (Fin M))) j =
        (WithLp.toLp 2 (V.col j) : EuclideanSpace 𝕜 (Fin M)) := by
    refine InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero ?_ (horth.1 j)
    intro k hkj
    exact horth.2 hkj.ne
  rw [gramSchmidtCols_apply, hfixed]
  rfl

/-! ### 2. Frobenius Perturbation Stability -/

private lemma re_star_dotProduct_self {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (v : ι → 𝕜) : RCLike.re (star v ⬝ᵥ v) = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma sum_norm_sq_mulVec_of_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) 𝕜} (hV : Vᴴ * V = 1) (c : Fin N → 𝕜) :
    ∑ i : Fin M, ‖(V *ᵥ c) i‖ ^ 2 = ∑ j : Fin N, ‖c j‖ ^ 2 := by
  have hdot : star (V *ᵥ c) ⬝ᵥ (V *ᵥ c) = star c ⬝ᵥ c := by
    calc
      star (V *ᵥ c) ⬝ᵥ (V *ᵥ c)
          = (star c ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ c) := by rw [Matrix.star_mulVec]
      _ = star c ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ c)) := (Matrix.dotProduct_mulVec (star c) Vᴴ (V *ᵥ c)).symm
      _ = star c ⬝ᵥ ((Vᴴ * V) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = star c ⬝ᵥ c := by rw [hV, one_mulVec]
  have hre : RCLike.re (star (V *ᵥ c) ⬝ᵥ (V *ᵥ c)) = RCLike.re (star c ⬝ᵥ c) := by
    rw [hdot]
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at hre
  exact hre

/-- If `V` has orthonormal columns (`Vᴴ * V = 1`) and
`PaperLib.Matrix.frobeniusNormSq (A - V) < 1`, then the columns of `A` are linearly independent
over `𝕜`. -/
theorem linearIndependent_cols_of_frobeniusNormSq_sub_lt_one {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {A V : Matrix (Fin M) (Fin N) 𝕜} (hV : Vᴴ * V = 1)
    (hF : frobeniusNormSq (A - V) < 1) :
    LinearIndependent 𝕜 A.col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hAc : A *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc i
    simpa [mulVec, dotProduct, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hi
  have hVc : V *ᵥ c = -((A - V) *ᵥ c) := by
    rw [sub_mulVec, hAc, zero_sub, neg_neg]
  have hnorm_V : ∑ i : Fin M, ‖(V *ᵥ c) i‖ ^ 2 = ∑ j : Fin N, ‖c j‖ ^ 2 :=
    sum_norm_sq_mulVec_of_conjTranspose_mul_self hV c
  have hbound_row : ∀ i : Fin M,
      ‖((A - V) *ᵥ c) i‖ ^ 2 ≤ (∑ j : Fin N, ‖(A - V) i j‖ ^ 2) * ∑ j : Fin N, ‖c j‖ ^ 2 := by
    intro i
    have h1 : ‖((A - V) *ᵥ c) i‖ ≤ ∑ j : Fin N, ‖(A - V) i j‖ * ‖c j‖ := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_mul]
    have h2 : ‖((A - V) *ᵥ c) i‖ ^ 2 ≤ (∑ j : Fin N, ‖(A - V) i j‖ * ‖c j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖(A - V) i j‖) (fun j ↦ ‖c j‖))
  have hsum_le :
      ∑ j : Fin N, ‖c j‖ ^ 2 ≤ frobeniusNormSq (A - V) * ∑ j : Fin N, ‖c j‖ ^ 2 := by
    calc
      ∑ j : Fin N, ‖c j‖ ^ 2
          = ∑ i : Fin M, ‖(V *ᵥ c) i‖ ^ 2 := hnorm_V.symm
      _ = ∑ i : Fin M, ‖((A - V) *ᵥ c) i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hVc, Pi.neg_apply, norm_neg]
      _ ≤ ∑ i : Fin M, (∑ j : Fin N, ‖(A - V) i j‖ ^ 2) * ∑ j : Fin N, ‖c j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hbound_row i
      _ = frobeniusNormSq (A - V) * ∑ j : Fin N, ‖c j‖ ^ 2 := by
            rw [← Finset.sum_mul, frobeniusNormSq_apply]
  have hcsum_nonneg : 0 ≤ ∑ j : Fin N, ‖c j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcsum_zero : ∑ j : Fin N, ‖c j‖ ^ 2 = 0 := by
    nlinarith
  intro j
  have hj : ‖c j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (‖c k‖))).mp hcsum_zero
      j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Combining Frobenius perturbation stability with Gram–Schmidt orthonormalization: if `Vᴴ * V = 1`
and `PaperLib.Matrix.frobeniusNormSq (A - V) < 1`, then `Matrix.gramSchmidtCols A` has orthonormal
columns. -/
theorem conjTranspose_gramSchmidtCols_mul_self_of_frobeniusNormSq_sub_lt_one
    {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ} {A V : Matrix (Fin M) (Fin N) 𝕜}
    (hV : Vᴴ * V = 1) (hF : frobeniusNormSq (A - V) < 1) :
    (gramSchmidtCols A)ᴴ * gramSchmidtCols A = 1 :=
  conjTranspose_gramSchmidtCols_mul_self
    (linearIndependent_cols_of_frobeniusNormSq_sub_lt_one hV hF)

/-! ### 3. Concrete Non-Trivial Complex Witness -/

/-- Explicit non-trivial `Fin 3 × Fin 2` complex perturbation witness with nonzero imaginary entries
in both `V` and `A`, satisfying `Vᴴ * V = 1`, `0 < PaperLib.Matrix.frobeniusNormSq (A - V) < 1`,
`LinearIndependent ℂ A.col`, and `(Matrix.gramSchmidtCols A)ᴴ * Matrix.gramSchmidtCols A = 1`. -/
theorem exists_nontrivial_gramSchmidt_perturbation_fin32 :
    ∃ (A V : Matrix (Fin 3) (Fin 2) ℂ),
      (∃ i j, (V i j).im ≠ 0) ∧
      (∃ i j, (A i j).im ≠ 0) ∧
      Vᴴ * V = 1 ∧
      0 < frobeniusNormSq (A - V) ∧
      frobeniusNormSq (A - V) < 1 ∧
      LinearIndependent ℂ A.col ∧
      (gramSchmidtCols A)ᴴ * gramSchmidtCols A = 1 := by
  let V : Matrix (Fin 3) (Fin 2) ℂ :=
    !![(3 / 5 : ℂ) * Complex.I, (4 / 5 : ℂ);
       (4 / 5 : ℂ), (3 / 5 : ℂ) * Complex.I;
       (0 : ℂ), (0 : ℂ)]
  let E : Matrix (Fin 3) (Fin 2) ℂ :=
    !![(1 / 5 : ℂ), (1 / 5 : ℂ) * Complex.I;
       (0 : ℂ), (1 / 5 : ℂ);
       (1 / 5 : ℂ) * Complex.I, (1 / 5 : ℂ)]
  let A : Matrix (Fin 3) (Fin 2) ℂ := V + E
  have hV_im : ∃ i j, (V i j).im ≠ 0 := ⟨0, 0, by simp [V]⟩
  have hA_im : ∃ i j, (A i j).im ≠ 0 := ⟨0, 0, by simp [A, V, E]⟩
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · apply Complex.ext <;>
          simp [V, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, map_ofNat]
        norm_num
  have hF_eq : frobeniusNormSq (A - V) = 1 / 5 := by
    have hsub : A - V = E := add_sub_cancel_left V E
    rw [hsub, frobeniusNormSq_apply]
    simp [E, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hF_pos : 0 < frobeniusNormSq (A - V) := by
    rw [hF_eq]
    norm_num
  have hF_lt : frobeniusNormSq (A - V) < 1 := by
    rw [hF_eq]
    norm_num
  have hli : LinearIndependent ℂ A.col :=
    linearIndependent_cols_of_frobeniusNormSq_sub_lt_one hV hF_lt
  have hgs : (gramSchmidtCols A)ᴴ * gramSchmidtCols A = 1 :=
    conjTranspose_gramSchmidtCols_mul_self hli
  exact ⟨A, V, hV_im, hA_im, hV, hF_pos, hF_lt, hli, hgs⟩

end Matrix
