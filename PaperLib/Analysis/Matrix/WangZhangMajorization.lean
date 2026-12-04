module

public import PaperLib.Analysis.Matrix.WielandtMinimax
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Wang–Zhang Eigenvalue Majorization Inequalities for PSD Matrix Products

For finite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module builds on the Hermitian sandwich
eigenvalues `(isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀` of `F^{1/2} G F^{1/2}`
(isospectral to `F * G`) and the Wielandt minimax theorem
(`PaperLib.Analysis.Matrix.WielandtMinimax`) to develop:

1. **Additional spectral bridges** (`Matrix.PosSemidef.map_algebraMap_real`,
   `Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt`,
   `Matrix.PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm`,
   `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal`).
2. **Wang–Zhang (1992) Theorems 3 & 4**:
   two-sided eigenvalue-sum majorization bounds for arbitrary strictly increasing index selections
   `idx : Fin k ↪o Fin d` (and general finite index types `n`), together with the single-eigenvalue
   corollaries `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul` and
   `Matrix.PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt`.
3. **Concrete `Fin 3` witnesses**: a non-commuting `3 × 3` PSD strict-separation witness and
   sharpness counterexamples showing neither strict monotonicity of `idx` nor positive
   semidefiniteness can be relaxed.

## Main declarations

- `Matrix.PosSemidef.map_algebraMap_real`,
  `Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal`.
- `Matrix.PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le`,
  `Matrix.PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype`,
  `Matrix.PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype`,
  `Matrix.PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul`,
  `Matrix.PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt`.
- `Matrix.exists_wangZhang_noncomm_witness_fin_three`,
  `Matrix.exists_wangZhang_monotone_not_strictMono_counterexample_fin_three`,
  `Matrix.exists_wangZhang_not_posSemidef_counterexample_fin_three`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Spectral Bridges for PSD Product Eigenvalues -/

section MulEigenvalues

/-- Lifting a real positive semidefinite matrix to `[RCLike 𝕜]` via `algebraMap ℝ 𝕜` preserves
positive semidefiniteness. -/
theorem PosSemidef.map_algebraMap_real {𝕜 n : Type*} [RCLike 𝕜] [Finite n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : (A.map (algebraMap ℝ 𝕜)).PosSemidef := by
  classical
  have _ := Fintype.ofFinite n
  have hH := hA.isHermitian.map_algebraMap_real (𝕜 := 𝕜)
  rw [hH.posSemidef_iff_eigenvalues_nonneg, hA.isHermitian.eigenvalues_map_algebraMap_real]
  exact hA.eigenvalues_nonneg

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Characteristic polynomial invariance `(F^{1/2} G F^{1/2}).charpoly = (F G).charpoly` for
positive semidefinite `F`. -/
theorem PosSemidef.charpoly_sqrt_mul_mul_sqrt {F : Matrix n n 𝕜} (hF : F.PosSemidef)
    (G : Matrix n n 𝕜) : (CFC.sqrt F * G * CFC.sqrt F).charpoly = (F * G).charpoly := by
  have hF_sq : CFC.sqrt F * CFC.sqrt F = F := CFC.sqrt_mul_sqrt_self F hF.nonneg
  calc (CFC.sqrt F * G * CFC.sqrt F).charpoly
      = (CFC.sqrt F * (G * CFC.sqrt F)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((G * CFC.sqrt F) * CFC.sqrt F).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (G * (CFC.sqrt F * CFC.sqrt F)).charpoly := by rw [Matrix.mul_assoc]
    _ = (G * F).charpoly := by rw [hF_sq]
    _ = (F * G).charpoly := Matrix.charpoly_mul_comm G F

/-- Factorization of `(F * G).charpoly` into linear factors over the ordered eigenvalues of
`CFC.sqrt F * G * CFC.sqrt F`. -/
theorem PosSemidef.charpoly_mul_eq_prod_eigenvalues₀_sqrt_mul {F G : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) :
    (F * G).charpoly =
      ∏ i : Fin (Fintype.card n),
        (Polynomial.X -
          Polynomial.C (((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i : ℝ) :
            𝕜)) := by
  have hM := isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  rw [← hF.charpoly_sqrt_mul_mul_sqrt G, hM.charpoly_eq]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ by simp [IsHermitian.eigenvalues]).symm

private lemma eigenvalues₀_eq_of_charpoly_eq_local {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- Identification of `(isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀` with the
eigenvalues of any Hermitian matrix having the same characteristic polynomial as `F * G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq {F G M : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) (hM : M.IsHermitian)
    (hchar : (F * G).charpoly = M.charpoly) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ = hM.eigenvalues₀ :=
  eigenvalues₀_eq_of_charpoly_eq_local _ hM ((hF.charpoly_sqrt_mul_mul_sqrt G).trans hchar)

/-- Symmetry of product eigenvalues: `F^{1/2} G F^{1/2}` and `G^{1/2} F G^{1/2}` share the same
descending eigenvalue sequence for positive semidefinite `F` and `G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_symm {F G : Matrix n n 𝕜}
    (hF : F.PosSemidef) (hG : G.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt G hF.isHermitian).eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_eq_local _ _ ?_
  rw [hF.charpoly_sqrt_mul_mul_sqrt G, Matrix.charpoly_mul_comm,
    ← hG.charpoly_sqrt_mul_mul_sqrt F]

/-- Lifting real PSD matrices to `[RCLike 𝕜]` preserves the product eigenvalues of
`CFC.sqrt F * G * CFC.sqrt F`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_map_ofReal {F G : Matrix n n ℝ}
    (hF : F.PosSemidef) (hG : G.PosSemidef)
    (hG' : (G.map (RCLike.ofReal (K := 𝕜))).PosSemidef := hG.map_algebraMap_real) :
    (isHermitian_sqrt_mul_mul_sqrt (F.map (RCLike.ofReal (K := 𝕜)))
        hG'.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ := by
  let M : Matrix n n ℝ := CFC.sqrt F * G * CFC.sqrt F
  let hM : M.IsHermitian := isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  have hF' : (F.map (RCLike.ofReal (K := 𝕜))).PosSemidef := hF.map_algebraMap_real
  have hmul : F.map (RCLike.ofReal (K := 𝕜)) * G.map (RCLike.ofReal (K := 𝕜)) =
      (F * G).map (algebraMap ℝ 𝕜) := by
    ext i j
    simpa only [map_apply, RCLike.algebraMap_eq_ofReal] using
      ((algebraMap ℝ 𝕜).map_matrix_mul F G i j).symm
  have hchar : (F.map (RCLike.ofReal (K := 𝕜)) * G.map (RCLike.ofReal (K := 𝕜))).charpoly =
      (M.map (algebraMap ℝ 𝕜)).charpoly := by
    rw [hmul, Matrix.charpoly_map, Matrix.charpoly_map, hF.charpoly_sqrt_mul_mul_sqrt G]
  rw [hF'.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG' (hM.map_algebraMap_real (𝕜 := 𝕜))
    hchar, hM.eigenvalues₀_map_algebraMap_real]

end MulEigenvalues

/-! ### 2. Wang–Zhang (1992) Theorems 3 and 4 -/

section WangZhangInequalities

private noncomputable def headEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Iic (Fin.cast (Fintype.card_fin d).symm j))

private lemma headEigenSubspace_mono {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Monotone (headEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Iic, Set.Iic_subset_Iic, Fin.le_def, Fin.val_cast]; exact hij)

private lemma headEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (headEigenSubspace hA j) = (j : ℕ) + 1 := by
  rw [headEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.val_cast]

private noncomputable def tailEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Ici (Fin.cast (Fintype.card_fin d).symm j))

private lemma tailEigenSubspace_anti {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Antitone (tailEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Ici, Set.Ici_subset_Ici, Fin.le_def, Fin.val_cast]; exact hij)

private lemma tailEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (tailEigenSubspace hA j) = d - (j : ℕ) := by
  rw [tailEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
    Fintype.card_fin]

private noncomputable def isometryOfGramEqOne {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) 𝕜} (hV : Vᴴ * V = 1) :
    EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearMap.isometryOfInner V.toEuclideanLin fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply]
    change ⟪x, (toEuclideanLin Vᴴ ∘ₗ toEuclideanLin V) y⟫_𝕜 = ⟪x, y⟫_𝕜
    rw [← toLpLin_mul_same, hV, toLpLin_one, LinearMap.id_apply]

private lemma isometry_eigenvalues₀_le_of_finrank_inf {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) {V : Matrix (Fin d) (Fin k) 𝕜}
    (hV : Vᴴ * V = 1) {j : Fin d} {t : Fin k}
    (hdim : (t : ℕ) + 1 ≤ Module.finrank 𝕜
      ↥(LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j)) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm t) := by
  let ι := isometryOfGramEqOne hV
  let T' := (LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j).comap ι.toLinearMap
  have hT'_dim : (t : ℕ) + 1 ≤ Module.finrank 𝕜 T' := by
    have hrg : LinearMap.range ι.toLinearMap = LinearMap.range V.toEuclideanLin := rfl
    rw [(Submodule.equivMapOfInjective _ ι.injective T').finrank_eq, Submodule.map_comap_eq,
      hrg, ← inf_assoc, inf_idem]; exact hdim
  let hBV := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul V hA)
  obtain ⟨z, hzT', hz1, hzle⟩ := hBV.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin k).symm t) T' (by simpa using hT'_dim)
  have hlow := (isSymmetric_toEuclideanLin_iff.mpr hA).le_re_inner_apply_self_of_mem_spanIndices
    finrank_euclideanSpace (fun _ hik ↦ hA.eigenvalues₀_antitone (by simpa using hik))
    (Submodule.mem_inf.mp hzT').2
  have hquad : RCLike.re ⟪A.toEuclideanLin (ι z), ι z⟫_𝕜 =
      RCLike.re ⟪(Vᴴ * A * V).toEuclideanLin z, z⟫_𝕜 := by
    rw [inner_re_symm, inner_re_symm (x := (Vᴴ * A * V).toEuclideanLin z)]
    change RCLike.re ⟪V.toEuclideanLin z, A.toEuclideanLin (V.toEuclideanLin z)⟫_𝕜 = _
    rw [inner_toEuclideanLin_toEuclideanLin]
  change hA.eigenvalues₀ _ * ‖ι z‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin (ι z), ι z⟫_𝕜 at hlow
  rw [ι.norm_map, hz1, one_pow, mul_one, hquad] at hlow
  exact hlow.trans hzle

private noncomputable def isometryMatrixOfOrthonormal {𝕜 : Type*} {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin k) 𝕜 :=
  Matrix.of fun i t ↦ x t i

private lemma range_isometryMatrixOfOrthonormal {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) :
    LinearMap.range (isometryMatrixOfOrthonormal x).toEuclideanLin =
      Submodule.span 𝕜 (Set.range x) := by
  have hcol : ∀ t : Fin k, (isometryMatrixOfOrthonormal x).toEuclideanLin
      (EuclideanSpace.single t (1 : 𝕜)) = x t := fun t ↦ by
    apply WithLp.ofLp_injective 2; ext i
    simp [toLpLin_apply, EuclideanSpace.single, mulVec_single, isometryMatrixOfOrthonormal]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv : v = ∑ t : Fin k, v t • EuclideanSpace.single t (1 : 𝕜) := by
      apply WithLp.ofLp_injective 2; ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    exact Submodule.sum_mem _ fun t _ ↦ by
      rw [map_smul, hcol t]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact ⟨EuclideanSpace.single t 1, hcol t⟩

private lemma trace_orthonormal_compression_eq {𝕜 : Type*} [RCLike 𝕜] {d r : ℕ}
    (F : Matrix (Fin d) (Fin d) 𝕜) (T : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    {b₁ b₂ : Fin r → EuclideanSpace 𝕜 (Fin d)} (hb₁ : Orthonormal 𝕜 b₁) (hb₂ : Orthonormal 𝕜 b₂)
    (hm₁ : ∀ t, b₁ t ∈ T) (hm₂ : ∀ t, b₂ t ∈ T) (hdim : Module.finrank 𝕜 T = r) :
    ∑ t : Fin r, RCLike.re ⟪b₁ t, F.toEuclideanLin (b₁ t)⟫_𝕜 =
      ∑ t : Fin r, RCLike.re ⟪b₂ t, F.toEuclideanLin (b₂ t)⟫_𝕜 := by
  let mkB : ∀ b : Fin r → EuclideanSpace 𝕜 (Fin d), Orthonormal 𝕜 b → (∀ t, b t ∈ T) →
      OrthonormalBasis (Fin r) 𝕜 T := fun b hb hm ↦ OrthonormalBasis.mk (v := fun t ↦ ⟨b t, hm t⟩)
    (by simpa [orthonormal_iff_ite] using hb)
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card (orthonormal_iff_ite.mpr
        (by simpa [orthonormal_iff_ite] using hb)).linearIndependent, Fintype.card_fin, hdim])).ge
  let B1 := mkB b₁ hb₁ hm₁
  let B2 := mkB b₂ hb₂ hm₂
  have hB1 : ∀ s : Fin r, (B1 s : EuclideanSpace 𝕜 (Fin d)) = b₁ s := fun s ↦ by
    simp [B1, mkB]
  have hB2 : ∀ t : Fin r, (B2 t : EuclideanSpace 𝕜 (Fin d)) = b₂ t := fun t ↦ by
    simp [B2, mkB]
  have hB12_inner : ∀ s t : Fin r, ⟪B1 s, B2 t⟫_𝕜 = ⟪b₁ s, b₂ t⟫_𝕜 := fun s t ↦ by
    change ⟪(B1 s : EuclideanSpace 𝕜 (Fin d)), (B2 t : EuclideanSpace 𝕜 (Fin d))⟫_𝕜 = _
    rw [hB1, hB2]
  have hB21_inner : ∀ t s : Fin r, ⟪B2 t, B1 s⟫_𝕜 = ⟪b₂ t, b₁ s⟫_𝕜 := fun t s ↦ by
    change ⟪(B2 t : EuclideanSpace 𝕜 (Fin d)), (B1 s : EuclideanSpace 𝕜 (Fin d))⟫_𝕜 = _
    rw [hB1, hB2]
  have hB11_inner : ∀ u s : Fin r, ⟪B1 u, B1 s⟫_𝕜 = ⟪b₁ u, b₁ s⟫_𝕜 := fun u s ↦ by
    change ⟪(B1 u : EuclideanSpace 𝕜 (Fin d)), (B1 s : EuclideanSpace 𝕜 (Fin d))⟫_𝕜 = _
    rw [hB1, hB1]
  have hcoe : ∀ t : Fin r, b₂ t = ∑ s : Fin r, ⟪b₁ s, b₂ t⟫_𝕜 • b₁ s := fun t ↦ by
    have h : (B2 t : EuclideanSpace 𝕜 (Fin d)) = (∑ s : Fin r, ⟪B1 s, B2 t⟫_𝕜 • B1 s : T) :=
      congrArg Subtype.val (B1.sum_repr' (B2 t)).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hB1, hB2, hB12_inner] using h
  have hB12 : ∀ s u : Fin r, ∑ t : Fin r, ⟪b₂ t, b₁ s⟫_𝕜 * ⟪b₁ u, b₂ t⟫_𝕜 =
      if s = u then 1 else 0 := fun s u ↦ by
    have hsum : ∑ t : Fin r, ⟪b₁ u, b₂ t⟫_𝕜 * ⟪b₂ t, b₁ s⟫_𝕜 = ⟪B1 u, B1 s⟫_𝕜 := by
      have hin := congrArg (inner 𝕜 (B1 u)) (B2.sum_repr' (B1 s))
      rw [inner_sum] at hin
      refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hin
      rw [inner_smul_right, hB12_inner, hB21_inner]
      exact mul_comm _ _
    have h12 : ⟪B1 u, B1 s⟫_𝕜 = if s = u then 1 else 0 := by
      rw [hB11_inner, orthonormal_iff_ite.mp hb₁ u s]
      simp [eq_comm]
    rw [h12] at hsum
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hsum
  have hsum_eq : ∑ t : Fin r, ⟪b₂ t, F.toEuclideanLin (b₂ t)⟫_𝕜 =
      ∑ s : Fin r, ⟪b₁ s, F.toEuclideanLin (b₁ s)⟫_𝕜 := by
    calc ∑ t : Fin r, ⟪b₂ t, F.toEuclideanLin (b₂ t)⟫_𝕜
        = ∑ t : Fin r, ∑ s : Fin r, ∑ u : Fin r,
            (⟪b₂ t, b₁ s⟫_𝕜 * ⟪b₁ u, b₂ t⟫_𝕜) * ⟪b₁ s, F.toEuclideanLin (b₁ u)⟫_𝕜 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          conv_lhs => rw [hcoe t]
          simp only [inner_sum, map_sum, sum_inner, inner_smul_left, map_smul, inner_smul_right,
            inner_conj_symm, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          ring
      _ = ∑ s : Fin r, ∑ u : Fin r,
            (∑ t : Fin r, ⟪b₂ t, b₁ s⟫_𝕜 * ⟪b₁ u, b₂ t⟫_𝕜) * ⟪b₁ s, F.toEuclideanLin (b₁ u)⟫_𝕜 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ s : Fin r, ⟪b₁ s, F.toEuclideanLin (b₁ s)⟫_𝕜 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [hB12, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
  simpa only [map_sum] using (congrArg RCLike.re hsum_eq).symm

private lemma prefix_sum_le_of_cols_in_tail {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (idx : Fin k ↪o Fin d)
    {V : Matrix (Fin d) (Fin k) 𝕜} (hV : Vᴴ * V = 1)
    (hcols : ∀ t : Fin k, WithLp.toLp 2 (V.col t) ∈ tailEigenSubspace hF.isHermitian (idx t))
    (r : ℕ) (hr : r ≤ k) :
    ∑ t : Fin r, (isHermitian_conjTranspose_mul_mul V hF.isHermitian).eigenvalues₀
        (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) ≤
      ∑ t : Fin r, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx (Fin.castLE hr t))) := by
  let B := Vᴴ * F * V
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  let bB := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvectorBasis finrank_euclideanSpace
    |>.reindex (finCongr (Fintype.card_fin k))
  let ι := isometryOfGramEqOne hV
  let S := LinearMap.range V.toEuclideanLin
  let T₀ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
    Submodule.span 𝕜 (Set.range fun t : Fin r ↦ bB (Fin.castLE hr t))
  let T : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) := T₀.map ι.toLinearMap
  have hT_le_S : T ≤ S := Submodule.map_le_iff_le_comap.mpr fun v _ ↦ ⟨v, rfl⟩
  have hT₀_ortho : Orthonormal 𝕜 (fun t : Fin r ↦ bB (Fin.castLE hr t)) :=
    bB.orthonormal.comp _ (Fin.castLE_injective hr)
  have hS_dim : Module.finrank 𝕜 S = k := by
    change Module.finrank 𝕜 (LinearMap.range ι.toLinearMap) = k
    rw [LinearMap.finrank_range_of_inj ι.injective, finrank_euclideanSpace_fin]
  have hT_dim : Module.finrank 𝕜 T = r := by
    rw [← (Submodule.equivMapOfInjective _ ι.injective T₀).finrank_eq,
      finrank_span_eq_card hT₀_ortho.linearIndependent, Fintype.card_fin]
  let x : Fin k → EuclideanSpace 𝕜 (Fin d) := fun t ↦ WithLp.toLp 2 (V.col t)
  have hx_ortho : Orthonormal 𝕜 x := orthonormal_iff_ite.mpr fun i j ↦ by
    have hinner : ⟪x i, x j⟫_𝕜 = (Vᴴ * V) i j := by
      simp only [Matrix.mul_apply, conjTranspose_apply, x, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, col_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hinner, hV, Matrix.one_apply]
  let St : Fin r → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) := fun t ↦
    Submodule.span 𝕜 (Set.range fun j : Fin (k - t.1) ↦ x ⟨t.1 + j.1, by omega⟩)
  have hSt_le_S : ∀ t : Fin r, St t ≤ S := fun t ↦ by
    have hx_V : isometryMatrixOfOrthonormal x = V := by ext i j; rfl
    have hx_span : S = Submodule.span 𝕜 (Set.range x) := by
      dsimp [S]; rw [← hx_V, range_isometryMatrixOfOrthonormal x]
    rw [hx_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨t.1 + j.1, by omega⟩, rfl⟩
  have hSt_dim : ∀ t : Fin r, Module.finrank 𝕜 (St t) = k - t.1 := fun t ↦ by
    have hlin : LinearIndependent 𝕜 (fun j : Fin (k - t.1) ↦ x ⟨t.1 + j.1, by omega⟩) :=
      (hx_ortho.comp _ fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).linearIndependent
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  let W' : Fin r → Submodule 𝕜 T := fun t ↦ (T ⊓ St t).comap T.subtype
  have hW'_anti : Antitone W' := fun t₁ t₂ hle ↦ Submodule.comap_mono (inf_le_inf_left T (by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨⟨(t₂.1 - t₁.1) + j.1, by have : t₁.1 ≤ t₂.1 := hle; omega⟩,
      congrArg x (Fin.ext (by have : t₁.1 ≤ t₂.1 := hle; dsimp; omega))⟩))
  have hW'_dim : ∀ t : Fin r, r - t.1 ≤ Module.finrank 𝕜 ↥(W' t) := fun t ↦ by
    have hmap : (W' t).map T.subtype = T ⊓ St t := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
      exact inf_eq_left.mpr inf_le_left
    rw [← Submodule.finrank_map_subtype_eq T (W' t), hmap]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq T (St t)
    have hsup_le : Module.finrank 𝕜 ↥(T ⊔ St t) ≤ k :=
      (Submodule.finrank_mono (sup_le hT_le_S (hSt_le_S t))).trans_eq hS_dim
    have := hT_dim; have := hSt_dim t; omega
  let bT := stdOrthonormalBasis 𝕜 T
  obtain ⟨_, e, he_ortho, _, he_W', _⟩ := wielandt_subspace_exists_of_finrank r hT_dim
    (RelEmbedding.refl (· ≤ ·))
    (fun t ↦ bT.spanIndices ↑(Finset.Iic (Fin.cast hT_dim.symm t))) W'
    (fun _ _ h ↦ bT.spanIndices_mono (by
      simp only [Finset.coe_Iic, Set.Iic_subset_Iic, Fin.le_def, Fin.val_cast]; exact h))
    (fun t ↦ by rw [bT.finrank_spanIndices, Fin.card_Iic, Fin.val_cast]; rfl)
    hW'_anti hW'_dim
  let b₁ : Fin r → EuclideanSpace 𝕜 (Fin d) := fun t ↦ ι (bB (Fin.castLE hr t))
  have hb₁_ortho : Orthonormal 𝕜 b₁ := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪ι (bB (Fin.castLE hr i)), ι (bB (Fin.castLE hr j))⟫_𝕜 = if i = j then 1 else 0
    rw [ι.inner_map_map, orthonormal_iff_ite.mp hT₀_ortho i j]
  have htr_eq := trace_orthonormal_compression_eq F T hb₁_ortho
    (orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp he_ortho i j)
    (fun t ↦ Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨t, rfl⟩, rfl⟩)
    (fun t ↦ (e t).2) hT_dim
  have hLHS : ∑ t : Fin r, hB.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) =
      ∑ t : Fin r, RCLike.re ⟪b₁ t, F.toEuclideanLin (b₁ t)⟫_𝕜 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have heig : B.toEuclideanLin (bB (Fin.castLE hr t)) =
        ((hB.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t) : ℝ) : 𝕜) •
          bB (Fin.castLE hr t) := by
      have hidx_eq : (finCongr (Fintype.card_fin k)).symm (Fin.castLE hr t) =
          Fin.castLE (by rw [Fintype.card_fin]; exact hr) t := Fin.ext rfl
      dsimp only [bB]; rw [OrthonormalBasis.reindex_apply, hidx_eq]
      exact (isSymmetric_toEuclideanLin_iff.mpr hB).apply_eigenvectorBasis finrank_euclideanSpace
        (Fin.castLE (by rw [Fintype.card_fin]; exact hr) t)
    have hquad : ⟪b₁ t, F.toEuclideanLin (b₁ t)⟫_𝕜 =
        ⟪bB (Fin.castLE hr t), B.toEuclideanLin (bB (Fin.castLE hr t))⟫_𝕜 := by
      change ⟪V.toEuclideanLin (bB (Fin.castLE hr t)),
        F.toEuclideanLin (V.toEuclideanLin (bB (Fin.castLE hr t)))⟫_𝕜 = _
      exact inner_toEuclideanLin_toEuclideanLin V F (bB (Fin.castLE hr t))
    rw [hquad, heig, inner_smul_right, orthonormal_iff_ite.mp bB.orthonormal]
    simp only [↓reduceIte, mul_one, RCLike.ofReal_re]
  rw [hLHS, htr_eq]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hSt_tail : St t ≤ tailEigenSubspace hF.isHermitian (idx (Fin.castLE hr t)) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact tailEigenSubspace_anti hF.isHermitian
      (idx.monotone (Fin.le_def.mpr (by dsimp; omega))) (hcols ⟨t.1 + j.1, by omega⟩)
  have hup :=
    (isSymmetric_toEuclideanLin_iff.mpr hF.isHermitian).re_inner_apply_self_le_of_mem_spanIndices
      finrank_euclideanSpace (fun _ hik ↦ hF.isHermitian.eigenvalues₀_antitone (by simpa using hik))
      (hSt_tail (he_W' t).2)
  have hnorm1 : ‖(e t : EuclideanSpace 𝕜 (Fin d))‖ = 1 :=
    (Submodule.norm_coe (e t)).trans (he_ortho.norm_eq_one t)
  change RCLike.re ⟪(e t : EuclideanSpace 𝕜 (Fin d)),
    F.toEuclideanLin (e t : EuclideanSpace 𝕜 (Fin d))⟫_𝕜 ≤ _
  rw [inner_re_symm]
  rwa [show T.subtype (e t) = (e t : EuclideanSpace 𝕜 (Fin d)) from rfl, hnorm1, one_pow,
    mul_one] at hup

private lemma abel_sum_fin {k : ℕ} {a b g : Fin k → ℝ}
    (hpref : ∀ (r : ℕ) (hr : r ≤ k), ∑ t : Fin r, a (Fin.castLE hr t) ≤
      ∑ t : Fin r, b (Fin.castLE hr t))
    (hg_anti : Antitone g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∑ t : Fin k, a t * g t ≤ ∑ t : Fin k, b t * g t := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  let f1 : ℕ → ℝ := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else 0
  let f2 : ℕ → ℝ := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < k then g ⟨i, hi⟩ else 0
  have hfg : ∀ r ≤ k, ∑ i ∈ Finset.range r, f1 i ≤ ∑ i ∈ Finset.range r, f2 i := fun r hr ↦ by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hcongr : ∀ (u : Fin k → ℝ), ∑ i : Fin r, (if hi : i.1 < k then u ⟨i.1, hi⟩ else 0) =
        ∑ i : Fin r, u (Fin.castLE hr i) := fun u ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [lt_of_lt_of_le i.isLt hr, ↓reduceDIte]; rfl
    rw [hcongr a, hcongr b]; exact hpref r hr
  have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
  have hw_anti : ∀ i, i + 1 < k → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi0 : i < k := Nat.lt_of_succ_lt hi
    simp only [w, hi, hi0, ↓reduceDIte]
    exact hg_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hw_nn : 0 ≤ w (k - 1) := by
    simp only [w, hk1, ↓reduceDIte]
    exact hg_nn _
  have hsum := TauCeti.sum_range_smul_le_sum_range_smul hfg hw_anti hw_nn
  simp only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range] at hsum
  have hlhs : ∑ i : Fin k, w i.1 * f1 i.1 = ∑ t : Fin k, a t * g t :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [w, f1]; simp only [t.isLt, ↓reduceDIte, mul_comm]
  have hrhs : ∑ i : Fin k, w i.1 * f2 i.1 = ∑ t : Fin k, b t * g t :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [w, f2]; simp only [t.isLt, ↓reduceDIte, mul_comm]
  rwa [hlhs, hrhs] at hsum

private lemma posSemidef_eigenvalues₀_nonneg_local {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (i : Fin (Fintype.card n)) :
    0 ≤ hA.isHermitian.eigenvalues₀ i := by
  simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] using
    hA.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i)

private lemma wangZhang_polar_reduction {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (_hG : G.PosSemidef)
    (V : Matrix (Fin d) (Fin k) 𝕜) :
    ∃ U : Matrix (Fin d) (Fin k) 𝕜,
      Uᴴ * U = 1 ∧
      (Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V).trace =
        ((Vᴴ * F * V) * (Uᴴ * G * U)).trace := by
  let Y : Matrix (Fin d) (Fin k) 𝕜 := CFC.sqrt F * V
  obtain ⟨U, hU, hYU⟩ := exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le hkd Y
  have hsqrtF_H : (CFC.sqrt F).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian
  have hYY : Yᴴ * Y = Vᴴ * F * V := by
    calc Yᴴ * Y = Vᴴ * (CFC.sqrt F * CFC.sqrt F) * V := by
          simp only [Y, conjTranspose_mul, hsqrtF_H.eq, Matrix.mul_assoc]
      _ = Vᴴ * F * V := by rw [CFC.sqrt_mul_sqrt_self F hF.nonneg]
  let R_k : Matrix (Fin k) (Fin k) 𝕜 := CFC.sqrt (Vᴴ * F * V)
  have hRk_H : R_k.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Vᴴ * F * V))).isHermitian
  have hRk_sq : R_k * R_k = Vᴴ * F * V :=
    CFC.sqrt_mul_sqrt_self _ (hF.conjTranspose_mul_mul_same V).nonneg
  refine ⟨U, hU, ?_⟩
  have hVMV : Vᴴ * (CFC.sqrt F * G * CFC.sqrt F) * V = Yᴴ * G * Y := by
    simp only [Y, conjTranspose_mul, hsqrtF_H.eq, Matrix.mul_assoc]
  have hYGY : Yᴴ * G * Y = R_k * (Uᴴ * G * U) * R_k := by
    have hY_eq : Y = U * R_k := by rwa [hYY] at hYU
    calc Yᴴ * G * Y = (U * R_k)ᴴ * G * (U * R_k) := by rw [hY_eq]
      _ = R_k * (Uᴴ * G * U) * R_k := by
          simp only [conjTranspose_mul, hRk_H.eq, Matrix.mul_assoc]
  rw [hVMV, hYGY, trace_mul_comm, ← Matrix.mul_assoc, hRk_sq]

private lemma interlaces_eigenvalues₀_le {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {G : Matrix (Fin d) (Fin d) 𝕜} (hG : G.IsHermitian) {U : Matrix (Fin d) (Fin k) 𝕜}
    (hU : Uᴴ * U = 1) (i : Fin (Fintype.card (Fin k))) :
    (isHermitian_conjTranspose_mul_mul U hG).eigenvalues₀ i ≤
      hG.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin, Fintype.card_fin]; exact hkd) i) := by
  have hle := (Interlaces.conjTranspose_mul_mul hG hU).eigenvaluesInc_le i.rev
  rw [(isHermitian_conjTranspose_mul_mul U hG).eigenvaluesInc_rev_eq_eigenvalues₀,
    hG.eigenvaluesInc_def] at hle
  refine hle.trans (le_of_eq (congrArg _ (Fin.ext ?_)))
  simp only [Fin.val_rev, Fin.val_castLE]
  have h1 : Fintype.card (Fin k) = k := Fintype.card_fin k
  have h2 : Fintype.card (Fin d) = d := Fintype.card_fin d
  have := i.isLt
  omega

private lemma interlaces_le_eigenvalues₀_rev {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hkd : k ≤ d)
    {G : Matrix (Fin d) (Fin d) 𝕜} (hG : G.IsHermitian) {U : Matrix (Fin d) (Fin k) 𝕜}
    (hU : Uᴴ * U = 1) (t : Fin k) :
    hG.eigenvalues₀ ⟨d - 1 - t.1, by rw [Fintype.card_fin]; have := t.2; omega⟩ ≤
      (isHermitian_conjTranspose_mul_mul U hG).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm t).rev := by
  have hle := (Interlaces.conjTranspose_mul_mul hG hU).le_eigenvaluesInc
    (Fin.cast (Fintype.card_fin k).symm t)
  rw [(isHermitian_conjTranspose_mul_mul U hG).eigenvaluesInc_def, hG.eigenvaluesInc_def] at hle
  refine (le_of_eq (congrArg _ (Fin.ext ?_))).trans hle
  simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast]
  have h1 : Fintype.card (Fin k) = k := Fintype.card_fin k
  have h2 : Fintype.card (Fin d) = d := Fintype.card_fin d
  have := t.2
  omega

/-- **Wang–Zhang (1992), Theorem 3**: for PSD `F, G : Matrix (Fin d) (Fin d) 𝕜` and
`idx : Fin k ↪o Fin d`,
`∑ t, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) ≤
∑ t, hF.isHermitian.eigenvalues₀ (idx t) * hG.isHermitian.eigenvalues₀ t`. -/
theorem PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE
          (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding)
          t) := by
  have hkd : k ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
  let hM : (CFC.sqrt F * G * CFC.sqrt F).IsHermitian :=
    isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  obtain ⟨V, hV, hcols, htrM⟩ := hM.exists_isometry_sum_eigenvalues₀_le_re_trace idx
    (fun t ↦ tailEigenSubspace hF.isHermitian (idx t))
    (fun _ _ h ↦ tailEigenSubspace_anti hF.isHermitian (idx.monotone h))
    (fun t ↦ (tailEigenSubspace_finrank hF.isHermitian (idx t)).ge)
  obtain ⟨U, hU, htr_eq⟩ := wangZhang_polar_reduction hkd hF hG V
  have hAk : (Vᴴ * F * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  have hBk : (Uᴴ * G * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hG.isHermitian
  have hvn := hAk.re_trace_mul_le_sum_eigenvalues₀ hBk
  have hAk_nn : ∀ i, 0 ≤ hAk.eigenvalues₀ i := fun i ↦
    posSemidef_eigenvalues₀_nonneg_local (hF.conjTranspose_mul_mul_same V) i
  have hG_nn : ∀ t : Fin k, 0 ≤ hG.isHermitian.eigenvalues₀
      (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t) := fun t ↦
    posSemidef_eigenvalues₀_nonneg_local hG _
  have hstep1 : ∑ i : Fin (Fintype.card (Fin k)), hAk.eigenvalues₀ i * hBk.eigenvalues₀ i ≤
      ∑ t : Fin k, hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t) := by
    rw [← (finCongr (Fintype.card_fin k).symm).sum_comp]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hAk_nn _)
    exact (interlaces_eigenvalues₀_le hkd hG.isHermitian hU
      (Fin.cast (Fintype.card_fin k).symm t)).trans_eq (congrArg _ (Fin.ext rfl))
  have hpref : ∀ (r : ℕ) (hr : r ≤ k),
      ∑ t : Fin r, hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm (Fin.castLE hr t)) ≤
      ∑ t : Fin r, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx (Fin.castLE hr t))) := fun r hr ↦ by
    simpa only [Fin.cast_castLE] using prefix_sum_le_of_cols_in_tail hF idx hV hcols r hr
  have hstep2 := abel_sum_fin (k := k)
    (a := fun t : Fin k ↦ hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t))
    (b := fun t : Fin k ↦ hF.isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin d).symm (idx t)))
    (g := fun t : Fin k ↦ hG.isHermitian.eigenvalues₀
      (Fin.castLE (by rw [Fintype.card_fin]; exact hkd) t))
    hpref (fun _ _ h ↦ hG.isHermitian.eigenvalues₀_antitone h) hG_nn
  exact htrM.trans (by rw [htr_eq]; exact hvn.trans (hstep1.trans hstep2))

/-- **Wang–Zhang (1992), Theorem 4**: for PSD `F, G : Matrix (Fin d) (Fin d) 𝕜` and
`idx : Fin k ↪o Fin d`, `∑ t, hF.isHermitian.eigenvalues₀ (idx t) *
hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, _⟩ ≤
∑ t, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t)`. -/
theorem PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, by
          rw [Fintype.card_fin]; have := t.2
          have hkd : k ≤ d := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) := by
  have hkd : k ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
  let hM : (CFC.sqrt F * G * CFC.sqrt F).IsHermitian :=
    isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian
  obtain ⟨V, hV, hdim, htrM⟩ := hM.exists_isometry_re_trace_le_sum_eigenvalues₀ idx
    (fun t ↦ headEigenSubspace hF.isHermitian (idx t))
    (fun _ _ h ↦ headEigenSubspace_mono hF.isHermitian (idx.monotone h))
    (fun t ↦ headEigenSubspace_finrank hF.isHermitian (idx t))
  obtain ⟨U, hU, htr_eq⟩ := wangZhang_polar_reduction hkd hF hG V
  have hAk : (Vᴴ * F * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hF.isHermitian
  have hBk : (Uᴴ * G * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hG.isHermitian
  have hvn := hAk.sum_eigenvalues₀_rev_mul_le_re_trace_mul hBk
  have hF_bound : ∀ t : Fin k,
      hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
        hAk.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) := fun t ↦
    isometry_eigenvalues₀_le_of_finrank_inf hF.isHermitian hV (hdim t)
  have hF_nn : ∀ t : Fin k, 0 ≤
      hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) := fun t ↦
    posSemidef_eigenvalues₀_nonneg_local hF _
  have hG_nn : ∀ t : Fin k, 0 ≤ hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, by
      rw [Fintype.card_fin]; have := t.2; omega⟩ := fun t ↦
    posSemidef_eigenvalues₀_nonneg_local hG _
  have hstep1 : ∑ t : Fin k, hF.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, by
          rw [Fintype.card_fin]; have := t.2; omega⟩ ≤
      ∑ i : Fin (Fintype.card (Fin k)), hAk.eigenvalues₀ i * hBk.eigenvalues₀ i.rev := by
    rw [← (finCongr (Fintype.card_fin k).symm).sum_comp]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul (hF_bound t)
      (interlaces_le_eigenvalues₀_rev hkd hG.isHermitian hU t) (hG_nn t)
      ((hF_nn t).trans (hF_bound t))
  exact hstep1.trans (hvn.trans (by rw [← htr_eq]; exact htrM))

private lemma charpoly_submatrix_equiv_local {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n 𝕜) (e : m ≃ n) :
    (A.submatrix e e).charpoly = A.charpoly := by
  simp only [Matrix.charpoly, Matrix.charmatrix]
  rw [← det_submatrix_equiv_self e]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]

private lemma submatrix_equiv_eigenvalues₀ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (e : Fin (Fintype.card n) ≃ n)
    (i : Fin (Fintype.card n)) :
    (hA.submatrix e).eigenvalues₀ (Fin.cast (Fintype.card_fin (Fintype.card n)).symm i) =
      hA.eigenvalues₀ i := by
  have hlist : List.ofFn (hA.submatrix e).eigenvalues₀ = List.ofFn hA.eigenvalues₀ := by
    rw [← (hA.submatrix e).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, charpoly_submatrix_equiv_local]
  have hs := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    show i.1 < Fintype.card (Fin (Fintype.card n)) from by rw [Fintype.card_fin]; exact i.isLt,
    Option.some.injEq] at hs
  exact hs

private lemma submatrix_equiv_sqrt_mul_mul_sqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (e : Fin (Fintype.card n) ≃ n) (i : Fin (Fintype.card n)) :
    (isHermitian_sqrt_mul_mul_sqrt (F.submatrix e e)
        (hG.submatrix e).isHermitian).eigenvalues₀
        (Fin.cast (Fintype.card_fin (Fintype.card n)).symm i) =
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i := by
  have hchar : (F.submatrix e e * G.submatrix e e).charpoly =
      ((CFC.sqrt F * G * CFC.sqrt F).submatrix e e).charpoly := by
    rw [submatrix_mul_equiv F G e e e, charpoly_submatrix_equiv_local,
      charpoly_submatrix_equiv_local, ← hF.charpoly_sqrt_mul_mul_sqrt G]
  have hM := (hF.submatrix e).eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq (hG.submatrix e)
    ((isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).submatrix e) hchar
  exact (congrFun hM _).trans (submatrix_equiv_eigenvalues₀ _ e i)

/-- **Wang–Zhang (1992), Theorem 3** on an arbitrary finite index type `n`. -/
theorem PosSemidef.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef)
    (hG : G.PosSemidef) (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding) t) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hfin := (hF.submatrix e).sum_eigenvalues₀_sqrt_mul_mul_sqrt_le (hG.submatrix e) idx
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦
    (submatrix_equiv_sqrt_mul_mul_sqrt hF hG e (idx t)).symm)) (hfin.trans_eq ?_)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [submatrix_equiv_eigenvalues₀ hF.isHermitian e (idx t)]
  congr 2; rw [← submatrix_equiv_eigenvalues₀ hG.isHermitian e]; congr 2

/-- **Wang–Zhang (1992), Theorem 4** on an arbitrary finite index type `n`. -/
theorem PosSemidef.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef)
    (hG : G.PosSemidef) (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1 - t.1, by
          have := t.2
          have hkn : k ≤ Fintype.card n := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hfin := (hF.submatrix e).sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt (hG.submatrix e) idx
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_))
    (hfin.trans_eq (Finset.sum_congr rfl fun t _ ↦
      submatrix_equiv_sqrt_mul_mul_sqrt hF hG e (idx t)))
  rw [submatrix_equiv_eigenvalues₀ hF.isHermitian e (idx t),
    ← submatrix_equiv_eigenvalues₀ hG.isHermitian e]
  rfl

/-- **Wang–Zhang single-eigenvalue upper bound (`k = 1` case of Theorem 3)**:
`λ_i(F * G) ≤ λ_i(F) * λ_0(G)` for positive semidefinite `F, G`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i ≤
      hF.isHermitian.eigenvalues₀ i * hG.isHermitian.eigenvalues₀ ⟨0, i.pos⟩ := by
  let idx : Fin 1 ↪o Fin (Fintype.card n) :=
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by simp only [Subsingleton.elim a b, le_refl]⟩
  have h := hF.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype hG idx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  exact h.trans_eq (by congr 2)

/-- **Wang–Zhang single-eigenvalue lower bound (`k = 1` case of Theorem 4)**:
`λ_i(F) * λ_{n-1}(G) ≤ λ_i(F * G)` for positive semidefinite `F, G`. -/
theorem PosSemidef.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hF.isHermitian.eigenvalues₀ i *
        hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt i.pos Nat.one_pos⟩ ≤
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i := by
  let idx : Fin 1 ↪o Fin (Fintype.card n) :=
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      fun {a b} ↦ by simp only [Subsingleton.elim a b, le_refl]⟩
  have h := hF.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype hG idx
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
  exact (le_of_eq (by congr 2)).trans h

end WangZhangInequalities

/-! ### 3. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section WitnessesFinThree

private lemma posSemidef_diag3 {𝕜 : Type*} [RCLike 𝕜] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (by fin_cases i <;> assumption)

private lemma diag_isHermitian_ofReal_fin_three {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eigenvalues₀_diagonal_fin_three {𝕜 : Type*} [RCLike 𝕜] {a b c : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b)
    (hD : (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).IsHermitian) (i : Fin 3) :
    hD.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) = ![a, b, c] i := by
  let d : Fin 3 → ℝ := ![a, b, c]
  have hd : Antitone d := fun x y hxy ↦ by
    dsimp only [d]; fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> linarith
  have hroots : ((diagonal fun j ↦ (d j : 𝕜)).charpoly.roots.map RCLike.re) =
      Multiset.map d Finset.univ.val := by
    rw [charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort₀ : List.ofFn hD.eigenvalues₀ = List.ofFn d := by
    rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hd.sortedGE_ofFn
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fintype.card_fin, Option.some.injEq]
    using congrArg (fun l : List ℝ ↦ l[i.1]?) hsort₀

private lemma eigs_of_charpoly_diag3 {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin 3) (Fin 3) 𝕜}
    (hA : A.IsHermitian) {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b)
    (hchar : A.charpoly = (diagonal fun i : Fin 3 ↦ ((![a, b, c] i : ℝ) : 𝕜)).charpoly)
    (i : Fin 3) : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm i) = ![a, b, c] i := by
  have hD := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![a, b, c]
  rw [eigenvalues₀_eq_of_charpoly_eq_local hA hD hchar]
  exact eigenvalues₀_diagonal_fin_three hab hbc hD i

private lemma not_posSemidef_diag_of_neg {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ) (i : Fin 3)
    (hdi : d i < 0) : ¬ (diagonal fun j ↦ (d j : 𝕜)).PosSemidef := fun hpsd ↦ by
  have hdiag := hpsd.diag_nonneg (i := i)
  simp only [diagonal_apply_eq, RCLike.ofReal_nonneg] at hdiag; linarith

private lemma castLE_fin3_eq (t : Fin 2) :
    Fin.castLE (by simp [Fintype.card_fin]) t =
      Fin.cast (Fintype.card_fin 3).symm ⟨t.1, by omega⟩ := Fin.ext rfl

private lemma rev_sub_fin3_eq (t : Fin 2) :
    (⟨3 - 1 - t.1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin 3))) =
      Fin.cast (Fintype.card_fin 3).symm ⟨2 - t.1, by omega⟩ := Fin.ext rfl

/-- **Non-commuting `Fin 3` PSD witness** for Wang–Zhang Theorems 3 & 4 at `idx = ![0, 2]`:
`F = diag(4, 2, 1)` and `G = ![![3, 0, 2], ![0, 3, 0], ![2, 0, 6]]` satisfy `F * G ≠ G * F` and
strict inequalities `11 < 18 < 31` for `λ₀(FG) + λ₂(FG) = 14 + 4 = 18`. -/
theorem exists_wangZhang_noncomm_witness_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![4, 2, 1] i : ℝ) : 𝕜))
    let G : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of ![![3, 0, 2], ![0, 3, 0], ![2, 0, 6]]
    let idx : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    ∃ (hF : F.PosSemidef) (hG : G.PosSemidef),
      F * G ≠ G * F ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG.isHermitian.eigenvalues₀ ⟨3 - 1 - t.1, by rw [Fintype.card_fin]; omega⟩ = 11) ∧
      (∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx t)) = 18) ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) = 31) := by
  intro F G idx
  have hF : F.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hG_herm : G.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_char : G.charpoly = (diagonal fun i : Fin 3 ↦ ((![7, 3, 2] i : ℝ) : 𝕜)).charpoly := by
    rw [charpoly_diagonal]
    simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Fin.prod_univ_three, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, G]
    norm_num; simp only [map_ofNat]; ring
  have hG_eigs := eigs_of_charpoly_diag3 hG_herm (a := 7) (b := 3) (c := 2)
    (by norm_num) (by norm_num) hG_char
  have hG : G.PosSemidef := hG_herm.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ by
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm i
    change 0 ≤ hG_herm.eigenvalues₀ j
    rw [show j = Fin.cast (Fintype.card_fin 3).symm (Fin.cast (Fintype.card_fin 3) j) from rfl,
      hG_eigs]
    rcases Fin.cast (Fintype.card_fin 3) j with ⟨_ | _ | _, _⟩ <;> norm_num
  have hF_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hF.isHermitian
  have hFG_char :
      (F * G).charpoly = (diagonal fun i : Fin 3 ↦ ((![14, 6, 4] i : ℝ) : 𝕜)).charpoly := by
    rw [charpoly_diagonal]
    simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Fin.prod_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, F, G]
    norm_num; simp only [map_ofNat]; ring
  have hFG_eigs : ∀ i : Fin 3,
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm i) =
        ![14, 6, 4] i := fun i ↦ by
    rw [hF.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG
      (diag_isHermitian_ofReal_fin_three _) hFG_char]
    exact eigenvalues₀_diagonal_fin_three (by norm_num) (by norm_num) _ i
  have hnc : F * G ≠ G * F := fun h ↦ by
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ RCLike.re (M 0 2)) h
    simp [Matrix.mul_apply, Fin.sum_univ_three, F, G] at h02
  have hidx0 : idx 0 = 0 := rfl; have hidx1 : idx 1 = 2 := rfl
  refine ⟨hF, hG, hnc, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF_eigs, rev_sub_fin3_eq, hG_eigs]; norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hFG_eigs]; norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF_eigs, castLE_fin3_eq, hG_eigs]; norm_num

/-- **Strict-monotonicity sharpness counterexample (`Fin 3`)**: relaxing `idx : Fin 2 ↪o Fin 3`
to a merely monotone map (`idx₀ = ![0, 0]` or `idx₂ = ![2, 2]`) violates both Theorem 3 (`12 < 16`)
and Theorem 4 (`2 < 3`) on `F = diag(2, 2, 1)`, `G = diag(4, 2, 1)`. -/
theorem exists_wangZhang_monotone_not_strictMono_counterexample_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![2, 2, 1] i : ℝ) : 𝕜))
    let G : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![4, 2, 1] i : ℝ) : 𝕜))
    let idx0 : Fin 2 → Fin 3 := fun _ ↦ 0
    let idx2 : Fin 2 → Fin 3 := fun _ ↦ 2
    ∃ (hF : F.PosSemidef) (hG : G.PosSemidef),
      Monotone idx0 ∧ ¬ StrictMono idx0 ∧ Monotone idx2 ∧ ¬ StrictMono idx2 ∧
      (∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx0 t)) *
          hG.isHermitian.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) <
        ∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx0 t))) ∧
      (∑ t : Fin 2, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm (idx2 t)) <
        ∑ t : Fin 2, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx2 t)) *
          hG.isHermitian.eigenvalues₀ ⟨3 - 1 - t.1, by rw [Fintype.card_fin]; omega⟩) := by
  intro F G idx0 idx2
  have hF : F.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hG : G.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hFG_eq : F * G = diagonal (fun i : Fin 3 ↦ ((![8, 4, 1] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, G, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_cast
  have hF_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hF.isHermitian
  have hG_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hG.isHermitian
  have hFG_eigs : ∀ i : Fin 3,
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin 3).symm i) =
        ![8, 4, 1] i := fun i ↦ by
    rw [hF.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hG
      (diag_isHermitian_ofReal_fin_three _) (congrArg Matrix.charpoly hFG_eq)]
    exact eigenvalues₀_diagonal_fin_three (by norm_num) (by norm_num) _ i
  refine ⟨hF, hG, fun _ _ _ ↦ le_rfl, fun h ↦ (h (show (0 : Fin 2) < 1 by decide)).false,
    fun _ _ _ ↦ le_rfl, fun h ↦ (h (show (0 : Fin 2) < 1 by decide)).false, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, idx0, hF_eigs, hFG_eigs, castLE_fin3_eq, hG_eigs]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.isValue, idx2, hF_eigs, hFG_eigs, rev_sub_fin3_eq, hG_eigs]
    norm_num

/-- **Positive-semidefiniteness sharpness counterexample (`Fin 3`)**: dropping `PosSemidef` violates
both Theorem 3 (on `F₁ = diag(1, 0, -1)`, `G₁ = diag(1, 0, -2)` at `idx = ![0, 2]`, giving `1 < 2`)
and Theorem 4 (even with `G₂ = diag(2, 1, 1)` PSD and `F₂ = diag(-1, -2, -3)`, giving `-5 < -4`). -/
theorem exists_wangZhang_not_posSemidef_counterexample_fin_three {𝕜 : Type*} [RCLike 𝕜] :
    let F₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![1, 0, -1] i : ℝ) : 𝕜))
    let G₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![1, 0, -2] i : ℝ) : 𝕜))
    let F₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![-1, -2, -3] i : ℝ) : 𝕜))
    let G₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal (fun i ↦ ((![2, 1, 1] i : ℝ) : 𝕜))
    let idx : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    ∃ (hF₁ : F₁.IsHermitian) (hG₁ : G₁.IsHermitian) (hFG₁ : (F₁ * G₁).IsHermitian)
      (hF₂ : F₂.IsHermitian) (hG₂ : G₂.PosSemidef) (hFG₂ : (F₂ * G₂).IsHermitian),
      ¬ F₁.PosSemidef ∧ ¬ G₁.PosSemidef ∧ ¬ F₂.PosSemidef ∧
      (∑ t : Fin 2, hF₁.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG₁.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_fin]) t) <
        ∑ t : Fin 2, hFG₁.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t))) ∧
      (∑ t : Fin 2, hFG₂.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) <
        ∑ t : Fin 2, hF₂.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm (idx t)) *
          hG₂.isHermitian.eigenvalues₀ ⟨3 - 1 - t.1, by rw [Fintype.card_fin]; omega⟩) := by
  intro F₁ G₁ F₂ G₂ idx
  have hF₁ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![1, 0, -1]
  have hG₁ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![1, 0, -2]
  have hF₂ := diag_isHermitian_ofReal_fin_three (𝕜 := 𝕜) ![-1, -2, -3]
  have hG₂ : G₂.PosSemidef := posSemidef_diag3 (by norm_num) (by norm_num) (by norm_num)
  have hFG₁_eq : F₁ * G₁ = diagonal (fun i ↦ ((![1, 0, 2] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F₁, G₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hFG₂_eq : F₂ * G₂ = diagonal (fun i ↦ ((![-2, -2, -3] i : ℝ) : 𝕜)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F₂, G₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hFG₁ : (F₁ * G₁).IsHermitian := hFG₁_eq ▸ diag_isHermitian_ofReal_fin_three _
  have hFG₂ : (F₂ * G₂).IsHermitian := hFG₂_eq ▸ diag_isHermitian_ofReal_fin_three _
  have hF₁_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hF₁
  have hG₁_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hG₁
  have hF₂_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num) hF₂
  have hG₂_eigs := eigenvalues₀_diagonal_fin_three (𝕜 := 𝕜) (by norm_num) (by norm_num)
    hG₂.isHermitian
  have hFG₁_eigs := eigs_of_charpoly_diag3 hFG₁ (a := 2) (b := 1) (c := 0)
    (by norm_num) (by norm_num)
    (by rw [hFG₁_eq, charpoly_diagonal, charpoly_diagonal, Fin.prod_univ_three, Fin.prod_univ_three]
        norm_num; simp only [map_ofNat]; ring)
  have hFG₂_eigs := eigs_of_charpoly_diag3 hFG₂ (a := -2) (b := -2) (c := -3)
    (by norm_num) (by norm_num) (congrArg Matrix.charpoly hFG₂_eq)
  have hidx0 : idx 0 = 0 := rfl; have hidx1 : idx 1 = 2 := rfl
  refine ⟨hF₁, hG₁, hFG₁, hF₂, hG₂, hFG₂,
    not_posSemidef_diag_of_neg ![1, 0, -1] 2 (by norm_num),
    not_posSemidef_diag_of_neg ![1, 0, -2] 2 (by norm_num),
    not_posSemidef_diag_of_neg ![-1, -2, -3] 0 (by norm_num), ?_, ?_⟩
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF₁_eigs, hFG₁_eigs, castLE_fin3_eq, hG₁_eigs]
    norm_num
  · simp only [Fin.sum_univ_two, hidx0, hidx1, hF₂_eigs, hFG₂_eigs, rev_sub_fin3_eq, hG₂_eigs]
    norm_num

end WitnessesFinThree

end Matrix
