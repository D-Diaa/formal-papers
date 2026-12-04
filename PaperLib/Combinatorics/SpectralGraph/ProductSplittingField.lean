module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.AlgebraicDegree

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Splitting Fields, Algebraic Degrees, and Connectedness of Product Graphs

Splitting-field, algebraic-degree, and Cayley connectedness theorems on `SimpleGraph`:

1. **Kronecker products** (`boxProd`, `tensorProd`, `strongProd`): real characteristic
   polynomials, complex root sets over `ℚ`, `≤ G.splittingField ⊔ H.splittingField`, and
   integral equalities.
2. **Lexicographic product** (`lexProd`): `adjMatrix_lexProd` and regular-factor reduction
   `(G.lexProd H).splittingField = G.splittingField`.
3. **Cayley product graphs**: `rightCayley` product identities, generation and connectedness
   (including non-abelian `tensorProd` parity), and integral-factor reductions.
4. **Sharpness witnesses**: `P_3.tensorProd P_3`, `P_2.lexProd K_{1,4}`, and `2`-colorable
   tensor disconnectedness.

## Main declarations (all in `namespace SimpleGraph`)

`charpoly_adjMatrix_{boxProd,tensorProd,strongProd}_real`,
`mem_rootSet_charpoly_adjMatrix_{boxProd,tensorProd,strongProd}_iff`,
`splittingField_{boxProd,tensorProd,strongProd}_le`, `splittingField_tensorProd_bot`,
`algebraicDegree_tensorProd_bot`,
`{splittingField,algebraicDegree}_{boxProd,tensorProd,strongProd}_of_isIntegral`,
`adjMatrix_lexProd`, `mem_rootSet_charpoly_adjMatrix_lexProd_regular_subset`,
`exists_rootSet_lexProd_of_rootSet_left`,
`{splittingField,algebraicDegree}_lexProd_of_isIntegral_regular`, `rightCayley_prod_*Iso`,
`closure_prod{Box,Strong,Lex,Tensor}_eq_top`, `closure_prodLex_eq_top_of_nonempty`,
`connected_rightCayley_prod{Box,Strong,Lex,Tensor}`,
`connected_rightCayley_prodLex_of_nontrivial`,
`{splittingField,algebraicDegree}_rightCayley_prod{Box,Tensor,Strong,Lex}_of_isIntegral`,
`algebraicDegree_tensorProd_pathGraph_three_eq_one`,
`not_isIntegralGraph_pathGraph_two_lexProd_k14`,
`not_connected_tensorProd_of_colorable_two`.
-/

public section

open scoped BigOperators Kronecker Matrix Pointwise Polynomial

namespace SimpleGraph

/-! ### 1. Characteristic Polynomials and Splitting Fields of Kronecker Products -/

section KroneckerProducts

private lemma charpoly_kronecker_comb_real {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (c₁ c₂ c₃ : ℝ) :
    (c₁ • (A ⊗ₖ (1 : Matrix W W ℝ)) + c₂ • ((1 : Matrix V V ℝ) ⊗ₖ B) +
      c₃ • (A ⊗ₖ B)).charpoly =
        ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
          (Polynomial.X - Polynomial.C (c₁ * hA.eigenvalues₀ i + c₂ * hB.eigenvalues₀ j +
            c₃ * (hA.eigenvalues₀ i * hB.eigenvalues₀ j))) := by
  let UA := hA.eigenvectorUnitary; let UB := hB.eigenvectorUnitary
  let UA' : Matrix V V ℝ := ↑(star UA); let UB' : Matrix W W ℝ := ↑(star UB)
  let DA := Matrix.diagonal hA.eigenvalues; let DB := Matrix.diagonal hB.eigenvalues
  have hspecA : A = (UA : Matrix V V ℝ) * DA * UA' := by
    simpa [UA, UA', DA, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hspecB : B = (UB : Matrix W W ℝ) * DB * UB' := by
    simpa [UB, UB', DB, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  let P := (UA : Matrix V V ℝ) ⊗ₖ (UB : Matrix W W ℝ); let Q := UA' ⊗ₖ UB'
  have hconj (X : Matrix V V ℝ) (Y : Matrix W W ℝ) :
      ((UA : Matrix V V ℝ) * X * UA') ⊗ₖ ((UB : Matrix W W ℝ) * Y * UB') = P * (X ⊗ₖ Y) * Q := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  let d : V × W → ℝ := fun p ↦ c₁ * hA.eigenvalues p.1 + c₂ * hB.eigenvalues p.2 +
    c₃ * (hA.eigenvalues p.1 * hB.eigenvalues p.2)
  have hdiag : c₁ • (DA ⊗ₖ (1 : Matrix W W ℝ)) + c₂ • ((1 : Matrix V V ℝ) ⊗ₖ DB) +
      c₃ • (DA ⊗ₖ DB) = Matrix.diagonal d := by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂ <;> simp [DA, DB, d, hu, hw]
  have hM : c₁ • (A ⊗ₖ (1 : Matrix W W ℝ)) + c₂ • ((1 : Matrix V V ℝ) ⊗ₖ B) +
      c₃ • (A ⊗ₖ B) = P * Matrix.diagonal d * Q := by
    rw [show A ⊗ₖ (1 : Matrix W W ℝ) = P * (DA ⊗ₖ 1) * Q by
        rw [← hconj DA 1, mul_one, Unitary.coe_mul_star_self UB, hspecA],
      show (1 : Matrix V V ℝ) ⊗ₖ B = P * (1 ⊗ₖ DB) * Q by
        rw [← hconj 1 DB, mul_one, Unitary.coe_mul_star_self UA, hspecB],
      show A ⊗ₖ B = P * (DA ⊗ₖ DB) * Q by rw [← hconj DA DB, hspecA, hspecB], ← hdiag]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
  have hQP : Q * P = 1 := by
    have h1 : UA' * (UA : Matrix V V ℝ) = 1 := Unitary.coe_star_mul_self UA
    have h2 : UB' * (UB : Matrix W W ℝ) = 1 := Unitary.coe_star_mul_self UB
    rw [← Matrix.mul_kronecker_mul, h1, h2, Matrix.one_kronecker_one]
  rw [hM, Matrix.charpoly_mul_comm (P * Matrix.diagonal d) Q, ← mul_assoc, hQP, one_mul,
    Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  let σV := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let σW := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))).symm
  refine (Finset.prod_congr rfl fun u _ ↦ Equiv.prod_comp σW fun j ↦
    Polynomial.X - Polynomial.C (c₁ * hA.eigenvalues₀ (σV u) + c₂ * hB.eigenvalues₀ j +
      c₃ * (hA.eigenvalues₀ (σV u) * hB.eigenvalues₀ j))).trans ?_
  exact Equiv.prod_comp σV fun i ↦ ∏ j : Fin (Fintype.card W),
    (Polynomial.X - Polynomial.C (c₁ * hA.eigenvalues₀ i + c₂ * hB.eigenvalues₀ j +
      c₃ * (hA.eigenvalues₀ i * hB.eigenvalues₀ j)))

private lemma mem_rootSet_iff_of_real_prod {U ι₁ ι₂ : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → ι₂ → ℝ) (hcp : (K.adjMatrix ℝ).charpoly =
      ∏ i : ι₁, ∏ j : ι₂, (Polynomial.X - Polynomial.C (f i j))) (z : ℂ) :
    z ∈ ((K.adjMatrix ℚ).charpoly).rootSet ℂ ↔ ∃ (i : ι₁) (j : ι₂), z = (f i j : ℂ) := by
  have hmap (R : Type) [CommRing R] (φ : R →+* ℂ) :
      ((K.adjMatrix R).charpoly).map φ = (K.adjMatrix ℂ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext a b
    simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [Polynomial.mem_rootSet, and_iff_right (Matrix.charpoly_monic _).ne_zero,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    hmap ℚ (algebraMap ℚ ℂ), ← hmap ℝ (algebraMap ℝ ℂ), hcp]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

private lemma adjMatrix_tensorProd_eq {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.tensorProd H).adjMatrix R = (G.adjMatrix R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;> simp [adjMatrix_apply, hG, hH]

private lemma adjMatrix_strongProd_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R = (G.adjMatrix R) ⊗ₖ (H.adjMatrix R) +
      (G.adjMatrix R) ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [adjMatrix_apply, strongProd_adj_iff_three_cases, Matrix.add_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv; simp
  · subst hu; by_cases hH : H.Adj v₁ v₂ <;> simp [hv, hH]
  · subst hv; by_cases hG : G.Adj u₁ u₂ <;> simp [hu, hG]
  · by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;> simp [hu, hv, hG, hH]

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Over `ℝ`, `((G □ H).adjMatrix ℝ).charpoly` splits over `λᵢ + μⱼ`. -/
theorem charpoly_adjMatrix_boxProd_real :
    ((G □ H).adjMatrix ℝ).charpoly = ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
      (Polynomial.X - Polynomial.C (G.adjEigenvalues i + H.adjEigenvalues j)) := by
  rw [adjMatrix_boxProd, Matrix.kroneckerSum_def]
  simpa [adjEigenvalues_def] using
    charpoly_kronecker_comb_real G.isHermitian_adjMatrix_real H.isHermitian_adjMatrix_real 1 1 0

/-- Over `ℝ`, `((G.tensorProd H).adjMatrix ℝ).charpoly` splits over `λᵢ * μⱼ`. -/
theorem charpoly_adjMatrix_tensorProd_real :
    ((G.tensorProd H).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i * H.adjEigenvalues j)) := by
  rw [adjMatrix_tensorProd_eq]
  simpa [adjEigenvalues_def] using
    charpoly_kronecker_comb_real G.isHermitian_adjMatrix_real H.isHermitian_adjMatrix_real 0 0 1

/-- Over `ℝ`, `((G ⊠ H).adjMatrix ℝ).charpoly` splits over `λᵢ + μⱼ + λᵢ * μⱼ`. -/
theorem charpoly_adjMatrix_strongProd_add_mul_real :
    ((G ⊠ H).adjMatrix ℝ).charpoly = ∏ i : Fin (Fintype.card V), ∏ j : Fin (Fintype.card W),
      (Polynomial.X - Polynomial.C (G.adjEigenvalues i + H.adjEigenvalues j +
        G.adjEigenvalues i * H.adjEigenvalues j)) := by
  rw [adjMatrix_strongProd_eq, show (G.adjMatrix ℝ) ⊗ₖ (H.adjMatrix ℝ) +
    (G.adjMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ) + (1 : Matrix V V ℝ) ⊗ₖ (H.adjMatrix ℝ) =
      (1 : ℝ) • ((G.adjMatrix ℝ) ⊗ₖ (1 : Matrix W W ℝ)) +
        (1 : ℝ) • ((1 : Matrix V V ℝ) ⊗ₖ (H.adjMatrix ℝ)) +
        (1 : ℝ) • ((G.adjMatrix ℝ) ⊗ₖ (H.adjMatrix ℝ)) by simp only [one_smul]; abel]
  simpa [adjEigenvalues_def] using
    charpoly_kronecker_comb_real G.isHermitian_adjMatrix_real H.isHermitian_adjMatrix_real 1 1 1

/-- Complex eigenvalue characterization for `G □ H`. -/
theorem mem_rootSet_charpoly_adjMatrix_boxProd_iff (z : ℂ) :
    z ∈ (((G □ H).adjMatrix ℚ).charpoly).rootSet ℂ ↔
      ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        z = (G.adjEigenvalues i : ℂ) + (H.adjEigenvalues j : ℂ) := by
  simpa using mem_rootSet_iff_of_real_prod (G □ H)
    (fun i j ↦ G.adjEigenvalues i + H.adjEigenvalues j) (charpoly_adjMatrix_boxProd_real G H) z

/-- Complex eigenvalue characterization for `G.tensorProd H`. -/
theorem mem_rootSet_charpoly_adjMatrix_tensorProd_iff (z : ℂ) :
    z ∈ (((G.tensorProd H).adjMatrix ℚ).charpoly).rootSet ℂ ↔
      ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        z = (G.adjEigenvalues i : ℂ) * (H.adjEigenvalues j : ℂ) := by
  simpa using mem_rootSet_iff_of_real_prod (G.tensorProd H)
    (fun i j ↦ G.adjEigenvalues i * H.adjEigenvalues j) (charpoly_adjMatrix_tensorProd_real G H) z

/-- Complex eigenvalue characterization for `G ⊠ H`. -/
theorem mem_rootSet_charpoly_adjMatrix_strongProd_iff (z : ℂ) :
    z ∈ (((G ⊠ H).adjMatrix ℚ).charpoly).rootSet ℂ ↔
      ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        z = (G.adjEigenvalues i : ℂ) + (H.adjEigenvalues j : ℂ) +
          (G.adjEigenvalues i : ℂ) * (H.adjEigenvalues j : ℂ) := by
  simpa using mem_rootSet_iff_of_real_prod (G ⊠ H)
    (fun i j ↦ G.adjEigenvalues i + H.adjEigenvalues j +
      G.adjEigenvalues i * H.adjEigenvalues j) (charpoly_adjMatrix_strongProd_add_mul_real G H) z

section KroneckerSplittingFields
omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma adjEig_mem_sf [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : (G.adjEigenvalues i : ℂ) ∈ G.splittingField := by
  rw [G.splittingField_eq_adjoin_adjEigenvalues]
  exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩

private lemma exists_int_adjEig [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsIntegralGraph) (j : Fin (Fintype.card W)) :
    ∃ n : ℤ, (H.adjEigenvalues j : ℂ) = (n : ℂ) :=
  (isIntegralGraph_iff_forall_int H).mp hH _
    ((H.mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues _).mpr ⟨j, rfl⟩)

private lemma sf_bot_of_int {U : Type*} [Fintype U] {K : SimpleGraph U} (hK : K.IsIntegralGraph) :
    K.splittingField = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp
    (by rw [← algebraicDegree_def, ← isIntegralGraph_iff]; exact hK)

/-- `(G □ H).splittingField ≤ G.splittingField ⊔ H.splittingField`. -/
theorem splittingField_boxProd_le :
    (G □ H).splittingField ≤ G.splittingField ⊔ H.splittingField := by
  classical
  rw [splittingField_eq_adjoin, IntermediateField.adjoin_le_iff]
  rintro z hz; obtain ⟨i, j, rfl⟩ := (mem_rootSet_charpoly_adjMatrix_boxProd_iff G H z).mp hz
  exact (G.splittingField ⊔ H.splittingField).add_mem
    ((le_sup_left : G.splittingField ≤ _) (adjEig_mem_sf i))
    ((le_sup_right : H.splittingField ≤ _) (adjEig_mem_sf j))

/-- `(G.tensorProd H).splittingField ≤ G.splittingField ⊔ H.splittingField`. -/
theorem splittingField_tensorProd_le :
    (G.tensorProd H).splittingField ≤ G.splittingField ⊔ H.splittingField := by
  classical
  rw [splittingField_eq_adjoin, IntermediateField.adjoin_le_iff]
  rintro z hz; obtain ⟨i, j, rfl⟩ := (mem_rootSet_charpoly_adjMatrix_tensorProd_iff G H z).mp hz
  exact (G.splittingField ⊔ H.splittingField).mul_mem
    ((le_sup_left : G.splittingField ≤ _) (adjEig_mem_sf i))
    ((le_sup_right : H.splittingField ≤ _) (adjEig_mem_sf j))

/-- `(G ⊠ H).splittingField ≤ G.splittingField ⊔ H.splittingField`. -/
theorem splittingField_strongProd_le :
    (G ⊠ H).splittingField ≤ G.splittingField ⊔ H.splittingField := by
  classical
  rw [splittingField_eq_adjoin, IntermediateField.adjoin_le_iff]
  rintro z hz; obtain ⟨i, j, rfl⟩ := (mem_rootSet_charpoly_adjMatrix_strongProd_iff G H z).mp hz
  let L := G.splittingField ⊔ H.splittingField
  have hi := (le_sup_left : G.splittingField ≤ L) (adjEig_mem_sf i)
  have hj := (le_sup_right : H.splittingField ≤ L) (adjEig_mem_sf j)
  exact L.add_mem (L.add_mem hi hj) (L.mul_mem hi hj)

private lemma sf_ge_of_affine {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁] [Fintype U₂]
    {G : SimpleGraph U₁} [DecidableRel G.Adj] {K : SimpleGraph U₂} {a b : ℂ} (ha : a ≠ 0)
    (ha_mem : a ∈ K.splittingField) (hb_mem : b ∈ K.splittingField)
    (himg : ∀ i : Fin (Fintype.card U₁), a * (G.adjEigenvalues i : ℂ) + b ∈ K.splittingField) :
    G.splittingField ≤ K.splittingField := by
  rw [G.splittingField_eq_adjoin_adjEigenvalues, IntermediateField.adjoin_le_iff]
  rintro z ⟨i, rfl⟩
  have hdiv := K.splittingField.div_mem (K.splittingField.sub_mem (himg i) hb_mem) ha_mem
  rwa [show (a * (G.adjEigenvalues i : ℂ) + b - b) / a = G.adjEigenvalues i by
    field_simp [ha]; ring] at hdiv

private lemma deg_eq_of_sf_eq {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂} (h : K₁.splittingField = K₂.splittingField) :
    K₁.algebraicDegree = K₂.algebraicDegree := by rw [algebraicDegree_def, algebraicDegree_def, h]

/-- When `H` is nonempty and integral, `(G □ H).splittingField = G.splittingField`. -/
theorem splittingField_boxProd_of_isIntegral [Nonempty W] (hH : H.IsIntegralGraph) :
    (G □ H).splittingField = G.splittingField := by
  classical
  refine le_antisymm ((splittingField_boxProd_le G H).trans
    (by rw [sf_bot_of_int hH, sup_bot_eq])) ?_
  let j₀ : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
  obtain ⟨n, hn⟩ := exists_int_adjEig hH j₀
  refine sf_ge_of_affine one_ne_zero (Subalgebra.one_mem _) (Subalgebra.intCast_mem _ n)
    fun i ↦ ?_
  rw [one_mul, ← hn, splittingField_eq_adjoin]
  exact IntermediateField.subset_adjoin ℚ _
    ((mem_rootSet_charpoly_adjMatrix_boxProd_iff G H _).mpr ⟨i, j₀, rfl⟩)

/-- When `H` is nonempty and integral, `(G □ H).algebraicDegree = G.algebraicDegree`. -/
theorem algebraicDegree_boxProd_of_isIntegral [Nonempty W] (hH : H.IsIntegralGraph) :
    (G □ H).algebraicDegree = G.algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_boxProd_of_isIntegral G H hH)

/-- When `H` is integral and has an edge, `(G.tensorProd H).splittingField = G.splittingField`.
-/
theorem splittingField_tensorProd_of_isIntegral (hH : H.IsIntegralGraph)
    (hne : ∃ u v : W, H.Adj u v) : (G.tensorProd H).splittingField = G.splittingField := by
  classical
  refine le_antisymm ((splittingField_tensorProd_le G H).trans
    (by rw [sf_bot_of_int hH, sup_bot_eq])) ?_
  obtain ⟨u₀, v₀, huv₀⟩ := hne
  have hMat_ne : H.adjMatrix ℝ ≠ 0 := fun h0 ↦ by
    simpa [adjMatrix_apply, huv₀] using congrFun (congrFun h0 u₀) v₀
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp
    (mt H.isHermitian_adjMatrix_real.eigenvalues_eq_zero_iff.mp hMat_ne)
  let j₀ : Fin (Fintype.card W) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm w₀
  have hj₀ : H.adjEigenvalues j₀ ≠ 0 := by rw [adjEigenvalues_def]; exact hw₀
  obtain ⟨n, hn⟩ := exists_int_adjEig hH j₀
  refine sf_ge_of_affine (by rw [← hn]; exact Complex.ofReal_ne_zero.mpr hj₀)
    (Subalgebra.intCast_mem _ n) (Subalgebra.zero_mem _) fun i ↦ ?_
  rw [add_zero, mul_comm, ← hn, splittingField_eq_adjoin]
  exact IntermediateField.subset_adjoin ℚ _
    ((mem_rootSet_charpoly_adjMatrix_tensorProd_iff G H _).mpr ⟨i, j₀, rfl⟩)

/-- Tensoring with `⊥` collapses the splitting field to `⊥`. -/
theorem splittingField_tensorProd_bot :
    (G.tensorProd (⊥ : SimpleGraph W)).splittingField = ⊥ := by
  rw [tensorProd_bot, splittingField_bot]

/-- When `H` is integral and has an edge, `(G.tensorProd H).algebraicDegree = G.algebraicDegree`.
-/
theorem algebraicDegree_tensorProd_of_isIntegral (hH : H.IsIntegralGraph)
    (hne : ∃ u v : W, H.Adj u v) : (G.tensorProd H).algebraicDegree = G.algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_tensorProd_of_isIntegral G H hH hne)

/-- Tensoring with `⊥` yields algebraic degree `1`. -/
theorem algebraicDegree_tensorProd_bot :
    (G.tensorProd (⊥ : SimpleGraph W)).algebraicDegree = 1 := by
  rw [tensorProd_bot, algebraicDegree_bot]

/-- When `H` is nonempty and integral, `(G ⊠ H).splittingField = G.splittingField`. -/
theorem splittingField_strongProd_of_isIntegral [Nonempty W] (hH : H.IsIntegralGraph) :
    (G ⊠ H).splittingField = G.splittingField := by
  classical
  refine le_antisymm ((splittingField_strongProd_le G H).trans
    (by rw [sf_bot_of_int hH, sup_bot_eq])) ?_
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (Fintype.card W), H.adjEigenvalues j + 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum := H.sum_adjEigenvalues_eq_zero
    simp_rw [fun j ↦ show H.adjEigenvalues j = -1 by linarith [hall j],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one] at hsum
    have : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos; linarith
  obtain ⟨n, hn⟩ := exists_int_adjEig hH j₀
  have hn1_ne : (n + 1 : ℂ) ≠ 0 := by
    rw [show (n : ℂ) + 1 = ((H.adjEigenvalues j₀ + 1 : ℝ) : ℂ) by rw [← hn]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hj₀
  refine sf_ge_of_affine hn1_ne
    ((G ⊠ H).splittingField.add_mem (Subalgebra.intCast_mem _ n) (Subalgebra.one_mem _))
    (Subalgebra.intCast_mem _ n) fun i ↦ ?_
  rw [show (n + 1 : ℂ) * (G.adjEigenvalues i : ℂ) + (n : ℂ) = (G.adjEigenvalues i : ℂ) +
    (H.adjEigenvalues j₀ : ℂ) + (G.adjEigenvalues i : ℂ) * (H.adjEigenvalues j₀ : ℂ) by
      rw [hn]; ring, splittingField_eq_adjoin]
  exact IntermediateField.subset_adjoin ℚ _
    ((mem_rootSet_charpoly_adjMatrix_strongProd_iff G H _).mpr ⟨i, j₀, rfl⟩)

/-- When `H` is nonempty and integral, `(G ⊠ H).algebraicDegree = G.algebraicDegree`. -/
theorem algebraicDegree_strongProd_of_isIntegral [Nonempty W] (hH : H.IsIntegralGraph) :
    (G ⊠ H).algebraicDegree = G.algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_strongProd_of_isIntegral G H hH)

end KroneckerSplittingFields
end KroneckerProducts

/-! ### 2. Lexicographic Product Spectra with a Regular Factor -/

section LexProdSpectrum

/-- Over any semiring `R`, `(G.lexProd H).adjMatrix R = A(G) ⊗ J_W + I_V ⊗ A(H)`. -/
theorem adjMatrix_lexProd {V W : Type*} [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.lexProd H).adjMatrix R = (G.adjMatrix R) ⊗ₖ Matrix.of (fun _ _ : W ↦ (1 : R)) +
      (1 : Matrix V V R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  simp only [adjMatrix_apply, lexProd_adj, Matrix.add_apply, Matrix.kronecker_apply,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hu : u₁ = u₂
  · subst hu; by_cases hw : H.Adj w₁ w₂ <;> simp [hw]
  · by_cases hG : G.Adj u₁ u₂ <;> simp [hu, hG]

private lemma adjMatrix_lexProd_mulVec {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (v : V × W → ℝ) (u : V) (w : W) :
    ((G.lexProd H).adjMatrix ℝ *ᵥ v) (u, w) =
      (G.adjMatrix ℝ *ᵥ fun u' ↦ ∑ w' : W, v (u', w')) u +
        (H.adjMatrix ℝ *ᵥ fun w' ↦ v (u, w')) w := by
  simp only [adjMatrix_lexProd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.add_apply, Matrix.kronecker_apply, Matrix.of_apply, mul_one, add_mul,
    Finset.sum_add_distrib]
  congr 1; · simp_rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w' _ ↦ by simp [Matrix.one_apply, ite_mul]

private lemma col_sum_adjMatrix_of_regular {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) (w' : W) :
    ∑ w : W, H.adjMatrix ℝ w w' = (d : ℝ) := by
  have h1 : ∑ w : W, H.adjMatrix ℝ w w' = ∑ _w ∈ H.neighborFinset w', (1 : ℝ) := by
    rw [H.neighborFinset_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [adjMatrix_apply, H.adj_comm]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, H.card_neighborFinset_eq_degree, hreg w']

private lemma eigenvector_mem_rootSet {U : Type*} [Fintype U] [DecidableEq U]
    {K : SimpleGraph U} [DecidableRel K.Adj] {μ : ℝ} {v : U → ℝ} (hv_ne : v ≠ 0)
    (hv_eig : v ∈ K.eigenspace μ) : (μ : ℂ) ∈ ((K.adjMatrix ℚ).charpoly).rootSet ℂ := by
  have hev := (K.mem_spectrumMultiset_iff_eval_charpoly_eq_zero μ).mp
    ((K.mem_spectrumMultiset_iff_exists_eigenvector μ).mpr ⟨v, hv_ne, hv_eig⟩)
  rw [K.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨j, _, hj⟩ := hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  exact (K.mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues (μ : ℂ)).mpr ⟨j, by rw [hj]⟩

/-- Every complex eigenvalue of `G.lexProd H` (for `d`-regular `H`) is either
`|W| * G.adjEigenvalues i + d` or a complex eigenvalue of `H`. -/
theorem mem_rootSet_charpoly_adjMatrix_lexProd_regular_subset {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d)
    {z : ℂ} (hz : z ∈ (((G.lexProd H).adjMatrix ℚ).charpoly).rootSet ℂ) :
    (∃ i : Fin (Fintype.card V),
      z = (Fintype.card W : ℂ) * (G.adjEigenvalues i : ℂ) + (d : ℂ)) ∨
    z ∈ ((H.adjMatrix ℚ).charpoly).rootSet ℂ := by
  obtain ⟨k, rfl⟩ :=
    ((G.lexProd H).mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues z).mp hz
  set θ : ℝ := (G.lexProd H).adjEigenvalues k
  obtain ⟨v, hv_ne, hv_eig⟩ := ((G.lexProd H).mem_spectrumMultiset_iff_exists_eigenvector θ).mp
    (((G.lexProd H).mem_spectrumMultiset_iff_eval_charpoly_eq_zero θ).mpr
      ((G.lexProd H).eval_charpoly_adjMatrix_adjEigenvalues k))
  rw [mem_eigenspace_iff] at hv_eig; let s : V → ℝ := fun u ↦ ∑ w' : W, v (u, w')
  have hpt (u : V) (w : W) :
      θ * v (u, w) = (G.adjMatrix ℝ *ᵥ s) u + (H.adjMatrix ℝ *ᵥ fun w' ↦ v (u, w')) w := by
    have h := congrFun hv_eig (u, w); rw [adjMatrix_lexProd_mulVec] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h.symm
  by_cases hs0 : s = 0
  · right
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, (fun w' : W ↦ v (u₀, w')) ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext fun p ↦ congrFun (hall p.1) p.2)
    refine eigenvector_mem_rootSet hu₀ ?_
    rw [mem_eigenspace_iff]; ext w
    have hw := hpt u₀ w; rw [hs0, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hw
    simpa only [Pi.smul_apply, smul_eq_mul] using hw.symm
  · left
    have hW_ne : (Fintype.card W : ℝ) ≠ 0 := fun h0 ↦ by
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
      exact hs0 (funext fun u ↦ by simp [s])
    have hs_eig : s ∈ G.eigenspace ((θ - d) / Fintype.card W) := by
      rw [mem_eigenspace_iff]; ext u
      have hsum : θ * s u =
          ∑ w : W, ((G.adjMatrix ℝ *ᵥ s) u + (H.adjMatrix ℝ *ᵥ fun w' ↦ v (u, w')) w) := by
        simp_rw [s, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ hpt u w
      have hs_eq : θ * s u = (Fintype.card W : ℝ) * (G.adjMatrix ℝ *ᵥ s) u + (d : ℝ) * s u := by
        rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1; simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, col_sum_adjMatrix_of_regular hreg, ← Finset.mul_sum, s]
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hW_ne]; linarith
    obtain ⟨i, hi⟩ := (G.mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues _).mp
      (eigenvector_mem_rootSet hs0 hs_eig)
    have hiR : (θ - d) / Fintype.card W = G.adjEigenvalues i := Complex.ofReal_inj.mp hi
    exact ⟨i, by rw [show θ = (Fintype.card W : ℝ) * G.adjEigenvalues i + d by
      field_simp [hW_ne] at hiR; linarith]; push_cast; rfl⟩

/-- When `W` is nonempty and `H` is `d`-regular, every shifted base eigenvalue
`|W| * G.adjEigenvalues i + d` lies in `(((G.lexProd H).adjMatrix ℚ).charpoly).rootSet ℂ`. -/
theorem exists_rootSet_lexProd_of_rootSet_left {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) :
    (Fintype.card W : ℂ) * (G.adjEigenvalues i : ℂ) + (d : ℂ) ∈
      (((G.lexProd H).adjMatrix ℚ).charpoly).rootSet ℂ := by
  let θ : ℝ := G.adjEigenvalues i
  obtain ⟨v, hv_ne, hv_eig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector θ).mp
    ((G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero θ).mpr
      (G.eval_charpoly_adjMatrix_adjEigenvalues i))
  rw [mem_eigenspace_iff] at hv_eig; let z : V × W → ℝ := fun p ↦ v p.1
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv_ne (funext fun u ↦ congrFun hz0 (u, Classical.arbitrary W))
  have hz_eig : z ∈ (G.lexProd H).eigenspace ((Fintype.card W : ℝ) * θ + d) := by
    rw [mem_eigenspace_iff]; ext ⟨u, w⟩; rw [adjMatrix_lexProd_mulVec]
    have h1 : (G.adjMatrix ℝ *ᵥ fun u' ↦ ∑ _w' : W, v u') u =
        (Fintype.card W : ℝ) * (θ * v u) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (G.adjMatrix ℝ *ᵥ ((Fintype.card W : ℝ) • v)) u = _
      rw [Matrix.mulVec_smul, hv_eig]; simp [smul_eq_mul]
    have h2 : (H.adjMatrix ℝ *ᵥ fun _w' : W ↦ v u) w = (d : ℝ) * v u := by
      have hrow : ∑ w' : W, H.adjMatrix ℝ w w' = (d : ℝ) := by
        simpa [H.adjMatrix_apply, H.adj_comm] using col_sum_adjMatrix_of_regular hreg w
      simp_rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow]
    change (G.adjMatrix ℝ *ᵥ fun u' ↦ ∑ _w' : W, v u') u +
        (H.adjMatrix ℝ *ᵥ fun _w' : W ↦ v u) w = ((Fintype.card W : ℝ) * θ + d) * v u
    rw [h1, h2]; ring
  simpa [θ] using eigenvector_mem_rootSet hz_ne hz_eig

/-- When `H` is nonempty, `d`-regular, and integral,
`(G.lexProd H).splittingField = G.splittingField`. -/
theorem splittingField_lexProd_of_isIntegral_regular {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) [hLF : H.LocallyFinite] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hH : H.IsIntegralGraph) :
    (G.lexProd H).splittingField = G.splittingField := by
  have hnc : ∀ w : W, (H.neighborSet w).ncard = d := fun w ↦ by rw [ncard_neighborSet, hreg w]
  clear hreg hLF; classical
  have hreg' : H.IsRegularOfDegree d := fun w ↦ by rw [← ncard_neighborSet, hnc w]
  apply le_antisymm
  · rw [splittingField_eq_adjoin, IntermediateField.adjoin_le_iff]; intro z hz
    rcases mem_rootSet_charpoly_adjMatrix_lexProd_regular_subset G H hreg' hz with ⟨i, rfl⟩ | hzH
    · exact G.splittingField.add_mem
        (G.splittingField.mul_mem (Subalgebra.natCast_mem _ _) (adjEig_mem_sf i))
        (Subalgebra.natCast_mem _ _)
    obtain ⟨n, rfl⟩ :=
      (isIntegralGraph_iff_forall_int H).mp hH z hzH; exact Subalgebra.intCast_mem _ n
  · refine sf_ge_of_affine (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Subalgebra.natCast_mem _ (Fintype.card W)) (Subalgebra.natCast_mem _ d) fun i ↦ ?_
    rw [splittingField_eq_adjoin]
    exact IntermediateField.subset_adjoin ℚ _ (exists_rootSet_lexProd_of_rootSet_left G H hreg' i)

/-- When `H` is nonempty, `d`-regular, and integral,
`(G.lexProd H).algebraicDegree = G.algebraicDegree`. -/
theorem algebraicDegree_lexProd_of_isIntegral_regular {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) [H.LocallyFinite] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hH : H.IsIntegralGraph) :
    (G.lexProd H).algebraicDegree = G.algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_lexProd_of_isIntegral_regular G H hreg hH)

end LexProdSpectrum

/-! ### 3. Cayley Product Graph Identities, Connectedness, and Splitting Fields -/

private lemma closure_prod_eq_top_of_axes {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {T : Set (G₁ × G₂)}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤)
    (h1 : ∀ s ∈ S₁, (s, (1 : G₂)) ∈ Subgroup.closure T)
    (h2 : ∀ t ∈ S₂, ((1 : G₁), t) ∈ Subgroup.closure T) : Subgroup.closure T = ⊤ := by
  let K := Subgroup.closure T
  have hL : ∀ g₁ : G₁, (g₁, (1 : G₂)) ∈ K := fun g₁ ↦ (show ⊤ ≤ K.comap (MonoidHom.inl G₁ G₂) by
    rw [← hGen₁, Subgroup.closure_le]; exact h1) trivial
  have hR : ∀ g₂ : G₂, ((1 : G₁), g₂) ∈ K := fun g₂ ↦ (show ⊤ ≤ K.comap (MonoidHom.inr G₁ G₂) by
    rw [← hGen₂, Subgroup.closure_le]; exact h2) trivial
  rw [eq_top_iff]; rintro ⟨g₁, g₂⟩ _
  rw [show (g₁, g₂) = (g₁, (1 : G₂)) * ((1 : G₁), g₂) by ext <;> simp]
  exact K.mul_mem (hL g₁) (hR g₂)

private lemma closure_prodTensor_eq_top_left {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hSymm₁ : S₁⁻¹ = S₁)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤)
    (hS₂ : S₂.Nonempty) (hnb : ¬ (rightCayley S₁).Colorable 2) :
    Subgroup.closure (S₁ ×ˢ S₂) = ⊤ := by
  let K := Subgroup.closure (S₁ ×ˢ S₂); obtain ⟨s₂, hs₂⟩ := hS₂
  have hwalk : ∀ {u v : G₁} (p : (rightCayley S₁).Walk u v), (v * u⁻¹, s₂ ^ p.length) ∈ K := by
    intro u v p; induction p with
    | nil => rw [mul_inv_cancel, SimpleGraph.Walk.length_nil, pow_zero]; exact K.one_mem
    | @cons u w v hadj q ih =>
      rw [show (v * u⁻¹, s₂ ^ (SimpleGraph.Walk.cons hadj q).length) =
          (v * w⁻¹, s₂ ^ q.length) * (w * u⁻¹, s₂) by
        ext; · dsimp only [Prod.fst_mul]; group
        · simp [SimpleGraph.Walk.length_cons, pow_succ]]
      exact K.mul_mem ih
        (Subgroup.subset_closure ⟨((rightCayley_adj_of_symm hSymm₁).mp hadj).2, hs₂⟩)
  obtain ⟨u, p, m, hm⟩ : ∃ u : G₁, ∃ p : (rightCayley S₁).Walk u u, Odd p.length := by
    by_contra hall; push Not at hall
    exact hnb (isBipartite_iff_forall_walk_even_length.mpr hall)
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : G₁, s₁ ∈ S₁ := by
    cases p with | nil => simp at hm | @cons u w _ hadj _ =>
      exact ⟨w * u⁻¹, ((rightCayley_adj_of_symm hSymm₁).mp hadj).2⟩
  have hsq : ((1 : G₁), s₂ ^ 2) ∈ K := by
    rw [show ((1 : G₁), s₂ ^ 2) = (s₁, s₂) * (s₁⁻¹, s₂) by ext <;> simp [sq]]
    exact K.mul_mem (Subgroup.subset_closure ⟨hs₁, hs₂⟩)
      (Subgroup.subset_closure ⟨by rwa [← Set.mem_inv, hSymm₁], hs₂⟩)
  have hs₂_mem : ((1 : G₁), s₂) ∈ K := by
    have heven : ((1 : G₁), s₂ ^ (2 * m)) ∈ K := by
      rw [show ((1 : G₁), s₂ ^ (2 * m)) = ((1 : G₁), s₂ ^ 2) ^ m by ext <;> simp [pow_mul]]
      exact K.pow_mem hsq m
    rw [show ((1 : G₁), s₂) = ((1 : G₁), s₂ ^ (2 * m))⁻¹ * ((1 : G₁), s₂ ^ (2 * m + 1)) by
      ext <;> simp [pow_succ]]
    exact K.mul_mem (K.inv_mem heven) (by simpa [hm] using hwalk p)
  have hs₁_mem : (s₁, (1 : G₂)) ∈ K := by
    rw [show (s₁, (1 : G₂)) = (s₁, s₂) * ((1 : G₁), s₂)⁻¹ by ext <;> simp]
    exact K.mul_mem (Subgroup.subset_closure ⟨hs₁, hs₂⟩) (K.inv_mem hs₂_mem)
  refine closure_prod_eq_top_of_axes hGen₁ hGen₂ (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rw [show (x, (1 : G₂)) = (x, s₂) * ((1 : G₁), s₂)⁻¹ by ext <;> simp]
    exact K.mul_mem (Subgroup.subset_closure ⟨hx, hs₂⟩) (K.inv_mem hs₂_mem)
  · rw [show ((1 : G₁), y) = (s₁, (1 : G₂))⁻¹ * (s₁, y) by ext <;> simp]
    exact K.mul_mem (K.inv_mem hs₁_mem) (Subgroup.subset_closure ⟨hs₁, hy⟩)

section CayleyProducts
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- `rightCayley (S₁ ×ˢ {1} ∪ {1} ×ˢ S₂) = (rightCayley S₁) □ (rightCayley S₂)`. -/
theorem rightCayley_prod_boxIso (S₁ : Set G₁) (S₂ : Set G₂) :
    rightCayley (S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) = (rightCayley S₁) □ (rightCayley S₂) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [rightCayley_adj_iff_mul_inv, boxProd_adj, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Prod.ext_iff,
    ne_eq, mul_inv_eq_one, eq_comm]; tauto

/-- `rightCayley (S₁ ×ˢ S₂) = (rightCayley S₁).tensorProd (rightCayley S₂)`. -/
theorem rightCayley_prod_tensorIso {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂) :
    rightCayley (S₁ ×ˢ S₂) = (rightCayley S₁).tensorProd (rightCayley S₂) := by
  have h1 : ((1 : G₁), (1 : G₂)) ∉ S₁ ×ˢ S₂ := fun h ↦ h1₁ h.1
  have hSymm : (S₁ ×ˢ S₂)⁻¹ = S₁ ×ˢ S₂ := by
    ext ⟨a, b⟩; simp only [Set.mem_inv, Set.mem_prod, Prod.inv_mk,
      show a⁻¹ ∈ S₁ ↔ a ∈ S₁ by rw [← Set.mem_inv, hSymm₁],
      show b⁻¹ ∈ S₂ ↔ b ∈ S₂ by rw [← Set.mem_inv, hSymm₂]]
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  rw [rightCayley_adj_iff_mem_of_notMem_one h1 hSymm, tensorProd_adj,
    rightCayley_adj_iff_mem_of_notMem_one h1₁ hSymm₁,
    rightCayley_adj_iff_mem_of_notMem_one h1₂ hSymm₂]; rfl

/-- `rightCayley ((S₁ ×ˢ {1} ∪ {1} ×ˢ S₂) ∪ S₁ ×ˢ S₂) = (rightCayley S₁) ⊠ (rightCayley S₂)`. -/
theorem rightCayley_prod_strongIso {S₁ : Set G₁} {S₂ : Set G₂}
    (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂) :
    rightCayley ((S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂)) =
      (rightCayley S₁) ⊠ (rightCayley S₂) := by
  have hSymm : ((S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂))⁻¹ =
      (S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂) := by
    ext ⟨a, b⟩; simp only [Set.mem_inv, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Prod.inv_mk, inv_eq_one, show a⁻¹ ∈ S₁ ↔ a ∈ S₁ by rw [← Set.mem_inv, hSymm₁],
      show b⁻¹ ∈ S₂ ↔ b ∈ S₂ by rw [← Set.mem_inv, hSymm₂]]
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  rw [rightCayley_adj_of_symm hSymm, strongProd_adj_iff_three_cases,
    rightCayley_adj_of_symm hSymm₁, rightCayley_adj_of_symm hSymm₂]
  simp only [ne_eq, Prod.ext_iff, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, mul_inv_eq_one, eq_comm]; tauto

/-- `rightCayley (S₁ ×ˢ Set.univ ∪ {1} ×ˢ S₂) = (rightCayley S₁).lexProd (rightCayley S₂)`. -/
theorem rightCayley_prod_lexIso {S₁ : Set G₁} (h1₁ : (1 : G₁) ∉ S₁) (S₂ : Set G₂) :
    rightCayley (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂) =
      (rightCayley S₁).lexProd (rightCayley S₂) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [rightCayley_adj_iff_mul_inv, lexProd_adj, Set.mem_union, Set.mem_prod, Set.mem_univ,
    and_true, Set.mem_singleton_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    ne_eq, Prod.ext_iff]
  by_cases hu : u₁ = v₁
  · subst hu; simp [mul_inv_cancel, h1₁]
  · simp [hu, mt mul_inv_eq_one.mp (Ne.symm hu), mt mul_inv_eq_one.mp hu]

/-- Box-product connection set generates `G₁ × G₂` when `S₁`, `S₂` generate `G₁`, `G₂`. -/
theorem closure_prodBox_eq_top {S₁ : Set G₁} {S₂ : Set G₂}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    Subgroup.closure (S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) = ⊤ :=
  closure_prod_eq_top_of_axes hGen₁ hGen₂
    (fun _ hs ↦ Subgroup.subset_closure (Or.inl ⟨hs, rfl⟩))
    (fun _ ht ↦ Subgroup.subset_closure (Or.inr ⟨rfl, ht⟩))

/-- Strong-product connection set generates `G₁ × G₂` when `S₁`, `S₂` generate `G₁`, `G₂`. -/
theorem closure_prodStrong_eq_top {S₁ : Set G₁} {S₂ : Set G₂}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    Subgroup.closure ((S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂)) = ⊤ :=
  eq_top_iff.mpr <| (closure_prodBox_eq_top hGen₁ hGen₂).ge.trans
    (Subgroup.closure_mono Set.subset_union_left)

/-- Lexicographic-product connection set generates `G₁ × G₂` when `S₁`, `S₂` generate. -/
theorem closure_prodLex_eq_top {S₁ : Set G₁} {S₂ : Set G₂}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    Subgroup.closure (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂) = ⊤ := by
  refine eq_top_iff.mpr <|
    (closure_prodBox_eq_top hGen₁ hGen₂).ge.trans (Subgroup.closure_mono ?_)
  rintro ⟨a, b⟩ (⟨ha, _⟩ | h) <;> [exact Or.inl ⟨ha, trivial⟩; exact Or.inr h]

/-- When `Nontrivial G₁` and `closure S₁ = ⊤`, `S₁ ×ˢ univ ∪ {1} ×ˢ S₂` generates `G₁ × G₂`. -/
theorem closure_prodLex_eq_top_of_nonempty [Nontrivial G₁] {S₁ : Set G₁}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (S₂ : Set G₂) :
    Subgroup.closure (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂) = ⊤ := by
  let K := Subgroup.closure (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂)
  obtain ⟨s₁, hs₁⟩ : S₁.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Subgroup.closure_empty] at hGen₁; exact bot_ne_top hGen₁
  have h1 : ∀ g₁ : G₁, (g₁, (1 : G₂)) ∈ K := fun g₁ ↦ (show ⊤ ≤ K.comap (MonoidHom.inl G₁ G₂) by
    rw [← hGen₁, Subgroup.closure_le]
    exact fun s hs ↦ Subgroup.subset_closure (Or.inl ⟨hs, trivial⟩)) trivial
  have h2 : ∀ g₂ : G₂, ((1 : G₁), g₂) ∈ K := fun g₂ ↦ by
    rw [show ((1 : G₁), g₂) = (s₁, (1 : G₂))⁻¹ * (s₁, g₂) by ext <;> simp]
    exact K.mul_mem (K.inv_mem (Subgroup.subset_closure (Or.inl ⟨hs₁, trivial⟩)))
      (Subgroup.subset_closure (Or.inl ⟨hs₁, trivial⟩))
  rw [eq_top_iff]; rintro ⟨g₁, g₂⟩ _
  rw [show (g₁, g₂) = (g₁, (1 : G₂)) * ((1 : G₁), g₂) by ext <;> simp]
  exact K.mul_mem (h1 g₁) (h2 g₂)

/-- For symmetric nonempty generating sets `S₁, S₂`, if `rightCayley S₁` or `rightCayley S₂`
is non-bipartite, then `S₁ ×ˢ S₂` generates `G₁ × G₂`. -/
theorem closure_prodTensor_eq_top {S₁ : Set G₁} {S₂ : Set G₂}
    (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hnb : ¬ (rightCayley S₁).Colorable 2 ∨ ¬ (rightCayley S₂).Colorable 2) :
    Subgroup.closure (S₁ ×ˢ S₂) = ⊤ := by
  rcases hnb with hnb₁ | hnb₂
  · exact closure_prodTensor_eq_top_left hSymm₁ hGen₁ hGen₂ hS₂ hnb₁
  · have hswap := closure_prodTensor_eq_top_left hSymm₂ hGen₂ hGen₁ hS₁ hnb₂
    let e : G₂ × G₁ ≃* G₁ × G₂ := MulEquiv.prodComm; let φ := e.toMonoidHom
    have himg : (φ '' (S₂ ×ˢ S₁)) = S₁ ×ˢ S₂ := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_prod, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_prodComm, Prod.exists, φ, e]
      exact ⟨fun ⟨b', a', ⟨hb, ha⟩, heq⟩ ↦ by cases heq; exact ⟨ha, hb⟩,
        fun ⟨ha, hb⟩ ↦ ⟨b, a, ⟨hb, ha⟩, rfl⟩⟩
    rw [← himg, ← φ.map_closure, hswap]; exact Subgroup.map_top_of_surjective φ e.surjective

/-- Connectedness of `(rightCayley S₁) □ (rightCayley S₂)`. -/
theorem connected_rightCayley_prodBox {S₁ : Set G₁} {S₂ : Set G₂}
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    ((rightCayley S₁) □ (rightCayley S₂)).Connected :=
  rightCayley_prod_boxIso S₁ S₂ ▸
    connected_rightCayley_of_closure_eq_top (closure_prodBox_eq_top hGen₁ hGen₂)

/-- Connectedness of `(rightCayley S₁) ⊠ (rightCayley S₂)` for symmetric generating sets. -/
theorem connected_rightCayley_prodStrong {S₁ : Set G₁} {S₂ : Set G₂}
    (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    ((rightCayley S₁) ⊠ (rightCayley S₂)).Connected :=
  rightCayley_prod_strongIso hSymm₁ hSymm₂ ▸
    connected_rightCayley_of_closure_eq_top (closure_prodStrong_eq_top hGen₁ hGen₂)

/-- Connectedness of `(rightCayley S₁).lexProd (rightCayley S₂)`. -/
theorem connected_rightCayley_prodLex {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤) :
    ((rightCayley S₁).lexProd (rightCayley S₂)).Connected :=
  rightCayley_prod_lexIso h1₁ S₂ ▸
    connected_rightCayley_of_closure_eq_top (closure_prodLex_eq_top hGen₁ hGen₂)

/-- Connectedness of `(rightCayley S₁).lexProd (rightCayley S₂)` when `Nontrivial G₁`. -/
theorem connected_rightCayley_prodLex_of_nontrivial [Nontrivial G₁] {S₁ : Set G₁}
    (h1₁ : (1 : G₁) ∉ S₁) (hGen₁ : Subgroup.closure S₁ = ⊤) (S₂ : Set G₂) :
    ((rightCayley S₁).lexProd (rightCayley S₂)).Connected :=
  rightCayley_prod_lexIso h1₁ S₂ ▸
    connected_rightCayley_of_closure_eq_top (closure_prodLex_eq_top_of_nonempty hGen₁ S₂)

/-- Connectedness of `(rightCayley S₁).tensorProd (rightCayley S₂)` when non-bipartite. -/
theorem connected_rightCayley_prodTensor {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂)
    (hGen₁ : Subgroup.closure S₁ = ⊤) (hGen₂ : Subgroup.closure S₂ = ⊤)
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hnb : ¬ (rightCayley S₁).Colorable 2 ∨ ¬ (rightCayley S₂).Colorable 2) :
    ((rightCayley S₁).tensorProd (rightCayley S₂)).Connected :=
  rightCayley_prod_tensorIso h1₁ h1₂ hSymm₁ hSymm₂ ▸ connected_rightCayley_of_closure_eq_top
    (closure_prodTensor_eq_top hSymm₁ hSymm₂ hGen₁ hGen₂ hS₁ hS₂ hnb)

variable [Fintype G₁] [Fintype G₂]

/-- Splitting field of a box-product Cayley graph when `rightCayley S₂` is integral. -/
theorem splittingField_rightCayley_prodBox_of_isIntegral (S₁ : Set G₁) {S₂ : Set G₂}
    (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂)).splittingField =
      (rightCayley S₁).splittingField := by
  rw [rightCayley_prod_boxIso]; exact splittingField_boxProd_of_isIntegral _ _ hInt₂

/-- Algebraic degree of a box-product Cayley graph when `rightCayley S₂` is integral. -/
theorem algebraicDegree_rightCayley_prodBox_of_isIntegral (S₁ : Set G₁) {S₂ : Set G₂}
    (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂)).algebraicDegree =
      (rightCayley S₁).algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_rightCayley_prodBox_of_isIntegral S₁ hInt₂)

/-- Splitting field of a tensor-product Cayley graph when `rightCayley S₂` is integral. -/
theorem splittingField_rightCayley_prodTensor_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂)
    (hS₂ : S₂.Nonempty) (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ S₂)).splittingField = (rightCayley S₁).splittingField := by
  obtain ⟨s₂, hs₂⟩ := hS₂; rw [rightCayley_prod_tensorIso h1₁ h1₂ hSymm₁ hSymm₂]
  exact splittingField_tensorProd_of_isIntegral _ _ hInt₂
    ⟨1, s₂, (rightCayley_adj_iff_mem_of_notMem_one h1₂ hSymm₂).mpr (by simpa using hs₂)⟩

/-- Algebraic degree of a tensor-product Cayley graph when `rightCayley S₂` is integral. -/
theorem algebraicDegree_rightCayley_prodTensor_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂)
    (hS₂ : S₂.Nonempty) (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ S₂)).algebraicDegree = (rightCayley S₁).algebraicDegree :=
  deg_eq_of_sf_eq
    (splittingField_rightCayley_prodTensor_of_isIntegral h1₁ h1₂ hSymm₁ hSymm₂ hS₂ hInt₂)

/-- Splitting field of a strong-product Cayley graph when `rightCayley S₂` is integral. -/
theorem splittingField_rightCayley_prodStrong_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂) (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley ((S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂))).splittingField =
      (rightCayley S₁).splittingField := by
  rw [rightCayley_prod_strongIso hSymm₁ hSymm₂]
  exact splittingField_strongProd_of_isIntegral _ _ hInt₂

/-- Algebraic degree of a strong-product Cayley graph when `rightCayley S₂` is integral. -/
theorem algebraicDegree_rightCayley_prodStrong_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (hSymm₁ : S₁⁻¹ = S₁) (hSymm₂ : S₂⁻¹ = S₂) (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley ((S₁ ×ˢ {(1 : G₂)} ∪ {(1 : G₁)} ×ˢ S₂) ∪ (S₁ ×ˢ S₂))).algebraicDegree =
      (rightCayley S₁).algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_rightCayley_prodStrong_of_isIntegral hSymm₁ hSymm₂ hInt₂)

/-- Splitting field of a lexicographic-product Cayley graph when `rightCayley S₂` is integral. -/
theorem splittingField_rightCayley_prodLex_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₂ : S₂⁻¹ = S₂)
    (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂)).splittingField =
      (rightCayley S₁).splittingField := by
  classical
  exact rightCayley_prod_lexIso h1₁ S₂ ▸ splittingField_lexProd_of_isIntegral_regular _ _
    (isRegularOfDegree_rightCayley S₂ h1₂ hSymm₂) hInt₂

/-- Algebraic degree of a lex-product Cayley graph when `rightCayley S₂` is integral. -/
theorem algebraicDegree_rightCayley_prodLex_of_isIntegral {S₁ : Set G₁} {S₂ : Set G₂}
    (h1₁ : (1 : G₁) ∉ S₁) (h1₂ : (1 : G₂) ∉ S₂) (hSymm₂ : S₂⁻¹ = S₂)
    (hInt₂ : (rightCayley S₂).IsIntegralGraph) :
    (rightCayley (S₁ ×ˢ (Set.univ : Set G₂) ∪ {(1 : G₁)} ×ˢ S₂)).algebraicDegree =
      (rightCayley S₁).algebraicDegree :=
  deg_eq_of_sf_eq (splittingField_rightCayley_prodLex_of_isIntegral h1₁ h1₂ hSymm₂ hInt₂)

end CayleyProducts

/-! ### 4. Nontriviality and Sharpness Witnesses -/

/-- Strictness of `splittingField_tensorProd_le`: `deg(P_3) = 2`, `P_3 × P_3` is integral. -/
theorem algebraicDegree_tensorProd_pathGraph_three_eq_one :
    ((pathGraph 3).tensorProd (pathGraph 3)).algebraicDegree = 1 ∧
      (pathGraph 3).algebraicDegree = 2 := by
  refine ⟨?_, algebraicDegree_pathGraph_three⟩
  classical
  rw [algebraicDegree_eq_one_iff_forall_int]; intro z hz
  obtain ⟨i, j, rfl⟩ :=
    (mem_rootSet_charpoly_adjMatrix_tensorProd_iff (pathGraph 3) (pathGraph 3) z).mp hz
  have hcases (k : Fin (Fintype.card (Fin 3))) : ((pathGraph 3).adjEigenvalues k : ℂ) = 0 ∨
      ((pathGraph 3).adjEigenvalues k : ℂ) ^ 2 = 2 := by
    have hae := (Polynomial.mem_rootSet.mp
      (((pathGraph 3).mem_rootSet_charpoly_adjMatrix_iff_exists_adjEigenvalues _).mpr ⟨k, rfl⟩)).2
    rw [charpoly_adjMatrix_pathGraph_three ℚ] at hae
    exact (mul_eq_zero.mp (by linear_combination (by
      simpa [map_sub, map_pow, map_mul, map_ofNat] using hae :
        ((pathGraph 3).adjEigenvalues k : ℂ) ^ 3 - 2 * ((pathGraph 3).adjEigenvalues k : ℂ) = 0) :
      ((pathGraph 3).adjEigenvalues k : ℂ) *
        (((pathGraph 3).adjEigenvalues k : ℂ) ^ 2 - 2) = 0)).imp id sub_eq_zero.mp
  rcases hcases i with hi0 | hi2 <;> rcases hcases j with hj0 | hj2
  · exact ⟨0, by simp [hi0]⟩
  · exact ⟨0, by simp [hi0]⟩
  · exact ⟨0, by simp [hj0]⟩
  · have hsq : (((pathGraph 3).adjEigenvalues i : ℂ) *
        ((pathGraph 3).adjEigenvalues j : ℂ)) ^ 2 = 4 := by rw [mul_pow, hi2, hj2]; norm_num
    rcases mul_eq_zero.mp (by linear_combination hsq :
        (((pathGraph 3).adjEigenvalues i : ℂ) * ((pathGraph 3).adjEigenvalues j : ℂ) - 2) *
        (((pathGraph 3).adjEigenvalues i : ℂ) * ((pathGraph 3).adjEigenvalues j : ℂ) + 2) =
          0) with hpos | hneg
    · exact ⟨2, by simpa using sub_eq_zero.mp hpos⟩
    · exact ⟨-2, by simpa using add_eq_zero_iff_eq_neg.mp hneg⟩

/-- Essentialness of regularity in `splittingField_lexProd_of_isIntegral_regular`: `P_2` and
`K_{1,4}` are integral, yet `P_2[K_{1,4}]` has eigenvalue `(5 + √73) / 2`. -/
theorem not_isIntegralGraph_pathGraph_two_lexProd_k14 :
    (pathGraph 2).IsIntegralGraph ∧ (completeBipartiteGraph (Fin 1) (Fin 4)).IsIntegralGraph ∧
      ¬ ((pathGraph 2).lexProd (completeBipartiteGraph (Fin 1) (Fin 4))).IsIntegralGraph := by
  classical
  have hP2 : (pathGraph 2).IsIntegralGraph := by
    rw [isIntegralGraph_iff_forall_int]; intro z hz
    have hae := (Polynomial.mem_rootSet.mp hz).2; rw [charpoly_adjMatrix_pathGraph_two ℚ] at hae
    rcases mul_eq_zero.mp (by linear_combination (by simpa using hae : z ^ 2 - 1 = 0) :
        (z - 1) * (z + 1) = 0) with h1 | hm1
    · exact ⟨1, by simpa using sub_eq_zero.mp h1⟩
    · exact ⟨-1, by simpa using add_eq_zero_iff_eq_neg.mp hm1⟩
  have hK14 : (completeBipartiteGraph (Fin 1) (Fin 4)).IsIntegralGraph := by
    rw [isIntegralGraph_iff, algebraicDegree_def, splittingField_completeBipartiteGraph,
      show IntermediateField.adjoin ℚ
        {(Real.sqrt ((Fintype.card (Fin 1) : ℝ) * Fintype.card (Fin 4)) : ℂ)} = ⊥ by
      rw [IntermediateField.adjoin_eq_bot_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
      rw [show Real.sqrt ((Fintype.card (Fin 1) : ℝ) * Fintype.card (Fin 4)) = (2 : ℝ) by
        simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, one_mul]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact IntermediateField.mem_bot.mpr ⟨2, by norm_num⟩, IntermediateField.finrank_bot]
  refine ⟨hP2, hK14, fun hInt ↦ ?_⟩
  let K := completeBipartiteGraph (Fin 1) (Fin 4); let P := (pathGraph 2).lexProd K
  let θ : ℝ := (5 + Real.sqrt 73) / 2
  have hs73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hθ_sq : θ ^ 2 = 5 * θ + 12 := by dsimp [θ]; linear_combination (1 / 4 : ℝ) * hs73
  let v : Fin 2 × (Fin 1 ⊕ Fin 4) → ℝ | (_, .inl _) => 8 | (_, .inr _) => θ - 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 (0, .inl 0); norm_num [v] at h00
  have hv_eig : v ∈ P.eigenspace θ := by
    rw [mem_eigenspace_iff]; ext ⟨u, x⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rcases x with a | b
    · fin_cases a; fin_cases u <;>
        simp [P, K, adjMatrix_apply, pathGraph_adj, completeBipartiteGraph_adj, v] <;> ring
    · fin_cases u <;> simp [P, K, adjMatrix_apply, pathGraph_adj, completeBipartiteGraph_adj, v]
        <;> linear_combination -hθ_sq
  obtain ⟨n, hn⟩ :=
    (isIntegralGraph_iff_forall_int P).mp hInt (θ : ℂ) (eigenvector_mem_rootSet hv_ne hv_eig)
  have hnR : θ = (n : ℝ) := Complex.ofReal_inj.mp (by simpa using hn)
  have hs : Real.sqrt 73 = (2 * n - 5 : ℤ) := by push_cast; dsimp [θ] at hnR; linarith
  have h73N : (73 : ℕ) = (2 * n - 5).natAbs ^ 2 := by
    have h := congrArg Int.natAbs (by exact_mod_cast (by rw [← hs, hs73] :
      (73 : ℝ) = (((2 * n - 5 : ℤ) : ℝ) ^ 2)) : (73 : ℤ) = (2 * n - 5) ^ 2)
    simpa [Int.natAbs_pow] using h
  rcases le_or_gt (2 * n - 5).natAbs 8 with hle | hgt
  · interval_cases (2 * n - 5).natAbs <;> norm_num at h73N
  · nlinarith

/-- Sharpness of non-bipartiteness for tensor connectedness. -/
theorem not_connected_tensorProd_of_colorable_two {V W : Type*} [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Colorable 2) (hH : H.Colorable 2) :
    ¬ (G.tensorProd H).Connected := by
  intro hconn; obtain ⟨c₁⟩ := hG; obtain ⟨c₂⟩ := hH
  let cG := G.recolorOfEquiv finTwoEquiv c₁; let cH := H.recolorOfEquiv finTwoEquiv c₂
  have hwalk : ∀ {p q : V × W} (w : (G.tensorProd H).Walk p q),
      xor (cG p.1) (cH p.2) = xor (cG q.1) (cH q.2) := by
    intro p q w; induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      rw [← ih]; have h1 := cG.valid hxy.1; have h2 := cH.valid hxy.2
      cases hx1 : cG x.1 <;> cases hy1 : cG y.1 <;>
        cases hx2 : cH x.2 <;> cases hy2 : cH y.2 <;> simp_all
  by_cases hdiff : ∃ u₁ u₂ : V, cG u₁ ≠ cG u₂
  · obtain ⟨u₁, u₂, hu⟩ := hdiff; obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨p⟩ := hconn.preconnected (u₁, w₀) (u₂, w₀); have heq := hwalk p
    cases h1 : cG u₁ <;> cases h2 : cG u₂ <;> cases hw0 : cH w₀ <;> simp_all
  · push Not at hdiff
    have hG_bot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]; exact fun hadj ↦ cG.valid hadj (hdiff u v)
    rw [hG_bot, bot_tensorProd] at hconn
    obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne V; obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨p⟩ := hconn.preconnected (u₁, w₀) (u₂, w₀)
    cases p with | nil => exact hne rfl | cons hadj _ => exact hadj

end SimpleGraph
