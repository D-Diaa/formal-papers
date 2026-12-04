module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.RandomMatrix.Hermitization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rectangular Matrix Bernstein Inequalities via Girko Hermitization

For real rectangular random matrices `Matrix p q ℝ` under `Matrix.Norms.L2Operator` and
`MatrixOrder`, this module derives Tropp's Rectangular Matrix Bernstein inequalities (Tropp 2012,
Theorem 1.6; Tropp 2015, Theorem 6.1.1) with prefactor `Fintype.card p + Fintype.card q` directly
from the one-sided classic `lambdaMax` bound `Matrix.matrix_bernstein_lambdaMax` and Girko's block
hermitization `PaperLib.Matrix.hermitize`:

1. **Block-diagonal Loewner order, hermitization spectrum, and Gram positivity**:
   * `posSemidef_fromBlocks_zero`, `fromBlocks_zero_le_fromBlocks_zero`, and
     `fromBlocks_zero_le_fromBlocks_zero_iff` transfer positive semidefiniteness and the Loewner
     partial order to block-diagonal matrices.
   * `lambdaMax_neg_hermitize` and `lambdaMax_hermitize_eq_l2_opNorm` combine
     `charpoly_neg_hermitize`, `IsSymm.l2_opNorm_eq_max_lambdaMax`, and `l2_opNorm_hermitize` to
     prove `(hermitize A).lambdaMax = ‖A‖`, eliminating the factor-of-2 union bound.
   * `posSemidef_integral_mul_transpose`, `posSemidef_integral_transpose_mul`,
     `posSemidef_sum_integral_mul_transpose`, and `posSemidef_sum_integral_transpose_mul` establish
     positive semidefiniteness of Bochner-integrated rectangular Gram matrices via
     `posSemidef_sum_integral_sq` on `hermitize (X i ω)`.
2. **Rectangular Matrix Bernstein tail and confidence bounds**:
   * `rectangular_matrix_bernstein_norm` proves the rectangular exponential tail bound with
     prefactor `(Fintype.card p + Fintype.card q : ℕ) : ℝ` and variance parameter
     `max ‖V₁‖ ‖V₂‖`.
   * `rectangular_matrix_bernstein_norm_eq` specializes to the exact Gram variance matrices
     `V₁ = ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` and `V₂ = ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ`.
   * `rectangular_matrix_bernstein_norm_of_pos` provides the empty-dimension-safe `0 < t` version.
   * `rectangular_matrix_bernstein_probReal_norm_le` proves the high-probability quantile form
     `1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ √(2 * v * u) + 2 / 3 * M * u}` for `0 < δ ≤ 1` and
     `max ‖V₁‖ ‖V₂‖ ≤ v` without assuming `[Nonempty (p ⊕ q)]`.
3. **Concrete positive and sharpness witnesses**:
   * `rectangular_matrix_bernstein_witness_fin_one_two` gives a `Fin 1 × Fin 2` rectangular
     Rademacher witness with prefactor `1 + 2 = 3`, strictly improving upon the two-sided square
     prefactor `2 * (1 + 2) = 6`.
   * `not_rectangular_matrix_bernstein_isEmpty_zero_threshold` gives a `Fin 0 × Fin 0` sharpness
     witness at `t = 0` showing necessity of `[Nonempty (p ⊕ q)]` or `0 < t`.

## Main declarations

* `Matrix.posSemidef_fromBlocks_zero`, `Matrix.fromBlocks_zero_le_fromBlocks_zero`,
  `Matrix.fromBlocks_zero_le_fromBlocks_zero_iff`
* `Matrix.lambdaMax_neg_hermitize`, `Matrix.lambdaMax_hermitize_eq_l2_opNorm`
* `Matrix.posSemidef_integral_mul_transpose`, `Matrix.posSemidef_integral_transpose_mul`,
  `Matrix.posSemidef_sum_integral_mul_transpose`, `Matrix.posSemidef_sum_integral_transpose_mul`
* `Matrix.rectangular_matrix_bernstein_norm`, `Matrix.rectangular_matrix_bernstein_norm_eq`,
  `Matrix.rectangular_matrix_bernstein_norm_of_pos`,
  `Matrix.rectangular_matrix_bernstein_probReal_norm_le`
* `Matrix.rectangular_matrix_bernstein_witness_fin_one_two`,
  `Matrix.not_rectangular_matrix_bernstein_isEmpty_zero_threshold`
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace PaperLib.Matrix ProbabilityTheory Set WithLp
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Block-Diagonal Norms, Loewner Positivity, and Hermitization Spectrum -/

section BlockL2OpNorm

private lemma l2_opNorm_fromBlocks_zero {𝕜 p₁ q₁ p₂ q₂ : Type*} [RCLike 𝕜]
    [Fintype p₁] [Fintype q₁] [Fintype p₂] [Fintype q₂] [DecidableEq q₁] [DecidableEq q₂]
    (V₁ : Matrix p₁ q₁ 𝕜) (V₂ : Matrix p₂ q₂ 𝕜) :
    ‖Matrix.fromBlocks V₁ (0 : Matrix p₁ q₂ 𝕜) (0 : Matrix p₂ q₁ 𝕜) V₂‖ =
      max ‖V₁‖ ‖V₂‖ := by
  let T := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
    (Matrix.fromBlocks V₁ (0 : Matrix p₁ q₂ 𝕜) (0 : Matrix p₂ q₁ 𝕜) V₂)
  let T₁ := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) V₁
  let T₂ := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) V₂
  have hnorm_sum_dom (w : EuclideanSpace 𝕜 (q₁ ⊕ q₂)) :
      ‖w‖ ^ 2 = ‖toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  have hnorm_sum_cod (w : EuclideanSpace 𝕜 (p₁ ⊕ p₂)) :
      ‖w‖ ^ 2 = ‖toLp 2 (w.ofLp ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (w.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  apply le_antisymm
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound T (le_max_of_le_left (norm_nonneg V₁)) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg V₁)) (norm_nonneg w))).mp ?_
    have hw_apply : (T w).ofLp =
        Sum.elim (V₁ *ᵥ (w.ofLp ∘ Sum.inl)) (V₂ *ᵥ (w.ofLp ∘ Sum.inr)) := by
      simp [T, toLpLin_apply, fromBlocks_mulVec]
    have hTw : ‖T w‖ ^ 2 =
        ‖toLp 2 (V₁ *ᵥ (w.ofLp ∘ Sum.inl))‖ ^ 2 +
          ‖toLp 2 (V₂ *ᵥ (w.ofLp ∘ Sum.inr))‖ ^ 2 := by
      rw [hnorm_sum_cod (T w), hw_apply]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    let u : EuclideanSpace 𝕜 q₁ := toLp 2 (w.ofLp ∘ Sum.inl)
    let v : EuclideanSpace 𝕜 q₂ := toLp 2 (w.ofLp ∘ Sum.inr)
    have hu : ‖toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ‖toLp 2 (V₁ *ᵥ u.ofLp)‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖u‖ :=
        (V₁.l2_opNorm_mulVec u).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hv : ‖toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖v‖ ^ 2 := by
      have h2 : ‖toLp 2 (V₂ *ᵥ v.ofLp)‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖v‖ :=
        (V₂.l2_opNorm_mulVec v).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc
      ‖T w‖ ^ 2 = ‖toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2 + ‖toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2 := hTw
      _ ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖u‖ ^ 2 + (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
      _ = (max ‖V₁‖ ‖V₂‖) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (max ‖V₁‖ ‖V₂‖ * ‖w‖) ^ 2 := by rw [← hnorm_sum_dom w, mul_pow]
  · refine max_le ?_ ?_
    · rw [l2_opNorm_def V₁]
      refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg _) fun u ↦ ?_
      let w : EuclideanSpace 𝕜 (q₁ ⊕ q₂) := toLp 2 (Sum.elim u.ofLp (0 : q₂ → 𝕜))
      have hw_norm : ‖w‖ = ‖u‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hnorm_sum_dom w]
        simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      have hTu : ‖T₁ u‖ = ‖T w‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hnorm_sum_cod (T w)]
        have hw_apply : (T w).ofLp = Sum.elim (V₁ *ᵥ u.ofLp) (0 : p₂ → 𝕜) := by
          simp [T, w, toLpLin_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hw_apply]
        simp [T₁, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      rw [hTu, ← hw_norm]
      exact T.le_opNorm w
    · rw [l2_opNorm_def V₂]
      refine ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg _) fun v ↦ ?_
      let w : EuclideanSpace 𝕜 (q₁ ⊕ q₂) := toLp 2 (Sum.elim (0 : q₁ → 𝕜) v.ofLp)
      have hw_norm : ‖w‖ = ‖v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hnorm_sum_dom w]
        simp [w, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      have hTv : ‖T₂ v‖ = ‖T w‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hnorm_sum_cod (T w)]
        have hw_apply : (T w).ofLp = Sum.elim (0 : p₁ → 𝕜) (V₂ *ᵥ v.ofLp) := by
          simp [T, w, toLpLin_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hw_apply]
        simp [T₂, toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.norm_sq_eq_of_L2]
      rw [hTv, ← hw_norm]
      exact T.le_opNorm w

end BlockL2OpNorm

section BlockPositivity

/-- A block-diagonal matrix `Matrix.fromBlocks V₁ 0 0 V₂` is positive semidefinite whenever both
diagonal blocks `V₁` and `V₂` are positive semidefinite. -/
theorem posSemidef_fromBlocks_zero {p q R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {V₁ : Matrix p p R} {V₂ : Matrix q q R}
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    (Matrix.fromBlocks V₁ 0 0 V₂).PosSemidef := by
  refine ⟨IsHermitian.fromBlocks hV₁.isHermitian (by simp) hV₂.isHermitian, fun x ↦ ?_⟩
  rw [← Finsupp.comapDomain_sumElim_comapDomain x]
  set x₁ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  set x₂ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have h1 : x₁.sum (fun i xi ↦ (x₁.sumElim x₂).sum fun j xj ↦
      star xi * Matrix.fromBlocks V₁ 0 0 V₂ (Sum.inl i) j * xj) =
      x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * V₁ i j * xj := by
    refine Finsupp.sum_congr fun i _ ↦ ?_
    simp [Finsupp.sum]
  have h2 : x₂.sum (fun i xi ↦ (x₁.sumElim x₂).sum fun j xj ↦
      star xi * Matrix.fromBlocks V₁ 0 0 V₂ (Sum.inr i) j * xj) =
      x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * V₂ i j * xj := by
    refine Finsupp.sum_congr fun i _ ↦ ?_
    simp [Finsupp.sum]
  rw [Finsupp.sum_sumElim]
  change 0 ≤ (x₁.sum fun i xi ↦ (x₁.sumElim x₂).sum fun j xj ↦
      star xi * Matrix.fromBlocks V₁ 0 0 V₂ (Sum.inl i) j * xj) +
    (x₂.sum fun i xi ↦ (x₁.sumElim x₂).sum fun j xj ↦
      star xi * Matrix.fromBlocks V₁ 0 0 V₂ (Sum.inr i) j * xj)
  rw [h1, h2]
  exact add_nonneg (hV₁.2 x₁) (hV₂.2 x₂)

private lemma posSemidef_fromBlocks_zero_iff {p q R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {V₁ : Matrix p p R} {V₂ : Matrix q q R} :
    (Matrix.fromBlocks V₁ 0 0 V₂).PosSemidef ↔ V₁.PosSemidef ∧ V₂.PosSemidef :=
  ⟨fun h ↦ ⟨(show (Matrix.fromBlocks V₁ 0 0 V₂).submatrix Sum.inl Sum.inl = V₁ from by ext; rfl) ▸
      h.submatrix Sum.inl,
    (show (Matrix.fromBlocks V₁ 0 0 V₂).submatrix Sum.inr Sum.inr = V₂ from by ext; rfl) ▸
      h.submatrix Sum.inr⟩,
    fun ⟨h₁, h₂⟩ ↦ posSemidef_fromBlocks_zero h₁ h₂⟩

/-- Block-diagonal monotonicity in the Loewner partial order `MatrixOrder`: if `A₁ ≤ V₁` and
`A₂ ≤ V₂`, then `Matrix.fromBlocks A₁ 0 0 A₂ ≤ Matrix.fromBlocks V₁ 0 0 V₂`. -/
theorem fromBlocks_zero_le_fromBlocks_zero {p q 𝕜 : Type*} [RCLike 𝕜]
    {A₁ V₁ : Matrix p p 𝕜} {A₂ V₂ : Matrix q q 𝕜} (h₁ : A₁ ≤ V₁) (h₂ : A₂ ≤ V₂) :
    Matrix.fromBlocks A₁ 0 0 A₂ ≤ Matrix.fromBlocks V₁ 0 0 V₂ := by
  rw [Matrix.le_iff] at h₁ h₂ ⊢
  have hsub : Matrix.fromBlocks V₁ (0 : Matrix p q 𝕜) 0 V₂ - Matrix.fromBlocks A₁ 0 0 A₂ =
      Matrix.fromBlocks (V₁ - A₁) 0 0 (V₂ - A₂) := by
    ext (i | i) (j | j) <;> simp
  rw [hsub]
  exact posSemidef_fromBlocks_zero h₁ h₂

/-- Block-diagonal characterization of the Loewner partial order `MatrixOrder`. -/
theorem fromBlocks_zero_le_fromBlocks_zero_iff {p q 𝕜 : Type*} [RCLike 𝕜]
    {A₁ V₁ : Matrix p p 𝕜} {A₂ V₂ : Matrix q q 𝕜} :
    Matrix.fromBlocks A₁ 0 0 A₂ ≤ Matrix.fromBlocks V₁ 0 0 V₂ ↔ A₁ ≤ V₁ ∧ A₂ ≤ V₂ := by
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.le_iff]
  have hsub : Matrix.fromBlocks V₁ (0 : Matrix p q 𝕜) 0 V₂ - Matrix.fromBlocks A₁ 0 0 A₂ =
      Matrix.fromBlocks (V₁ - A₁) 0 0 (V₂ - A₂) := by
    ext (i | i) (j | j) <;> simp
  rw [hsub, posSemidef_fromBlocks_zero_iff]

end BlockPositivity

section HermitizeSpectral

/-- Negating the Girko hermitization of a real rectangular matrix preserves `lambdaMax`, as a
consequence of chiral spectral symmetry (`charpoly_neg_hermitize`). -/
@[simp]
theorem lambdaMax_neg_hermitize {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    (-hermitize A).lambdaMax = (hermitize A).lambdaMax := by
  by_cases hne : Nonempty (p ⊕ q)
  · have hH : (hermitize A).IsHermitian := isHermitian_hermitize A
    have hHn : (-hermitize A).IsHermitian := hH.neg
    have hroots : Finset.univ.val.map hHn.eigenvalues = Finset.univ.val.map hH.eigenvalues := by
      simpa only [pow_zero, one_mul, Multiset.replicate_zero, zero_add] using
        hHn.map_eigenvalues_of_charpoly_eq_X_pow_mul hH (k := 0)
          (by simpa only [pow_zero, one_mul] using charpoly_neg_hermitize A)
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := hHn.exists_eigenvalues_eq_lambdaMax
      have hj_mem : hHn.eigenvalues j ∈ Finset.univ.val.map hH.eigenvalues := by
        rw [← hroots]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hj_mem
      rw [← hj, ← hi]
      exact hH.le_lambdaMax_eigenvalues i
    · obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMax
      have hi_mem : hH.eigenvalues i ∈ Finset.univ.val.map hHn.eigenvalues := by
        rw [hroots]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi_mem
      rw [← hi, ← hj]
      exact hHn.le_lambdaMax_eigenvalues j
  · have : IsEmpty (p ⊕ q) := not_nonempty_iff.mp hne
    simp [lambdaMax_empty]

/-- For every real rectangular matrix `A : Matrix p q ℝ` (including empty dimensions), the largest
eigenvalue of its Girko hermitization equals its Euclidean operator norm:
`(hermitize A).lambdaMax = ‖A‖`. -/
@[simp]
theorem lambdaMax_hermitize_eq_l2_opNorm {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    (hermitize A).lambdaMax = ‖A‖ := by
  have hsymm : (hermitize A).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_hermitize A)
  rw [← l2_opNorm_hermitize A, hsymm.l2_opNorm_eq_max_lambdaMax, lambdaMax_neg_hermitize A,
    max_self]

end HermitizeSpectral

section GramIntegralPositivity

private def hermitizeLI (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] :
    Matrix p q ℝ →ₗᵢ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℝ where
  toFun := hermitize
  map_add' := hermitize_add
  map_smul' := hermitize_real_smul
  norm_map' := l2_opNorm_hermitize

private def fromBlocksDiagLI (p q : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] :
    Matrix p p ℝ × Matrix q q ℝ →ₗᵢ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℝ where
  toFun V := Matrix.fromBlocks V.1 0 0 V.2
  map_add' V W := by simp [fromBlocks_add]
  map_smul' c V := by simp [fromBlocks_smul]
  norm_map' V := by
    change ‖Matrix.fromBlocks V.1 0 0 V.2‖ = ‖V‖
    rw [Prod.norm_def, l2_opNorm_fromBlocks_zero]

private lemma fromBlocksDiagLI_apply {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (V : Matrix p p ℝ × Matrix q q ℝ) :
    fromBlocksDiagLI p q V = Matrix.fromBlocks V.1 0 0 V.2 :=
  rfl

private lemma sum_fromBlocks_zero {p q ι : Type*} (s : Finset ι)
    (A : ι → Matrix p p ℝ) (B : ι → Matrix q q ℝ) :
    ∑ i ∈ s, Matrix.fromBlocks (A i) 0 0 (B i) =
      Matrix.fromBlocks (∑ i ∈ s, A i) 0 0 (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fromBlocks_zero]
  | @insert a s' ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, ih, fromBlocks_add, zero_add, zero_add]

private lemma integrable_mul_transpose {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ X ω * (X ω)ᵀ) μ := by
  have hcont : Continuous (fun A : Matrix p q ℝ ↦ A * Aᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  refine Integrable.of_bound
    (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [hX_bdd] with ω hω
  refine (l2_opNorm_mul (X ω) (X ω)ᵀ).trans ?_
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integrable_transpose_mul {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    Integrable (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  classical
  have hcont : Continuous (fun A : Matrix p q ℝ ↦ Aᵀ * A) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  refine Integrable.of_bound
    (hcont.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [hX_bdd] with ω hω
  refine (l2_opNorm_mul (X ω)ᵀ (X ω)).trans ?_
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integral_hermitize_sq_eq_fromBlocks {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    ∫ ω, (hermitize (X ω)) ^ 2 ∂μ =
      Matrix.fromBlocks (∫ ω, X ω * (X ω)ᵀ ∂μ) 0 0 (∫ ω, (X ω)ᵀ * X ω ∂μ) := by
  have h1 : Integrable (fun ω ↦ X ω * (X ω)ᵀ) μ := integrable_mul_transpose hX_meas hX_bdd
  have h2 : Integrable (fun ω ↦ (X ω)ᵀ * X ω) μ := integrable_transpose_mul hX_meas hX_bdd
  have h12 : Integrable (fun ω ↦ (X ω * (X ω)ᵀ, (X ω)ᵀ * X ω)) μ := h1.prodMk h2
  have hsq : (fun ω ↦ (hermitize (X ω)) ^ 2) =
      fun ω ↦ (fromBlocksDiagLI p q).toContinuousLinearMap (X ω * (X ω)ᵀ, (X ω)ᵀ * X ω) := by
    ext ω (i | i) (j | j) <;>
      simp [hermitize_sq, conjTranspose_eq_transpose_of_trivial, fromBlocksDiagLI_apply]
  have hint_prod : ∫ ω, (X ω * (X ω)ᵀ, (X ω)ᵀ * X ω) ∂μ =
      (∫ ω, X ω * (X ω)ᵀ ∂μ, ∫ ω, (X ω)ᵀ * X ω ∂μ) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ (Matrix p p ℝ) (Matrix q q ℝ)).integral_comp_comm
        h12).symm
    · exact ((ContinuousLinearMap.snd ℝ (Matrix p p ℝ) (Matrix q q ℝ)).integral_comp_comm
        h12).symm
  rw [hsq, (fromBlocksDiagLI p q).toContinuousLinearMap.integral_comp_comm h12, hint_prod]
  rfl

private lemma sum_integral_hermitize_sq_eq_fromBlocks {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    ∑ i ∈ s, ∫ ω, (hermitize (X i ω)) ^ 2 ∂μ =
      Matrix.fromBlocks (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0
        (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
  have hterm (i : ι) (hi : i ∈ s) :
      ∫ ω, (hermitize (X i ω)) ^ 2 ∂μ =
        Matrix.fromBlocks (∫ ω, X i ω * (X i ω)ᵀ ∂μ) 0 0 (∫ ω, (X i ω)ᵀ * X i ω ∂μ) :=
    integral_hermitize_sq_eq_fromBlocks (hX_meas i hi) (hX_bdd i hi)
  rw [sum_congr rfl hterm, sum_fromBlocks_zero]

private lemma posSemidef_fromBlocks_sum_integral_gram {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ).PosSemidef ∧
      (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ).PosSemidef := by
  have hpsd : (∑ i ∈ s, ∫ ω, (hermitize (X i ω)) ^ 2 ∂μ).PosSemidef :=
    posSemidef_sum_integral_sq s
      (fun i hi ↦ (hermitizeLI p q).continuous.measurable.comp_aemeasurable (hX_meas i hi))
      (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦
        isHermitian_iff_isSymm.mp (isHermitian_hermitize (X _ ω)))
      (fun i hi ↦ by
        filter_upwards [hX_bdd i hi] with ω hω
        simpa only [l2_opNorm_hermitize] using hω)
  rwa [sum_integral_hermitize_sq_eq_fromBlocks s hX_meas hX_bdd,
    posSemidef_fromBlocks_zero_iff] at hpsd

/-- A finite sum of Bochner-integrated rectangular Gram matrices
`∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` under a finite measure is positive semidefinite. -/
theorem posSemidef_sum_integral_mul_transpose {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ).PosSemidef :=
  (posSemidef_fromBlocks_sum_integral_gram s hX_meas hX_bdd).1

/-- A finite sum of Bochner-integrated rectangular Gram matrices
`∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ` under a finite measure is positive semidefinite. -/
theorem posSemidef_sum_integral_transpose_mul {p q ι Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → Matrix p q ℝ} (s : Finset ι) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {M : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ).PosSemidef := by
  classical
  exact (posSemidef_fromBlocks_sum_integral_gram s hX_meas hX_bdd).2

/-- The Bochner expectation `∫ ω, X ω * (X ω)ᵀ ∂μ` of a bounded measurable rectangular random
matrix under a finite measure is positive semidefinite. -/
theorem posSemidef_integral_mul_transpose {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    (∫ ω, X ω * (X ω)ᵀ ∂μ).PosSemidef := by
  simpa using posSemidef_sum_integral_mul_transpose (p := p) (q := q)
    (Finset.univ : Finset Unit) (X := fun _ ↦ X) (fun _ _ ↦ hX_meas) (fun _ _ ↦ hX_bdd)

/-- The Bochner expectation `∫ ω, (X ω)ᵀ * X ω ∂μ` of a bounded measurable rectangular random
matrix under a finite measure is positive semidefinite. -/
theorem posSemidef_integral_transpose_mul {p q Ω : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Matrix p q ℝ} (hX_meas : AEMeasurable X μ) {M : ℝ}
    (hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M) :
    (∫ ω, (X ω)ᵀ * X ω ∂μ).PosSemidef := by
  simpa using posSemidef_sum_integral_transpose_mul (p := p) (q := q)
    (Finset.univ : Finset Unit) (X := fun _ ↦ X) (fun _ _ ↦ hX_meas) (fun _ _ ↦ hX_bdd)

end GramIntegralPositivity

/-! ### 2. Rectangular Matrix Bernstein Tail and Quantile Inequalities -/

section RectangularBernstein

private lemma aemeasurable_finsetSum_rect {p q ι Ω : Type*} [Finite p] [Finite q]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → Matrix p q ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  let _ : Fintype p := Fintype.ofFinite p
  let _ : Fintype q := Fintype.ofFinite q
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hX_meas a).add ih

variable {p q ι Ω : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Matrix p q ℝ}

/-- **Rectangular Matrix Bernstein inequality (Tropp 2012, Theorem 1.6)**: for independent centered
bounded real rectangular random matrices `X i : Ω → Matrix p q ℝ` (`i ∈ s`) with `Nonempty (p ⊕ q)`
and Gram variance proxies `∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁` and
`∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂`, every `t ≥ 0` satisfies
`μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤`
`(card p + card q) * exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3))`. -/
theorem rectangular_matrix_bernstein_norm [Nonempty (p ⊕ q)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  let Z : ι → Ω → Matrix (p ⊕ q) (p ⊕ q) ℝ := fun i ω ↦ hermitize (X i ω)
  let V : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks V₁ 0 0 V₂
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ ↦ hermitize) (fun _ ↦ (hermitizeLI p q).continuous.measurable)
  have hZ_meas (i : ι) : AEMeasurable (Z i) μ :=
    (hermitizeLI p q).continuous.measurable.comp_aemeasurable (hX_meas i)
  have hZ_symm (i : ι) (_ : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ isHermitian_iff_isSymm.mp (isHermitian_hermitize (X i ω))
  have hZ_mean (i : ι) (hi : i ∈ s) : ∫ ω, Z i ω ∂μ = 0 := by
    have hXi_int : Integrable (X i) μ :=
      Integrable.of_bound (hX_meas i).aestronglyMeasurable M (hX_bdd i hi)
    change ∫ ω, (hermitizeLI p q).toContinuousLinearMap (X i ω) ∂μ = 0
    rw [(hermitizeLI p q).toContinuousLinearMap.integral_comp_comm hXi_int]
    change hermitize (∫ ω, X i ω ∂μ) = 0
    rw [hX_mean i hi, hermitize_zero]
  have hZ_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M := by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [Z, l2_opNorm_hermitize] using hω
  have hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    change ∑ i ∈ s, ∫ ω, (hermitize (X i ω)) ^ 2 ∂μ ≤ Matrix.fromBlocks V₁ 0 0 V₂
    rw [sum_integral_hermitize_sq_eq_fromBlocks s (fun i _ ↦ hX_meas i) hX_bdd]
    exact fromBlocks_zero_le_fromBlocks_zero hV₁ hV₂
  have hclassic := matrix_bernstein_lambdaMax hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht
  have hevent : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = {ω | t ≤ (∑ i ∈ s, Z i ω).lambdaMax} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsum : ∑ i ∈ s, Z i ω = hermitize (∑ i ∈ s, X i ω) :=
      (map_sum (hermitizeLI p q).toLinearMap (fun i ↦ X i ω) s).symm
    rw [hsum, lambdaMax_hermitize_eq_l2_opNorm]
  rw [← hevent, Fintype.card_sum, l2_opNorm_fromBlocks_zero V₁ V₂] at hclassic
  exact hclassic

/-- Direct specialization of `rectangular_matrix_bernstein_norm` taking the exact variance
matrices `V₁ = ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ` and `V₂ = ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ`. -/
theorem rectangular_matrix_bernstein_norm_eq [Nonempty (p ⊕ q)]
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) /
          (max ‖∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ‖
            ‖∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ‖ + M * t / 3)) :=
  rectangular_matrix_bernstein_norm hX_ind hX_meas hM hX_mean hX_bdd le_rfl le_rfl ht

/-- Empty-dimension-safe rectangular Matrix Bernstein inequality assuming `0 < t`. -/
theorem rectangular_matrix_bernstein_norm_of_pos
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ((Fintype.card p + Fintype.card q : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) := by
  by_cases hpq : Nonempty (p ⊕ q)
  · exact rectangular_matrix_bernstein_norm hX_ind hX_meas hM hX_mean hX_bdd hV₁ hV₂ ht.le
  · have : IsEmpty (p ⊕ q) := not_nonempty_iff.mp hpq
    have : IsEmpty p := Function.isEmpty (Sum.inl : p → p ⊕ q)
    have : IsEmpty q := Function.isEmpty (Sum.inr : q → p ⊕ q)
    have h0 : ∀ ω, ∑ i ∈ s, X i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

/-- **High-probability quantile form of Rectangular Matrix Bernstein**: without assuming
`[Nonempty (p ⊕ q)]`, for any `0 < δ ≤ 1` and any scalar variance upper bound `max ‖V₁‖ ‖V₂‖ ≤ v`,
letting `u = Real.log ((Fintype.card p + Fintype.card q : ℕ) / δ)`,
`1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ √(2 * v * u) + 2 / 3 * M * u}`. -/
theorem rectangular_matrix_bernstein_probReal_norm_le
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {V₁ : Matrix p p ℝ} (hV₁ : ∑ i ∈ s, ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix q q ℝ} (hV₂ : ∑ i ∈ s, ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂)
    {v : ℝ} (hv : max ‖V₁‖ ‖V₂‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤
      Real.sqrt (2 * v * Real.log (((Fintype.card p + Fintype.card q : ℕ) : ℝ) / δ)) +
        2 / 3 * M * Real.log (((Fintype.card p + Fintype.card q : ℕ) : ℝ) / δ)} := by
  set d : ℕ := Fintype.card p + Fintype.card q
  set u : ℝ := Real.log ((d : ℝ) / δ)
  set t : ℝ := Real.sqrt (2 * v * u) + 2 / 3 * M * u
  have hv_nn : 0 ≤ v := (le_max_of_le_left (norm_nonneg V₁)).trans hv
  have ht_nn : 0 ≤ t := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hu0 : u = 0 := by simp [u, hd0]
      simp [t, hu0]
    · have h1le : (1 : ℝ) ≤ (d : ℝ) / δ := (one_le_div hδ0).mpr (by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
        linarith)
      have hu_nn : 0 ≤ u := Real.log_nonneg h1le
      exact add_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hsum_meas : AEMeasurable (fun ω ↦ ‖∑ i ∈ s, X i ω‖) μ :=
    continuous_norm.measurable.comp_aemeasurable (aemeasurable_finsetSum_rect hX_meas s)
  have hE_null : NullMeasurableSet {ω | ‖∑ i ∈ s, X i ω‖ ≤ t} μ :=
    hsum_meas.nullMeasurable measurableSet_Iic
  have hprob_of_ae (hae : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, X i ω‖ ≤ t) :
      1 - δ ≤ μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ t} := by
    have hcompl0 : μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ = 0 := by
      have hnull : μ {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ = 0 := ae_iff.mp hae
      simp [Measure.real, hnull]
    rw [probReal_compl_eq_one_sub₀ hE_null] at hcompl0
    linarith
  rcases hM.eq_or_lt with rfl | hMpos
  · refine hprob_of_ae ?_
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hω
    have hnorm0 : ‖∑ i ∈ s, X i ω‖ ≤ 0 :=
      (norm_sum_le s fun i ↦ X i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
    exact hnorm0.trans ht_nn
  · by_cases hne : Nonempty p ∧ Nonempty q
    · obtain ⟨hp, hq⟩ := hne
      have hd_ge2 : 2 ≤ d := by
        have h1 : 0 < Fintype.card p := Fintype.card_pos
        have h2 : 0 < Fintype.card q := Fintype.card_pos
        omega
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have h1lt : (1 : ℝ) < (d : ℝ) / δ := (one_lt_div hδ0).mpr (by linarith)
      have hu_pos : 0 < u := Real.log_pos h1lt
      have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
      have hsub : {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ ⊆ {ω | t ≤ ‖∑ i ∈ s, X i ω‖} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        exact hω.le
      have htail : μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
          (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) :=
        rectangular_matrix_bernstein_norm_of_pos hX_ind hX_meas hM hX_mean hX_bdd hV₁ hV₂ ht_pos
      have hdenom_pos : 0 < max ‖V₁‖ ‖V₂‖ + M * t / 3 :=
        add_pos_of_nonneg_of_pos (le_max_of_le_left (norm_nonneg V₁)) (by positivity)
      have hsq : Real.sqrt (2 * v * u) ^ 2 = 2 * v * u := Real.sq_sqrt (by positivity)
      have hu_le : u ≤ (t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3) := by
        rw [le_div_iff₀ hdenom_pos]
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * v * u) := Real.sqrt_nonneg _
        have hdiff : u * (max ‖V₁‖ ‖V₂‖ + M * t / 3) ≤ u * (v + M * t / 3) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hv _) hu_pos.le
        have halg : u * (v + M * t / 3) ≤ t ^ 2 / 2 := by
          dsimp only [t]
          nlinarith [mul_nonneg (mul_nonneg hMpos.le hsqrt_nn) hu_pos.le]
        exact hdiff.trans halg
      have hexp_le : (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) ≤ δ := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        have h1 : Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3)) ≤ Real.exp (-u) := by
          rw [neg_div]
          exact Real.exp_le_exp.mpr (neg_le_neg hu_le)
        calc (d : ℝ) * Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + M * t / 3))
            ≤ (d : ℝ) * Real.exp (-u) := mul_le_mul_of_nonneg_left h1 hd_pos.le
          _ = δ := by
            rw [Real.exp_neg, Real.exp_log (div_pos hd_pos hδ0), inv_div,
              mul_div_cancel₀ _ hd_pos.ne']
      have hcompl : μ.real {ω | ‖∑ i ∈ s, X i ω‖ ≤ t}ᶜ ≤ δ :=
        (measureReal_mono hsub).trans (htail.trans hexp_le)
      rw [probReal_compl_eq_one_sub₀ hE_null] at hcompl
      linarith
    · refine hprob_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hsub : Subsingleton (Matrix p q ℝ) := by
        rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
        rcases hne with hp | hq
        · infer_instance
        · infer_instance
      have hzero : ∑ i ∈ s, X i ω = 0 := Subsingleton.elim _ _
      simp [hzero, ht_nn]

end RectangularBernstein

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma iIndepFun_fin_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → α) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hS1 : S = {0} := by
      ext i
      simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by
        obtain ⟨j, hj⟩ := hSne
        rwa [hi, ← Fin.eq_zero j]⟩
    subst hS1
    simp

/-- Positive `Fin 1 × Fin 2` rectangular Rademacher witness: verifies every hypothesis of
`rectangular_matrix_bernstein_norm` with `M = 1`, `V₁ = 1`, `V₂ = diagonal ![1, 0]`,
`max ‖V₁‖ ‖V₂‖ = 1`, exact tail probability `1` at `t = 1`, and strict prefactor improvement
`1 + 2 = 3 < 2 * (1 + 2) = 6`. -/
theorem rectangular_matrix_bernstein_witness_fin_one_two :
    ∃ (μ : Measure (Fin 2)) (X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      let V₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
      let V₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ ∧
        max ‖V₁‖ ‖V₂‖ = 1 ∧
        ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 3 ∧
        2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} ≤
          ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} <
          ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) ∧
        ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) <
          2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
            Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.single 0 0 1
  let X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ω ↦ (![1, -1] ω : ℝ) • A
  let V₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hμ_prob : IsProbabilityMeasure μ :=
    (isUniformFintype_iff.mpr
      ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩).isProbabilityMeasure
  have hAT_mul : Aᵀ * A = V₂ := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [A, V₂, Matrix.mul_apply, Matrix.single]
  have hA_mul_T : A * Aᵀ = V₁ := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, V₁, Matrix.mul_apply, Matrix.single]
  have hV₁_norm : ‖V₁‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hV₂_norm : ‖V₂‖ = 1 := by
    rw [l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hA_norm : ‖A‖ = 1 := by
    have hsq : ‖A‖ * ‖A‖ = 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hAT_mul,
        hV₂_norm]
    nlinarith [norm_nonneg A]
  have hmax : max ‖V₁‖ ‖V₂‖ = 1 := by simp [hV₁_norm, hV₂_norm]
  have hind : iIndepFun X μ := iIndepFun_fin_one X
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun i ↦ (measurable_of_finite (X i)).aemeasurable
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0 := by
    intro i _
    rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
    simp [X, μ]
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (1 : ℝ) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases ω <;> simp [X, hA_norm]
  have hvar1 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ := by
    have hconst (ω : Fin 2) : X 0 ω * (X 0 ω)ᵀ = V₁ := by
      fin_cases ω <;> simp [X, hA_mul_T]
    simp [hconst]
  have hvar2 : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ := by
    have hconst (ω : Fin 2) : (X 0 ω)ᵀ * X 0 ω = V₂ := by
      fin_cases ω <;> simp [X, hAT_mul]
    simp [hconst]
  have hbound := rectangular_matrix_bernstein_norm hind hmeas zero_le_one hmean hbdd
    hvar1 hvar2 zero_le_one
  have hprob : μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    rw [show {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      fin_cases ω <;> simp [X, hA_norm], probReal_univ]
  have hexp_gt : 1 < 3 * Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
    rw [hmax]
    have hpow : Real.exp (3 / 8 : ℝ) < 3 :=
      (Real.exp_le_exp.mpr (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hinv : 1 / 3 < (Real.exp (3 / 8 : ℝ))⁻¹ := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) hpow
    rw [show -((1 : ℝ) ^ 2 / 2) / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 8 : ℝ) by norm_num,
      Real.exp_neg]
    linarith
  have hcard3 : ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 3 := by norm_num
  have hcard6 : 2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) = 6 := by norm_num
  have hlt_two :
      ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
          Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) <
        2 * ((Fintype.card (Fin 1) + Fintype.card (Fin 2) : ℕ) : ℝ) *
          Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := by
    have hexp_pos :
        0 < Real.exp (-((1 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 1 * 1 / 3)) := Real.exp_pos _
    rw [hcard3]
    nlinarith
  refine ⟨μ, X, hμ_prob, hind, hmeas, hmean, hbdd, hvar1, hvar2, hmax, hcard3, hcard6,
    hprob, hbound, ?_, hlt_two⟩
  rw [hprob, hcard3]
  exact hexp_gt

/-- Negative sharpness witness on `Fin 0 × Fin 0` (`IsEmpty (p ⊕ q)`) at `t = 0`: every hypothesis
of `rectangular_matrix_bernstein_norm` except `[Nonempty (p ⊕ q)]` (or `0 < t`) holds, yet the
LHS probability equals `1` while the RHS bound equals `0`. -/
theorem not_rectangular_matrix_bernstein_isEmpty_zero_threshold :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
    let V₁ : Matrix (Fin 0) (Fin 0) ℝ := 0
    let V₂ : Matrix (Fin 0) (Fin 0) ℝ := 0
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (0 : ℝ)) ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, X i ω * (X i ω)ᵀ ∂μ ≤ V₁ ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (X i ω)ᵀ * X i ω ∂μ ≤ V₂ ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 ∧
      ((Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℕ) : ℝ) *
        Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} ≤
        ((Fintype.card (Fin 0) + Fintype.card (Fin 0) : ℕ) : ℝ) *
          Real.exp (-((0 : ℝ) ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + 0 * 0 / 3))) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
  let V₁ : Matrix (Fin 0) (Fin 0) ℝ := 0
  let V₂ : Matrix (Fin 0) (Fin 0) ℝ := 0
  have hind : iIndepFun X μ := iIndepFun_fin_one X
  have hlhs : μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    simp [probReal_univ]
  refine ⟨inferInstance, hind, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ by simp, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    by simp, by simp, hlhs, by simp, by rw [hlhs]; simp⟩

end Witnesses

end Matrix
