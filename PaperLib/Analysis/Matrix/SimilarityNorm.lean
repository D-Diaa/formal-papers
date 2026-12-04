module

public import PaperLib.Analysis.Matrix.WeightedNorm

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Similarity-Induced Metric Optimization, Conformal Modal Blocks, and Spectral Lower Bounds

For square matrices over $\mathbb{R}$ and $\mathbb{C}$, this module develops the spectral
optimization theory of the single-metric stretching factor
$\Lambda(A, F) = \|A F A^{-1}\|_{2 \to 2}$ and its induced analytic quadratic metrics
$M(V) = (V^{-1})^{\mathsf{T}} V^{-1}$ (over $\mathbb{R}$) and
$M_{\mathbb{C}}(V) = (V^{-1})^{\mathrm{H}} V^{-1}$ (over $\mathbb{C}$):

1. **Analytic factors, metrics, diagonalizability, and $2 \times 2$ normal forms**:
   `Matrix.analyticFactor`, `Matrix.analyticMetric`, `Matrix.analyticMetricComplex`,
   `Matrix.IsRealDiagonalizable`, `Matrix.IsComplexDiagonalizable`, `Matrix.realModalBlock`,
   and `Matrix.jordanBlockTwo`, with `_def`/`@[simp, grind =]` APIs, symmetry/Hermitian/positive-
   definiteness certificates, orthogonal/unitary invariance, and column unit-norm identities.
2. **Bilinear unit-sphere characterization and spectral lower bounds**:
   `Matrix.unitSphereBilinearSet`, `Matrix.sSup_unitSphereBilinearSet_eq_l2_opNorm`,
   `Matrix.sSup_unitSphereBilinearSet_eq_singleMetricStretching`, the real eigenvalue lower bound
   `Matrix.abs_eigenvalue_le_singleMetricStretching`, and the complex eigenvalue lower bound
   `Matrix.norm_complex_eigenvalue_le_singleMetricStretching` for real invertible similarity
   factors via the real/imaginary norm splitting identity.
3. **Real and complex diagonalizable optimality & metric non-uniqueness**:
   exact evaluation (`‖d‖`, `Finset.univ.sup'`, `⨆ i, |d i|`), global optimality and infimum
   attainment for real and complex diagonalizable matrices, and non-uniqueness of optimal
   positive-definite metrics for $F = I$ on any `[Nontrivial n]` (and explicitly on `Fin 2`).
4. **$2 \times 2$ real conformal modal blocks, defective Jordan non-attainment, and witnesses**:
   exact Euclidean operator norm `‖realModalBlock α β‖ = √(α ^ 2 + β ^ 2)`, complex eigenpairs
   `α ± β * I`, global optimality over all invertible real $2 \times 2$ factors, strict
   non-attainment `1 < singleMetricStretching A (jordanBlockTwo 1)` with arbitrarily tight scaling
   `≤ 1 + ε` and `sInf = 1`, and `[Nontrivial]` `Fin 2` witnesses for `IsRealDiagonalizable` and
   `IsComplexDiagonalizable`.

## Main declarations

- `Matrix.analyticFactor`, `Matrix.analyticMetric`, `Matrix.analyticMetricComplex`,
  `Matrix.IsRealDiagonalizable`, `Matrix.IsComplexDiagonalizable`, `Matrix.realModalBlock`,
  `Matrix.jordanBlockTwo`.
- `Matrix.unitSphereBilinearSet`, `Matrix.sSup_unitSphereBilinearSet_eq_l2_opNorm`,
  `Matrix.sSup_unitSphereBilinearSet_eq_singleMetricStretching`,
  `Matrix.abs_inner_conjugatedDeformation_le_singleMetricStretching`,
  `Matrix.norm_eigenvalue_le_l2_opNorm_conj`, `Matrix.abs_eigenvalue_le_singleMetricStretching`,
  `Matrix.norm_complex_eigenvalue_le_singleMetricStretching`.
- `Matrix.singleMetricStretching_analyticFactor_eq_norm`,
  `Matrix.singleMetricStretching_analyticFactor_eq_sup'`,
  `Matrix.singleMetricStretching_analyticFactor_eq_iSup`,
  `Matrix.singleMetricStretching_analyticFactor_le`,
  `Matrix.sInf_singleMetricStretching_eq_analyticFactor`,
  `Matrix.l2_opNorm_analyticFactor_complex_eq_norm`,
  `Matrix.l2_opNorm_analyticFactor_complex_le`,
  `Matrix.exists_unit_norm_toEuclideanLin_analyticFactor_complex_eq`.
- `Matrix.singleMetricStretching_one_eq_one`,
  `Matrix.exists_ne_posDef_optimal_singleMetricStretching_one`,
  `Matrix.exists_ne_posDef_optimal_singleMetricStretching_one_fin_two`.
- `Matrix.l2_opNorm_realModalBlock`, `Matrix.mulVec_realModalBlock_complex_plus`,
  `Matrix.mulVec_realModalBlock_complex_minus`,
  `Matrix.singleMetricStretching_analyticFactor_eq_sqrt_of_realModalBlock`,
  `Matrix.singleMetricStretching_analyticFactor_le_of_realModalBlock`,
  `Matrix.sInf_singleMetricStretching_eq_sqrt_of_realModalBlock`.
- `Matrix.one_lt_singleMetricStretching_jordanBlockTwo_one`,
  `Matrix.exists_isUnit_singleMetricStretching_jordanBlockTwo_one_le`,
  `Matrix.sInf_singleMetricStretching_jordanBlockTwo_one`,
  `Matrix.not_exists_attaining_singleMetricStretching_jordanBlockTwo_one`,
  `Matrix.isRealDiagonalizable_witnesses_fin_two`,
  `Matrix.isComplexDiagonalizable_witnesses_fin_two`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace ComplexOrder

namespace Matrix

noncomputable section SimilarityNorm

private lemma col_ne_zero_of_isUnit_det {R n : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Nontrivial R] {V : Matrix n n R} (hV : IsUnit V.det) (i : n) :
    V *ᵥ Pi.single i (1 : R) ≠ 0 := by
  intro hv0
  have hvec : (Pi.single i (1 : R) : n → R) = 0 := by
    calc Pi.single i (1 : R) = (1 : Matrix n n R) *ᵥ Pi.single i (1 : R) := (one_mulVec _).symm
      _ = (V⁻¹ * V) *ᵥ Pi.single i (1 : R) := by rw [nonsing_inv_mul V hV]
      _ = V⁻¹ *ᵥ (V *ᵥ Pi.single i (1 : R)) := (mulVec_mulVec _ V⁻¹ V).symm
      _ = 0 := by rw [hv0, mulVec_zero]
  have h1 := congrFun hvec i
  simp at h1

private lemma mulVec_col_eq_smul_of_mul_diagonal {R n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {F V : Matrix n n R} {d : n → R} (hFV : F * V = V * diagonal d) (i : n) :
    F *ᵥ (V *ᵥ Pi.single i (1 : R)) = d i • (V *ᵥ Pi.single i (1 : R)) := by
  rw [mulVec_mulVec, hFV, ← mulVec_mulVec, diagonal_mulVec_single, mul_one,
    show Pi.single i (d i) = d i • Pi.single i (1 : R) by
      ext j; by_cases hji : j = i <;> simp [hji],
    mulVec_smul]

private lemma bddBelow_singleMetricStretching_image {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) :
    BddBelow ((fun A : Matrix n n ℝ ↦ singleMetricStretching A F) ''
      {A : Matrix n n ℝ | IsUnit A.det}) :=
  ⟨0, by rintro _ ⟨A, _, rfl⟩; dsimp only; rw [singleMetricStretching_def]; exact norm_nonneg _⟩

/-! ### Analytic Factors, Metrics, Diagonalizability, and `2 × 2` Canonical Blocks -/

section CoreDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The analytic similarity factor `V⁻¹` induced by `V : Matrix n n ℝ`. -/
def analyticFactor (V : Matrix n n ℝ) : Matrix n n ℝ := V⁻¹

/-- Unfolded definition of `Matrix.analyticFactor`. -/
theorem analyticFactor_def (V : Matrix n n ℝ) : analyticFactor V = V⁻¹ := by rfl

@[simp, grind =]
theorem analyticFactor_one : analyticFactor (1 : Matrix n n ℝ) = 1 := by
  rw [analyticFactor_def, inv_one]

/-- If `IsUnit V.det`, then `analyticFactor V` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_analyticFactor {V : Matrix n n ℝ} (hV : IsUnit V.det) :
    IsUnit (analyticFactor V) := by
  rw [analyticFactor_def, isUnit_iff_isUnit_det, det_nonsing_inv]; exact hV.ringInverse

/-- Double-inversion identity `(analyticFactor V)⁻¹ = V` for invertible `V`. -/
@[grind =]
theorem inv_analyticFactor {V : Matrix n n ℝ} (hV : IsUnit V.det) :
    (analyticFactor V)⁻¹ = V := by
  rw [analyticFactor_def, nonsing_inv_nonsing_inv V hV]

/-- The real analytic quadratic metric `(V⁻¹)ᵀ * V⁻¹` induced by `V : Matrix n n ℝ`. -/
def analyticMetric (V : Matrix n n ℝ) : Matrix n n ℝ := (V⁻¹)ᵀ * V⁻¹

/-- Unfolded definition of `Matrix.analyticMetric`. -/
theorem analyticMetric_def (V : Matrix n n ℝ) : analyticMetric V = (V⁻¹)ᵀ * V⁻¹ := by rfl

/-- Gram-factorization identity `(analyticFactor V)ᵀ * analyticFactor V = analyticMetric V`. -/
theorem transpose_analyticFactor_mul_self (V : Matrix n n ℝ) :
    (analyticFactor V)ᵀ * analyticFactor V = analyticMetric V := by
  rw [analyticFactor_def, analyticMetric_def]

@[simp, grind =]
theorem analyticMetric_one : analyticMetric (1 : Matrix n n ℝ) = 1 := by
  rw [analyticMetric_def, inv_one, transpose_one, Matrix.one_mul]

/-- `analyticMetric V` is always symmetric. -/
theorem isSymm_analyticMetric (V : Matrix n n ℝ) : (analyticMetric V).IsSymm := by
  rw [analyticMetric_def, IsSymm, transpose_mul, transpose_transpose]

/-- `analyticMetric V` is always positive semidefinite. -/
theorem posSemidef_analyticMetric (V : Matrix n n ℝ) : (analyticMetric V).PosSemidef := by
  rw [analyticMetric_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self V⁻¹

/-- For invertible `V` (`IsUnit V.det`), `analyticMetric V` is positive definite. -/
theorem posDef_analyticMetric {V : Matrix n n ℝ} (hV : IsUnit V.det) :
    (analyticMetric V).PosDef :=
  (isUnit_iff_posDef_of_transpose_mul_self (transpose_analyticFactor_mul_self V)).mp
    (isUnit_analyticFactor hV)

/-- For invertible `V` (`IsUnit V.det`), `analyticMetric V = (V * Vᵀ)⁻¹`. -/
theorem analyticMetric_eq_inv_mul_transpose {V : Matrix n n ℝ} (hV : IsUnit V.det) :
    analyticMetric V = (V * Vᵀ)⁻¹ := by
  rw [analyticMetric_def]
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (V * Vᵀ) * ((V⁻¹)ᵀ * V⁻¹) = V * (Vᵀ * (V⁻¹)ᵀ) * V⁻¹ := by simp only [Matrix.mul_assoc]
    _ = V * (V⁻¹ * V)ᵀ * V⁻¹ := by rw [transpose_mul]
    _ = 1 := by rw [nonsing_inv_mul V hV, transpose_one, Matrix.mul_one, mul_nonsing_inv V hV]

/-- Invariance of `analyticMetric V` under right multiplication by an orthogonal matrix `Q`. -/
theorem analyticMetric_mul_of_mem_orthogonalGroup {V Q : Matrix n n ℝ} (hV : IsUnit V.det)
    (hQ : Q ∈ orthogonalGroup n ℝ) : analyticMetric (V * Q) = analyticMetric V := by
  have hQ_mul : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hQ
  have hQ_det : IsUnit Q.det := isUnit_iff_exists_inv.mpr ⟨Q.det, by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hQ_mul⟩
  have hVQ : IsUnit (V * Q).det := by rw [det_mul]; exact hV.mul hQ_det
  rw [analyticMetric_eq_inv_mul_transpose hVQ, analyticMetric_eq_inv_mul_transpose hV,
    transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V Q Qᵀ, hQ_mul, Matrix.mul_one]

/-- The weighted norm with respect to `analyticMetric V` equals `‖V⁻¹.toEuclideanLin x‖`. -/
theorem weightedNorm_analyticMetric (V : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    weightedNorm (analyticMetric V) x = ‖V⁻¹.toEuclideanLin x‖ :=
  weightedNorm_eq_norm_toEuclideanLin (transpose_analyticFactor_mul_self V) x

/-- Every column `V *ᵥ Pi.single i 1` of an invertible `V` has unit `analyticMetric V`-norm. -/
theorem weightedNorm_analyticMetric_col {V : Matrix n n ℝ} (hV : IsUnit V.det) (i : n) :
    weightedNorm (analyticMetric V) (WithLp.toLp 2 (V *ᵥ Pi.single i (1 : ℝ))) = 1 := by
  rw [weightedNorm_analyticMetric]
  have hact : V⁻¹.toEuclideanLin (WithLp.toLp 2 (V *ᵥ Pi.single i (1 : ℝ))) =
      EuclideanSpace.single i (1 : ℝ) := WithLp.ofLp_injective 2 <| by
    simp only [toLpLin_apply, mulVec_mulVec, nonsing_inv_mul V hV, one_mulVec]; rfl
  rw [hact, PiLp.norm_single, norm_one]

/-- The complex analytic quadratic metric `(V⁻¹)ᴴ * V⁻¹` induced by `V : Matrix n n ℂ`. -/
def analyticMetricComplex (V : Matrix n n ℂ) : Matrix n n ℂ := (V⁻¹)ᴴ * V⁻¹

/-- Unfolded definition of `Matrix.analyticMetricComplex`. -/
theorem analyticMetricComplex_def (V : Matrix n n ℂ) :
    analyticMetricComplex V = (V⁻¹)ᴴ * V⁻¹ := by rfl

@[simp, grind =]
theorem analyticMetricComplex_one : analyticMetricComplex (1 : Matrix n n ℂ) = 1 := by
  rw [analyticMetricComplex_def, inv_one, conjTranspose_one, Matrix.one_mul]

/-- `analyticMetricComplex V` is always Hermitian. -/
theorem isHermitian_analyticMetricComplex (V : Matrix n n ℂ) :
    (analyticMetricComplex V).IsHermitian := by
  rw [analyticMetricComplex_def]; exact isHermitian_conjTranspose_mul_self V⁻¹

/-- `analyticMetricComplex V` is always positive semidefinite. -/
theorem posSemidef_analyticMetricComplex (V : Matrix n n ℂ) :
    (analyticMetricComplex V).PosSemidef := by
  rw [analyticMetricComplex_def]; exact posSemidef_conjTranspose_mul_self V⁻¹

/-- For invertible `V : Matrix n n ℂ` (`IsUnit V.det`), `analyticMetricComplex V` is positive
definite. -/
theorem posDef_analyticMetricComplex {V : Matrix n n ℂ} (hV : IsUnit V.det) :
    (analyticMetricComplex V).PosDef := by
  rw [analyticMetricComplex_def]
  have hunit : IsUnit V⁻¹ := by
    rw [isUnit_iff_isUnit_det, det_nonsing_inv]; exact hV.ringInverse
  exact PosDef.conjTranspose_mul_self V⁻¹ (Matrix.mulVec_injective_iff_isUnit.mpr hunit)

/-- For invertible `V : Matrix n n ℂ`, `analyticMetricComplex V = (V * Vᴴ)⁻¹`. -/
theorem analyticMetricComplex_eq_inv_mul_conjTranspose {V : Matrix n n ℂ} (hV : IsUnit V.det) :
    analyticMetricComplex V = (V * Vᴴ)⁻¹ := by
  rw [analyticMetricComplex_def]
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (V * Vᴴ) * ((V⁻¹)ᴴ * V⁻¹) = V * (Vᴴ * (V⁻¹)ᴴ) * V⁻¹ := by simp only [Matrix.mul_assoc]
    _ = V * (V⁻¹ * V)ᴴ * V⁻¹ := by rw [conjTranspose_mul]
    _ = 1 := by rw [nonsing_inv_mul V hV, conjTranspose_one, Matrix.mul_one, mul_nonsing_inv V hV]

/-- Invariance of `analyticMetricComplex V` under right multiplication by a unitary matrix `U`. -/
theorem analyticMetricComplex_mul_of_mem_unitaryGroup {V U : Matrix n n ℂ} (hV : IsUnit V.det)
    (hU : U ∈ unitaryGroup n ℂ) : analyticMetricComplex (V * U) = analyticMetricComplex V := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hU_det : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨star U.det, by
    simpa only [det_mul, det_conjTranspose, det_one] using congrArg Matrix.det hU_mul⟩
  have hVU : IsUnit (V * U).det := by rw [det_mul]; exact hV.mul hU_det
  rw [analyticMetricComplex_eq_inv_mul_conjTranspose hVU,
    analyticMetricComplex_eq_inv_mul_conjTranspose hV, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc V U Uᴴ, hU_mul, Matrix.mul_one]

/-- A real square matrix `F : Matrix n n ℝ` is real-diagonalizable if there exist an invertible
real matrix `V` (`IsUnit V.det`) and `d : n → ℝ` with `V⁻¹ * F * V = diagonal d`. -/
def IsRealDiagonalizable (F : Matrix n n ℝ) : Prop :=
  ∃ (V : Matrix n n ℝ) (d : n → ℝ), IsUnit V.det ∧ V⁻¹ * F * V = diagonal d

@[simp, grind =]
theorem isRealDiagonalizable_iff (F : Matrix n n ℝ) :
    IsRealDiagonalizable F ↔
      ∃ (V : Matrix n n ℝ) (d : n → ℝ), IsUnit V.det ∧ V⁻¹ * F * V = diagonal d := Iff.rfl

/-- Similarity equivalence: for `IsUnit V.det`, `V⁻¹ * F * V = diagonal d` iff
`F * V = V * diagonal d`. -/
theorem inv_mul_mul_eq_diagonal_iff {R : Type*} [CommRing R] {F V : Matrix n n R} {d : n → R}
    (hV : IsUnit V.det) : V⁻¹ * F * V = diagonal d ↔ F * V = V * diagonal d :=
  ⟨fun h ↦ by
      calc F * V = (V * V⁻¹) * (F * V) := by rw [mul_nonsing_inv V hV, Matrix.one_mul]
        _ = V * (V⁻¹ * F * V) := by simp only [Matrix.mul_assoc]
        _ = V * diagonal d := by rw [h],
    fun h ↦ by
      calc V⁻¹ * F * V = V⁻¹ * (F * V) := by rw [Matrix.mul_assoc]
        _ = V⁻¹ * (V * diagonal d) := by rw [h]
        _ = diagonal d := by rw [← Matrix.mul_assoc, nonsing_inv_mul V hV, Matrix.one_mul]⟩

/-- Every real diagonal matrix is real-diagonalizable. -/
theorem isRealDiagonalizable_diagonal (d : n → ℝ) : IsRealDiagonalizable (diagonal d) :=
  ⟨1, d, by simp, by simp⟩

/-- A complex square matrix `F : Matrix n n ℂ` is complex-diagonalizable if there exist an
invertible complex matrix `V` (`IsUnit V.det`) and `d : n → ℂ` with
`V⁻¹ * F * V = diagonal d`. -/
def IsComplexDiagonalizable (F : Matrix n n ℂ) : Prop :=
  ∃ (V : Matrix n n ℂ) (d : n → ℂ), IsUnit V.det ∧ V⁻¹ * F * V = diagonal d

@[simp, grind =]
theorem isComplexDiagonalizable_iff (F : Matrix n n ℂ) :
    IsComplexDiagonalizable F ↔
      ∃ (V : Matrix n n ℂ) (d : n → ℂ), IsUnit V.det ∧ V⁻¹ * F * V = diagonal d := Iff.rfl

/-- Every complex diagonal matrix is complex-diagonalizable. -/
theorem isComplexDiagonalizable_diagonal (d : n → ℂ) : IsComplexDiagonalizable (diagonal d) :=
  ⟨1, d, by simp, by simp⟩

/-- Every real-diagonalizable matrix remains complex-diagonalizable after scalar extension
`Matrix.map (algebraMap ℝ ℂ)`. -/
theorem IsRealDiagonalizable.isComplexDiagonalizable_map {F : Matrix n n ℝ}
    (hF : IsRealDiagonalizable F) : IsComplexDiagonalizable (F.map (algebraMap ℝ ℂ)) := by
  obtain ⟨V, d, hV, hdiag⟩ := hF
  have hFV : F * V = V * diagonal d := (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
  let Vc : Matrix n n ℂ := V.map (algebraMap ℝ ℂ)
  have hVc : IsUnit Vc.det := by
    rw [show Vc.det = (algebraMap ℝ ℂ) V.det from (RingHom.map_det (algebraMap ℝ ℂ) V).symm]
    exact hV.map (algebraMap ℝ ℂ)
  refine ⟨Vc, fun i ↦ (algebraMap ℝ ℂ) (d i), hVc, (inv_mul_mul_eq_diagonal_iff hVc).mpr ?_⟩
  calc F.map (algebraMap ℝ ℂ) * Vc
      = (F * V).map (algebraMap ℝ ℂ) := (Matrix.map_mul (f := algebraMap ℝ ℂ)).symm
    _ = (V * diagonal d).map (algebraMap ℝ ℂ) := by rw [hFV]
    _ = Vc * (diagonal d).map (algebraMap ℝ ℂ) := Matrix.map_mul (f := algebraMap ℝ ℂ)
    _ = Vc * diagonal (fun i ↦ (algebraMap ℝ ℂ) (d i)) := by
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- The `2 × 2` real conformal modal block `Matrix.of ![![α, β], ![-β, α]]`. -/
def realModalBlock (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![α, β], ![-β, α]]

/-- Unfolded definition of `Matrix.realModalBlock`. -/
theorem realModalBlock_def (α β : ℝ) :
    realModalBlock α β = Matrix.of ![![α, β], ![-β, α]] := by rfl

@[simp, grind =]
theorem realModalBlock_apply (α β : ℝ) (i j : Fin 2) :
    realModalBlock α β i j = ![![α, β], ![-β, α]] i j := by rfl

/-- The `2 × 2` real Jordan block `Matrix.of ![![μ, 1], ![0, μ]]` with eigenvalue `μ`. -/
def jordanBlockTwo (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, 1], ![0, μ]]

/-- Unfolded definition of `Matrix.jordanBlockTwo`. -/
theorem jordanBlockTwo_def (μ : ℝ) :
    jordanBlockTwo μ = Matrix.of ![![μ, 1], ![0, μ]] := by rfl

@[simp, grind =]
theorem jordanBlockTwo_apply (μ : ℝ) (i j : Fin 2) :
    jordanBlockTwo μ i j = ![![μ, 1], ![0, μ]] i j := by rfl

@[simp, grind =]
theorem det_jordanBlockTwo (μ : ℝ) : (jordanBlockTwo μ).det = μ ^ 2 := by
  simp [Matrix.det_fin_two, sq]

end CoreDefs

/-! ### Bilinear Characterization and Spectral Lower Bounds -/

section BilinearAndSpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set `{|⟪u, B.toEuclideanLin v⟫_ℝ| | ‖u‖ = 1 ∧ ‖v‖ = 1}` of unit-sphere bilinear
magnitudes for a real square matrix `B : Matrix n n ℝ`. -/
def unitSphereBilinearSet (B : Matrix n n ℝ) : Set ℝ :=
  {r : ℝ | ∃ u v : EuclideanSpace ℝ n,
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, B.toEuclideanLin v⟫_ℝ|}

/-- Unfolded definition of `Matrix.unitSphereBilinearSet`. -/
theorem unitSphereBilinearSet_def (B : Matrix n n ℝ) :
    unitSphereBilinearSet B =
      {r : ℝ | ∃ u v : EuclideanSpace ℝ n,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, B.toEuclideanLin v⟫_ℝ|} := by rfl

@[simp, grind =]
theorem mem_unitSphereBilinearSet_iff (B : Matrix n n ℝ) (r : ℝ) :
    r ∈ unitSphereBilinearSet B ↔
      ∃ u v : EuclideanSpace ℝ n,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ r = |⟪u, B.toEuclideanLin v⟫_ℝ| := Iff.rfl

/-- Bilinear Cauchy–Schwarz bound: `|⟪u, B.toEuclideanLin v⟫_ℝ| ≤ ‖B‖ * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le (B : Matrix n n ℝ) (u v : EuclideanSpace ℝ n) :
    |⟪u, B.toEuclideanLin v⟫_ℝ| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  calc |⟪u, B.toEuclideanLin v⟫_ℝ|
      ≤ ‖u‖ * ‖B.toEuclideanLin v‖ := abs_real_inner_le_norm u (B.toEuclideanLin v)
    _ ≤ ‖u‖ * (‖B‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v) (norm_nonneg u)
    _ = ‖B‖ * ‖u‖ * ‖v‖ := by ring

private lemma abs_inner_toEuclideanLin_le_of_unit (B : Matrix n n ℝ)
    {u v : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, B.toEuclideanLin v⟫_ℝ| ≤ ‖B‖ := by
  simpa only [hu, hv, mul_one] using abs_inner_toEuclideanLin_le B u v

/-- On unit vectors `‖u‖ = 1` and `‖v‖ = 1`,
`|⟪u, (A * F * A⁻¹).toEuclideanLin v⟫_ℝ| ≤ singleMetricStretching A F`. -/
theorem abs_inner_conjugatedDeformation_le_singleMetricStretching (A F : Matrix n n ℝ)
    {u v : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, (A * F * A⁻¹).toEuclideanLin v⟫_ℝ| ≤ singleMetricStretching A F := by
  rw [singleMetricStretching_def]; exact abs_inner_toEuclideanLin_le_of_unit (A * F * A⁻¹) hu hv

/-- `unitSphereBilinearSet B` is bounded above by `‖B‖`. -/
theorem bddAbove_unitSphereBilinearSet (B : Matrix n n ℝ) :
    BddAbove (unitSphereBilinearSet B) :=
  ⟨‖B‖, by rintro r ⟨u, v, hu, hv, rfl⟩; exact abs_inner_toEuclideanLin_le_of_unit B hu hv⟩

/-- On a nonempty finite index type, `‖B‖` is attained in `unitSphereBilinearSet B`. -/
theorem l2_opNorm_mem_unitSphereBilinearSet [Nonempty n] (B : Matrix n n ℝ) :
    ‖B‖ ∈ unitSphereBilinearSet B := by
  let v : EuclideanSpace ℝ n := B.l2OpNormMaximizer
  have hv : ‖v‖ = 1 := norm_l2OpNormMaximizer B
  have hBv : ‖B.toEuclideanLin v‖ = ‖B‖ := norm_toEuclideanLin_l2OpNormMaximizer B
  by_cases hB0 : ‖B‖ = 0
  · refine ⟨v, v, hv, hv, ?_⟩
    rw [hB0, norm_eq_zero.mp (hBv.trans hB0), inner_zero_right, abs_zero]
  · have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
    refine ⟨‖B‖⁻¹ • B.toEuclideanLin v, v, ?_, hv, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBpos, hBv, inv_mul_cancel₀ hB0]
    · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hBv, sq, ← mul_assoc,
        inv_mul_cancel₀ hB0, one_mul, abs_of_pos hBpos]

/-- On a nonempty finite index type, `sSup (unitSphereBilinearSet B) = ‖B‖`. -/
theorem sSup_unitSphereBilinearSet_eq_l2_opNorm [Nonempty n] (B : Matrix n n ℝ) :
    sSup (unitSphereBilinearSet B) = ‖B‖ :=
  le_antisymm
    (csSup_le ⟨‖B‖, l2_opNorm_mem_unitSphereBilinearSet B⟩ fun _ ⟨_, _, hu, hv, hr⟩ ↦
      hr ▸ abs_inner_toEuclideanLin_le_of_unit B hu hv)
    (le_csSup (bddAbove_unitSphereBilinearSet B) (l2_opNorm_mem_unitSphereBilinearSet B))

/-- On a nonempty finite index type,
`sSup (unitSphereBilinearSet (A * F * A⁻¹)) = singleMetricStretching A F`. -/
theorem sSup_unitSphereBilinearSet_eq_singleMetricStretching [Nonempty n] (A F : Matrix n n ℝ) :
    sSup (unitSphereBilinearSet (A * F * A⁻¹)) = singleMetricStretching A F := by
  rw [sSup_unitSphereBilinearSet_eq_l2_opNorm, singleMetricStretching_def]

/-- Eigenvalue lower bound for `‖A * F * A⁻¹‖` over any `RCLike` field `𝕜` (`ℝ` or `ℂ`):
for every invertible `A` (`IsUnit A.det`) and eigenpair `F *ᵥ v = μ • v` (`v ≠ 0`),
`‖μ‖ ≤ ‖A * F * A⁻¹‖`. -/
theorem norm_eigenvalue_le_l2_opNorm_conj {𝕜 : Type*} [RCLike 𝕜] {A F : Matrix n n 𝕜}
    (hA : IsUnit A.det) {μ : 𝕜} {v : n → 𝕜} (hv : v ≠ 0) (heig : F *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖A * F * A⁻¹‖ := by
  let w : EuclideanSpace 𝕜 n := WithLp.toLp 2 (A *ᵥ v)
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv
    have hAv : A *ᵥ v = 0 := congrArg WithLp.ofLp hw0
    calc v = (1 : Matrix n n 𝕜) *ᵥ v := (one_mulVec v).symm
      _ = (A⁻¹ * A) *ᵥ v := by rw [nonsing_inv_mul A hA]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := (mulVec_mulVec v A⁻¹ A).symm
      _ = 0 := by rw [hAv, mulVec_zero]
  have hact : (A * F * A⁻¹).toEuclideanLin w = μ • w := WithLp.ofLp_injective 2 <| by
    change (A * F * A⁻¹) *ᵥ (A *ᵥ v) = μ • (A *ᵥ v)
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul A hA, Matrix.mul_one, ← mulVec_mulVec,
      heig, mulVec_smul]
  have hle := norm_toEuclideanLin_le (A * F * A⁻¹) w
  rw [hact, norm_smul] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hw_ne)

/-- **Universal real eigenvalue lower bound**: for every invertible real matrix `A`
(`IsUnit A.det`) and every real eigenpair `F *ᵥ v = μ • v` with `v ≠ 0`,
`|μ| ≤ singleMetricStretching A F`. -/
theorem abs_eigenvalue_le_singleMetricStretching {A F : Matrix n n ℝ} (hA : IsUnit A.det)
    {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heig : F *ᵥ v = μ • v) :
    |μ| ≤ singleMetricStretching A F := by
  rw [singleMetricStretching_def, ← Real.norm_eq_abs]
  exact norm_eigenvalue_le_l2_opNorm_conj hA hv heig

omit [DecidableEq n] in
private lemma norm_sq_re_add_im_eq_complex_norm_sq (z : n → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (z i).re)‖ ^ 2 + ‖WithLp.toLp 2 (fun i ↦ (z i).im)‖ ^ 2 =
      ∑ i : n, ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    sq, sq]

omit [DecidableEq n] in
private lemma mulVec_real_im_split (B : Matrix n n ℝ) (z : n → ℂ) :
    (∀ i, ((B.map (algebraMap ℝ ℂ) *ᵥ z) i).re = (B *ᵥ fun j ↦ (z j).re) i) ∧
    (∀ i, ((B.map (algebraMap ℝ ℂ) *ᵥ z) i).im = (B *ᵥ fun j ↦ (z j).im) i) := by
  constructor <;> intro i <;>
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

/-- **Universal complex eigenvalue lower bound for real similarity factors**: for every invertible
real matrix `A` (`IsUnit A.det`) and every complex eigenpair
`(F.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v` with `v ≠ 0`, `‖μ‖ ≤ singleMetricStretching A F`.
Proved by splitting `w = A_{\mathbb{C}} v` into real and imaginary parts `u = Re(w), y = Im(w)`
so that `‖(A F A⁻¹) u‖² + ‖(A F A⁻¹) y‖² = ‖μ‖² (‖u‖² + ‖y‖²)`. -/
theorem norm_complex_eigenvalue_le_singleMetricStretching {A F : Matrix n n ℝ} (hA : IsUnit A.det)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : F.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    ‖μ‖ ≤ singleMetricStretching A F := by
  let B : Matrix n n ℝ := A * F * A⁻¹
  let Ac : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let AinvC : Matrix n n ℂ := A⁻¹.map (algebraMap ℝ ℂ)
  have hAinv_mul : AinvC * Ac = 1 := by
    rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), nonsing_inv_mul A hA,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hBmap : B.map (algebraMap ℝ ℂ) = Ac * F.map (algebraMap ℝ ℂ) * AinvC := by
    rw [Matrix.map_mul, Matrix.map_mul]
  let w : n → ℂ := Ac *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv
    calc v = (1 : Matrix n n ℂ) *ᵥ v := (one_mulVec v).symm
      _ = (AinvC * Ac) *ᵥ v := by rw [hAinv_mul]
      _ = AinvC *ᵥ (Ac *ᵥ v) := (mulVec_mulVec v AinvC Ac).symm
      _ = 0 := by rw [show Ac *ᵥ v = 0 from hw0, mulVec_zero]
  have hBw : B.map (algebraMap ℝ ℂ) *ᵥ w = μ • w := by
    change B.map (algebraMap ℝ ℂ) *ᵥ (Ac *ᵥ v) = μ • (Ac *ᵥ v)
    rw [hBmap, mulVec_mulVec, Matrix.mul_assoc, hAinv_mul, Matrix.mul_one, ← mulVec_mulVec,
      heig, mulVec_smul]
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (w i).re)
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (w i).im)
  have hsplit := mulVec_real_im_split B w
  have hBu : B.toEuclideanLin u =
      WithLp.toLp 2 (fun i ↦ ((B.map (algebraMap ℝ ℂ) *ᵥ w) i).re) :=
    WithLp.ofLp_injective 2 (funext fun i ↦ (hsplit.1 i).symm)
  have hBy : B.toEuclideanLin y =
      WithLp.toLp 2 (fun i ↦ ((B.map (algebraMap ℝ ℂ) *ᵥ w) i).im) :=
    WithLp.ofLp_injective 2 (funext fun i ↦ (hsplit.2 i).symm)
  have huy_pos : 0 < ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_sq_re_add_im_eq_complex_norm_sq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, w i₀ ≠ 0 := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖w i‖)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hnorm_sum : ‖B.toEuclideanLin u‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 =
      ‖μ‖ ^ 2 * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [hBu, hBy, norm_sq_re_add_im_eq_complex_norm_sq, norm_sq_re_add_im_eq_complex_norm_sq,
      hBw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hupper : ‖B.toEuclideanLin u‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 ≤
      ‖B‖ ^ 2 * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by
    have hu_le : ‖B.toEuclideanLin u‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le B u) 2
    have hy_le : ‖B.toEuclideanLin y‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le B y) 2
    linarith
  have hsq : ‖μ‖ ^ 2 ≤ ‖B‖ ^ 2 := le_of_mul_le_mul_right (hnorm_sum ▸ hupper) huy_pos
  simpa only [singleMetricStretching_def] using
    (sq_le_sq₀ (norm_nonneg μ) (norm_nonneg B)).mp hsq

end BilinearAndSpectralBounds

/-! ### Optimality for Real and Complex Diagonalizable Matrices -/

section DiagonalizableOptimality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `IsUnit V.det` and `V⁻¹ * F * V = diagonal d`, then
`singleMetricStretching (analyticFactor V) F = ‖d‖` (works for both empty and nonempty `n`). -/
theorem singleMetricStretching_analyticFactor_eq_norm {F V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d) :
    singleMetricStretching (analyticFactor V) F = ‖d‖ := by
  rw [singleMetricStretching_def, inv_analyticFactor hV, analyticFactor_def, hdiag,
    l2_opNorm_diagonal]

omit [DecidableEq n] in
private lemma pi_norm_eq_sup'_abs [Nonempty n] (d : n → ℝ) :
    ‖d‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i₀))
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i)

/-- On a nonempty finite index type, if `IsUnit V.det` and `V⁻¹ * F * V = diagonal d`, then
`singleMetricStretching (analyticFactor V) F = Finset.univ.sup' Finset.univ_nonempty (|d ·|)`. -/
theorem singleMetricStretching_analyticFactor_eq_sup' [Nonempty n] {F V : Matrix n n ℝ}
    {d : n → ℝ} (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d) :
    singleMetricStretching (analyticFactor V) F =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
  rw [singleMetricStretching_analyticFactor_eq_norm hV hdiag, pi_norm_eq_sup'_abs]

/-- For every finite index type `n` (empty or nonempty), if `IsUnit V.det` and
`V⁻¹ * F * V = diagonal d`, then `singleMetricStretching (analyticFactor V) F = ⨆ i, |d i|`. -/
theorem singleMetricStretching_analyticFactor_eq_iSup {F V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d) :
    singleMetricStretching (analyticFactor V) F = ⨆ i, |d i| := by
  rw [singleMetricStretching_analyticFactor_eq_norm hV hdiag]
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    rw [pi_norm_eq_sup'_abs]
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦
        le_ciSup (f := fun j ↦ |d j|) (Set.finite_range (fun j ↦ |d j|)).bddAbove i)
      (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i))
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : ‖d‖ = 0 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ isEmptyElim i) (norm_nonneg d)
    rw [h0, Real.iSup_of_isEmpty]

/-- **Global optimality of `analyticFactor V` for real-diagonalizable matrices**: if `IsUnit V.det`
and `V⁻¹ * F * V = diagonal d`, then for EVERY invertible `A : Matrix n n ℝ` (`IsUnit A.det`),
`singleMetricStretching (analyticFactor V) F ≤ singleMetricStretching A F`. Holds for both empty
and nonempty `n`. -/
theorem singleMetricStretching_analyticFactor_le {F V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d)
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    singleMetricStretching (analyticFactor V) F ≤ singleMetricStretching A F := by
  rw [singleMetricStretching_analyticFactor_eq_norm hV hdiag]
  have hnonneg : 0 ≤ singleMetricStretching A F := by
    rw [singleMetricStretching_def]; exact norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hFV : F * V = V * diagonal d := (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
  exact abs_eigenvalue_le_singleMetricStretching hA (col_ne_zero_of_isUnit_det hV i)
    (mulVec_col_eq_smul_of_mul_diagonal hFV i)

/-- Infimum attainment of `singleMetricStretching` over all invertible real matrices when
`V⁻¹ * F * V = diagonal d`. -/
theorem sInf_singleMetricStretching_eq_analyticFactor {F V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d) :
    sInf ((fun A : Matrix n n ℝ ↦ singleMetricStretching A F) ''
        {A : Matrix n n ℝ | IsUnit A.det}) =
      singleMetricStretching (analyticFactor V) F := by
  have hmem : singleMetricStretching (analyticFactor V) F ∈
      (fun A : Matrix n n ℝ ↦ singleMetricStretching A F) ''
        {A : Matrix n n ℝ | IsUnit A.det} :=
    ⟨analyticFactor V, (isUnit_iff_isUnit_det _).mp (isUnit_analyticFactor hV), rfl⟩
  refine le_antisymm (csInf_le (bddBelow_singleMetricStretching_image F) hmem)
    (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨A, hA, rfl⟩
  exact singleMetricStretching_analyticFactor_le hV hdiag hA

/-- Complex diagonalizable evaluation: if `V : Matrix n n ℂ` satisfies `IsUnit V.det` and
`V⁻¹ * F * V = diagonal d`, then `‖V⁻¹ * F * (V⁻¹)⁻¹‖ = ‖d‖`. -/
theorem l2_opNorm_analyticFactor_complex_eq_norm {F V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d) :
    ‖V⁻¹ * F * (V⁻¹)⁻¹‖ = ‖d‖ := by
  rw [nonsing_inv_nonsing_inv V hV, hdiag, l2_opNorm_diagonal]

/-- Exact attainment at a maximizing standard eigenvector for complex diagonalizable matrices on a
nonempty finite index type: if `V⁻¹ * F * V = diagonal d`, every `w` satisfies
`‖(V⁻¹ * F * V).toEuclideanLin w‖ ≤ ‖d‖ * ‖w‖` and some unit vector `e` attains `‖d‖`. -/
theorem exists_unit_norm_toEuclideanLin_analyticFactor_complex_eq [Nonempty n]
    {F V : Matrix n n ℂ} {d : n → ℂ} (hdiag : V⁻¹ * F * V = diagonal d) :
    (∀ w : EuclideanSpace ℂ n, ‖(V⁻¹ * F * V).toEuclideanLin w‖ ≤ ‖d‖ * ‖w‖) ∧
      ∃ e : EuclideanSpace ℂ n, ‖e‖ = 1 ∧ ‖(V⁻¹ * F * V).toEuclideanLin e‖ = ‖d‖ := by
  refine ⟨fun w ↦ by
    simpa only [hdiag, l2_opNorm_diagonal] using norm_toEuclideanLin_le (diagonal d) w, ?_⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ ‖d j‖) Finset.univ_nonempty
  have hnorm_d : ‖d‖ = ‖d i‖ :=
    le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (d i))).mpr fun j ↦ hi j (Finset.mem_univ j))
      (norm_le_pi_norm d i)
  refine ⟨EuclideanSpace.single i (1 : ℂ), by simp [PiLp.norm_single], ?_⟩
  rw [hdiag, hnorm_d]
  have hact : (diagonal d).toEuclideanLin (EuclideanSpace.single i (1 : ℂ)) =
      EuclideanSpace.single i (d i) := WithLp.ofLp_injective 2 <| by
    ext j; by_cases hji : j = i
    · subst hji; simp [toLpLin_apply, EuclideanSpace.single]
    · simp [toLpLin_apply, EuclideanSpace.single, hji]
  rw [hact, PiLp.norm_single]

/-- **Global optimality of `V⁻¹` for complex-diagonalizable matrices**: if `V : Matrix n n ℂ`
satisfies `IsUnit V.det` and `V⁻¹ * F * V = diagonal d`, then for EVERY invertible
`A : Matrix n n ℂ` (`IsUnit A.det`), `‖V⁻¹ * F * (V⁻¹)⁻¹‖ ≤ ‖A * F * A⁻¹‖`. -/
theorem l2_opNorm_analyticFactor_complex_le {F V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * F * V = diagonal d)
    {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    ‖V⁻¹ * F * (V⁻¹)⁻¹‖ ≤ ‖A * F * A⁻¹‖ := by
  rw [l2_opNorm_analyticFactor_complex_eq_norm hV hdiag]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have hFV : F * V = V * diagonal d := (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
  exact norm_eigenvalue_le_l2_opNorm_conj hA (col_ne_zero_of_isUnit_det hV i)
    (mulVec_col_eq_smul_of_mul_diagonal hFV i)

end DiagonalizableOptimality

/-! ### Non-Uniqueness of Optimal Positive-Definite Metrics -/

section MetricNonUniqueness

/-- On a nonempty finite index type, every invertible real similarity factor `A` gives
`singleMetricStretching A 1 = 1`. -/
theorem singleMetricStretching_one_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) : singleMetricStretching A 1 = 1 := by
  rw [singleMetricStretching_def, Matrix.mul_one, mul_nonsing_inv A hA, ← diagonal_one,
    l2_opNorm_diagonal]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hle : (1 : ℝ) ≤ ‖(fun _ : n ↦ (1 : ℝ))‖ := by
    have h := norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) i₀; rwa [norm_one] at h
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) hle

/-- **Non-uniqueness of optimal metrics**: on any nontrivial finite index type `n`, there exist
distinct positive-definite metrics `M₁ = A₁ᵀ * A₁` and `M₂ = A₂ᵀ * A₂` (with invertible
factors `A₁, A₂`) both attaining the global minimum `singleMetricStretching · 1 = 1`. -/
theorem exists_ne_posDef_optimal_singleMetricStretching_one {n : Type*} [Fintype n]
    [DecidableEq n] [Nontrivial n] :
    ∃ (A₁ A₂ M₁ M₂ : Matrix n n ℝ),
      IsUnit A₁.det ∧ IsUnit A₂.det ∧ A₁ᵀ * A₁ = M₁ ∧ A₂ᵀ * A₂ = M₂ ∧
        M₁.PosDef ∧ M₂.PosDef ∧ M₁ ≠ M₂ ∧
        singleMetricStretching A₁ 1 = 1 ∧ singleMetricStretching A₂ 1 = 1 ∧
        ∀ A : Matrix n n ℝ, IsUnit A.det → 1 ≤ singleMetricStretching A 1 := by
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne n
  let s : n → ℝ := fun i ↦ if i = i₀ then 1 else 2
  let A₂ : Matrix n n ℝ := diagonal s
  have hA₁ : IsUnit (1 : Matrix n n ℝ).det := by simp
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hA₂ : IsUnit A₂.det := by
    rw [show A₂.det = ∏ i, s i from det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs_pos i).ne')
  have hM₂_eq : A₂ᵀ * A₂ = diagonal (fun i ↦ s i ^ 2) := by
    rw [diagonal_transpose, diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
  have hM_ne : (1 : Matrix n n ℝ) ≠ diagonal (fun i ↦ s i ^ 2) := fun heq ↦ by
    have h1 := congrFun (congrFun heq i₁) i₁
    simp only [one_apply_eq, diagonal_apply_eq, s, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm]
      at h1
    norm_num at h1
  exact ⟨1, A₂, 1, diagonal (fun i ↦ s i ^ 2), hA₁, hA₂, by simp, hM₂_eq, PosDef.one,
    PosDef.diagonal fun i ↦ sq_pos_of_pos (hs_pos i), hM_ne,
    singleMetricStretching_one_eq_one hA₁, singleMetricStretching_one_eq_one hA₂,
    fun A hA ↦ (singleMetricStretching_one_eq_one hA).ge⟩

/-- Explicit `Fin 2` witness of non-uniqueness of optimal metrics for `F = 1`:
`M₁ = 1` and `M₂ = diagonal ![1, 2]` are distinct `PosDef` metrics both achieving the minimum
stretching factor `1` (with factors `A₁ = 1` and `A₂ = diagonal ![1, √2]`). -/
theorem exists_ne_posDef_optimal_singleMetricStretching_one_fin_two :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (2 : ℝ)]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, Real.sqrt 2]
    M₁.PosDef ∧ M₂.PosDef ∧ M₁ ≠ M₂ ∧
      A₁ᵀ * A₁ = M₁ ∧ A₂ᵀ * A₂ = M₂ ∧ IsUnit A₁.det ∧ IsUnit A₂.det ∧
      singleMetricStretching A₁ 1 = 1 ∧ singleMetricStretching A₂ 1 = 1 := by
  dsimp only
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, Real.sqrt 2]
  have hA₁ : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  have hA₂ : IsUnit A₂.det := by
    rw [show A₂.det = ∏ i : Fin 2, ![1, Real.sqrt 2] i from det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hM₂_eq : A₂ᵀ * A₂ = diagonal ![1, (2 : ℝ)] := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨PosDef.one, PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, fun heq ↦ ?_, by simp,
    hM₂_eq, hA₁, hA₂, singleMetricStretching_one_eq_one hA₁,
    singleMetricStretching_one_eq_one hA₂⟩
  have h11 := congrFun (congrFun heq 1) 1; simp at h11

end MetricNonUniqueness

/-! ### `2 × 2` Real Conformal Modal Blocks -/

section RealModalBlock

@[simp, grind =]
theorem det_realModalBlock (α β : ℝ) : (realModalBlock α β).det = α ^ 2 + β ^ 2 := by
  simp [Matrix.det_fin_two]; ring

/-- Gram identity: `(realModalBlock α β)ᵀ * realModalBlock α β = (α ^ 2 + β ^ 2) • 1`. -/
theorem transpose_mul_self_realModalBlock (α β : ℝ) :
    (realModalBlock α β)ᵀ * realModalBlock α β =
      (α ^ 2 + β ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Isotropic Euclidean action:
`‖(realModalBlock α β).toEuclideanLin x‖ = √(α ^ 2 + β ^ 2) * ‖x‖`. -/
theorem norm_toEuclideanLin_realModalBlock (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(realModalBlock α β).toEuclideanLin x‖ = Real.sqrt (α ^ 2 + β ^ 2) * ‖x‖ := by
  rw [← sqrt_inner_transpose_mul_self_toEuclideanLin, transpose_mul_self_realModalBlock,
    map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg x)]

/-- Exact Euclidean `ℓ₂` operator norm `‖realModalBlock α β‖ = √(α ^ 2 + β ^ 2)`. -/
@[simp, grind =]
theorem l2_opNorm_realModalBlock (α β : ℝ) :
    ‖realModalBlock α β‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  have hsq : ‖realModalBlock α β‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [← l2_opNorm_transpose_mul_self, transpose_mul_self_realModalBlock, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), ← diagonal_one, l2_opNorm_diagonal]
    have hle : (1 : ℝ) ≤ ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ := by
      have h := norm_le_pi_norm (fun _ : Fin 2 ↦ (1 : ℝ)) 0; rwa [norm_one] at h
    rw [le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) hle, mul_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Complex eigenvector `![1, I]` of `realModalBlock α β` with eigenvalue `α + β * I`. -/
theorem mulVec_realModalBlock_complex_plus (α β : ℝ) :
    (realModalBlock α β).map (algebraMap ℝ ℂ) *ᵥ ![(1 : ℂ), Complex.I] =
      ((α : ℂ) + (β : ℂ) * Complex.I) • ![(1 : ℂ), Complex.I] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(β : ℂ) * Complex.I_sq

/-- Complex eigenvector `![1, -I]` of `realModalBlock α β` with eigenvalue `α - β * I`. -/
theorem mulVec_realModalBlock_complex_minus (α β : ℝ) :
    (realModalBlock α β).map (algebraMap ℝ ℂ) *ᵥ ![(1 : ℂ), -Complex.I] =
      ((α : ℂ) - (β : ℂ) * Complex.I) • ![(1 : ℂ), -Complex.I] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ring
  · linear_combination -(β : ℂ) * Complex.I_sq

private lemma norm_ofReal_add_mul_I (α β : ℝ) :
    ‖(α : ℂ) + (β : ℂ) * Complex.I‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]; congr 1; simp [sq]

/-- If `IsUnit V.det` and `V⁻¹ * F * V = realModalBlock α β`, then
`singleMetricStretching (analyticFactor V) F = √(α ^ 2 + β ^ 2)`. -/
theorem singleMetricStretching_analyticFactor_eq_sqrt_of_realModalBlock
    {F V : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ} (hV : IsUnit V.det)
    (hconj : V⁻¹ * F * V = realModalBlock α β) :
    singleMetricStretching (analyticFactor V) F = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [singleMetricStretching_def, inv_analyticFactor hV, analyticFactor_def, hconj,
    l2_opNorm_realModalBlock]

/-- **Global optimality of `analyticFactor V` for `2 × 2` real conformal modal similarity**:
if `IsUnit V.det` and `V⁻¹ * F * V = realModalBlock α β`, then for EVERY invertible real matrix
`A : Matrix (Fin 2) (Fin 2) ℝ` (`IsUnit A.det`),
`singleMetricStretching (analyticFactor V) F ≤ singleMetricStretching A F`. -/
theorem singleMetricStretching_analyticFactor_le_of_realModalBlock
    {F V : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ} (hV : IsUnit V.det)
    (hconj : V⁻¹ * F * V = realModalBlock α β)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det) :
    singleMetricStretching (analyticFactor V) F ≤ singleMetricStretching A F := by
  rw [singleMetricStretching_analyticFactor_eq_sqrt_of_realModalBlock hV hconj,
    ← norm_ofReal_add_mul_I α β]
  have hFV : F * V = V * realModalBlock α β := by
    calc F * V = (V * V⁻¹) * (F * V) := by rw [mul_nonsing_inv V hV, Matrix.one_mul]
      _ = V * (V⁻¹ * F * V) := by simp only [Matrix.mul_assoc]
      _ = V * realModalBlock α β := by rw [hconj]
  let Vc : Matrix (Fin 2) (Fin 2) ℂ := V.map (algebraMap ℝ ℂ)
  let VinvC : Matrix (Fin 2) (Fin 2) ℂ := V⁻¹.map (algebraMap ℝ ℂ)
  have hVinv_mul : VinvC * Vc = 1 := by
    rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), nonsing_inv_mul V hV,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  let e : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  let v : Fin 2 → ℂ := Vc *ᵥ e
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have he : e = 0 := by
      calc e = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e := (one_mulVec e).symm
        _ = (VinvC * Vc) *ᵥ e := by rw [hVinv_mul]
        _ = VinvC *ᵥ v := (mulVec_mulVec e VinvC Vc).symm
        _ = 0 := by rw [hv0, mulVec_zero]
    have he0 := congrFun he 0; simp [e] at he0
  have heig : F.map (algebraMap ℝ ℂ) *ᵥ v = ((α : ℂ) + (β : ℂ) * Complex.I) • v := by
    change F.map (algebraMap ℝ ℂ) *ᵥ (Vc *ᵥ e) =
      ((α : ℂ) + (β : ℂ) * Complex.I) • (Vc *ᵥ e)
    rw [mulVec_mulVec, ← Matrix.map_mul (f := algebraMap ℝ ℂ), hFV,
      Matrix.map_mul (f := algebraMap ℝ ℂ), ← mulVec_mulVec,
      mulVec_realModalBlock_complex_plus α β, mulVec_smul]
  exact norm_complex_eigenvalue_le_singleMetricStretching hA hv_ne heig

/-- Infimum attainment for `2 × 2` real conformal modal similarity: if `IsUnit V.det` and
`V⁻¹ * F * V = realModalBlock α β`, then the infimum of `singleMetricStretching A F` over all
invertible real `A` equals `√(α ^ 2 + β ^ 2)`. -/
theorem sInf_singleMetricStretching_eq_sqrt_of_realModalBlock
    {F V : Matrix (Fin 2) (Fin 2) ℝ} {α β : ℝ} (hV : IsUnit V.det)
    (hconj : V⁻¹ * F * V = realModalBlock α β) :
    sInf ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ singleMetricStretching A F) ''
        {A : Matrix (Fin 2) (Fin 2) ℝ | IsUnit A.det}) = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [← singleMetricStretching_analyticFactor_eq_sqrt_of_realModalBlock hV hconj]
  have hmem : singleMetricStretching (analyticFactor V) F ∈
      (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ singleMetricStretching A F) ''
        {A : Matrix (Fin 2) (Fin 2) ℝ | IsUnit A.det} :=
    ⟨analyticFactor V, (isUnit_iff_isUnit_det _).mp (isUnit_analyticFactor hV), rfl⟩
  refine le_antisymm (csInf_le (bddBelow_singleMetricStretching_image F) hmem)
    (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨A, hA, rfl⟩
  exact singleMetricStretching_analyticFactor_le_of_realModalBlock hV hconj hA

end RealModalBlock

/-! ### Defective Jordan Block Non-Attainment and Diagonalizability Witnesses -/

section JordanNonAttainmentAndWitnesses

/-- Every complex eigenvalue of `jordanBlockTwo μ` equals `(μ : ℂ)`. -/
theorem complex_eigenvalue_jordanBlockTwo_eq (μ : ℝ) {z : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (heig : (jordanBlockTwo μ).map (algebraMap ℝ ℂ) *ᵥ v = z • v) : z = (μ : ℂ) := by
  have h0 : (μ : ℂ) * v 0 + v 1 = z * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have h1 : (μ : ℂ) * v 1 = z * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  by_cases hv1 : v 1 = 0
  · rw [hv1, add_zero] at h0
    exact mul_right_cancel₀ (fun h ↦ hv (by ext i; fin_cases i <;> assumption)) h0.symm
  · exact mul_right_cancel₀ hv1 h1.symm

/-- `jordanBlockTwo μ` is not diagonalizable over `ℂ` (nor over `ℝ`), for every `μ : ℝ`. -/
theorem not_isComplexDiagonalizable_jordanBlockTwo (μ : ℝ) :
    ¬ IsComplexDiagonalizable ((jordanBlockTwo μ).map (algebraMap ℝ ℂ)) := by
  rintro ⟨V, d, hV, hdiag⟩
  have hFV : (jordanBlockTwo μ).map (algebraMap ℝ ℂ) * V = V * diagonal d :=
    (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
  have hd_eq : ∀ i : Fin 2, d i = (μ : ℂ) := fun i ↦
    complex_eigenvalue_jordanBlockTwo_eq μ (col_ne_zero_of_isUnit_det hV i)
      (mulVec_col_eq_smul_of_mul_diagonal hFV i)
  have hJ : (jordanBlockTwo μ).map (algebraMap ℝ ℂ) =
      (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiag_eq : diagonal d = (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hd_eq]
    calc (jordanBlockTwo μ).map (algebraMap ℝ ℂ)
        = (V * (V⁻¹ * (jordanBlockTwo μ).map (algebraMap ℝ ℂ) * V)) * V⁻¹ := by
            simp only [Matrix.mul_assoc]
            rw [mul_nonsing_inv V hV, Matrix.mul_one, ← Matrix.mul_assoc,
              mul_nonsing_inv V hV, Matrix.one_mul]
      _ = V * diagonal d * V⁻¹ := by rw [hdiag]
      _ = (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hdiag_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv V hV]
  have h01 := congrFun (congrFun hJ 0) 1; simp at h01

/-- `jordanBlockTwo μ` is not diagonalizable over `ℝ`. -/
theorem not_isRealDiagonalizable_jordanBlockTwo (μ : ℝ) :
    ¬ IsRealDiagonalizable (jordanBlockTwo μ) :=
  fun h ↦ not_isComplexDiagonalizable_jordanBlockTwo μ h.isComplexDiagonalizable_map

/-- **Strict lower bound for the defective Jordan block**: for EVERY invertible real matrix
`A : Matrix (Fin 2) (Fin 2) ℝ` (`IsUnit A.det`),
`1 < singleMetricStretching A (jordanBlockTwo 1)`. -/
theorem one_lt_singleMetricStretching_jordanBlockTwo_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsUnit A.det) : 1 < singleMetricStretching A (jordanBlockTwo 1) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A * jordanBlockTwo 1 * A⁻¹
  have hB_ge : 1 ≤ ‖B‖ := by
    have heig : jordanBlockTwo 1 *ᵥ ![(1 : ℝ), 0] = (1 : ℝ) • ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv_ne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    simpa only [abs_one, singleMetricStretching_def] using
      abs_eigenvalue_le_singleMetricStretching hA hv_ne heig
  rw [singleMetricStretching_def]
  refine lt_of_le_of_ne hB_ge fun hEq ↦ ?_
  have hB_norm : ‖B‖ = 1 := hEq.symm
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hJE : jordanBlockTwo 1 = 1 + E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE_sq : E * E = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  let N : Matrix (Fin 2) (Fin 2) ℝ := A * E * A⁻¹
  have hB_eq : B = 1 + N := by
    dsimp only [B, N]
    rw [hJE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_nonsing_inv A hA]
  have hN_ne : N ≠ 0 := fun hN0 ↦ by
    have hE0 : E = 0 := by
      calc E = (A⁻¹ * A) * E * (A⁻¹ * A) := by
              rw [nonsing_inv_mul A hA, Matrix.one_mul, Matrix.mul_one]
        _ = A⁻¹ * N * A := by simp only [N, Matrix.mul_assoc]
        _ = 0 := by rw [hN0, Matrix.mul_zero, Matrix.zero_mul]
    have h01 := congrFun (congrFun hE0 0) 1; simp [E] at h01
  have hN_sq : N * N = 0 := by
    calc N * N = A * E * (A⁻¹ * A) * E * A⁻¹ := by simp only [N, Matrix.mul_assoc]
      _ = A * (E * E) * A⁻¹ := by
          rw [nonsing_inv_mul A hA, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hE_sq, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), N.toEuclideanLin x ≠ 0 := by
    by_contra h; push Not at h
    exact hN_ne (toEuclideanLin.injective (LinearMap.ext fun y ↦ by
      rw [h y, map_zero, LinearMap.zero_apply]))
  let w : EuclideanSpace ℝ (Fin 2) := N.toEuclideanLin x
  have hNw : N.toEuclideanLin w = 0 := by
    rw [← mul_toEuclideanLin_apply, hN_sq, map_zero, LinearMap.zero_apply]
  have hlin : ∀ t : ℝ, 2 * t * ‖w‖ ^ 2 + (2 * ⟪x, w⟫_ℝ + ‖w‖ ^ 2) ≤ 0 := fun t ↦ by
    have hquad : ‖B.toEuclideanLin (t • w + x)‖ ^ 2 ≤ ‖t • w + x‖ ^ 2 := by
      have hle := norm_toEuclideanLin_le B (t • w + x)
      rw [hB_norm, one_mul] at hle; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hBact : B.toEuclideanLin (t • w + x) = (t • w + x) + w := by
      have hsplit := LinearMap.congr_fun (map_add toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) N)
        (t • w + x)
      rw [hB_eq, hsplit, LinearMap.add_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        map_add, map_smul, show N.toEuclideanLin w = 0 from hNw, smul_zero, zero_add]
    rw [hBact, norm_add_sq_real, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq] at hquad
    linarith
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hbad := hlin ((1 - 2 * ⟪x, w⟫_ℝ) / (2 * ‖w‖ ^ 2))
  have hcancel :
      2 * ((1 - 2 * ⟪x, w⟫_ℝ) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 = 1 - 2 * ⟪x, w⟫_ℝ := by
    calc 2 * ((1 - 2 * ⟪x, w⟫_ℝ) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2
        = ((1 - 2 * ⟪x, w⟫_ℝ) / (2 * ‖w‖ ^ 2)) * (2 * ‖w‖ ^ 2) := by ring
      _ = 1 - 2 * ⟪x, w⟫_ℝ := div_mul_cancel₀ _ (mul_pos two_pos hw_pos).ne'
  rw [hcancel] at hbad; linarith

/-- **Arbitrarily tight diagonal scaling for `jordanBlockTwo 1`**: for every `ε > 0`, the
invertible diagonal matrix `A = diagonal ![ε, 1]` satisfies
`singleMetricStretching A (jordanBlockTwo 1) ≤ 1 + ε`. -/
theorem exists_isUnit_singleMetricStretching_jordanBlockTwo_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A.det ∧ singleMetricStretching A (jordanBlockTwo 1) ≤ 1 + ε := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![ε, (1 : ℝ)]
  have hA : IsUnit A.det := by
    rw [show A.det = ∏ i : Fin 2, ![ε, (1 : ℝ)] i from det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    exact isUnit_iff_ne_zero.mpr hε.ne'
  have hAinv : A⁻¹ = diagonal ![ε⁻¹, (1 : ℝ)] := Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [hε.ne']
  have hconj :
      A * jordanBlockTwo 1 * A⁻¹ = 1 + ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]] := by
    rw [hAinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, hε.ne']
  refine ⟨A, hA, ?_⟩
  rw [singleMetricStretching_def, hconj]
  have hE_le : ‖Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖ ≤ 1 := by
    refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero,
      norm_zero, sq]
    nlinarith [sq_nonneg ‖x 0‖]
  calc ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖
      ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
          ‖ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖ := norm_add_le _ _
    _ ≤ 1 + ε * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact add_le_add l2_opNorm_one_le (mul_le_mul_of_nonneg_left hE_le hε.le)
    _ = 1 + ε := by ring

/-- The infimum of `singleMetricStretching A (jordanBlockTwo 1)` over all invertible real matrices
`A : Matrix (Fin 2) (Fin 2) ℝ` equals `1`. -/
theorem sInf_singleMetricStretching_jordanBlockTwo_one :
    sInf ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ singleMetricStretching A (jordanBlockTwo 1)) ''
        {A : Matrix (Fin 2) (Fin 2) ℝ | IsUnit A.det}) = 1 := by
  let S : Set ℝ :=
    (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ singleMetricStretching A (jordanBlockTwo 1)) ''
      {A : Matrix (Fin 2) (Fin 2) ℝ | IsUnit A.det}
  have hS_ne : S.Nonempty := ⟨singleMetricStretching 1 (jordanBlockTwo 1), 1, by simp, rfl⟩
  have hS_lb : ∀ r ∈ S, (1 : ℝ) ≤ r := by
    rintro _ ⟨A, hA, rfl⟩; exact (one_lt_singleMetricStretching_jordanBlockTwo_one hA).le
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hS_ne hS_lb)
  obtain ⟨A, hA, hle⟩ := exists_isUnit_singleMetricStretching_jordanBlockTwo_one_le hε
  exact (csInf_le ⟨1, hS_lb⟩ ⟨A, hA, rfl⟩).trans hle

/-- **Strict non-attainment for the defective Jordan block**: no invertible real matrix `A` attains
the infimum `1` of `singleMetricStretching A (jordanBlockTwo 1)`. -/
theorem not_exists_attaining_singleMetricStretching_jordanBlockTwo_one :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit A.det ∧ singleMetricStretching A (jordanBlockTwo 1) =
        sInf ((fun B : Matrix (Fin 2) (Fin 2) ℝ ↦
            singleMetricStretching B (jordanBlockTwo 1)) ''
          {B : Matrix (Fin 2) (Fin 2) ℝ | IsUnit B.det}) := by
  rw [sInf_singleMetricStretching_jordanBlockTwo_one]
  rintro ⟨A, hA, heq⟩
  exact (one_lt_singleMetricStretching_jordanBlockTwo_one hA).ne' heq

/-- Positive and negative witnesses for `Matrix.IsRealDiagonalizable` on `[Nontrivial (Fin 2)]`:
`diagonal ![2, 3]` is real-diagonalizable, while `realModalBlock 0 1` (rotation by `π / 2`, which
is complex-diagonalizable!) and `jordanBlockTwo 1` are not real-diagonalizable. -/
theorem isRealDiagonalizable_witnesses_fin_two :
    Nontrivial (Fin 2) ∧
      IsRealDiagonalizable (diagonal ![(2 : ℝ), 3]) ∧
      ¬ IsRealDiagonalizable (realModalBlock 0 1) ∧
      ¬ IsRealDiagonalizable (jordanBlockTwo 1) := by
  refine ⟨inferInstance, isRealDiagonalizable_diagonal ![(2 : ℝ), 3], ?_,
    not_isRealDiagonalizable_jordanBlockTwo 1⟩
  rintro ⟨V, d, hV, hdiag⟩
  have hFV : realModalBlock 0 1 * V = V * diagonal d := (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
  let v : Fin 2 → ℝ := V *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)
  have heig : realModalBlock 0 1 *ᵥ v = d 0 • v := mulVec_col_eq_smul_of_mul_diagonal hFV 0
  have h0 : v 1 = d 0 * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have h1 : -v 0 = d 0 * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  have hsq : (1 + d 0 ^ 2) * v 0 = 0 := by linear_combination -h1 - d 0 * h0
  have hpos : (0 : ℝ) < 1 + d 0 ^ 2 := by positivity
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos.ne'
  have hv1 : v 1 = 0 := by rw [h0, hv0, mul_zero]
  exact col_ne_zero_of_isUnit_det hV 0 (by ext i; fin_cases i <;> assumption)

/-- Positive and negative witnesses for `Matrix.IsComplexDiagonalizable` on `[Nontrivial (Fin 2)]`:
`(realModalBlock 0 1).map (algebraMap ℝ ℂ)` is complex-diagonalizable (separating real from
complex diagonalizability), whereas `(jordanBlockTwo 1).map (algebraMap ℝ ℂ)` is not. -/
theorem isComplexDiagonalizable_witnesses_fin_two :
    Nontrivial (Fin 2) ∧
      IsComplexDiagonalizable ((realModalBlock 0 1).map (algebraMap ℝ ℂ)) ∧
      ¬ IsComplexDiagonalizable ((jordanBlockTwo 1).map (algebraMap ℝ ℂ)) := by
  refine ⟨inferInstance, ?_, not_isComplexDiagonalizable_jordanBlockTwo 1⟩
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![Complex.I, -Complex.I]]
  have hV : IsUnit V.det := by
    rw [show V.det = -(2 * Complex.I) by simp [V, Matrix.det_fin_two]; ring]
    exact isUnit_iff_ne_zero.mpr (by simp [Complex.I_ne_zero])
  refine ⟨V, ![Complex.I, -Complex.I], hV, (inv_mul_mul_eq_diagonal_iff hV).mpr ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]

end JordanNonAttainmentAndWitnesses

end SimilarityNorm

end Matrix
