module

public import PaperLib.Probability.SpikedSampleCovariance.LowerEdge
public import PaperLib.Probability.SpikedSampleCovariance.SpectralEdge
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

/-!
# Bai–Yin Two-Sided Spectral Edge for Sample Covariance and Design Gram Matrices

This module proves the Bai–Yin (1993) almost-sure upper spectral edge for isotropic sample
covariance matrices `Matrix.sampleCovariance` and combines it with the lower spectral edge
(`PaperLib.Probability.SpikedSampleCovariance.LowerEdge`) and Loewner order spectral bounds to
obtain the almost-sure two-sided spectral band and Rayleigh-quotient bounds for high-dimensional
row-observation design Gram matrices `(d k)⁻¹ • (Z_kᵀ * Z_k)` under standardized fourth-moment
i.i.d. entries.

## Main declarations

- `Matrix.IsHermitian.le_smul_one_of_l2_opNorm_le_real`,
  `Matrix.IsHermitian.smul_one_le_of_le_nthEigenvalue_pred`: Loewner order upper and lower scalar
  bounds from Euclidean operator norm and smallest eigenvalue.
- `ProbabilityTheory.sampleCovariance_l2_opNorm_eventually_le_ae`: almost-sure eventual
  Marchenko–Pastur upper spectral edge `‖Matrix.sampleCovariance Z_k‖ ≤ (1 + √c)² + ε`.
- `ProbabilityTheory.designGramSpectralBand`,
  `ProbabilityTheory.isClosed_designGram_spectralBand`,
  `ProbabilityTheory.measurableSet_designGram_spectralBand`: two-sided design-Gram spectral band
  `{X₀ | α • 1 ≤ X₀ᵀ * X₀ ∧ X₀ᵀ * X₀ ≤ β • 1}`, its closedness, and Borel measurability.
- `ProbabilityTheory.ae_eventually_designGram_spectralBand`,
  `ProbabilityTheory.ae_eventually_designGram_rayleigh_band`: almost-sure eventual two-sided
  Loewner and Rayleigh-quotient spectral band
  `[(max (√δ - 1) 0)² - ε, (√δ + 1)² + ε]` for `X_k = (√(d k))⁻¹ • Z_k` when `d k / n k → δ⁻¹`.
- `ProbabilityTheory.rademacher_designGram_spectralBand_eventually_ae`,
  `ProbabilityTheory.not_designGram_spectralBand_zero_array`: positive Rademacher witness (`δ = 4`,
  band `[1 - ε, 9 + ε]`) and zero-array sharpness counterexample.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator Topology

namespace Matrix

section OrderBounds

/-- If a real Hermitian matrix `A` has Euclidean operator norm at most `μ`, then `A ≤ μ • 1` in
the Loewner order. -/
theorem IsHermitian.le_smul_one_of_l2_opNorm_le_real {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHermitian) {μ : ℝ} (hμ : ‖A‖ ≤ μ) :
    A ≤ μ • (1 : Matrix q q ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (star_trivial μ)).sub hA, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ q := WithLp.toLp 2 v
  let y : EuclideanSpace ℝ q := WithLp.toLp 2 (A *ᵥ v)
  have hinner : v ⬝ᵥ (A *ᵥ v) = @inner ℝ (EuclideanSpace ℝ q) _ x y := by
    simp [x, y, PiLp.inner_apply, dotProduct, mul_comm]
  have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq x]
    simp [x, dotProduct, sq]
  have hcs : v ⬝ᵥ (A *ᵥ v) ≤ ‖A‖ * (v ⬝ᵥ v) := by
    calc v ⬝ᵥ (A *ᵥ v) = @inner ℝ (EuclideanSpace ℝ q) _ x y := hinner
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by
        gcongr
        simpa [x, y] using A.l2_opNorm_mulVec x
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
      _ = ‖A‖ * (v ⬝ᵥ v) := by rw [hnorm_sq]
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hle : v ⬝ᵥ (A *ᵥ v) ≤ μ * (v ⬝ᵥ v) :=
    hcs.trans (mul_le_mul_of_nonneg_right hμ hv_nn)
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] using hle

/-- If `α` is at most the smallest eigenvalue `hA.nthEigenvalue (Fintype.card q - 1)` of a real
Hermitian matrix `A`, then `α • 1 ≤ A` in the Loewner order (including when `q` is empty). -/
theorem IsHermitian.smul_one_le_of_le_nthEigenvalue_pred {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHermitian) {α : ℝ}
    (hα : α ≤ hA.nthEigenvalue (Fintype.card q - 1)) :
    α • (1 : Matrix q q ℝ) ≤ A := by
  rw [Matrix.le_iff]
  set U : Matrix q q ℝ := (hA.eigenvectorUnitary : Matrix q q ℝ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hA_spec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.comp_id] using hA.spectral_theorem
  have hspec : A - α • (1 : Matrix q q ℝ) =
      U * Matrix.diagonal (fun i : q ↦ hA.eigenvalues i - α) * Uᴴ := by
    conv_lhs => rw [hA_spec]
    have hdiag : Matrix.diagonal (fun i : q ↦ hA.eigenvalues i - α) =
        Matrix.diagonal hA.eigenvalues - α • (1 : Matrix q q ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU1]
  rw [hspec]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same U
  have : Nonempty q := ⟨i⟩
  have hpred_lt : Fintype.card q - 1 < Fintype.card q := Nat.sub_lt Fintype.card_pos zero_lt_one
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card q))
  have heq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := rfl
  have hmin : hA.nthEigenvalue (Fintype.card q - 1) =
      hA.eigenvalues₀ ⟨Fintype.card q - 1, hpred_lt⟩ :=
    hA.nthEigenvalue_of_lt hpred_lt
  have hanti : hA.eigenvalues₀ ⟨Fintype.card q - 1, hpred_lt⟩ ≤ hA.eigenvalues₀ (e.symm i) :=
    hA.eigenvalues₀_antitone (by
      change (e.symm i).val ≤ Fintype.card q - 1
      have hlt := (e.symm i).isLt
      omega)
  linarith

private lemma mul_dotProduct_le_dotProduct_mulVec_of_smul_one_le {q : Type*} [Fintype q]
    [DecidableEq q] {A : Matrix q q ℝ} {α : ℝ} (h : α • (1 : Matrix q q ℝ) ≤ A) (v : q → ℝ) :
    α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hnn := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] using hnn

private lemma dotProduct_mulVec_le_mul_dotProduct_of_le_smul_one {q : Type*} [Fintype q]
    [DecidableEq q] {A : Matrix q q ℝ} {μ : ℝ} (h : A ≤ μ • (1 : Matrix q q ℝ)) (v : q → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ μ * (v ⬝ᵥ v) := by
  have hnn := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] using hnn

end OrderBounds

end Matrix

namespace ProbabilityTheory

section SampleCovarianceUpperEdge

private lemma spectralMeasure_one_dirac_one (m : ℕ) [Nonempty (Fin m)] :
    (1 : Matrix (Fin m) (Fin m) ℝ).spectralMeasure Matrix.PosSemidef.one.isHermitian =
      ⟨Measure.dirac 1, inferInstance⟩ := by
  set hH : (1 : Matrix (Fin m) (Fin m) ℝ).IsHermitian := Matrix.PosSemidef.one.isHermitian
  have heig : ∀ i : Fin m, hH.eigenvalues i = 1 := fun i ↦ by
    have hmul := hH.mulVec_eigenvectorBasis i
    rw [Matrix.one_mulVec] at hmul
    have hne : ⇑(hH.eigenvectorBasis i) ≠ (0 : Fin m → ℝ) := fun h0 ↦
      hH.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    exact (smul_left_injective ℝ hne (by simpa using hmul)).symm
  ext s hs
  simp only [ProbabilityMeasure.coe_mk]
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : ((m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ (Fintype.card_pos (α := Fin m)).ne')
  rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]

private lemma l2_opNorm_one_eq_one (m : ℕ) [Nonempty (Fin m)] :
    ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp) ?_
  simp only [Pi.norm_def]
  have h1 : (1 : ℝ≥0) ≤ Finset.univ.sup (fun _ : Fin m ↦ ‖(1 : ℝ)‖₊) := by simp
  exact_mod_cast h1

private lemma anisotropicSampleCovariance_one {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.anisotropicSampleCovariance (1 : Matrix (Fin p) (Fin p) ℝ) Z =
      Matrix.sampleCovariance Z := by
  rw [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

/-- **Bai–Yin Almost-Sure Upper Spectral Edge for Isotropic Sample Covariance Matrices**:
under a Marchenko–Pastur schedule `p k / n k → c > 0` with strictly increasing sample sizes
`StrictMono n` and a standardized fourth-moment i.i.d. array `X` with bound `M₄ > 0`, for every
`ε > 0` almost surely eventually `‖Matrix.sampleCovariance (nestedMatrixSlice X (p k) (n k) ω)‖ ≤
marchenkoPasturUpperEdge c + ε`. -/
theorem sampleCovariance_l2_opNorm_eventually_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ‖Matrix.sampleCovariance (nestedMatrixSlice X (p k) (n k) ω)‖ ≤
        marchenkoPasturUpperEdge c + ε := by
  have : ∀ k, Nonempty (Fin (p k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)
  have : ∀ k, Nonempty (Fin (n k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.sampleSize_pos k)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (marchenkoPasturUpperEdge c) hε)
  set B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ := fun _ ↦ 1
  have hB_psd : ∀ k, (B k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hH : IsCompactNonnegProbMeasure (Measure.dirac (1 : ℝ)) :=
    isCompactNonnegProbMeasure_dirac_one
  have hB_norm_lim :
      Tendsto (fun k ↦ ‖B k‖) atTop (𝓝 (upperSupportEdge (Measure.dirac (1 : ℝ)))) := by
    have h1 : (fun k ↦ ‖B k‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ l2_opNorm_one_eq_one (p k)
    rw [h1, upperSupportEdge_dirac]
    exact tendsto_const_nhds
  have hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun k ↦ (l2_opNorm_one_eq_one (p k)).le
  have hB_spec :
      Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian) atTop
        (𝓝 (⟨Measure.dirac 1, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)) := by
    have h1 : ∀ k, (B k).spectralMeasure (hB_psd k).isHermitian =
        ⟨Measure.dirac 1, inferInstance⟩ := fun k ↦ spectralMeasure_one_dirac_one (p k)
    simp_rw [h1]
    exact tendsto_const_nhds
  have hbulk : generalizedMPBulkEdge c (Measure.dirac (1 : ℝ)) = marchenkoPasturUpperEdge c := by
    rw [generalizedMPBulkEdge_dirac hS.aspectRatio_pos.le zero_le_one, one_mul]
  have hupper_tr := ae_upper_stdTrunc hS hn_mono hM₄ hB_psd hH hB_norm_lim hB_spec hX
  have hupper := ae_upper_of_ae_upper_stdTrunc hS hn_mono hM₄ hB_psd zero_le_one hB_norm hX
    hupper_tr q (hbulk ▸ hq_gt)
  filter_upwards [hupper] with ω hω
  filter_upwards [hω] with k hk
  set Zk := nestedMatrixSlice X (p k) (n k) ω
  have hnorm_eq : ‖Matrix.sampleCovariance Zk‖ =
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) Zk).nthEigenvalue 0 := by
    rw [(Matrix.posSemidef_sampleCovariance Zk).l2_opNorm_eq_nthEigenvalue_zero]
    have hchar : (Matrix.sampleCovariance Zk).charpoly =
        (Matrix.anisotropicSampleCovariance (B k) Zk).charpoly :=
      congrArg Matrix.charpoly (anisotropicSampleCovariance_one Zk).symm
    exact (Matrix.IsHermitian.nthEigenvalue_eq_of_charpoly_eq _ _ hchar 0).trans
      (Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hB_psd k) Zk 0)
  rw [hnorm_eq]
  exact (hk.trans hq_lt).le

end SampleCovarianceUpperEdge

section DesignGramSpectralBand

/-- The set of real `m × n` design matrices `X₀` whose Gram matrix `X₀ᵀ * X₀` lies in the Loewner
spectral band `[α • 1, β • 1]`. -/
def designGramSpectralBand (m n : Type*) [Fintype m] [DecidableEq n]
    (α β : ℝ) : Set (Matrix m n ℝ) :=
  {X₀ | α • (1 : Matrix n n ℝ) ≤ X₀ᵀ * X₀ ∧ X₀ᵀ * X₀ ≤ β • (1 : Matrix n n ℝ)}

/-- Definitional expansion of `designGramSpectralBand`. -/
theorem designGramSpectralBand_def (m n : Type*) [Fintype m] [DecidableEq n]
    (α β : ℝ) :
    designGramSpectralBand m n α β =
      {X₀ : Matrix m n ℝ | α • (1 : Matrix n n ℝ) ≤ X₀ᵀ * X₀ ∧
        X₀ᵀ * X₀ ≤ β • (1 : Matrix n n ℝ)} := by rfl

/-- Membership characterization for `designGramSpectralBand`. -/
@[simp, grind =]
theorem mem_designGramSpectralBand_iff {m n : Type*} [Fintype m] [DecidableEq n]
    {α β : ℝ} {X₀ : Matrix m n ℝ} :
    X₀ ∈ designGramSpectralBand m n α β ↔
      α • (1 : Matrix n n ℝ) ≤ X₀ᵀ * X₀ ∧ X₀ᵀ * X₀ ≤ β • (1 : Matrix n n ℝ) := by rfl

/-- The spectral band `designGramSpectralBand m n α β` is closed in `Matrix m n ℝ`. -/
theorem isClosed_designGram_spectralBand (m n : Type*) [Fintype m] [DecidableEq n]
    (α β : ℝ) : IsClosed (designGramSpectralBand m n α β) := by
  have hgram_cont : Continuous (fun X₀ : Matrix m n ℝ ↦ X₀ᵀ * X₀) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have hset : designGramSpectralBand m n α β =
      (fun X₀ : Matrix m n ℝ ↦ X₀ᵀ * X₀) ⁻¹'
        Set.Icc (α • (1 : Matrix n n ℝ)) (β • (1 : Matrix n n ℝ)) := by
    ext X₀
    simp [Set.mem_Icc]
  rw [hset]
  exact isClosed_Icc.preimage hgram_cont

/-- The spectral band `designGramSpectralBand m n α β` is Borel measurable in `Matrix m n ℝ`. -/
theorem measurableSet_designGram_spectralBand (m n : Type*) [Fintype m] [Countable n]
    [DecidableEq n] (α β : ℝ) : MeasurableSet (designGramSpectralBand m n α β) :=
  (isClosed_designGram_spectralBand m n α β).measurableSet

private lemma delta_mul_marchenkoPasturUpperEdge_inv {δ : ℝ} (hδ : 0 < δ) :
    δ * marchenkoPasturUpperEdge δ⁻¹ = (Real.sqrt δ + 1) ^ 2 := by
  rw [marchenkoPasturUpperEdge_def, Real.sqrt_inv]
  have hsq : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  calc δ * (1 + (Real.sqrt δ)⁻¹) ^ 2
      = (Real.sqrt δ) ^ 2 * (1 + (Real.sqrt δ)⁻¹) ^ 2 := by rw [Real.sq_sqrt hδ.le]
    _ = (Real.sqrt δ * (1 + (Real.sqrt δ)⁻¹)) ^ 2 := by rw [mul_pow]
    _ = (Real.sqrt δ + 1) ^ 2 := by
        congr 1; rw [mul_add, mul_one, mul_inv_cancel₀ hsq]

private lemma delta_mul_marchenkoPasturLowerEdge_inv {δ : ℝ} (hδ : 0 < δ) :
    δ * marchenkoPasturLowerEdge δ⁻¹ = (Real.sqrt δ - 1) ^ 2 := by
  rw [marchenkoPasturLowerEdge_def, Real.sqrt_inv]
  have hsq : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  calc δ * (1 - (Real.sqrt δ)⁻¹) ^ 2
      = (Real.sqrt δ) ^ 2 * (1 - (Real.sqrt δ)⁻¹) ^ 2 := by rw [Real.sq_sqrt hδ.le]
    _ = (Real.sqrt δ * (1 - (Real.sqrt δ)⁻¹)) ^ 2 := by rw [mul_pow]
    _ = (Real.sqrt δ - 1) ^ 2 := by
        congr 1; rw [mul_sub, mul_one, mul_inv_cancel₀ hsq]

/-- **Bai–Yin Almost-Sure Two-Sided Design Gram Spectral Band**:
for an `n k × d k` row-observation design matrix
`X_k(ω) = (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω` under a schedule
`d k / n k → δ⁻¹` (`0 < δ`, `StrictMono n`) and standardized fourth-moment i.i.d. array `Z`, for
every `ε > 0` almost surely eventually
`((max (√δ - 1) 0)² - ε) • 1 ≤ X_k(ω)ᵀ * X_k(ω) ≤ ((√δ + 1)² + ε) • 1`. -/
theorem ae_eventually_designGram_spectralBand
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {δ M₄ : ℝ} (hδ : 0 < δ)
    (hS : IsMarchenkoPasturSchedule d n δ⁻¹) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω
      (((max (Real.sqrt δ - 1) 0) ^ 2 - ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤
          Xkᵀ * Xk) ∧
        (Xkᵀ * Xk ≤
          ((Real.sqrt δ + 1) ^ 2 + ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)) := by
  have : ∀ k, Nonempty (Fin (d k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)
  have hr_lim : Tendsto (fun k ↦ (n k : ℝ) / (d k : ℝ)) atTop (𝓝 δ) := by
    have hinv := (hS.tendsto_aspectRatio).inv₀ (inv_ne_zero hδ.ne')
    rw [inv_inv] at hinv
    refine hinv.congr fun k ↦ ?_
    rw [inv_div]
  have hgram_eq (ω : Ω) (k : ℕ) :
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω
      Xkᵀ * Xk = ((n k : ℝ) / (d k : ℝ)) •
        Matrix.sampleCovariance (nestedMatrixSlice (fun ω' q ↦ Z ω' q.swap) (d k) (n k) ω) := by
    intro Xk
    set Zk := nestedMatrixSlice Z (n k) (d k) ω
    have hslice : nestedMatrixSlice (fun ω' q ↦ Z ω' q.swap) (d k) (n k) ω = Zkᵀ := by
      ext i j; simp [Zk, nestedMatrixSlice_apply]
    have hXk : Xkᵀ * Xk = (d k : ℝ)⁻¹ • (Zkᵀ * Zk) := by
      dsimp only [Xk]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
    rw [hXk, hslice, Matrix.sampleCovariance_transpose, smul_smul, one_div]
    congr 1
    field_simp [hn_ne]
  have hae_upper : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω
      Xkᵀ * Xk ≤ ((Real.sqrt δ + 1) ^ 2 + ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := by
    set U : ℝ := marchenkoPasturUpperEdge δ⁻¹
    have hU_nn : 0 ≤ U := (marchenkoPasturUpperEdge_pos δ⁻¹).le
    set ε₁ : ℝ := min 1 (ε / (δ + U + 1))
    have hden_pos : 0 < δ + U + 1 := by positivity
    have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hε hden_pos)
    have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
    have hε₁_mul : ε₁ * (δ + U + 1) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
        (div_mul_cancel₀ ε hden_pos.ne')
    have hup_sc := sampleCovariance_l2_opNorm_eventually_le_ae hS hn_mono hM₄ hZ.prodSwap hε₁_pos
    have hr_ev : ∀ᶠ k in atTop, (n k : ℝ) / (d k : ℝ) ≤ δ + ε₁ :=
      (hr_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right δ hε₁_pos))).mono fun _ h ↦ h.le
    filter_upwards [hup_sc] with ω hω
    filter_upwards [hω, hr_ev] with k hk_sc hk_r
    intro Xk
    have hXk_psd : (Xkᵀ * Xk).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self Xk
    refine hXk_psd.isHermitian.le_smul_one_of_l2_opNorm_le_real ?_
    rw [hgram_eq ω k, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hprod : ((n k : ℝ) / (d k : ℝ)) *
        ‖Matrix.sampleCovariance (nestedMatrixSlice (fun ω' q ↦ Z ω' q.swap) (d k) (n k) ω)‖ ≤
        (δ + ε₁) * (U + ε₁) :=
      mul_le_mul hk_r hk_sc (norm_nonneg _) (by positivity)
    have hexpand : (δ + ε₁) * (U + ε₁) = δ * U + ε₁ * (δ + U + ε₁) := by ring
    have hbound : δ * U + ε₁ * (δ + U + ε₁) ≤ (Real.sqrt δ + 1) ^ 2 + ε := by
      rw [show δ * U = (Real.sqrt δ + 1) ^ 2 from delta_mul_marchenkoPasturUpperEdge_inv hδ]
      linarith [mul_le_mul_of_nonneg_left (by linarith : δ + U + ε₁ ≤ δ + U + 1) hε₁_pos.le]
    exact hprod.trans (hexpand ▸ hbound)
  have hae_lower : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω
      ((max (Real.sqrt δ - 1) 0) ^ 2 - ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤
        Xkᵀ * Xk := by
    by_cases hδ_gt : 1 < δ
    · have hsq_gt1 : 1 < Real.sqrt δ := by rw [Real.lt_sqrt zero_le_one]; linarith
      have hmax_eq : max (Real.sqrt δ - 1) 0 = Real.sqrt δ - 1 :=
        max_eq_left (sub_nonneg.mpr hsq_gt1.le)
      have hc_le1 : δ⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hδ_gt).le
      have hlo_ae := designGram_smallestEigenvalue_tendsto_ae hS hc_le1 hn_mono hM₄ hZ
      filter_upwards [hlo_ae] with ω hω
      have hmul_lim : Tendsto (fun k ↦ ((n k : ℝ) / (d k : ℝ)) *
          ((Matrix.posSemidef_conjTranspose_mul_self (nestedMatrixSlice Z (n k) (d k) ω)).smul
            (show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity)).isHermitian.nthEigenvalue (d k - 1))
          atTop (𝓝 ((Real.sqrt δ - 1) ^ 2)) := by
        simpa only [delta_mul_marchenkoPasturLowerEdge_inv hδ] using hr_lim.mul hω
      have hev := hmul_lim.eventually
        (Ici_mem_nhds (sub_lt_self ((Real.sqrt δ - 1) ^ 2) hε))
      filter_upwards [hev] with k hk
      intro Xk
      rw [hmax_eq]
      set Zk := nestedMatrixSlice Z (n k) (d k) ω
      set Gk := (1 / (n k : ℝ)) • (Zkᴴ * Zk)
      have hGk_psd : Gk.PosSemidef :=
        (Matrix.posSemidef_conjTranspose_mul_self Zk).smul (by positivity)
      have hGk_le := hGk_psd.isHermitian.smul_one_le_of_le_nthEigenvalue_pred le_rfl
      rw [Fintype.card_fin] at hGk_le
      set αk := hGk_psd.isHermitian.nthEigenvalue (d k - 1)
      have hXk_eq : Xkᵀ * Xk = ((n k : ℝ) / (d k : ℝ)) • Gk := by
        rw [hgram_eq ω k]
        dsimp only [Gk]
        have hslice : nestedMatrixSlice (fun ω' q ↦ Z ω' q.swap) (d k) (n k) ω = Zkᵀ := by
          ext i j; simp [Zk, nestedMatrixSlice_apply]
        rw [hslice, Matrix.sampleCovariance_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hr_nn : 0 ≤ (n k : ℝ) / (d k : ℝ) := by positivity
      have hscaled : (((n k : ℝ) / (d k : ℝ)) * αk) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤
          Xkᵀ * Xk := by
        rw [Matrix.le_iff, hXk_eq]
        have hdiff := (Matrix.le_iff.mp hGk_le).smul hr_nn
        simpa [smul_sub, smul_smul] using hdiff
      have hscalar : ((Real.sqrt δ - 1) ^ 2 - ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤
          (((n k : ℝ) / (d k : ℝ)) * αk) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hk)
      exact hscalar.trans hscaled
    · have hδ_le1 : δ ≤ 1 := not_lt.mp hδ_gt
      have hsq_le1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ_le1
      have hmax_eq : max (Real.sqrt δ - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr hsq_le1)
      refine ae_of_all _ fun ω ↦ Eventually.of_forall fun k ↦ ?_
      intro Xk
      rw [hmax_eq, zero_pow two_ne_zero, zero_sub]
      have hneg_le0 : (-ε) • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤ 0 := by
        rw [Matrix.le_iff, zero_sub, neg_smul, neg_neg]
        exact Matrix.PosSemidef.one.smul hε.le
      have hXk_nn : (0 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤ Xkᵀ * Xk := by
        rw [Matrix.nonneg_iff_posSemidef]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self Xk
      exact hneg_le0.trans hXk_nn
  filter_upwards [hae_lower, hae_upper] with ω hlo hup
  filter_upwards [hlo, hup] with k hk_lo hk_up
  exact ⟨hk_lo, hk_up⟩

/-- **Rayleigh-Quotient Form of the Two-Sided Design Gram Spectral Band**:
under the hypotheses of `ae_eventually_designGram_spectralBand`, almost surely eventually for every
vector `v : Fin (d k) → ℝ`,
`((max (√δ - 1) 0)² - ε) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X_kᵀ * X_k) *ᵥ v) ≤ ((√δ + 1)² + ε) * (v ⬝ᵥ v)`. -/
theorem ae_eventually_designGram_rayleigh_band
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {δ M₄ : ℝ} (hδ : 0 < δ)
    (hS : IsMarchenkoPasturSchedule d n δ⁻¹) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {Z : Ω → ℕ × ℕ → ℝ} (hZ : IsStandardizedFourthMomentIIDArray Z P M₄)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z (n k) (d k) ω
      ∀ v : Fin (d k) → ℝ,
        ((max (Real.sqrt δ - 1) 0) ^ 2 - ε) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xkᵀ * Xk) *ᵥ v) ∧
          v ⬝ᵥ ((Xkᵀ * Xk) *ᵥ v) ≤ ((Real.sqrt δ + 1) ^ 2 + ε) * (v ⬝ᵥ v) := by
  filter_upwards [ae_eventually_designGram_spectralBand hδ hS hn_mono hM₄ hZ hε] with ω hω
  refine hω.mono fun k hk v ↦ ?_
  exact ⟨Matrix.mul_dotProduct_le_dotProduct_mulVec_of_smul_one_le hk.1 v,
    Matrix.dotProduct_mulVec_le_mul_dotProduct_of_le_smul_one hk.2 v⟩

end DesignGramSpectralBand

section Witnesses

/-- **Concrete Rademacher Design-Gram Spectral Band Witness (`δ = 4`, band `[1 - ε, 9 + ε]`)**:
for `d k = k + 1`, `n k = 4 * (k + 1)` (`d k / n k = 1 / 4 = 4⁻¹`) on `rademacherNestedArray`,
almost surely eventually `((1 - ε) • 1 ≤ X_kᵀ * X_k ∧ X_kᵀ * X_k ≤ (9 + ε) • 1)`. -/
theorem rademacher_designGram_spectralBand_eventually_ae {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂rademacherArrayMeasure, ∀ᶠ k in atTop,
      let Xk : Matrix (Fin (4 * (k + 1))) (Fin (k + 1)) ℝ :=
        (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ •
          nestedMatrixSlice rademacherNestedArray (4 * (k + 1)) (k + 1) ω
      ((1 - ε) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) ≤ Xkᵀ * Xk) ∧
        (Xkᵀ * Xk ≤ (9 + ε) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) := by
  have hS : IsMarchenkoPasturSchedule (fun k ↦ k + 1) (fun k ↦ 4 * (k + 1)) (4 : ℝ)⁻¹ := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega,
      (tendsto_add_atTop_nat 1).const_mul_atTop' (by omega), by norm_num, ?_⟩
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk]
  have hn_mono : StrictMono (fun k ↦ 4 * (k + 1)) := fun _ _ hab ↦
    Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hab 1) (by omega)
  have hband := ae_eventually_designGram_spectralBand (δ := 4) (by norm_num) hS hn_mono
    zero_lt_one isStandardizedFourthMomentIIDArray_rademacherNestedArray hε
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hlo : (max (Real.sqrt 4 - 1) 0) ^ 2 - ε = 1 - ε := by
    rw [hsqrt4]; norm_num
  have hhi : (Real.sqrt 4 + 1) ^ 2 + ε = 9 + ε := by
    rw [hsqrt4]; norm_num
  simpa only [hlo, hhi] using hband

/-- **Sharpness Counterexample (failure of the design-Gram lower edge without unit variance)**:
for `δ > 1` and `ε < (√δ - 1)²`, the identically zero array `Z₀ = 0` fails
`IsStandardizedFourthMomentIIDArray` and violates the lower spectral-band inequality
`((max (√δ - 1) 0)² - ε) • 1 ≤ X_kᵀ * X_k` deterministically at every index `k` and almost surely
eventually under any probability measure `P`. -/
theorem not_designGram_spectralBand_zero_array
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ → ℕ} {δ M₄ : ℝ} (hδ : 1 < δ) (hS : IsMarchenkoPasturSchedule d n δ⁻¹)
    {ε : ℝ} (hε : ε < (Real.sqrt δ - 1) ^ 2) :
    let Z₀ : Ω → ℕ × ℕ → ℝ := fun _ _ ↦ 0
    ¬ IsStandardizedFourthMomentIIDArray Z₀ P M₄ ∧
      (∀ (ω : Ω) (k : ℕ),
        let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
          (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z₀ (n k) (d k) ω
        ¬ (((max (Real.sqrt δ - 1) 0) ^ 2 - ε) •
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤ Xkᵀ * Xk)) ∧
      ¬ (∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
          (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z₀ (n k) (d k) ω
        (((max (Real.sqrt δ - 1) 0) ^ 2 - ε) •
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤ Xkᵀ * Xk) ∧
          (Xkᵀ * Xk ≤ ((Real.sqrt δ + 1) ^ 2 + ε) •
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ))) := by
  intro Z₀
  have hsq_gt1 : 1 < Real.sqrt δ := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hmax : max (Real.sqrt δ - 1) 0 = Real.sqrt δ - 1 := max_eq_left (sub_nonneg.mpr hsq_gt1.le)
  have hα_pos : 0 < (max (Real.sqrt δ - 1) 0) ^ 2 - ε := by
    rw [hmax]; linarith
  have hpt : ∀ (ω : Ω) (k : ℕ),
      let Xk : Matrix (Fin (n k)) (Fin (d k)) ℝ :=
        (Real.sqrt (d k : ℝ))⁻¹ • nestedMatrixSlice Z₀ (n k) (d k) ω
      ¬ (((max (Real.sqrt δ - 1) 0) ^ 2 - ε) •
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) ≤ Xkᵀ * Xk) := by
    intro ω k Xk hle
    have hXk0 : Xk = 0 := by
      ext i j; simp [Xk, Z₀, nestedMatrixSlice_apply]
    rw [hXk0, Matrix.transpose_zero, Matrix.zero_mul] at hle
    have hpsd : (-(((max (Real.sqrt δ - 1) 0) ^ 2 - ε) •
        (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ))).PosSemidef := by
      simpa only [Matrix.le_iff, zero_sub] using hle
    have i₀ : Fin (d k) := ⟨0, hS.featureDim_pos k⟩
    have hdiag := hpsd.diag_nonneg (i := i₀)
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hdiag
    linarith
  refine ⟨not_isStandardizedFourthMomentIIDArray_zero P M₄, hpt, fun hae ↦ ?_⟩
  have hfalse : ∀ᵐ _ : Ω ∂P, False := by
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := hω.exists
    exact hpt ω k hk.1
  exact absurd (ae_iff.mp hfalse) (by simp)

end Witnesses

end ProbabilityTheory
