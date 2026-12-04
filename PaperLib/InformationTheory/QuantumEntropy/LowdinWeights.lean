module

public import PaperLib.Analysis.InnerProductSpace.LowdinOrthogonalization
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Density-Matrix Löwdin Weights, Pure-State Weights, Participation Ratio, and Base-2 Entropy

This module develops Löwdin's symmetric-orthogonalization transform for positive semidefinite
matrices and density matrices, the associated Löwdin probability weights for general states and
pure-state superpositions in non-orthogonal frames, and the quantitative localization and
information measures given by inverse participation ratio (IPR), participation ratio (PR), and
base-2 Shannon entropy.

## Main declarations

* `Matrix.lowdinTransform`, `Matrix.lowdinWeights`, `Matrix.lowdinWeightsPMF` (with `_def`,
  `_apply`, `posSemidef_cfc_sqrt_mul_mul`, `re_trace_cfc_sqrt_mul_pos`,
  `isDensityMatrix_lowdinTransform`, `lowdinWeights_nonneg`, `sum_lowdinWeights_eq_one`,
  `lowdinWeights_one_left`, `lowdinWeights_smul_right`, `lowdinWeights_submatrix_equiv`).
* `InnerProductSpace.pureLowdinWeights` (with `_def`, `_apply`, `_nonneg`,
  `pureLowdinWeights_eq_norm_sq_inner_lowdinSymm`, `sum_pureLowdinWeights_eq_norm_sq`,
  `sum_pureLowdinWeights_eq_one`, `lowdinWeights_vecMulVec_eq_pureLowdinWeights`,
  `isDensityMatrix_lowdinTransform_gram_vecMulVec`, `pureLowdinWeights_map_linearIsometry`,
  `pureLowdinWeights_eq_of_gram_eq`, `pureLowdinWeights_comp_equiv`).
* `InformationTheory.inverseParticipationRatio`, `InformationTheory.participationRatio`,
  `InformationTheory.shannonEntropyBaseTwo` (with `_def`, nonnegativity, reciprocal identity,
  uniformity and concentration sharp bounds, and `PMF` base-2 entropy bridge).
* Non-vacuity and strict bounds witness on `Fin 2`: `InformationTheory.lowdinWitnessUnitFamily`,
  `InformationTheory.lowdinWitnessOverlap`, `InformationTheory.lowdinWitnessPureCoeff`,
  `InformationTheory.lowdinWitnessDensity`, and the strict witness inequalities.
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace Matrix

section LowdinTransformCFC

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- For positive semidefinite matrices `O` and `R`, `CFC.sqrt O * R * CFC.sqrt O` is positive
semidefinite. -/
theorem posSemidef_cfc_sqrt_mul_mul (O R : Matrix ι ι 𝕜)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint]
    [NonnegSpectrumClass ℝ (Matrix ι ι 𝕜)] (_hO : O.PosSemidef) (hR : R.PosSemidef) :
    (CFC.sqrt O * R * CFC.sqrt O).PosSemidef := by
  have hS : (CFC.sqrt O).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg O)).isHermitian
  simpa only [hS.eq] using hR.mul_mul_conjTranspose_same (CFC.sqrt O)

/-- If `O` is positive definite and `R` is nonzero and positive semidefinite, then
`RCLike.re (CFC.sqrt O * R * CFC.sqrt O).trace` is strictly positive. -/
theorem re_trace_cfc_sqrt_mul_pos (O R : Matrix ι ι 𝕜)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint]
    [NonnegSpectrumClass ℝ (Matrix ι ι 𝕜)]
    (hO : O.PosDef) (hR : R.PosSemidef) (hRne : R ≠ 0) :
    0 < RCLike.re (CFC.sqrt O * R * CFC.sqrt O).trace := by
  classical
  have hpsd : (CFC.sqrt O * R * CFC.sqrt O).PosSemidef :=
    posSemidef_cfc_sqrt_mul_mul O R hO.posSemidef hR
  have hmul : CFC.sqrt O * CFC.sqrt O = O :=
    CFC.sqrt_mul_sqrt_self O hO.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt O) := by
    have hsq : IsUnit (CFC.sqrt O * CFC.sqrt O) := by
      rw [hmul]
      exact hO.isUnit
    exact isUnit_of_mul_isUnit_left hsq
  have hne : CFC.sqrt O * R * CFC.sqrt O ≠ 0 := fun hzero ↦ hRne <| by
    have h1 : CFC.sqrt O * R = 0 := hunit.mul_left_eq_zero.mp hzero
    exact hunit.mul_right_eq_zero.mp h1
  exact hpsd.re_trace_pos_of_ne_zero hne

end LowdinTransformCFC

section LowdinTransform

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The normalized Löwdin density-matrix transform
`ρ̃ = (re Tr(O^{1/2} R O^{1/2}))⁻¹ • (O^{1/2} R O^{1/2})` associated to an overlap matrix `O`
and state operator `R`. -/
noncomputable def lowdinTransform (O R : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (RCLike.re (CFC.sqrt O * R * CFC.sqrt O).trace)⁻¹ • (CFC.sqrt O * R * CFC.sqrt O)

/-- Definitional equation for `Matrix.lowdinTransform`. -/
theorem lowdinTransform_def (O R : Matrix ι ι 𝕜) :
    lowdinTransform O R =
      (RCLike.re (CFC.sqrt O * R * CFC.sqrt O).trace)⁻¹ • (CFC.sqrt O * R * CFC.sqrt O) := by
  rfl

/-- The diagonal Löwdin probability weights `p_k = re((lowdinTransform O R)_{k k})` of a state
operator `R` with respect to an overlap matrix `O`. -/
noncomputable def lowdinWeights (O R : Matrix ι ι 𝕜) (k : ι) : ℝ :=
  RCLike.re (lowdinTransform O R k k)

/-- Functional definitional equation for `Matrix.lowdinWeights`. -/
theorem lowdinWeights_def (O R : Matrix ι ι 𝕜) :
    lowdinWeights O R = fun k ↦ RCLike.re (lowdinTransform O R k k) := by
  rfl

/-- Pointwise evaluation formula for `Matrix.lowdinWeights`. -/
@[simp, grind =]
theorem lowdinWeights_apply (O R : Matrix ι ι 𝕜) (k : ι) :
    lowdinWeights O R k = RCLike.re (lowdinTransform O R k k) := by
  rfl

/-- If `O` is positive definite and `R` is nonzero and positive semidefinite, then
`lowdinTransform O R` is a density matrix. -/
theorem isDensityMatrix_lowdinTransform {O R : Matrix ι ι 𝕜} (hO : O.PosDef) (hR : R.PosSemidef)
    (hRne : R ≠ 0) : (lowdinTransform O R).IsDensityMatrix := by
  let M : Matrix ι ι 𝕜 := CFC.sqrt O * R * CFC.sqrt O
  have hM : M.PosSemidef := posSemidef_cfc_sqrt_mul_mul O R hO.posSemidef hR
  have htr_pos : 0 < RCLike.re M.trace := re_trace_cfc_sqrt_mul_pos O R hO hR hRne
  have htr_eq : M.trace = (RCLike.re M.trace : 𝕜) := by
    rw [hM.1.trace_eq_sum_eigenvalues, map_sum, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
  rw [lowdinTransform_def, isDensityMatrix_iff]
  refine ⟨hM.smul (inv_pos.mpr htr_pos).le, ?_⟩
  change ((RCLike.re M.trace)⁻¹ • M).trace = 1
  rw [trace_smul, RCLike.real_smul_eq_coe_mul]
  nth_rw 2 [htr_eq]
  rw [← RCLike.ofReal_mul, inv_mul_cancel₀ htr_pos.ne', RCLike.ofReal_one]

/-- For positive semidefinite `O` and `R`, every Löwdin weight `lowdinWeights O R k` is
nonnegative. -/
theorem lowdinWeights_nonneg {O R : Matrix ι ι 𝕜} (hO : O.PosSemidef) (hR : R.PosSemidef)
    (k : ι) : 0 ≤ lowdinWeights O R k := by
  let M : Matrix ι ι 𝕜 := CFC.sqrt O * R * CFC.sqrt O
  have hM : M.PosSemidef := posSemidef_cfc_sqrt_mul_mul O R hO hR
  have htr_nn : 0 ≤ RCLike.re M.trace := by
    rw [hM.1.trace_eq_sum_eigenvalues, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa only [RCLike.ofReal_re] using hM.eigenvalues_nonneg i
  have hT : ((RCLike.re M.trace)⁻¹ • M).PosSemidef := hM.smul (inv_nonneg.mpr htr_nn)
  rw [lowdinWeights_apply, lowdinTransform_def]
  exact RCLike.nonneg_iff.mp (hT.diag_nonneg (i := k)) |>.1

/-- If `O` is positive definite and `R` is nonzero and positive semidefinite, the Löwdin weights
sum to `1`. -/
theorem sum_lowdinWeights_eq_one {O R : Matrix ι ι 𝕜} (hO : O.PosDef) (hR : R.PosSemidef)
    (hRne : R ≠ 0) : ∑ k, lowdinWeights O R k = 1 := by
  have hd : (lowdinTransform O R).IsDensityMatrix := isDensityMatrix_lowdinTransform hO hR hRne
  have hre : RCLike.re (lowdinTransform O R).trace = 1 := hd.re_trace
  simpa only [lowdinWeights_apply, Matrix.trace, Matrix.diag_apply, map_sum] using hre

/-- When the overlap matrix is the identity `1`, the Löwdin weights of a density matrix `R` are
its diagonal real parts `RCLike.re (R k k)`. -/
theorem lowdinWeights_one_left {R : Matrix ι ι 𝕜} (hR : R.IsDensityMatrix) (k : ι) :
    lowdinWeights (1 : Matrix ι ι 𝕜) R k = RCLike.re (R k k) := by
  have htr : RCLike.re R.trace = 1 := hR.re_trace
  rw [lowdinWeights_apply, lowdinTransform_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
    htr, inv_one, one_smul]

/-- Scaling the positive operator `R` by a positive real scalar `c > 0` leaves the Löwdin weights
invariant. -/
theorem lowdinWeights_smul_right (O R : Matrix ι ι 𝕜) {c : ℝ} (hc : 0 < c) (k : ι) :
    lowdinWeights O ((c : 𝕜) • R) k = lowdinWeights O R k := by
  let M : Matrix ι ι 𝕜 := CFC.sqrt O * R * CFC.sqrt O
  have hmul : CFC.sqrt O * ((c : 𝕜) • R) * CFC.sqrt O = (c : 𝕜) • M := by
    simp only [M, Matrix.mul_smul, Matrix.smul_mul]
  have htr :
      RCLike.re ((c : 𝕜) • M).trace = c * RCLike.re M.trace := by
    rw [trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]
  have hcoe : (c : 𝕜) • M = c • M := algebraMap_smul 𝕜 c M
  have htrans : lowdinTransform O ((c : 𝕜) • R) = lowdinTransform O R := by
    rw [lowdinTransform_def, lowdinTransform_def, hmul, htr, hcoe, smul_smul, mul_inv,
      mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  rw [lowdinWeights_apply, lowdinWeights_apply, htrans]

/-- Reindexing rows and columns along an equivalence `σ : ι' ≃ ι` permutes the Löwdin weights
equivariantly: `lowdinWeights (O.submatrix σ σ) (R.submatrix σ σ) j = lowdinWeights O R (σ j)`.
-/
theorem lowdinWeights_submatrix_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (O R : Matrix ι ι 𝕜) (σ : ι' ≃ ι) (j : ι') :
    lowdinWeights (O.submatrix σ σ) (R.submatrix σ σ) j = lowdinWeights O R (σ j) := by
  have hsqrt_sub : CFC.sqrt (O.submatrix σ σ) = (CFC.sqrt O).submatrix σ σ := by
    by_cases hO : 0 ≤ O
    · have hsqrt_psd : ((CFC.sqrt O).submatrix σ σ).PosSemidef :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg O)).submatrix σ
      refine CFC.sqrt_unique ?_ hsqrt_psd.nonneg
      rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self O hO]
    · have hnot : ¬0 ≤ O.submatrix σ σ := fun hle ↦ hO <| by
        have hsub_psd : (O.submatrix σ σ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hle
        have hback : O = (O.submatrix σ σ).submatrix σ.symm σ.symm := by
          ext i j; simp
        rw [hback]
        exact (hsub_psd.submatrix σ.symm).nonneg
      rw [CFC.sqrt_of_not_nonneg hnot, CFC.sqrt_of_not_nonneg hO]
      ext i j
      simp
  let M : Matrix ι ι 𝕜 := CFC.sqrt O * R * CFC.sqrt O
  have hmul :
      CFC.sqrt (O.submatrix σ σ) * R.submatrix σ σ * CFC.sqrt (O.submatrix σ σ) =
        M.submatrix σ σ := by
    rw [hsqrt_sub, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have htr : (M.submatrix σ σ).trace = M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ fun i ↦ M i i
  rw [lowdinWeights_apply, lowdinWeights_apply, lowdinTransform_def, lowdinTransform_def,
    hmul, htr, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.smul_apply]

/-- The bundled probability mass function `PMF ι` formed by the Löwdin weights `lowdinWeights O R`
when `O` is positive definite and `R` is nonzero and positive semidefinite. -/
noncomputable def lowdinWeightsPMF {O R : Matrix ι ι 𝕜} (hO : O.PosDef) (hR : R.PosSemidef)
    (hRne : R ≠ 0) : PMF ι :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (lowdinWeights O R k)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ lowdinWeights_nonneg hO.posSemidef hR k),
      sum_lowdinWeights_eq_one hO hR hRne, ENNReal.ofReal_one]

/-- Pointwise evaluation of `Matrix.lowdinWeightsPMF`. -/
@[simp, grind =]
theorem lowdinWeightsPMF_apply {O R : Matrix ι ι 𝕜} (hO : O.PosDef) (hR : R.PosSemidef)
    (hRne : R ≠ 0) (k : ι) :
    lowdinWeightsPMF hO hR hRne k = ENNReal.ofReal (lowdinWeights O R k) := by
  rfl

end LowdinTransform

end Matrix

namespace InnerProductSpace

section PureLowdinWeights

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

variable (𝕜) in
/-- Pure-state Löwdin weights `p_k = ‖(S^{1/2} a)_k‖²` associated to a family of vectors
`c : ι → E` and expansion coefficients `a : ι → 𝕜`. -/
noncomputable def pureLowdinWeights (c : ι → E) (a : ι → 𝕜) (k : ι) : ℝ :=
  ‖(lowdinSqrt 𝕜 c *ᵥ a) k‖ ^ 2

variable (𝕜) in
/-- Functional definitional equation for `InnerProductSpace.pureLowdinWeights`. -/
theorem pureLowdinWeights_def (c : ι → E) (a : ι → 𝕜) :
    pureLowdinWeights 𝕜 c a = fun k ↦ ‖(lowdinSqrt 𝕜 c *ᵥ a) k‖ ^ 2 := by
  rfl

variable (𝕜) in
/-- Pointwise evaluation formula for `InnerProductSpace.pureLowdinWeights`. -/
@[simp, grind =]
theorem pureLowdinWeights_apply (c : ι → E) (a : ι → 𝕜) (k : ι) :
    pureLowdinWeights 𝕜 c a k = ‖(lowdinSqrt 𝕜 c *ᵥ a) k‖ ^ 2 := by
  rfl

/-- Pure-state Löwdin weights are nonnegative. -/
theorem pureLowdinWeights_nonneg (c : ι → E) (a : ι → 𝕜) (k : ι) :
    0 ≤ pureLowdinWeights 𝕜 c a k := by
  rw [pureLowdinWeights_apply]
  exact sq_nonneg _

/-- For a linearly independent family `c : ι → E`, the pure-state Löwdin weight at index `k`
equals the squared overlap `‖⟪lowdinSymm 𝕜 c k, ∑ i, a i • c i⟫_𝕜‖²` with the `k`-th Löwdin
symmetric orthonormal vector. -/
theorem pureLowdinWeights_eq_norm_sq_inner_lowdinSymm {c : ι → E} (hli : LinearIndependent 𝕜 c)
    (a : ι → 𝕜) (k : ι) :
    pureLowdinWeights 𝕜 c a k = ‖⟪lowdinSymm 𝕜 c k, ∑ i, a i • c i⟫_𝕜‖ ^ 2 := by
  rw [pureLowdinWeights_apply]
  congr 2
  rw [inner_sum]
  simp only [inner_smul_right, inner_lowdinSymm_eq_lowdinSqrt hli, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The sum of the pure-state Löwdin weights equals `‖∑ i, a i • c i‖²` for every finite family
`c : ι → E`. -/
theorem sum_pureLowdinWeights_eq_norm_sq (c : ι → E) (a : ι → 𝕜) :
    ∑ k, pureLowdinWeights 𝕜 c a k = ‖∑ i, a i • c i‖ ^ 2 := by
  let v : ι → 𝕜 := lowdinSqrt 𝕜 c *ᵥ a
  have hK :
      (∑ k, (‖v k‖ ^ 2 : 𝕜)) = (‖∑ i, a i • c i‖ ^ 2 : 𝕜) := by
    calc
      (∑ k, (‖v k‖ ^ 2 : 𝕜))
          = ∑ k, star (v k) * v k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [RCLike.star_def, RCLike.conj_mul]
      _ = star v ⬝ᵥ v := rfl
      _ = star a ⬝ᵥ ((lowdinSqrt 𝕜 c)ᴴ *ᵥ (lowdinSqrt 𝕜 c *ᵥ a)) := by
            dsimp only [v]
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star a ⬝ᵥ ((lowdinSqrt 𝕜 c * lowdinSqrt 𝕜 c) *ᵥ a) := by
            rw [(isHermitian_lowdinSqrt c).eq, Matrix.mulVec_mulVec]
      _ = star a ⬝ᵥ (Matrix.gram 𝕜 c *ᵥ a) := by
            rw [lowdinSqrt_mul_self]
      _ = ∑ i, ∑ j, star (a i) * a j * ⟪c i, c j⟫_𝕜 := by
            simp only [dotProduct, Matrix.mulVec, Matrix.gram_apply, Finset.mul_sum, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ⟪∑ i, a i • c i, ∑ j, a j • c j⟫_𝕜 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, RCLike.star_def]
            ring
      _ = (‖∑ i, a i • c i‖ ^ 2 : 𝕜) := by
            rw [inner_self_eq_norm_sq_to_K]
  have hre := congrArg (RCLike.re (K := 𝕜)) hK
  simp only [map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
  simpa only [pureLowdinWeights_apply, v] using hre

/-- For a normalized superposition `‖∑ i, a i • c i‖ = 1`, the pure-state Löwdin weights sum to
`1`. -/
theorem sum_pureLowdinWeights_eq_one {c : ι → E} {a : ι → 𝕜} (ha : ‖∑ i, a i • c i‖ = 1) :
    ∑ k, pureLowdinWeights 𝕜 c a k = 1 := by
  rw [sum_pureLowdinWeights_eq_norm_sq, ha, one_pow]

private lemma cfc_sqrt_mul_vecMulVec_self_star_apply (c : ι → E) (a : ι → 𝕜) (k l : ι) :
    (lowdinSqrt 𝕜 c * Matrix.vecMulVec a (star a) * lowdinSqrt 𝕜 c) k l =
      (lowdinSqrt 𝕜 c *ᵥ a) k * star ((lowdinSqrt 𝕜 c *ᵥ a) l) := by
  have hH := (isHermitian_lowdinSqrt (𝕜 := 𝕜) c).apply
  calc
    (lowdinSqrt 𝕜 c * Matrix.vecMulVec a (star a) * lowdinSqrt 𝕜 c) k l
        = ∑ m, (lowdinSqrt 𝕜 c * Matrix.vecMulVec a (star a)) k m * lowdinSqrt 𝕜 c m l := by
          rw [Matrix.mul_apply]
    _ = ∑ m, (∑ i, lowdinSqrt 𝕜 c k i * (a i * star (a m))) * lowdinSqrt 𝕜 c m l := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.mul_apply]
          refine congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Matrix.vecMulVec_apply, Pi.star_apply]
    _ = ∑ m, ∑ i, (lowdinSqrt 𝕜 c k i * a i) * (star (lowdinSqrt 𝕜 c l m) * star (a m)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hH m l]
          ring
    _ = (∑ i, lowdinSqrt 𝕜 c k i * a i) *
          (∑ m, star (lowdinSqrt 𝕜 c l m) * star (a m)) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (lowdinSqrt 𝕜 c *ᵥ a) k * star ((lowdinSqrt 𝕜 c *ᵥ a) l) := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']

/-- Consistency between matrix Löwdin weights of the rank-one density operator
`Matrix.vecMulVec a (star a)` with overlap `Matrix.gram 𝕜 c` and the pure-state Löwdin weights
`pureLowdinWeights 𝕜 c a` whenever `‖∑ i, a i • c i‖ = 1`. -/
theorem lowdinWeights_vecMulVec_eq_pureLowdinWeights {c : ι → E} {a : ι → 𝕜}
    (ha : ‖∑ i, a i • c i‖ = 1) (k : ι) :
    Matrix.lowdinWeights (Matrix.gram 𝕜 c) (Matrix.vecMulVec a (star a)) k =
      pureLowdinWeights 𝕜 c a k := by
  let R : Matrix ι ι 𝕜 := Matrix.vecMulVec a (star a)
  let M : Matrix ι ι 𝕜 := lowdinSqrt 𝕜 c * R * lowdinSqrt 𝕜 c
  have hdiag : ∀ l, M l l = (pureLowdinWeights 𝕜 c a l : 𝕜) := fun l ↦ by
    dsimp only [M, R]
    rw [cfc_sqrt_mul_vecMulVec_self_star_apply, RCLike.star_def, RCLike.mul_conj,
      pureLowdinWeights_apply, RCLike.ofReal_pow]
  have htr : RCLike.re M.trace = 1 := by
    have htrK : M.trace = ∑ l, (pureLowdinWeights 𝕜 c a l : 𝕜) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun l _ ↦ hdiag l
    rw [htrK, map_sum]
    simpa only [RCLike.ofReal_re] using sum_pureLowdinWeights_eq_one ha
  rw [Matrix.lowdinWeights_apply, Matrix.lowdinTransform_def, ← lowdinSqrt_def]
  change RCLike.re (((RCLike.re M.trace)⁻¹ • M) k k) = pureLowdinWeights 𝕜 c a k
  rw [htr, inv_one, one_smul, hdiag, RCLike.ofReal_re]

/-- For a linearly independent family `c : ι → E` and normalized coefficients
`‖∑ i, a i • c i‖ = 1`, `Matrix.vecMulVec a (star a)` is nonzero and positive semidefinite, so its
Löwdin transform `Matrix.lowdinTransform (Matrix.gram 𝕜 c) (Matrix.vecMulVec a (star a))` is a
density matrix. -/
theorem isDensityMatrix_lowdinTransform_gram_vecMulVec {c : ι → E}
    (hli : LinearIndependent 𝕜 c) {a : ι → 𝕜} (ha : ‖∑ i, a i • c i‖ = 1) :
    (Matrix.lowdinTransform (Matrix.gram 𝕜 c) (Matrix.vecMulVec a (star a))).IsDensityMatrix := by
  have hO : (Matrix.gram 𝕜 c).PosDef := Matrix.posDef_gram_of_linearIndependent hli
  have hRpsd : (Matrix.vecMulVec a (star a)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star a
  have hRne : Matrix.vecMulVec a (star a) ≠ 0 := fun hzero ↦ by
    have ha0 : a = 0 := funext fun i ↦ by
      have hdiag := congrArg (fun M : Matrix ι ι 𝕜 ↦ M i i) hzero
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, RCLike.star_def,
        RCLike.mul_conj] at hdiag
      have hnorm : ‖a i‖ ^ 2 = 0 := by
        simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re, map_zero] using
          congrArg (RCLike.re (K := 𝕜)) hdiag
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hsum0 : ∑ i, a i • c i = 0 := by simp [ha0]
    rw [hsum0, norm_zero] at ha
    exact zero_ne_one ha
  exact Matrix.isDensityMatrix_lowdinTransform hO hRpsd hRne

/-- Any `𝕜`-linear isometry preserves pure-state Löwdin weights. -/
theorem pureLowdinWeights_map_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E →ₗᵢ[𝕜] F) (c : ι → E) (a : ι → 𝕜) (k : ι) :
    pureLowdinWeights 𝕜 (U ∘ c) a k = pureLowdinWeights 𝕜 c a k := by
  simp only [pureLowdinWeights_apply, lowdinSqrt_map_linearIsometry]

/-- Pure-state Löwdin weights depend on `c` only through its Gram matrix `Matrix.gram 𝕜 c`. -/
theorem pureLowdinWeights_eq_of_gram_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {c : ι → E} {c' : ι → F} (h : Matrix.gram 𝕜 c = Matrix.gram 𝕜 c')
    (a : ι → 𝕜) : pureLowdinWeights 𝕜 c a = pureLowdinWeights 𝕜 c' a := by
  rw [pureLowdinWeights_def, pureLowdinWeights_def, lowdinSqrt_def, lowdinSqrt_def, h]

/-- Basis democracy (permutation equivariance) of pure-state Löwdin weights:
`pureLowdinWeights 𝕜 (c ∘ σ) (a ∘ σ) j = pureLowdinWeights 𝕜 c a (σ j)` for every equivalence
`σ : ι' ≃ ι`. -/
theorem pureLowdinWeights_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (c : ι → E)
    (a : ι → 𝕜) (σ : ι' ≃ ι) (j : ι') :
    pureLowdinWeights 𝕜 (c ∘ σ) (a ∘ σ) j = pureLowdinWeights 𝕜 c a (σ j) := by
  rw [pureLowdinWeights_apply, pureLowdinWeights_apply, lowdinSqrt_comp_equiv]
  congr 2
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp σ fun k ↦ lowdinSqrt 𝕜 c (σ j) k * a k

end PureLowdinWeights

end InnerProductSpace

namespace InformationTheory

section IPRAndEntropy

variable {ι : Type*} [Fintype ι]

/-- Inverse participation ratio `IPR(p) = ∑ k, (p k)^2` of a real weight vector `p : ι → ℝ`. -/
noncomputable def inverseParticipationRatio (p : ι → ℝ) : ℝ :=
  ∑ k, p k ^ 2

/-- Definitional equation for `InformationTheory.inverseParticipationRatio`. -/
theorem inverseParticipationRatio_def (p : ι → ℝ) :
    inverseParticipationRatio p = ∑ k, p k ^ 2 := by
  rfl

/-- Participation ratio `PR(p) = (IPR(p))⁻¹` of a real weight vector `p : ι → ℝ`. -/
noncomputable def participationRatio (p : ι → ℝ) : ℝ :=
  (inverseParticipationRatio p)⁻¹

/-- Definitional equation for `InformationTheory.participationRatio`. -/
theorem participationRatio_def (p : ι → ℝ) :
    participationRatio p = (inverseParticipationRatio p)⁻¹ := by
  rfl

/-- Base-2 discrete Shannon entropy `H₂(p) = ∑ k, Real.negMulLog (p k) / Real.log 2` of a real
weight vector `p : ι → ℝ`. -/
noncomputable def shannonEntropyBaseTwo (p : ι → ℝ) : ℝ :=
  ∑ k, Real.negMulLog (p k) / Real.log 2

/-- Definitional equation for `InformationTheory.shannonEntropyBaseTwo`. -/
theorem shannonEntropyBaseTwo_def (p : ι → ℝ) :
    shannonEntropyBaseTwo p = ∑ k, Real.negMulLog (p k) / Real.log 2 := by
  rfl

private lemma nonempty_of_sum_eq_one {p : ι → ℝ} (hsum : ∑ k, p k = 1) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- The inverse participation ratio is always nonnegative. -/
theorem inverseParticipationRatio_nonneg (p : ι → ℝ) : 0 ≤ inverseParticipationRatio p := by
  rw [inverseParticipationRatio_def]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (p k)

/-- The participation ratio is always nonnegative. -/
theorem participationRatio_nonneg (p : ι → ℝ) : 0 ≤ participationRatio p := by
  rw [participationRatio_def]
  exact inv_nonneg.mpr (inverseParticipationRatio_nonneg p)

private lemma sum_sub_inv_card_sq_eq {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    ∑ k : ι, (p k - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
      inverseParticipationRatio p - (Fintype.card ι : ℝ)⁻¹ := by
  have : Nonempty ι := nonempty_of_sum_eq_one hsum
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp :
      ∑ k : ι, (p k - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
        ∑ k : ι, (p k ^ 2 - 2 * (Fintype.card ι : ℝ)⁻¹ * p k +
          ((Fintype.card ι : ℝ)⁻¹) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← inverseParticipationRatio_def]
  field_simp [hcard]
  ring

/-- Lower bound `|ι|⁻¹ ≤ IPR(p)` for any normalized weight vector `∑ k, p k = 1`. -/
theorem inv_card_le_inverseParticipationRatio {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    (Fintype.card ι : ℝ)⁻¹ ≤ inverseParticipationRatio p := by
  have hnn : 0 ≤ ∑ k : ι, (p k - (Fintype.card ι : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [sum_sub_inv_card_sq_eq hsum] at hnn
  linarith

private lemma inverseParticipationRatio_pos_of_sum_eq_one {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    0 < inverseParticipationRatio p := by
  have : Nonempty ι := nonempty_of_sum_eq_one hsum
  have hcard_pos : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact lt_of_lt_of_le hcard_pos (inv_card_le_inverseParticipationRatio hsum)

/-- For any normalized weight vector `∑ k, p k = 1`, `PR(p) * IPR(p) = 1`. -/
theorem participationRatio_mul_inverseParticipationRatio {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    participationRatio p * inverseParticipationRatio p = 1 := by
  rw [participationRatio_def]
  exact inv_mul_cancel₀ (inverseParticipationRatio_pos_of_sum_eq_one hsum).ne'

/-- Upper bound `IPR(p) ≤ 1` for any probability weight vector (`0 ≤ p k` and `∑ k, p k = 1`). -/
theorem inverseParticipationRatio_le_one {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) : inverseParticipationRatio p ≤ 1 := by
  rw [inverseParticipationRatio_def, ← hsum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle1 : p k ≤ 1 := by
    calc
      p k ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ k)
      _ = 1 := hsum
  nlinarith [hp k]

/-- Equality `IPR(p) = |ι|⁻¹` holds for a normalized weight vector `∑ k, p k = 1` if and only if
`p` is the uniform distribution `p k = |ι|⁻¹`. -/
theorem inverseParticipationRatio_eq_inv_card_iff {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    inverseParticipationRatio p = (Fintype.card ι : ℝ)⁻¹ ↔
      ∀ k, p k = (Fintype.card ι : ℝ)⁻¹ := by
  rw [← sub_eq_zero, ← sum_sub_inv_card_sq_eq hsum,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))
  · rw [h k, sub_self, sq, mul_zero]

/-- Lower bound `1 ≤ PR(p)` for any probability weight vector (`0 ≤ p k` and `∑ k, p k = 1`). -/
theorem one_le_participationRatio {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    1 ≤ participationRatio p := by
  rw [participationRatio_def]
  exact one_le_inv₀ (inverseParticipationRatio_pos_of_sum_eq_one hsum) |>.mpr
    (inverseParticipationRatio_le_one hp hsum)

/-- Upper bound `PR(p) ≤ |ι|` for any normalized weight vector `∑ k, p k = 1`. -/
theorem participationRatio_le_card {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    participationRatio p ≤ (Fintype.card ι : ℝ) := by
  have : Nonempty ι := nonempty_of_sum_eq_one hsum
  have hcard_pos : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [participationRatio_def]
  calc
    (inverseParticipationRatio p)⁻¹ ≤ ((Fintype.card ι : ℝ)⁻¹)⁻¹ :=
      inv_anti₀ hcard_pos (inv_card_le_inverseParticipationRatio hsum)
    _ = (Fintype.card ι : ℝ) := inv_inv _

/-- Equality `PR(p) = |ι|` holds for a normalized weight vector `∑ k, p k = 1` if and only if
`p` is the uniform distribution `p k = |ι|⁻¹`. -/
theorem participationRatio_eq_card_iff {p : ι → ℝ} (hsum : ∑ k, p k = 1) :
    participationRatio p = (Fintype.card ι : ℝ) ↔ ∀ k, p k = (Fintype.card ι : ℝ)⁻¹ := by
  rw [← inverseParticipationRatio_eq_inv_card_iff hsum, participationRatio_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_inv]⟩
  calc
    inverseParticipationRatio p = (inverseParticipationRatio p)⁻¹⁻¹ := (inv_inv _).symm
    _ = (Fintype.card ι : ℝ)⁻¹ := by rw [h]

/-- Expression of base-2 Shannon entropy using `Real.logb 2`:
`shannonEntropyBaseTwo p = ∑ k, -p k * Real.logb 2 (p k)`. -/
theorem shannonEntropyBaseTwo_eq_sum_neg_mul_logb (p : ι → ℝ) :
    shannonEntropyBaseTwo p = ∑ k, -p k * Real.logb 2 (p k) := by
  rw [shannonEntropyBaseTwo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  dsimp only
  ring

/-- Bridge between `shannonEntropyBaseTwo` on real weights `(p k).toReal` and
`pmfShannonEntropyReal p / Real.log 2` for any `p : PMF ι`. -/
theorem shannonEntropyBaseTwo_eq_pmfShannonEntropyReal_div_log_two (p : PMF ι) :
    shannonEntropyBaseTwo (fun k ↦ (p k).toReal) = pmfShannonEntropyReal p / Real.log 2 := by
  rw [shannonEntropyBaseTwo_def, pmfShannonEntropyReal_def, Finset.sum_div]

/-- Base-2 Shannon entropy is nonnegative when every entry satisfies `0 ≤ p k ≤ 1`. -/
theorem shannonEntropyBaseTwo_nonneg {p : ι → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    0 ≤ shannonEntropyBaseTwo p := by
  rw [shannonEntropyBaseTwo_def]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (Real.negMulLog_nonneg (hp0 k) (hp1 k)) hlog2

/-- Base-2 Shannon entropy is nonnegative for any probability weight vector (`0 ≤ p k` and
`∑ k, p k = 1`). -/
theorem shannonEntropyBaseTwo_nonneg_of_sum_eq_one {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) : 0 ≤ shannonEntropyBaseTwo p :=
  shannonEntropyBaseTwo_nonneg hp fun k ↦
    (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ k)).trans_eq hsum

private noncomputable def pmfOfWeights {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    PMF ι :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (p k)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp k), hsum, ENNReal.ofReal_one]

private lemma pmfOfWeights_toReal {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    (fun k ↦ (pmfOfWeights hp hsum k).toReal) = p := by
  ext k
  change (ENNReal.ofReal (p k)).toReal = p k
  exact ENNReal.toReal_ofReal (hp k)

/-- Upper bound `shannonEntropyBaseTwo p ≤ Real.logb 2 (Fintype.card ι)` for any probability
weight vector (`0 ≤ p k` and `∑ k, p k = 1`). -/
theorem shannonEntropyBaseTwo_le_logb_card {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) : shannonEntropyBaseTwo p ≤ Real.logb 2 (Fintype.card ι) := by
  let q : PMF ι := pmfOfWeights hp hsum
  have hq : shannonEntropyBaseTwo p = pmfShannonEntropyReal q / Real.log 2 := by
    rw [← pmfOfWeights_toReal hp hsum]
    exact shannonEntropyBaseTwo_eq_pmfShannonEntropyReal_div_log_two q
  rw [hq, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card q)
    (Real.log_nonneg (by norm_num))

/-- Equality `shannonEntropyBaseTwo p = Real.logb 2 (Fintype.card ι)` holds for a probability
weight vector if and only if `p` is uniform: `∀ k, p k = (Fintype.card ι : ℝ)⁻¹`. -/
theorem shannonEntropyBaseTwo_eq_logb_card_iff {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) :
    shannonEntropyBaseTwo p = Real.logb 2 (Fintype.card ι) ↔
      ∀ k, p k = (Fintype.card ι : ℝ)⁻¹ := by
  have : Nonempty ι := nonempty_of_sum_eq_one hsum
  have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let q : PMF ι := pmfOfWeights hp hsum
  have hq : shannonEntropyBaseTwo p = pmfShannonEntropyReal q / Real.log 2 := by
    rw [← pmfOfWeights_toReal hp hsum]
    exact shannonEntropyBaseTwo_eq_pmfShannonEntropyReal_div_log_two q
  rw [hq, Real.logb, div_eq_div_iff hlog2 hlog2, mul_left_inj' hlog2,
    pmfShannonEntropyReal_eq_log_card_iff q, PMF.ext_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have htoReal := congrArg ENNReal.toReal (h k)
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at htoReal
    simpa only [q, pmfOfWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp k)] using htoReal
  · change ENNReal.ofReal (p k) = (Fintype.card ι : ℝ≥0∞)⁻¹
    rw [h k, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast]

/-- Base-2 Shannon entropy vanishes on a probability weight vector (`0 ≤ p k` and `∑ k, p k = 1`)
if and only if `p` is concentrated on a single index (`∃ a, p a = 1 ∧ ∀ k, k ≠ a → p k = 0`). -/
theorem shannonEntropyBaseTwo_eq_zero_iff {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) :
    shannonEntropyBaseTwo p = 0 ↔ ∃ a : ι, p a = 1 ∧ ∀ k, k ≠ a → p k = 0 := by
  have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let q : PMF ι := pmfOfWeights hp hsum
  have hq : shannonEntropyBaseTwo p = pmfShannonEntropyReal q / Real.log 2 := by
    rw [← pmfOfWeights_toReal hp hsum]
    exact shannonEntropyBaseTwo_eq_pmfShannonEntropyReal_div_log_two q
  rw [hq, div_eq_zero_iff, or_iff_left hlog2, pmfShannonEntropyReal_eq_zero_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_, fun k hka ↦ ?_⟩, fun ⟨a, ha1, hak⟩ ↦ ⟨a, ?_⟩⟩
  · have := congrArg (fun r : PMF ι ↦ (r a).toReal) ha
    simpa only [q, pmfOfWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp a),
      PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] using this
  · classical
    have := congrArg (fun r : PMF ι ↦ (r k).toReal) ha
    simpa only [q, pmfOfWeights, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp k),
      PMF.pure_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hka, ENNReal.toReal_zero] using this
  · classical
    ext k
    change ENNReal.ofReal (p k) = PMF.pure a k
    by_cases hka : k = a
    · subst hka; simp [ha1]
    · simp [hak k hka, hka]

end IPRAndEntropy

section Witnesses

open Matrix InnerProductSpace

/-- Concrete unit-norm non-orthogonal family on `EuclideanSpace ℝ (Fin 2)` given by
`c 0 = (4/5, 3/5)` and `c 1 = (3/5, 4/5)`, whose Gram matrix has off-diagonal overlap `24/25`. -/
noncomputable def lowdinWitnessUnitFamily : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![4 / 5, 3 / 5]
  | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- Non-orthogonal `2 × 2` overlap matrix `Matrix.gram ℝ lowdinWitnessUnitFamily`, whose entries
are `1` on the diagonal and `24/25` off the diagonal. -/
noncomputable def lowdinWitnessOverlap : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.gram ℝ lowdinWitnessUnitFamily

/-- Pure-state expansion coefficients `![1, 0]` for the `Fin 2` witness. -/
noncomputable def lowdinWitnessPureCoeff : Fin 2 → ℝ :=
  ![1, 0]

/-- Rank-one pure-state density matrix `vecMulVec ![1, 0] ![1, 0]` for the `Fin 2` witness. -/
noncomputable def lowdinWitnessDensity : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec lowdinWitnessPureCoeff (star lowdinWitnessPureCoeff)

private lemma lowdinWitnessOverlap_apply (i j : Fin 2) :
    lowdinWitnessOverlap i j = if i = j then (1 : ℝ) else 24 / 25 := by
  rw [lowdinWitnessOverlap, Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [lowdinWitnessUnitFamily] <;> norm_num

private lemma linearIndependent_lowdinWitnessUnitFamily :
    LinearIndependent ℝ lowdinWitnessUnitFamily := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * (4 / 5 : ℝ) + g 1 * (3 / 5 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simpa [Fin.sum_univ_two, lowdinWitnessUnitFamily] using this
  have h1 : g 0 * (3 / 5 : ℝ) + g 1 * (4 / 5 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simpa [Fin.sum_univ_two, lowdinWitnessUnitFamily] using this
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

private lemma lowdinWitnessOverlap_posDef : lowdinWitnessOverlap.PosDef :=
  Matrix.posDef_gram_of_linearIndependent linearIndependent_lowdinWitnessUnitFamily

private lemma lowdinWitnessDensity_posSemidef : lowdinWitnessDensity.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star lowdinWitnessPureCoeff

private lemma lowdinWitnessDensity_ne_zero : lowdinWitnessDensity ≠ 0 := fun h ↦ by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp [lowdinWitnessDensity, lowdinWitnessPureCoeff, Matrix.vecMulVec_apply] at h00

private noncomputable def lowdinWitnessHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (4 / 5 : ℝ) else (3 / 5 : ℝ)

private lemma lowdinWitnessHalf_posDef : lowdinWitnessHalf.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [lowdinWitnessHalf]
  · have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hx (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2])
    have hdot :
        star x ⬝ᵥ (lowdinWitnessHalf *ᵥ x) =
          (1 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + 3 * (x 0 + x 1) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        lowdinWitnessHalf, Matrix.of_apply]
      norm_num
      ring
    rw [hdot]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (x 0 + x 1)]

private lemma cfc_sqrt_lowdinWitnessOverlap :
    CFC.sqrt lowdinWitnessOverlap = lowdinWitnessHalf := by
  refine CFC.sqrt_unique ?_ lowdinWitnessHalf_posDef.posSemidef.nonneg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lowdinWitnessHalf, lowdinWitnessOverlap_apply] <;>
    norm_num

/-- On the `Fin 2` non-orthogonal overlap witness, `Matrix.lowdinTransform` produces a genuine
density matrix. -/
theorem isDensityMatrix_lowdinTransform_witness :
    (Matrix.lowdinTransform lowdinWitnessOverlap lowdinWitnessDensity).IsDensityMatrix :=
  Matrix.isDensityMatrix_lowdinTransform lowdinWitnessOverlap_posDef
    lowdinWitnessDensity_posSemidef lowdinWitnessDensity_ne_zero

/-- The first Löwdin weight of the `Fin 2` witness equals `16 / 25` (distinct from `1 / 2`). -/
theorem lowdinWeights_witness_apply_zero :
    Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity 0 = 16 / 25 := by
  have hM :
      CFC.sqrt lowdinWitnessOverlap * lowdinWitnessDensity * CFC.sqrt lowdinWitnessOverlap =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (16 / 25 : ℝ)
          else if i = 1 ∧ j = 1 then (9 / 25 : ℝ)
          else (12 / 25 : ℝ) := by
    rw [cfc_sqrt_lowdinWitnessOverlap]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, lowdinWitnessHalf, lowdinWitnessDensity,
        lowdinWitnessPureCoeff] <;>
      norm_num
  rw [Matrix.lowdinWeights_apply, Matrix.lowdinTransform_def, hM]
  have htr :
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (16 / 25 : ℝ)
        else if i = 1 ∧ j = 1 then (9 / 25 : ℝ)
        else (12 / 25 : ℝ)).trace = 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  simp [htr]

/-- The second Löwdin weight of the `Fin 2` witness equals `9 / 25` (distinct from `1 / 2`). -/
theorem lowdinWeights_witness_apply_one :
    Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity 1 = 9 / 25 := by
  have hsum :
      Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity 0 +
        Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity 1 = 1 := by
    simpa only [Fin.sum_univ_two] using
      Matrix.sum_lowdinWeights_eq_one lowdinWitnessOverlap_posDef
        lowdinWitnessDensity_posSemidef lowdinWitnessDensity_ne_zero
  linarith [lowdinWeights_witness_apply_zero]

/-- On the `Fin 2` witness, `InnerProductSpace.pureLowdinWeights` agrees pointwise with
`Matrix.lowdinWeights`. -/
theorem pureLowdinWeights_witness_eq_lowdinWeights :
    InnerProductSpace.pureLowdinWeights ℝ lowdinWitnessUnitFamily lowdinWitnessPureCoeff =
      Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity := by
  have hnorm : ‖∑ i, lowdinWitnessPureCoeff i • lowdinWitnessUnitFamily i‖ = 1 := by
    have hsum :
        ∑ i, lowdinWitnessPureCoeff i • lowdinWitnessUnitFamily i =
          lowdinWitnessUnitFamily 0 := by
      simp [Fin.sum_univ_two, lowdinWitnessPureCoeff]
    rw [hsum, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [lowdinWitnessUnitFamily]
    norm_num
  ext k
  exact (InnerProductSpace.lowdinWeights_vecMulVec_eq_pureLowdinWeights hnorm k).symm

/-- On the `Fin 2` non-uniform Löwdin weight witness, `IPR = 337 / 625` satisfies the strict
inequalities `1 / 2 < IPR < 1`. -/
theorem inverseParticipationRatio_witness_bounds :
    (1 / 2 : ℝ) <
        inverseParticipationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) ∧
      inverseParticipationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) <
        1 := by
  have hipr :
      inverseParticipationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) =
        337 / 625 := by
    rw [inverseParticipationRatio_def, Fin.sum_univ_two, lowdinWeights_witness_apply_zero,
      lowdinWeights_witness_apply_one]
    norm_num
  rw [hipr]
  constructor <;> norm_num

/-- On the `Fin 2` non-uniform Löwdin weight witness, `PR = 625 / 337` satisfies the strict
inequalities `1 < PR < 2`. -/
theorem participationRatio_witness_bounds :
    1 < participationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) ∧
      participationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) < 2 := by
  have hipr :
      inverseParticipationRatio (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) =
        337 / 625 := by
    rw [inverseParticipationRatio_def, Fin.sum_univ_two, lowdinWeights_witness_apply_zero,
      lowdinWeights_witness_apply_one]
    norm_num
  rw [participationRatio_def, hipr]
  constructor <;> norm_num

/-- On the `Fin 2` non-uniform Löwdin weight witness, `shannonEntropyBaseTwo` satisfies the strict
inequalities `0 < H₂ < 1`. -/
theorem shannonEntropyBaseTwo_witness_bounds :
    0 < shannonEntropyBaseTwo (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) ∧
      shannonEntropyBaseTwo (Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity) <
        1 := by
  let p := Matrix.lowdinWeights lowdinWitnessOverlap lowdinWitnessDensity
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦
    Matrix.lowdinWeights_nonneg lowdinWitnessOverlap_posDef.posSemidef
      lowdinWitnessDensity_posSemidef k
  have hp_sum : ∑ k, p k = 1 :=
    Matrix.sum_lowdinWeights_eq_one lowdinWitnessOverlap_posDef
      lowdinWitnessDensity_posSemidef lowdinWitnessDensity_ne_zero
  have hgt0 : 0 < shannonEntropyBaseTwo p := by
    refine lt_of_le_of_ne (shannonEntropyBaseTwo_nonneg_of_sum_eq_one hp_nn hp_sum) fun h0 ↦ ?_
    obtain ⟨a, ha1, _⟩ := (shannonEntropyBaseTwo_eq_zero_iff hp_nn hp_sum).mp h0.symm
    fin_cases a
    · change p 0 = 1 at ha1; linarith [lowdinWeights_witness_apply_zero]
    · change p 1 = 1 at ha1; linarith [lowdinWeights_witness_apply_one]
  have hlt1 : shannonEntropyBaseTwo p < 1 := by
    have hlog2 : Real.logb 2 (Fintype.card (Fin 2)) = 1 := by
      rw [Fintype.card_fin]
      exact Real.logb_self_eq_one (by norm_num)
    refine lt_of_le_of_ne
      ((shannonEntropyBaseTwo_le_logb_card hp_nn hp_sum).trans_eq hlog2) fun heq ↦ ?_
    have hunif := (shannonEntropyBaseTwo_eq_logb_card_iff hp_nn hp_sum).mp (heq.trans hlog2.symm) 0
    rw [Fintype.card_fin] at hunif
    linarith [lowdinWeights_witness_apply_zero]
  exact ⟨hgt0, hlt1⟩

end Witnesses

end InformationTheory
