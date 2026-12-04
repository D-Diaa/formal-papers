module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.MatrixWeight.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Matrix Muckenhoupt $A_2$, Dyadic $A_2$, Strong Dyadic $A_2$, and Matrix Jensen Inequalities

Paper-independent reusable theory of matrix Muckenhoupt $A_2$ weights on $\mathbb{R}$ and
$[0, 1)$, extending `PaperLib.Analysis.MatrixWeight.Basic` (`UnitDyadic`, `IsMatrixWeight`,
`posDef_setAverage`) and `PaperLib.Analysis.Matrix.Loewner.Basic` (`PosDef.inv_le_inv`):

1. **LMI Equivalence & Congruence Invariance** (`Matrix.l2_opNorm_le_iff_le_smul_one`,
   `Matrix.l2_opNorm_sqrt_mul_sqrt_sq_le_iff`, `Matrix.l2_opNorm_sqrt_mul_sqrt_conj_eq`):
   equivalence between `‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 ≤ Q`, `v ≤ Q • w⁻¹`, and `w ≤ Q • v⁻¹`,
   together with invariance under invertible Hermitian congruence `A * · * A`.
2. **Matrix Set-Integral Loewner Order & Jensen Inequality** (`Matrix.setIntegral_mono_loewner`,
   `Matrix.setAverage_le_mul_of_subset`, `Matrix.posDef_setAverage_inv_le`): monotonicity of
   PSD matrix integrals and the averaged matrix Jensen bound `⟨W⟩_s⁻¹ ≤ ⟨W⁻¹⟩_s`.
3. **Continuous, Dyadic, and Strong Dyadic Matrix $A_2$ Classes** (`MeasureTheory.matrixA2PairTerm`,
   `MeasureTheory.eMatrixMuckenhouptA2Char`, `MeasureTheory.matrixMuckenhouptA2Char`,
   `MeasureTheory.IsMatrixMuckenhouptA2`, `MeasureTheory.eDyadicMatrixMuckenhouptA2Char`,
   `MeasureTheory.dyadicMatrixMuckenhouptA2Char`, `MeasureTheory.IsDyadicMatrixMuckenhouptA2`,
   `MeasureTheory.adjacentDyadicUnion`, `MeasureTheory.eStrongDyadicMatrixPairA2Char`,
   `MeasureTheory.strongDyadicMatrixPairA2Char`,
   `MeasureTheory.eStrongDyadicMatrixMuckenhouptA2Char`,
   `MeasureTheory.strongDyadicMatrixMuckenhouptA2Char`,
   `MeasureTheory.IsStrongDyadicMatrixA2Pair`): ENNReal-backed characteristics, congruence and
   inverse invariances, unit lower bounds, the inequality `[W]_{A_2} ≤ 16 [W]_{A_2}^{sd}`, and
   concrete positive and negative `Fin 2` witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  RealInnerProductSpace

/-! ### Section 1: Matrix LMI Equivalences, Congruence Invariance, and Integral Jensen -/

namespace Matrix

section LMIAndCongruence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a positive-semidefinite real matrix `M` and `Q ≥ 0`, `‖M‖ ≤ Q ↔ M ≤ Q • 1`. -/
theorem l2_opNorm_le_iff_le_smul_one {M : Matrix n n ℝ} (hM : M.PosSemidef) {Q : ℝ}
    (hQ : 0 ≤ Q) : ‖M‖ ≤ Q ↔ M ≤ Q • (1 : Matrix n n ℝ) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · constructor <;> intro _
    · rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((isHermitian_one.smul (IsSelfAdjoint.all Q)).sub hM.isHermitian) fun x ↦ ?_
      have hx : x = 0 := funext fun i ↦ (hE.false i).elim
      simp [hx]
    · simpa [Subsingleton.elim M 0] using hQ
  · rw [hM.l2_opNorm_eq_maxEigenvalue]
    constructor
    · intro hle
      rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isHermitian_one.smul (IsSelfAdjoint.all Q)).sub hM.isHermitian, fun x ↦ ?_⟩
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hdot := hM.isHermitian.dotProduct_le_maxEigenvalue_mul x
      have hx2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      nlinarith
    · intro hle
      obtain ⟨i, hi⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      set v : n → ℝ := (hM.isHermitian.eigenvectorBasis i : n → ℝ)
      have hv_norm : v ⬝ᵥ v = 1 := by
        have h := hM.isHermitian.eigenvectorBasis.norm_eq_one i
        rw [EuclideanSpace.norm_eq] at h
        have hsq : ∑ j : n, ‖(hM.isHermitian.eigenvectorBasis i).ofLp j‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) h
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
        simpa [dotProduct, v, Real.norm_eq_abs, sq] using hsq
      have hMv : M *ᵥ v = hM.isHermitian.eigenvalues i • v :=
        hM.isHermitian.mulVec_eigenvectorBasis i
      have hquad := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, hMv, hv_norm, mul_one] at hquad
      linarith

private lemma posDef_inv_sqrt_mul_mul_inv_sqrt {w v : Matrix n n ℝ} (hw : w.PosDef) :
    (CFC.sqrt w)⁻¹ * (CFC.sqrt w * v * CFC.sqrt w) * (CFC.sqrt w)⁻¹ = v := by
  let _ : Invertible (CFC.sqrt w) := (hw.isStrictlyPositive.isUnit_cfcSqrt w).invertible
  calc (CFC.sqrt w)⁻¹ * (CFC.sqrt w * v * CFC.sqrt w) * (CFC.sqrt w)⁻¹
      = ((CFC.sqrt w)⁻¹ * CFC.sqrt w) * v * (CFC.sqrt w * (CFC.sqrt w)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = v := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
        Matrix.mul_one]

private lemma posDef_inv_sqrt_mul_one_mul_inv_sqrt {w : Matrix n n ℝ} (hw : w.PosDef) :
    (CFC.sqrt w)⁻¹ * (1 : Matrix n n ℝ) * (CFC.sqrt w)⁻¹ = w⁻¹ := by
  have h := hw.inv_sub_eq_conjugate (0 : Matrix n n ℝ)
  simpa only [sub_zero, Matrix.mul_zero, Matrix.zero_mul] using h.symm

private lemma loewner_conj_le_iff {A B C : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) : A * B * A ≤ A * C * A ↔ B ≤ C := by
  let _ : Invertible A := hAu.invertible
  constructor <;> intro hle
  · have h := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same A⁻¹
    have hconj (X : Matrix n n ℝ) : A⁻¹ * (A * X * A) * A⁻¹ = X := by
      calc A⁻¹ * (A * X * A) * A⁻¹
          = (A⁻¹ * A) * X * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = X := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
    have heq : (A⁻¹)ᴴ * (A * C * A - A * B * A) * A⁻¹ = C - B := by
      rw [hA.inv.eq, Matrix.mul_sub, Matrix.sub_mul, hconj C, hconj B]
    exact Matrix.le_iff.mpr (heq ▸ h)
  · have h := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same A
    have heq : Aᴴ * (C - B) * A = A * C * A - A * B * A := by
      rw [hA.eq, Matrix.mul_sub, Matrix.sub_mul]
    exact Matrix.le_iff.mpr (heq ▸ h)

/-- **LMI characterization of the matrix $A_2$ pairing** (left form): for positive-definite `v, w`
and `Q ≥ 0`, `‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 ≤ Q ↔ v ≤ Q • w⁻¹`. -/
theorem l2_opNorm_sqrt_mul_sqrt_sq_le_iff {v w : Matrix n n ℝ} (hv : v.PosDef) (hw : w.PosDef)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 ≤ Q ↔ v ≤ Q • w⁻¹ := by
  set X : Matrix n n ℝ := CFC.sqrt v * CFC.sqrt w
  have hXv : (CFC.sqrt v).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg v)).isHermitian
  have hXw : (CFC.sqrt w).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg w)).isHermitian
  have hXX : star X * X = CFC.sqrt w * v * CFC.sqrt w := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, hXv.eq, hXw.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt v),
      CFC.sqrt_mul_sqrt_self v hv.posSemidef.nonneg, Matrix.mul_assoc]
  have hM_psd : (CFC.sqrt w * v * CFC.sqrt w).PosSemidef := by
    have h := hv.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt w)
    rwa [hXw.eq] at h
  have hnorm_sq : ‖X‖ ^ 2 = ‖CFC.sqrt w * v * CFC.sqrt w‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hXX]
  rw [hnorm_sq, l2_opNorm_le_iff_le_smul_one hM_psd hQ]
  have hunit : IsUnit (CFC.sqrt w)⁻¹ := by
    let _ : Invertible (CFC.sqrt w) := (hw.isStrictlyPositive.isUnit_cfcSqrt w).invertible
    exact ⟨⟨(CFC.sqrt w)⁻¹, CFC.sqrt w, Matrix.inv_mul_of_invertible _,
      Matrix.mul_inv_of_invertible _⟩, rfl⟩
  have heq : (CFC.sqrt w)⁻¹ * (Q • (1 : Matrix n n ℝ)) * (CFC.sqrt w)⁻¹ = Q • w⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, posDef_inv_sqrt_mul_one_mul_inv_sqrt hw]
  calc CFC.sqrt w * v * CFC.sqrt w ≤ Q • (1 : Matrix n n ℝ)
      ↔ (CFC.sqrt w)⁻¹ * (CFC.sqrt w * v * CFC.sqrt w) * (CFC.sqrt w)⁻¹ ≤
          (CFC.sqrt w)⁻¹ * (Q • (1 : Matrix n n ℝ)) * (CFC.sqrt w)⁻¹ :=
        (loewner_conj_le_iff hXw.inv hunit).symm
    _ ↔ v ≤ Q • w⁻¹ := by rw [posDef_inv_sqrt_mul_mul_inv_sqrt hw, heq]

/-- Symmetry of the product operator norm `‖CFC.sqrt v * CFC.sqrt w‖ = ‖CFC.sqrt w * CFC.sqrt v‖`.
-/
theorem l2_opNorm_sqrt_mul_sqrt_comm (v w : Matrix n n ℝ) :
    ‖CFC.sqrt v * CFC.sqrt w‖ = ‖CFC.sqrt w * CFC.sqrt v‖ := by
  have hXv : (CFC.sqrt v).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg v)).isHermitian
  have hXw : (CFC.sqrt w).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg w)).isHermitian
  have hstar : star (CFC.sqrt v * CFC.sqrt w) = CFC.sqrt w * CFC.sqrt v := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, hXv.eq, hXw.eq]
  rw [← hstar, norm_star]

/-- **LMI characterization of the matrix $A_2$ pairing** (right form): for positive-definite
`v, w` and `Q ≥ 0`, `‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 ≤ Q ↔ w ≤ Q • v⁻¹`. -/
theorem l2_opNorm_sqrt_mul_sqrt_sq_le_iff_right {v w : Matrix n n ℝ} (hv : v.PosDef)
    (hw : w.PosDef) {Q : ℝ} (hQ : 0 ≤ Q) :
    ‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 ≤ Q ↔ w ≤ Q • v⁻¹ := by
  rw [l2_opNorm_sqrt_mul_sqrt_comm, l2_opNorm_sqrt_mul_sqrt_sq_le_iff hw hv hQ]

/-- **Congruence invariance of the matrix $A_2$ pairing**: for invertible Hermitian `A` and
positive-definite `v, w`, `‖CFC.sqrt (A * v * A) * CFC.sqrt (A⁻¹ * w * A⁻¹)‖ =
‖CFC.sqrt v * CFC.sqrt w‖`. -/
theorem l2_opNorm_sqrt_mul_sqrt_conj_eq {A v w : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) (hv : v.PosDef) (hw : w.PosDef) :
    ‖CFC.sqrt (A * v * A) * CFC.sqrt (A⁻¹ * w * A⁻¹)‖ = ‖CFC.sqrt v * CFC.sqrt w‖ := by
  let _ : Invertible A := hAu.invertible
  have hvA : (A * v * A).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hAu).mpr hv
    rwa [Matrix.star_eq_conjTranspose, hA.eq] at h
  have hAu_inv : IsUnit A⁻¹ :=
    ⟨⟨A⁻¹, A, Matrix.inv_mul_of_invertible A, Matrix.mul_inv_of_invertible A⟩, rfl⟩
  have hwA : (A⁻¹ * w * A⁻¹).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hAu_inv).mpr hw
    rwa [Matrix.star_eq_conjTranspose, hA.inv.eq] at h
  have hinv_conj : (A⁻¹ * w * A⁻¹)⁻¹ = A * w⁻¹ * A := by
    apply Matrix.inv_eq_right_inv
    calc (A⁻¹ * w * A⁻¹) * (A * w⁻¹ * A)
        = A⁻¹ * w * (A⁻¹ * A) * w⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (w * w⁻¹) * A := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          have := hw.isUnit.invertible
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]
  have hsq_eq : ‖CFC.sqrt (A * v * A) * CFC.sqrt (A⁻¹ * w * A⁻¹)‖ ^ 2 =
      ‖CFC.sqrt v * CFC.sqrt w‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_sqrt_mul_sqrt_sq_le_iff hvA hwA (sq_nonneg _), hinv_conj,
        ← Matrix.smul_mul, ← Matrix.mul_smul, loewner_conj_le_iff hA hAu,
        ← l2_opNorm_sqrt_mul_sqrt_sq_le_iff hv hw (sq_nonneg _)]
    · rw [l2_opNorm_sqrt_mul_sqrt_sq_le_iff hv hw (sq_nonneg _),
        ← loewner_conj_le_iff hA hAu, Matrix.mul_smul, Matrix.smul_mul, ← hinv_conj,
        ← l2_opNorm_sqrt_mul_sqrt_sq_le_iff hvA hwA (sq_nonneg _)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

/-- Positive scalar rescaling invariance of the matrix $A_2$ pairing. -/
theorem l2_opNorm_sqrt_mul_sqrt_smul_eq {c : ℝ} (hc : 0 < c) {v w : Matrix n n ℝ}
    (hv : v.PosDef) (hw : w.PosDef) :
    ‖CFC.sqrt (c • v) * CFC.sqrt (c⁻¹ • w)‖ = ‖CFC.sqrt v * CFC.sqrt w‖ := by
  have hA : (Real.sqrt c • (1 : Matrix n n ℝ)).IsHermitian :=
    isHermitian_one.smul (IsSelfAdjoint.all _)
  have hAu : IsUnit (Real.sqrt c • (1 : Matrix n n ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne')
  have hinvA : (Real.sqrt c • (1 : Matrix n n ℝ))⁻¹ = (Real.sqrt c)⁻¹ • (1 : Matrix n n ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul]
  have h1 : (Real.sqrt c • (1 : Matrix n n ℝ)) * v * (Real.sqrt c • (1 : Matrix n n ℝ)) =
      c • v := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Real.mul_self_sqrt hc.le]
  have h2 : (Real.sqrt c • (1 : Matrix n n ℝ))⁻¹ * w * (Real.sqrt c • (1 : Matrix n n ℝ))⁻¹ =
      c⁻¹ • w := by
    rw [hinvA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      ← mul_inv, Real.mul_self_sqrt hc.le]
  simpa only [h1, h2] using l2_opNorm_sqrt_mul_sqrt_conj_eq hA hAu hv hw

end LMIAndCongruence

section MatrixJensen

variable {α n : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype n] [DecidableEq n]

private noncomputable def evalEuclideanCLM' (v : EuclideanSpace ℝ n) :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.toEuclideanLin v, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }

private lemma evalEuclideanCLM'_apply (v : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    evalEuclideanCLM' v A = A.toEuclideanLin v := rfl

private lemma ae_restrict_of_forall_mem_pred' {β : Type*} [MeasurableSpace β]
    [NormedAddCommGroup β] [BorelSpace β] {W : α → β} {s : Set α}
    (hmeas : AEStronglyMeasurable W (μ.restrict s)) {P : Set β}
    (hP_meas : MeasurableSet P) (hP : ∀ x ∈ s, W x ∈ P) :
    ∀ᵐ x ∂(μ.restrict s), W x ∈ P := by
  set W' := hmeas.mk W
  have hEq : W =ᵐ[μ.restrict s] W' := hmeas.ae_eq_mk
  obtain ⟨T, hET, hT_meas, hT_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
  rw [Measure.restrict_apply hT_meas] at hT_null
  have hzero : (μ.restrict s) (W' ⁻¹' P)ᶜ = 0 := by
    rw [Measure.restrict_apply (hmeas.stronglyMeasurable_mk.measurable hP_meas).compl]
    exact measure_mono_null (s := (W' ⁻¹' P)ᶜ ∩ s) (t := T ∩ s) (fun x ⟨hxA, hxs⟩ ↦
      ⟨hET fun hW ↦ hxA (show W' x ∈ P by rw [← hW]; exact hP x hxs), hxs⟩) hT_null
  exact hEq.symm.mp ((ae_iff.mpr hzero).mono fun _ hx hEqx ↦ hEqx ▸ hx)

private lemma dotProduct_mulVec_eq_inner' (A : Matrix n n ℝ) (v : n → ℝ) :
    star v ⬝ᵥ A *ᵥ v = ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  rw [← toEuclideanCLM_apply, inner_toEuclideanCLM, star_trivial]

private lemma toEuclideanLin_mulVec (A B : Matrix n n ℝ) (w : EuclideanSpace ℝ n) :
    A.toEuclideanLin (B.toEuclideanLin w) = (A * B).toEuclideanLin w := by
  ext i
  change (A *ᵥ (B *ᵥ w.ofLp)) i = ((A * B) *ᵥ w.ofLp) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply (w : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin w = w := by
  ext i; simp

private lemma inner_toEuclideanLin_left {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ n) : ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  have htr : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  have hsym : ∀ i j, M j i = M i j := fun i j ↦ by
    have := congrFun (congrFun htr i) j
    simpa [Matrix.transpose_apply] using this
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change y.ofLp ⬝ᵥ star (M *ᵥ x.ofLp) = (M *ᵥ y.ofLp) ⬝ᵥ star x.ofLp
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsym i j]; ring

/-- Loewner monotonicity of set integrals of positive-semidefinite matrix fields. -/
theorem setIntegral_mono_loewner {W : α → Matrix n n ℝ} {s t : Set α} (hst : s ⊆ t)
    (hW : IntegrableOn W t μ) (hP : ∀ x ∈ t, (W x).PosSemidef) :
    ∫ x in s, W x ∂μ ≤ ∫ x in t, W x ∂μ := by
  have hWs : IntegrableOn W s μ := hW.mono_set hst
  have hPs := posSemidef_setIntegral hWs fun x hx ↦ hP x (hst hx)
  have hPt := posSemidef_setIntegral hW hP
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPt.isHermitian.sub hPs.isHermitian, fun v ↦ ?_⟩
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  let g : α → ℝ := fun x ↦ ⟪u, (W x).toEuclideanLin u⟫_ℝ
  have hg_int : IntegrableOn g t μ :=
    (innerSL ℝ u).integrable_comp ((evalEuclideanCLM' u).integrable_comp hW)
  have hP_ae : ∀ᵐ x ∂μ.restrict t, (W x).PosSemidef :=
    ae_restrict_of_forall_mem_pred' hW.aestronglyMeasurable
      isClosed_setOfPred_posSemidef.measurableSet hP
  have hg_nn : ∀ᵐ x ∂μ.restrict t, 0 ≤ g x := hP_ae.mono fun x hx ↦ by
    change 0 ≤ ⟪u, (W x).toEuclideanLin u⟫_ℝ
    rw [← dotProduct_mulVec_eq_inner']
    exact hx.dotProduct_mulVec_nonneg v
  have hmono := setIntegral_mono_set hg_int hg_nn (ae_of_all _ hst)
  have hsub : 0 ≤ (∫ x in t, g x ∂μ) - (∫ x in s, g x ∂μ) := sub_nonneg.mpr hmono
  dsimp only [g] at hsub
  rw [← inner_setIntegral_toEuclideanLin hW u u, ← inner_setIntegral_toEuclideanLin hWs u u] at hsub
  have hsub' : 0 ≤ star v ⬝ᵥ (∫ x in t, W x ∂μ) *ᵥ v -
      star v ⬝ᵥ (∫ x in s, W x ∂μ) *ᵥ v := by
    rw [dotProduct_mulVec_eq_inner', dotProduct_mulVec_eq_inner']; exact hsub
  simpa only [star_trivial, sub_mulVec, dotProduct_sub] using hsub'

/-- Scaled average comparison `⨍ x in s, W x ∂μ ≤ C • ⨍ x in t, W x ∂μ` when `s ⊆ t` and
`μ.real t ≤ C * μ.real s`. -/
theorem setAverage_le_mul_of_subset {W : α → Matrix n n ℝ} {s t : Set α} (hst : s ⊆ t)
    (hW : IntegrableOn W t μ) (hP : ∀ x ∈ t, (W x).PosSemidef)
    (hs0 : 0 < μ s) (ht_top : μ t ≠ ⊤) {C : ℝ} (hC : μ.real t ≤ C * μ.real s) :
    ⨍ x in s, W x ∂μ ≤ C • ⨍ x in t, W x ∂μ := by
  have hs_top : μ s ≠ ⊤ := ne_top_of_le_ne_top ht_top (measure_mono hst)
  have hs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hs_top
  have ht_pos : 0 < μ.real t := ENNReal.toReal_pos (hs0.trans_le (measure_mono hst)).ne' ht_top
  have hmono := setIntegral_mono_loewner hst hW hP
  have hsmul := smul_le_smul_of_nonneg_left hmono (inv_nonneg.mpr hs_pos.le)
  have hPt : (⨍ x in t, W x ∂μ).PosSemidef := posSemidef_setAverage hW hP
  have hC_ge : μ.real t / μ.real s ≤ C := (div_le_iff₀ hs_pos).mpr hC
  have h1 : (μ.real s)⁻¹ • ∫ x in s, W x ∂μ ≤ (μ.real s)⁻¹ • ∫ x in t, W x ∂μ := hsmul
  have h2 : (μ.real s)⁻¹ • ∫ x in t, W x ∂μ = (μ.real t / μ.real s) • ⨍ x in t, W x ∂μ := by
    rw [setAverage_eq, smul_smul]
    congr 1
    field_simp [ht_pos.ne']
  have h3 : (μ.real t / μ.real s) • ⨍ x in t, W x ∂μ ≤ C • ⨍ x in t, W x ∂μ := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hPt.smul (sub_nonneg.mpr hC_ge)
  rw [setAverage_eq]
  exact h1.trans (h2.symm ▸ h3)

/-- **Matrix Jensen inequality for inversion**: for a positive-definite integrable matrix field
`W` with integrable inverse `W⁻¹` on a positive finite-measure set `s`,
`(⨍ x in s, W x ∂μ)⁻¹ ≤ ⨍ x in s, (W x)⁻¹ ∂μ`. -/
theorem posDef_setAverage_inv_le {W : α → Matrix n n ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (hWinv : IntegrableOn (fun x ↦ (W x)⁻¹) s μ)
    (hs0 : 0 < μ s) (hsTop : μ s ≠ ⊤) (hP : ∀ x ∈ s, (W x).PosDef) :
    (⨍ x in s, W x ∂μ)⁻¹ ≤ ⨍ x in s, (W x)⁻¹ ∂μ := by
  set A : Matrix n n ℝ := ⨍ x in s, W x ∂μ
  set B : Matrix n n ℝ := ⨍ x in s, (W x)⁻¹ ∂μ
  have hA : A.PosDef := posDef_setAverage hW hs0 hsTop hP
  have hB : B.PosDef := posDef_setAverage hWinv hs0 hsTop fun x hx ↦ (hP x hx).inv
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hB.isHermitian.sub hA.inv.isHermitian, fun e ↦ ?_⟩
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 e
  let u : EuclideanSpace ℝ n := A⁻¹.toEuclideanLin v
  let g₁ : α → ℝ := fun x ↦ ⟪u, (W x).toEuclideanLin u⟫_ℝ
  let g₂ : α → ℝ := fun x ↦ ⟪v, (W x)⁻¹.toEuclideanLin v⟫_ℝ
  let g : α → ℝ := fun x ↦ g₁ x - 2 * ⟪u, v⟫_ℝ + g₂ x
  have hg₁_int : IntegrableOn g₁ s μ :=
    (innerSL ℝ u).integrable_comp ((evalEuclideanCLM' u).integrable_comp hW)
  have hg₂_int : IntegrableOn g₂ s μ :=
    (innerSL ℝ v).integrable_comp ((evalEuclideanCLM' v).integrable_comp hWinv)
  have hgc_int : IntegrableOn (fun _ : α ↦ 2 * ⟪u, v⟫_ℝ) s μ :=
    integrableOn_const hsTop
  have hg_int : IntegrableOn g s μ := (hg₁_int.sub hgc_int).add hg₂_int
  have hg_nn : ∀ x ∈ s, 0 ≤ g x := fun x hx ↦ by
    have hWx := hP x hx
    let S : Matrix n n ℝ := CFC.sqrt (W x)
    let Sinv : Matrix n n ℝ := (CFC.sqrt (W x))⁻¹
    have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W x))).isHermitian
    have hSS : S * S = W x := CFC.sqrt_mul_sqrt_self (W x) hWx.posSemidef.nonneg
    have hSSinv : S * Sinv = 1 := by
      let _ : Invertible S := (hWx.isStrictlyPositive.isUnit_cfcSqrt (W x)).invertible
      exact Matrix.mul_inv_of_invertible S
    have hSinvSinv : Sinv * Sinv = (W x)⁻¹ := by
      have hsq : Sinv = CFC.sqrt (W x)⁻¹ := hWx.posSemidef.inv_sqrt
      rw [hsq]
      exact CFC.sqrt_mul_sqrt_self (W x)⁻¹ hWx.inv.posSemidef.nonneg
    have h1 : ⟪S.toEuclideanLin u, S.toEuclideanLin u⟫_ℝ = g₁ x := by
      rw [inner_toEuclideanLin_left hS, toEuclideanLin_mulVec, hSS]
    have h2 : ⟪S.toEuclideanLin u, Sinv.toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
      rw [inner_toEuclideanLin_left hS, toEuclideanLin_mulVec, hSSinv, toEuclideanLin_one_apply]
    have h3 : ⟪Sinv.toEuclideanLin v, Sinv.toEuclideanLin v⟫_ℝ = g₂ x := by
      rw [inner_toEuclideanLin_left hS.inv, toEuclideanLin_mulVec, hSinvSinv]
    have hsq : 0 ≤ ‖S.toEuclideanLin u - Sinv.toEuclideanLin v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    have hnorm : ‖S.toEuclideanLin u‖ ^ 2 - 2 * ⟪S.toEuclideanLin u, Sinv.toEuclideanLin v⟫_ℝ +
        ‖Sinv.toEuclideanLin v‖ ^ 2 = g x := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, h2, h3]
    exact hnorm ▸ hsq
  have hint_nn : 0 ≤ ∫ x in s, g x ∂μ :=
    integral_nonneg_of_ae <| (ae_restrict_of_forall_mem_pred' hg_int.aestronglyMeasurable
      measurableSet_Ici hg_nn).mono fun _ hx ↦ hx
  have havg_nn : 0 ≤ ⨍ x in s, g x ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hint_nn
  have hμs_pos : 0 < μ.real s := ENNReal.toReal_pos hs0.ne' hsTop
  have hc_avg : ⨍ _ in s, (2 * ⟪u, v⟫_ℝ) ∂μ = 2 * ⟪u, v⟫_ℝ := by
    rw [setAverage_eq, setIntegral_const, smul_smul, inv_mul_cancel₀ hμs_pos.ne', one_smul]
  have havg_eq : ⨍ x in s, g x ∂μ =
      ⟪u, A.toEuclideanLin u⟫_ℝ - 2 * ⟪u, v⟫_ℝ + ⟪v, B.toEuclideanLin v⟫_ℝ := by
    rw [setAverage_eq, show ∫ x in s, g x ∂μ =
        (∫ x in s, g₁ x - 2 * ⟪u, v⟫_ℝ ∂μ) + ∫ x in s, g₂ x ∂μ from
        integral_add (hg₁_int.sub hgc_int) hg₂_int,
      smul_add, integral_sub hg₁_int hgc_int, smul_sub,
      ← setAverage_eq, ← setAverage_eq, ← setAverage_eq, hc_avg,
      inner_setAverage_toEuclideanLin hW u u, inner_setAverage_toEuclideanLin hWinv v v]
  have hAu : A.toEuclideanLin u = v := by
    simp only [u, ← toEuclideanCLM_apply]
    exact toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA.det_pos.ne' v
  have huv : ⟪u, v⟫_ℝ = ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ := by
    change ⟪A⁻¹.toEuclideanLin v, v⟫_ℝ = ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ
    exact real_inner_comm _ _
  rw [havg_eq, hAu, huv] at havg_nn
  have hfin : 0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ - ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ := by linarith
  rw [← dotProduct_mulVec_eq_inner', ← dotProduct_mulVec_eq_inner'] at hfin
  simpa only [star_trivial, sub_mulVec, dotProduct_sub] using hfin

end MatrixJensen

end Matrix

/-! ### Section 2: Adjacent Dyadic Unions and Interval Covering -/

namespace MeasureTheory

/-- Union of two adjacent 1D dyadic intervals of the same level `ℓ`:
`dyadicInterval1D ℓ a ∪ dyadicInterval1D ℓ (a + 1)`. -/
noncomputable def adjacentDyadicUnion (ℓ a : ℤ) : Set ℝ :=
  dyadicInterval1D ℓ a ∪ dyadicInterval1D ℓ (a + 1)

theorem adjacentDyadicUnion_def (ℓ a : ℤ) :
    adjacentDyadicUnion ℓ a = dyadicInterval1D ℓ a ∪ dyadicInterval1D ℓ (a + 1) := rfl

/-- Endpoint half-open interval form `Ico (a * 2^(-ℓ)) ((a + 2) * 2^(-ℓ))` of
`adjacentDyadicUnion ℓ a`. -/
theorem adjacentDyadicUnion_eq_Ico (ℓ a : ℤ) :
    adjacentDyadicUnion ℓ a =
      Set.Ico ((a : ℝ) * (2 : ℝ) ^ (-ℓ)) (((a : ℝ) + 2) * (2 : ℝ) ^ (-ℓ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := zpow_pos two_pos _
  rw [adjacentDyadicUnion_def, dyadicInterval1D_def, dyadicInterval1D_def]
  push_cast
  have h1 : (a : ℝ) * (2 : ℝ) ^ (-ℓ) ≤ ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := by nlinarith
  have h2 : ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) ≤ ((a : ℝ) + 1 + 1) * (2 : ℝ) ^ (-ℓ) := by nlinarith
  rw [Set.Ico_union_Ico_eq_Ico h1 h2]; ring_nf

/-- Measurability of `adjacentDyadicUnion ℓ a`. -/
@[measurability] theorem measurableSet_adjacentDyadicUnion (ℓ a : ℤ) :
    MeasurableSet (adjacentDyadicUnion ℓ a) := by
  rw [adjacentDyadicUnion_eq_Ico]; exact measurableSet_Ico

/-- Lebesgue measure of `adjacentDyadicUnion ℓ a`. -/
theorem volume_adjacentDyadicUnion (ℓ a : ℤ) :
    volume (adjacentDyadicUnion ℓ a) = ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ (-ℓ)) := by
  rw [adjacentDyadicUnion_eq_Ico, Real.volume_Ico]; congr 1; ring

/-- Real Lebesgue measure of `adjacentDyadicUnion ℓ a`. -/
theorem volume_real_adjacentDyadicUnion (ℓ a : ℤ) :
    volume.real (adjacentDyadicUnion ℓ a) = (2 : ℝ) * (2 : ℝ) ^ (-ℓ) := by
  rw [measureReal_def, volume_adjacentDyadicUnion,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (zpow_nonneg zero_le_two _))]

/-- Positivity of Lebesgue measure on `adjacentDyadicUnion ℓ a`. -/
theorem volume_adjacentDyadicUnion_pos (ℓ a : ℤ) :
    0 < volume (adjacentDyadicUnion ℓ a) := by
  rw [volume_adjacentDyadicUnion]
  exact ENNReal.ofReal_pos.mpr (mul_pos two_pos (zpow_pos two_pos _))

/-- Finiteness of Lebesgue measure on `adjacentDyadicUnion ℓ a`. -/
theorem volume_adjacentDyadicUnion_ne_top (ℓ a : ℤ) :
    volume (adjacentDyadicUnion ℓ a) ≠ ⊤ := by
  rw [volume_adjacentDyadicUnion]; exact ENNReal.ofReal_ne_top

/-- Every 1D dyadic interval is an adjacent union of its two dyadic children. -/
theorem dyadicInterval1D_eq_adjacentDyadicUnion (ℓ a : ℤ) :
    dyadicInterval1D ℓ a = adjacentDyadicUnion (ℓ + 1) (2 * a) := by
  rw [dyadicInterval1D_eq_even_union_odd, dyadicInterval1DEven_def, dyadicInterval1DOdd_def,
    adjacentDyadicUnion_def]

/-- Every `UnitDyadic` interval is an adjacent union of its two dyadic children. -/
theorem unitDyadic_toSet_eq_adjacentDyadicUnion (I : UnitDyadic) :
    I.toSet = adjacentDyadicUnion ((I.level : ℤ) + 1) (2 * (I.idx : ℤ)) := by
  rw [UnitDyadic.toSet_def, dyadicInterval1D_eq_adjacentDyadicUnion]

/-- Any bounded interval `[α, β)` (`α < β`) is contained in an adjacent dyadic union
`adjacentDyadicUnion ℓ a` of length strictly less than `4 * (β - α)`. -/
theorem exists_adjacentDyadicUnion_superset_and_length_lt {α β : ℝ} (hab : α < β) :
    ∃ ℓ a : ℤ, Set.Ico α β ⊆ adjacentDyadicUnion ℓ a ∧
      volume.real (adjacentDyadicUnion ℓ a) < 4 * (β - α) := by
  set L : ℝ := β - α
  have hL : 0 < L := sub_pos.mpr hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set m : ℤ := ⌈Real.log L / Real.log 2⌉
  set ℓ : ℤ := -m
  have hm_ge : Real.log L / Real.log 2 ≤ (m : ℝ) := Int.le_ceil _
  have hm_lt : (m : ℝ) < Real.log L / Real.log 2 + 1 := Int.ceil_lt_add_one _
  have h2_ge : L ≤ (2 : ℝ) ^ (-ℓ) := by
    rw [show -ℓ = m by ring, ← Real.rpow_intCast]
    calc L = Real.exp (Real.log L) := (Real.exp_log hL).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp hm_ge)
      _ = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have h2_lt : (2 : ℝ) ^ (-ℓ) < 2 * L := by
    rw [show -ℓ = m by ring, ← Real.rpow_intCast, Real.rpow_def_of_pos two_pos]
    have hmul : Real.log 2 * (m : ℝ) < Real.log L + Real.log 2 := by
      have h1 := (mul_lt_mul_of_pos_left hm_lt hlog2)
      rwa [mul_add, mul_div_cancel₀ _ hlog2.ne', mul_one] at h1
    calc Real.exp (Real.log 2 * (m : ℝ)) < Real.exp (Real.log L + Real.log 2) :=
          Real.exp_lt_exp.mpr hmul
      _ = L * 2 := by rw [Real.exp_add, Real.exp_log hL, Real.exp_log two_pos]
      _ = 2 * L := mul_comm _ _
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos two_pos ℓ
  have h2ml_pos : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := zpow_pos two_pos (-ℓ)
  set a : ℤ := ⌊α * (2 : ℝ) ^ ℓ⌋
  have ha_le : (a : ℝ) * (2 : ℝ) ^ (-ℓ) ≤ α := by
    have h1 := Int.floor_le (α * (2 : ℝ) ^ ℓ)
    calc (a : ℝ) * (2 : ℝ) ^ (-ℓ) ≤ (α * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-ℓ) :=
          mul_le_mul_of_nonneg_right h1 h2ml_pos.le
      _ = α := by rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have ha_lt : α < ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := by
    have h1 := Int.lt_floor_add_one (α * (2 : ℝ) ^ ℓ)
    calc α = (α * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-ℓ) := by
          rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
      _ < ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) := mul_lt_mul_of_pos_right h1 h2ml_pos
  have hb_lt : β < ((a : ℝ) + 2) * (2 : ℝ) ^ (-ℓ) := by
    calc β = α + L := by ring
      _ < ((a : ℝ) + 1) * (2 : ℝ) ^ (-ℓ) + (2 : ℝ) ^ (-ℓ) := add_lt_add_of_lt_of_le ha_lt h2_ge
      _ = ((a : ℝ) + 2) * (2 : ℝ) ^ (-ℓ) := by ring
  refine ⟨ℓ, a, ?_, ?_⟩
  · rw [adjacentDyadicUnion_eq_Ico]
    exact Set.Ico_subset_Ico ha_le hb_lt.le
  · rw [volume_real_adjacentDyadicUnion]
    linarith

end MeasureTheory

/-! ### Section 3: Matrix $A_2$, Dyadic $A_2$, and Strong Dyadic $A_2$ Classes -/

namespace MeasureTheory

section MatrixA2Classes

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Single-interval matrix $A_2$ pairing `‖CFC.sqrt V * CFC.sqrt W‖ ^ 2`. -/
noncomputable def matrixA2PairTerm (V W : Matrix n n ℝ) : ℝ :=
  ‖CFC.sqrt V * CFC.sqrt W‖ ^ 2

@[simp, grind =]
theorem matrixA2PairTerm_def (V W : Matrix n n ℝ) :
    matrixA2PairTerm V W = ‖CFC.sqrt V * CFC.sqrt W‖ ^ 2 := rfl

/-- Nonnegativity of `matrixA2PairTerm`. -/
theorem matrixA2PairTerm_nonneg (V W : Matrix n n ℝ) : 0 ≤ matrixA2PairTerm V W := sq_nonneg _

/-- Symmetry `matrixA2PairTerm V W = matrixA2PairTerm W V`. -/
theorem matrixA2PairTerm_comm (V W : Matrix n n ℝ) :
    matrixA2PairTerm V W = matrixA2PairTerm W V := by
  rw [matrixA2PairTerm_def, matrixA2PairTerm_def, Matrix.l2_opNorm_sqrt_mul_sqrt_comm]

/-- Left LMI equivalence `matrixA2PairTerm V W ≤ Q ↔ V ≤ Q • W⁻¹` for positive-definite
`V, W` and `Q ≥ 0`. -/
theorem matrixA2PairTerm_le_iff {V W : Matrix n n ℝ} (hV : V.PosDef) (hW : W.PosDef)
    {Q : ℝ} (hQ : 0 ≤ Q) : matrixA2PairTerm V W ≤ Q ↔ V ≤ Q • W⁻¹ :=
  Matrix.l2_opNorm_sqrt_mul_sqrt_sq_le_iff hV hW hQ

/-- Right LMI equivalence `matrixA2PairTerm V W ≤ Q ↔ W ≤ Q • V⁻¹` for positive-definite
`V, W` and `Q ≥ 0`. -/
theorem matrixA2PairTerm_le_iff_right {V W : Matrix n n ℝ} (hV : V.PosDef) (hW : W.PosDef)
    {Q : ℝ} (hQ : 0 ≤ Q) : matrixA2PairTerm V W ≤ Q ↔ W ≤ Q • V⁻¹ :=
  Matrix.l2_opNorm_sqrt_mul_sqrt_sq_le_iff_right hV hW hQ

/-- Congruence invariance of `matrixA2PairTerm` under `V ↦ A * V * A`, `W ↦ A⁻¹ * W * A⁻¹`. -/
theorem matrixA2PairTerm_conj {A V W : Matrix n n ℝ} (hA : A.IsHermitian) (hAu : IsUnit A)
    (hV : V.PosDef) (hW : W.PosDef) :
    matrixA2PairTerm (A * V * A) (A⁻¹ * W * A⁻¹) = matrixA2PairTerm V W := by
  rw [matrixA2PairTerm_def, matrixA2PairTerm_def,
    Matrix.l2_opNorm_sqrt_mul_sqrt_conj_eq hA hAu hV hW]

/-- Positive scalar rescaling invariance of `matrixA2PairTerm`. -/
theorem matrixA2PairTerm_smul {c : ℝ} (hc : 0 < c) {V W : Matrix n n ℝ}
    (hV : V.PosDef) (hW : W.PosDef) :
    matrixA2PairTerm (c • V) (c⁻¹ • W) = matrixA2PairTerm V W := by
  rw [matrixA2PairTerm_def, matrixA2PairTerm_def, Matrix.l2_opNorm_sqrt_mul_sqrt_smul_eq hc hV hW]

/-- Lower bound `1 ≤ matrixA2PairTerm (⨍ x in s, W x) (⨍ x in s, (W x)⁻¹)` on nonempty `n`. -/
theorem one_le_matrixA2PairTerm_setAverage [Nonempty n] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {W : α → Matrix n n ℝ} {s : Set α}
    (hW : IntegrableOn W s μ) (hWinv : IntegrableOn (fun x ↦ (W x)⁻¹) s μ)
    (hs0 : 0 < μ s) (hsTop : μ s ≠ ⊤) (hP : ∀ x ∈ s, (W x).PosDef) :
    1 ≤ matrixA2PairTerm (⨍ x in s, W x ∂μ) (⨍ x in s, (W x)⁻¹ ∂μ) := by
  have hA : (⨍ x in s, W x ∂μ).PosDef := Matrix.posDef_setAverage hW hs0 hsTop hP
  have hB : (⨍ x in s, (W x)⁻¹ ∂μ).PosDef :=
    Matrix.posDef_setAverage hWinv hs0 hsTop fun x hx ↦ (hP x hx).inv
  have hJ := Matrix.posDef_setAverage_inv_le hW hWinv hs0 hsTop hP
  by_contra! hlt
  have hlo := (matrixA2PairTerm_le_iff_right hA hB (matrixA2PairTerm_nonneg _ _)).mp le_rfl
  set q := matrixA2PairTerm (⨍ x in s, W x ∂μ) (⨍ x in s, (W x)⁻¹ ∂μ)
  have hdiff : ((q - 1) • (⨍ x in s, W x ∂μ)⁻¹).PosSemidef := by
    have h1 : ((⨍ x in s, (W x)⁻¹ ∂μ) - (⨍ x in s, W x ∂μ)⁻¹).PosSemidef := Matrix.le_iff.mp hJ
    have h2 : (q • (⨍ x in s, W x ∂μ)⁻¹ - (⨍ x in s, (W x)⁻¹ ∂μ)).PosSemidef :=
      Matrix.le_iff.mp hlo
    convert h2.add h1 using 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  obtain ⟨i0⟩ := ‹Nonempty n›
  have hpos := hA.inv.diag_pos (i := i0)
  have hq_diag := hdiff.dotProduct_mulVec_nonneg (Pi.single i0 (1 : ℝ))
  have hval : star (Pi.single i0 (1 : ℝ)) ⬝ᵥ
      (((q - 1) • (⨍ x in s, W x ∂μ)⁻¹) *ᵥ Pi.single i0 (1 : ℝ)) =
      (q - 1) * (⨍ x in s, W x ∂μ)⁻¹ i0 i0 := by
    rw [star_trivial, dotProduct, Finset.sum_eq_single i0 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Pi.single_eq_same, one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.sum_eq_single i0 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  rw [hval] at hq_diag
  nlinarith

/-- Extended-real continuous matrix $A_2$ characteristic `[W]_{A_2}` over all `Ico a b`
(`a < b`). -/
noncomputable def eMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b),
    ENNReal.ofReal (matrixA2PairTerm (⨍ x in Set.Ico a b, W x) (⨍ x in Set.Ico a b, (W x)⁻¹))

/-- Real-valued continuous matrix $A_2$ characteristic `(eMatrixMuckenhouptA2Char W).toReal`. -/
noncomputable def matrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ :=
  (eMatrixMuckenhouptA2Char W).toReal

/-- Quantitative matrix Muckenhoupt $A_2$ predicate on `ℝ`: `W` and `W⁻¹` are locally
integrable, `W(x) > 0` everywhere, and `[W]_{A_2} < ∞`. -/
def IsMatrixMuckenhouptA2 (W : ℝ → Matrix n n ℝ) : Prop :=
  Measurable W ∧ LocallyIntegrable W volume ∧ LocallyIntegrable (fun x ↦ (W x)⁻¹) volume ∧
    (∀ x, (W x).PosDef) ∧ eMatrixMuckenhouptA2Char W < ⊤

/-- Extended-real dyadic matrix $A_2$ characteristic `[W]_{A_2}^{dy}` over `UnitDyadic`. -/
noncomputable def eDyadicMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ≥0∞ :=
  ⨆ I : UnitDyadic,
    ENNReal.ofReal (matrixA2PairTerm (⨍ x in I.toSet, W x) (⨍ x in I.toSet, (W x)⁻¹))

/-- Real-valued dyadic matrix $A_2$ characteristic
`(eDyadicMatrixMuckenhouptA2Char W).toReal`. -/
noncomputable def dyadicMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ :=
  (eDyadicMatrixMuckenhouptA2Char W).toReal

/-- Dyadic matrix Muckenhoupt $A_2$ predicate on `[0, 1)`: `W` and `W⁻¹` are integrable on
`[0, 1)`, `W(x) > 0` on `[0, 1)`, and `[W]_{A_2}^{dy} < ∞`. -/
def IsDyadicMatrixMuckenhouptA2 (W : ℝ → Matrix n n ℝ) : Prop :=
  Measurable W ∧ IntegrableOn W (Set.Ico 0 1) volume ∧
    IntegrableOn (fun x ↦ (W x)⁻¹) (Set.Ico 0 1) volume ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1, (W x).PosDef) ∧ eDyadicMatrixMuckenhouptA2Char W < ⊤

/-- Extended-real strong dyadic two-weight $A_2$ characteristic `[V, W]_{A_2}^{sd}` over all
adjacent dyadic unions `adjacentDyadicUnion ℓ a`. -/
noncomputable def eStrongDyadicMatrixPairA2Char (V W : ℝ → Matrix n n ℝ) : ℝ≥0∞ :=
  ⨆ (ℓ : ℤ) (a : ℤ), ENNReal.ofReal
    (matrixA2PairTerm (⨍ x in adjacentDyadicUnion ℓ a, V x)
      (⨍ x in adjacentDyadicUnion ℓ a, W x))

/-- Real-valued strong dyadic two-weight $A_2$ characteristic. -/
noncomputable def strongDyadicMatrixPairA2Char (V W : ℝ → Matrix n n ℝ) : ℝ :=
  (eStrongDyadicMatrixPairA2Char V W).toReal

/-- Extended-real strong dyadic one-weight $A_2$ characteristic `[W]_{A_2}^{sd}`. -/
noncomputable def eStrongDyadicMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ≥0∞ :=
  eStrongDyadicMatrixPairA2Char (fun x ↦ (W x)⁻¹) W

/-- Real-valued strong dyadic one-weight $A_2$ characteristic. -/
noncomputable def strongDyadicMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) : ℝ :=
  (eStrongDyadicMatrixMuckenhouptA2Char W).toReal

/-- Strong dyadic two-weight $A_2$ predicate `(V, W) ∈ A_2^{sd}` on `ℝ`. -/
def IsStrongDyadicMatrixA2Pair (V W : ℝ → Matrix n n ℝ) : Prop :=
  Measurable V ∧ Measurable W ∧ LocallyIntegrable V volume ∧ LocallyIntegrable W volume ∧
    (∀ x, (V x).PosDef) ∧ (∀ x, (W x).PosDef) ∧ eStrongDyadicMatrixPairA2Char V W < ⊤

@[simp, grind =]
theorem isMatrixMuckenhouptA2_iff {W : ℝ → Matrix n n ℝ} :
    IsMatrixMuckenhouptA2 W ↔ Measurable W ∧ LocallyIntegrable W volume ∧
      LocallyIntegrable (fun x ↦ (W x)⁻¹) volume ∧ (∀ x, (W x).PosDef) ∧
      eMatrixMuckenhouptA2Char W < ⊤ := Iff.rfl

@[simp, grind =]
theorem isDyadicMatrixMuckenhouptA2_iff {W : ℝ → Matrix n n ℝ} :
    IsDyadicMatrixMuckenhouptA2 W ↔ Measurable W ∧ IntegrableOn W (Set.Ico 0 1) volume ∧
      IntegrableOn (fun x ↦ (W x)⁻¹) (Set.Ico 0 1) volume ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, (W x).PosDef) ∧ eDyadicMatrixMuckenhouptA2Char W < ⊤ := Iff.rfl

@[simp, grind =]
theorem isStrongDyadicMatrixA2Pair_iff {V W : ℝ → Matrix n n ℝ} :
    IsStrongDyadicMatrixA2Pair V W ↔ Measurable V ∧ Measurable W ∧
      LocallyIntegrable V volume ∧ LocallyIntegrable W volume ∧
      (∀ x, (V x).PosDef) ∧ (∀ x, (W x).PosDef) ∧ eStrongDyadicMatrixPairA2Char V W < ⊤ := Iff.rfl

/-- Sufficient criterion for `IsMatrixMuckenhouptA2 W` from a uniform `Ico` bound `Q`. -/
theorem isMatrixMuckenhouptA2_of_forall_le {W : ℝ → Matrix n n ℝ} (hWm : Measurable W)
    (hWi : LocallyIntegrable W volume) (hWii : LocallyIntegrable (fun x ↦ (W x)⁻¹) volume)
    (hWp : ∀ x, (W x).PosDef) {Q : ℝ}
    (hQ : ∀ a b : ℝ, a < b →
      matrixA2PairTerm (⨍ x in Set.Ico a b, W x) (⨍ x in Set.Ico a b, (W x)⁻¹) ≤ Q) :
    IsMatrixMuckenhouptA2 W ∧ eMatrixMuckenhouptA2Char W ≤ ENNReal.ofReal Q ∧
      matrixMuckenhouptA2Char W ≤ Q := by
  have hQ0 : 0 ≤ Q := (matrixA2PairTerm_nonneg _ _).trans (hQ 0 1 zero_lt_one)
  have he : eMatrixMuckenhouptA2Char W ≤ ENNReal.ofReal Q :=
    iSup₂_le fun a b ↦ iSup_le fun hab ↦ ENNReal.ofReal_le_ofReal (hQ a b hab)
  have hlt : eMatrixMuckenhouptA2Char W < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hWm, hWi, hWii, hWp, hlt⟩, he, ?_⟩
  rw [matrixMuckenhouptA2Char]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hQ0)

/-- Sufficient criterion for `IsDyadicMatrixMuckenhouptA2 W` from a uniform `UnitDyadic` bound `Q`.
-/
theorem isDyadicMatrixMuckenhouptA2_of_forall_le {W : ℝ → Matrix n n ℝ} (hWm : Measurable W)
    (hWi : IntegrableOn W (Set.Ico 0 1) volume)
    (hWii : IntegrableOn (fun x ↦ (W x)⁻¹) (Set.Ico 0 1) volume)
    (hWp : ∀ x ∈ Set.Ico (0 : ℝ) 1, (W x).PosDef) {Q : ℝ}
    (hQ : ∀ I : UnitDyadic,
      matrixA2PairTerm (⨍ x in I.toSet, W x) (⨍ x in I.toSet, (W x)⁻¹) ≤ Q) :
    IsDyadicMatrixMuckenhouptA2 W ∧ eDyadicMatrixMuckenhouptA2Char W ≤ ENNReal.ofReal Q ∧
      dyadicMatrixMuckenhouptA2Char W ≤ Q := by
  have hQ0 : 0 ≤ Q := (matrixA2PairTerm_nonneg _ _).trans (hQ UnitDyadic.root)
  have he : eDyadicMatrixMuckenhouptA2Char W ≤ ENNReal.ofReal Q :=
    iSup_le fun I ↦ ENNReal.ofReal_le_ofReal (hQ I)
  have hlt : eDyadicMatrixMuckenhouptA2Char W < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hWm, hWi, hWii, hWp, hlt⟩, he, ?_⟩
  rw [dyadicMatrixMuckenhouptA2Char]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hQ0)

/-- Sufficient criterion for `IsStrongDyadicMatrixA2Pair V W` from a uniform adjacent-dyadic
bound `Q`. -/
theorem isStrongDyadicMatrixA2Pair_of_forall_le {V W : ℝ → Matrix n n ℝ}
    (hVm : Measurable V) (hWm : Measurable W) (hVi : LocallyIntegrable V volume)
    (hWi : LocallyIntegrable W volume) (hVp : ∀ x, (V x).PosDef) (hWp : ∀ x, (W x).PosDef)
    {Q : ℝ} (hQ : ∀ ℓ a : ℤ,
      matrixA2PairTerm (⨍ x in adjacentDyadicUnion ℓ a, V x)
        (⨍ x in adjacentDyadicUnion ℓ a, W x) ≤ Q) :
    IsStrongDyadicMatrixA2Pair V W ∧ eStrongDyadicMatrixPairA2Char V W ≤ ENNReal.ofReal Q ∧
      strongDyadicMatrixPairA2Char V W ≤ Q := by
  have hQ0 : 0 ≤ Q := (matrixA2PairTerm_nonneg _ _).trans (hQ 0 0)
  have he : eStrongDyadicMatrixPairA2Char V W ≤ ENNReal.ofReal Q :=
    iSup₂_le fun ℓ a ↦ ENNReal.ofReal_le_ofReal (hQ ℓ a)
  have hlt : eStrongDyadicMatrixPairA2Char V W < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hVm, hWm, hVi, hWi, hVp, hWp, hlt⟩, he, ?_⟩
  rw [strongDyadicMatrixPairA2Char]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hQ0)

/-- Interval pairing bound `matrixA2PairTerm ≤ matrixMuckenhouptA2Char W` when `[W]_{A_2} < ∞`. -/
theorem matrixA2PairTerm_setAverage_le_char {W : ℝ → Matrix n n ℝ}
    (hW : eMatrixMuckenhouptA2Char W ≠ ⊤) {a b : ℝ} (hab : a < b) :
    matrixA2PairTerm (⨍ x in Set.Ico a b, W x) (⨍ x in Set.Ico a b, (W x)⁻¹) ≤
      matrixMuckenhouptA2Char W := by
  rw [matrixMuckenhouptA2Char, ← ENNReal.ofReal_le_iff_le_toReal hW]
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab le_rfl))

/-- Unit-dyadic pairing bound `matrixA2PairTerm ≤ dyadicMatrixMuckenhouptA2Char W` when
`[W]_{A_2}^{dy} < ∞`. -/
theorem matrixA2PairTerm_unitDyadic_le_char {W : ℝ → Matrix n n ℝ}
    (hW : eDyadicMatrixMuckenhouptA2Char W ≠ ⊤) (I : UnitDyadic) :
    matrixA2PairTerm (⨍ x in I.toSet, W x) (⨍ x in I.toSet, (W x)⁻¹) ≤
      dyadicMatrixMuckenhouptA2Char W := by
  rw [dyadicMatrixMuckenhouptA2Char, ← ENNReal.ofReal_le_iff_le_toReal hW]
  exact le_iSup (fun J : UnitDyadic ↦ ENNReal.ofReal
    (matrixA2PairTerm (⨍ x in J.toSet, W x) (⨍ x in J.toSet, (W x)⁻¹))) I

/-- Adjacent-dyadic pairing bound `matrixA2PairTerm ≤ strongDyadicMatrixPairA2Char V W` when
`[V, W]_{A_2}^{sd} < ∞`. -/
theorem matrixA2PairTerm_adjacentDyadicUnion_le_char {V W : ℝ → Matrix n n ℝ}
    (hVW : eStrongDyadicMatrixPairA2Char V W ≠ ⊤) (ℓ a : ℤ) :
    matrixA2PairTerm (⨍ x in adjacentDyadicUnion ℓ a, V x)
        (⨍ x in adjacentDyadicUnion ℓ a, W x) ≤
      strongDyadicMatrixPairA2Char V W := by
  rw [strongDyadicMatrixPairA2Char, ← ENNReal.ofReal_le_iff_le_toReal hVW]
  exact le_iSup_of_le ℓ (le_iSup_of_le a le_rfl)

private noncomputable def conjMatrixCLM (A : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M * A
      map_add' := fun M N ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

private lemma isUnit_inv_of_isUnit {A : Matrix n n ℝ} (hAu : IsUnit A) : IsUnit A⁻¹ := by
  let _ : Invertible A := hAu.invertible
  exact ⟨⟨A⁻¹, A, Matrix.inv_mul_of_invertible A, Matrix.mul_inv_of_invertible A⟩, rfl⟩

private lemma not_isUnit_inv_eq_zero {M : Matrix n n ℝ} (hM : ¬ IsUnit M) : M⁻¹ = 0 := by
  rw [Matrix.inv_def, show M.det = 0 from by_contra fun hd ↦
    hM ((Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hd)), Ring.inverse_zero, zero_smul]

private lemma setAverage_conj_matrix {A : Matrix n n ℝ} (hAu : IsUnit A)
    (F : ℝ → Matrix n n ℝ) (s : Set ℝ) :
    (⨍ x in s, A * F x * A) = A * (⨍ x in s, F x) * A := by
  let _ : Invertible A := hAu.invertible
  by_cases hF : IntegrableOn F s volume
  · rw [setAverage_eq, setAverage_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact (conjMatrixCLM A).integral_comp_comm hF
  · have hAF : ¬ IntegrableOn (fun x ↦ A * F x * A) s volume := fun h ↦ by
      apply hF
      have h' := (conjMatrixCLM A⁻¹).integrable_comp h
      refine h'.congr (ae_of_all _ fun x ↦ ?_)
      change A⁻¹ * (A * F x * A) * A⁻¹ = F x
      simp only [← Matrix.mul_assoc A⁻¹ A, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [setAverage_eq, integral_undef hAF, setAverage_eq, integral_undef hF]
    simp

private lemma conj_matrix_inv_eq {A M : Matrix n n ℝ} (hAu : IsUnit A) :
    (A * M * A)⁻¹ = A⁻¹ * M⁻¹ * A⁻¹ := by
  let _ : Invertible A := hAu.invertible
  by_cases hM : IsUnit M
  · let _ : Invertible M := hM.invertible
    apply Matrix.inv_eq_right_inv
    calc (A * M * A) * (A⁻¹ * M⁻¹ * A⁻¹)
        = A * M * (A * A⁻¹) * M⁻¹ * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * (M * M⁻¹) * A⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  · have hAMA : ¬ IsUnit (A * M * A) := fun h ↦ by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul] at h
      exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_of_mul_isUnit_right
        (isUnit_of_mul_isUnit_left h)))
    rw [not_isUnit_inv_eq_zero hAMA, not_isUnit_inv_eq_zero hM, Matrix.mul_zero, Matrix.zero_mul]

private lemma matrixA2PairTerm_setAverage_conj {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) {W : ℝ → Matrix n n ℝ} (hWp : ∀ x, (W x).PosDef)
    {s : Set ℝ} (hs0 : 0 < volume s) (hsTop : volume s ≠ ⊤) :
    matrixA2PairTerm (⨍ x in s, A * W x * A) (⨍ x in s, (A * W x * A)⁻¹) =
      matrixA2PairTerm (⨍ x in s, W x) (⨍ x in s, (W x)⁻¹) := by
  have hAu_inv : IsUnit A⁻¹ := isUnit_inv_of_isUnit hAu
  have h1 : (⨍ x in s, A * W x * A) = A * (⨍ x in s, W x) * A :=
    setAverage_conj_matrix hAu W s
  have h2 : (⨍ x in s, (A * W x * A)⁻¹) = A⁻¹ * (⨍ x in s, (W x)⁻¹) * A⁻¹ := by
    simp_rw [conj_matrix_inv_eq hAu]
    exact setAverage_conj_matrix hAu_inv (fun x ↦ (W x)⁻¹) s
  rw [h1, h2]
  by_cases hWi : IntegrableOn W s volume <;> by_cases hWii : IntegrableOn (fun x ↦ (W x)⁻¹) s volume
  · exact matrixA2PairTerm_conj hA hAu
      (Matrix.posDef_setAverage hWi hs0 hsTop fun x _ ↦ hWp x)
      (Matrix.posDef_setAverage hWii hs0 hsTop fun x _ ↦ (hWp x).inv)
  · simp only [setAverage_eq, integral_undef hWii, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hWi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hWi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

/-- **Congruence invariance** of `[W]_{A_2}` under `W ↦ A * W * A` for invertible Hermitian `A`.
-/
theorem eMatrixMuckenhouptA2Char_conj {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAu : IsUnit A)
    {W : ℝ → Matrix n n ℝ} (hWp : ∀ x, (W x).PosDef) :
    eMatrixMuckenhouptA2Char (fun x ↦ A * W x * A) = eMatrixMuckenhouptA2Char W := by
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun hab ↦ ?_
  have hs0 : 0 < volume (Set.Ico a b) := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hsTop : volume (Set.Ico a b) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  rw [matrixA2PairTerm_setAverage_conj hA hAu hWp hs0 hsTop]

/-- Congruence invariance of `[W]_{A_2}^{dy}` under `W ↦ A * W * A` for invertible Hermitian `A`.
-/
theorem eDyadicMatrixMuckenhouptA2Char_conj {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) {W : ℝ → Matrix n n ℝ} (hWp : ∀ x ∈ Set.Ico (0 : ℝ) 1, (W x).PosDef) :
    eDyadicMatrixMuckenhouptA2Char (fun x ↦ A * W x * A) = eDyadicMatrixMuckenhouptA2Char W := by
  refine iSup_congr fun I ↦ ?_
  have hAu_inv : IsUnit A⁻¹ := isUnit_inv_of_isUnit hAu
  have h1 := setAverage_conj_matrix hAu W I.toSet
  have h2 : (⨍ x in I.toSet, (A * W x * A)⁻¹) = A⁻¹ * (⨍ x in I.toSet, (W x)⁻¹) * A⁻¹ := by
    simp_rw [conj_matrix_inv_eq hAu]
    exact setAverage_conj_matrix hAu_inv (fun x ↦ (W x)⁻¹) I.toSet
  rw [h1, h2]
  by_cases hWi : IntegrableOn W I.toSet volume <;>
    by_cases hWii : IntegrableOn (fun x ↦ (W x)⁻¹) I.toSet volume
  · rw [matrixA2PairTerm_conj hA hAu
      (Matrix.posDef_setAverage hWi I.volume_toSet_pos I.volume_toSet_ne_top
        fun x hx ↦ hWp x (I.toSet_subset_Ico hx))
      (Matrix.posDef_setAverage hWii I.volume_toSet_pos I.volume_toSet_ne_top
        fun x hx ↦ (hWp x (I.toSet_subset_Ico hx)).inv)]
  · simp only [setAverage_eq, integral_undef hWii, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hWi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hWi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

/-- Congruence invariance of `[V, W]_{A_2}^{sd}` under `(V, W) ↦ (A⁻¹ V A⁻¹, A W A)`. -/
theorem eStrongDyadicMatrixPairA2Char_conj {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) {V W : ℝ → Matrix n n ℝ}
    (hVp : ∀ x, (V x).PosDef) (hWp : ∀ x, (W x).PosDef) :
    eStrongDyadicMatrixPairA2Char (fun x ↦ A⁻¹ * V x * A⁻¹) (fun x ↦ A * W x * A) =
      eStrongDyadicMatrixPairA2Char V W := by
  have hAu_inv : IsUnit A⁻¹ := isUnit_inv_of_isUnit hAu
  refine iSup_congr fun ℓ ↦ iSup_congr fun a ↦ ?_
  have hs0 := volume_adjacentDyadicUnion_pos ℓ a
  have hsTop := volume_adjacentDyadicUnion_ne_top ℓ a
  rw [setAverage_conj_matrix hAu_inv V _, setAverage_conj_matrix hAu W _]
  by_cases hVi : IntegrableOn V (adjacentDyadicUnion ℓ a) volume <;>
    by_cases hWi : IntegrableOn W (adjacentDyadicUnion ℓ a) volume
  · have hVavg : (⨍ x in adjacentDyadicUnion ℓ a, V x).PosDef :=
      Matrix.posDef_setAverage hVi hs0 hsTop fun x _ ↦ hVp x
    have hWavg : (⨍ x in adjacentDyadicUnion ℓ a, W x).PosDef :=
      Matrix.posDef_setAverage hWi hs0 hsTop fun x _ ↦ hWp x
    rw [matrixA2PairTerm_comm, matrixA2PairTerm_conj hA hAu hWavg hVavg, matrixA2PairTerm_comm]
  · simp only [setAverage_eq, integral_undef hWi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hVi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · simp only [setAverage_eq, integral_undef hVi, smul_zero, Matrix.mul_zero, Matrix.zero_mul,
      matrixA2PairTerm, CFC.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

private lemma matrix_inv_inv_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹⁻¹ = M := by
  let _ : Invertible M := hM.isUnit.invertible; exact Matrix.inv_inv_of_invertible M

/-- Inversion invariance `[W⁻¹]_{A_2} = [W]_{A_2}` for pointwise positive-definite `W`. -/
theorem eMatrixMuckenhouptA2Char_inv {W : ℝ → Matrix n n ℝ} (hWp : ∀ x, (W x).PosDef) :
    eMatrixMuckenhouptA2Char (fun x ↦ (W x)⁻¹) = eMatrixMuckenhouptA2Char W := by
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ iSup_congr fun _ ↦ ?_
  simp_rw [fun x ↦ matrix_inv_inv_of_posDef (hWp x)]
  rw [matrixA2PairTerm_comm]

/-- Inversion invariance `[W⁻¹]_{A_2}^{dy} = [W]_{A_2}^{dy}` for `W > 0` on `[0, 1)`. -/
theorem eDyadicMatrixMuckenhouptA2Char_inv {W : ℝ → Matrix n n ℝ}
    (hWp : ∀ x ∈ Set.Ico (0 : ℝ) 1, (W x).PosDef) :
    eDyadicMatrixMuckenhouptA2Char (fun x ↦ (W x)⁻¹) = eDyadicMatrixMuckenhouptA2Char W := by
  refine iSup_congr fun I ↦ ?_
  have hcongr : (⨍ x in I.toSet, (W x)⁻¹⁻¹) = ⨍ x in I.toSet, W x := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun I.measurableSet_toSet fun x hx ↦
      matrix_inv_inv_of_posDef (hWp x (I.toSet_subset_Ico hx))
  rw [hcongr, matrixA2PairTerm_comm]

/-- `[W]_{A_2}^{dy} ≤ [W]_{A_2}`: dyadic intervals are bounded half-open intervals. -/
theorem eDyadicMatrixMuckenhouptA2Char_le_eMatrixMuckenhouptA2Char (W : ℝ → Matrix n n ℝ) :
    eDyadicMatrixMuckenhouptA2Char W ≤ eMatrixMuckenhouptA2Char W := by
  refine iSup_le fun I ↦ ?_
  rw [I.toSet_eq_Ico]
  exact le_iSup_of_le I.leftEndpoint (le_iSup_of_le I.rightEndpoint
    (le_iSup_of_le I.leftEndpoint_lt_rightEndpoint le_rfl))

/-- `[W]_{A_2}^{dy} ≤ [W]_{A_2}^{sd}`: every `UnitDyadic` is an adjacent dyadic union. -/
theorem eDyadicMatrixMuckenhouptA2Char_le_eStrongDyadic (W : ℝ → Matrix n n ℝ) :
    eDyadicMatrixMuckenhouptA2Char W ≤ eStrongDyadicMatrixMuckenhouptA2Char W := by
  refine iSup_le fun I ↦ ?_
  rw [unitDyadic_toSet_eq_adjacentDyadicUnion I, matrixA2PairTerm_comm]
  exact le_iSup_of_le ((I.level : ℤ) + 1) (le_iSup_of_le (2 * (I.idx : ℤ)) le_rfl)

/-- **Comparison between continuous and strong dyadic $A_2$**: for a locally integrable
positive-definite weight `W` with locally integrable `W⁻¹`, `[W]_{A_2} ≤ 16 [W]_{A_2}^{sd}`. -/
theorem eMatrixMuckenhouptA2Char_le_sixteen_mul_eStrongDyadic {W : ℝ → Matrix n n ℝ}
    (hWi : LocallyIntegrable W volume) (hWii : LocallyIntegrable (fun x ↦ (W x)⁻¹) volume)
    (hWp : ∀ x, (W x).PosDef) :
    eMatrixMuckenhouptA2Char W ≤ 16 * eStrongDyadicMatrixMuckenhouptA2Char W := by
  set K := eStrongDyadicMatrixMuckenhouptA2Char W
  rcases eq_or_ne K ⊤ with hK | hK
  · rw [hK, ENNReal.mul_top (by norm_num)]; exact le_top
  set Q : ℝ := K.toReal
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  refine iSup₂_le fun a b ↦ iSup_le fun hab ↦ ?_
  obtain ⟨ℓ, k, hsub, hlen⟩ := exists_adjacentDyadicUnion_superset_and_length_lt hab
  set J : Set ℝ := Set.Ico a b
  set I : Set ℝ := adjacentDyadicUnion ℓ k
  have hWJ_int : IntegrableOn W J volume := hWi.integrableOn_isCompact isCompact_Icc |>.mono_set
    Set.Ico_subset_Icc_self
  have hWI_int : IntegrableOn W I volume := by
    dsimp only [I]
    rw [adjacentDyadicUnion_eq_Ico]
    exact (hWi.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hWinvJ_int : IntegrableOn (fun x ↦ (W x)⁻¹) J volume :=
    (hWii.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hWinvI_int : IntegrableOn (fun x ↦ (W x)⁻¹) I volume := by
    dsimp only [I]
    rw [adjacentDyadicUnion_eq_Ico]
    exact (hWii.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hJ0 : 0 < volume J := by rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hJ_top : volume J ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hI0 : 0 < volume I := volume_adjacentDyadicUnion_pos ℓ k
  have hI_top : volume I ≠ ⊤ := volume_adjacentDyadicUnion_ne_top ℓ k
  have hJ_real : volume.real J = b - a := by
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hlen4 : volume.real I ≤ 4 * volume.real J := by rw [hJ_real]; exact hlen.le
  have hW_cmp : (⨍ x in J, W x) ≤ (4 : ℝ) • ⨍ x in I, W x :=
    Matrix.setAverage_le_mul_of_subset hsub hWI_int (fun x _ ↦ (hWp x).posSemidef)
      hJ0 hI_top hlen4
  have hWinv_cmp : (⨍ x in J, (W x)⁻¹) ≤ (4 : ℝ) • ⨍ x in I, (W x)⁻¹ :=
    Matrix.setAverage_le_mul_of_subset hsub hWinvI_int (fun x _ ↦ (hWp x).inv.posSemidef)
      hJ0 hI_top hlen4
  have hWinv_I_pd : (⨍ x in I, (W x)⁻¹).PosDef :=
    Matrix.posDef_setAverage hWinvI_int hI0 hI_top fun x _ ↦ (hWp x).inv
  have hW_I_pd : (⨍ x in I, W x).PosDef :=
    Matrix.posDef_setAverage hWI_int hI0 hI_top fun x _ ↦ hWp x
  have hWinv_J_pd : (⨍ x in J, (W x)⁻¹).PosDef :=
    Matrix.posDef_setAverage hWinvJ_int hJ0 hJ_top fun x _ ↦ (hWp x).inv
  have hW_J_pd : (⨍ x in J, W x).PosDef :=
    Matrix.posDef_setAverage hWJ_int hJ0 hJ_top fun x _ ↦ hWp x
  have hWinv_inv_cmp : (⨍ x in I, (W x)⁻¹)⁻¹ ≤ (4 : ℝ) • (⨍ x in J, (W x)⁻¹)⁻¹ := by
    have h4 : ((4 : ℝ) • ⨍ x in I, (W x)⁻¹)⁻¹ ≤ (⨍ x in J, (W x)⁻¹)⁻¹ :=
      hWinv_J_pd.inv_le_inv hWinv_cmp
    have hinv_smul : ((4 : ℝ) • ⨍ x in I, (W x)⁻¹)⁻¹ = (4 : ℝ)⁻¹ • (⨍ x in I, (W x)⁻¹)⁻¹ := by
      let _ : Invertible (⨍ x in I, (W x)⁻¹) := hWinv_I_pd.isUnit.invertible
      let _ : Invertible (4 : ℝ) := invertibleOfNonzero (by norm_num)
      exact Matrix.inv_smul _ (4 : ℝ) (hWinv_I_pd.det_pos.ne'.isUnit)
    rw [hinv_smul] at h4
    have h4' := smul_le_smul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4)
    rwa [smul_smul, show (4 : ℝ) * 4⁻¹ = 1 by norm_num, one_smul] at h4'
  have hI_bound : matrixA2PairTerm (⨍ x in I, (W x)⁻¹) (⨍ x in I, W x) ≤ Q := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hK]
    exact le_iSup_of_le ℓ (le_iSup_of_le k le_rfl)
  have hWI_lmi : (⨍ x in I, W x) ≤ Q • (⨍ x in I, (W x)⁻¹)⁻¹ :=
    (matrixA2PairTerm_le_iff_right hWinv_I_pd hW_I_pd hQ0).mp hI_bound
  have hWJ_lmi : (⨍ x in J, W x) ≤ (16 * Q) • (⨍ x in J, (W x)⁻¹)⁻¹ := by
    have hstep1 : (4 : ℝ) • (⨍ x in I, W x) ≤ (4 : ℝ) • (Q • (⨍ x in I, (W x)⁻¹)⁻¹) :=
      smul_le_smul_of_nonneg_left hWI_lmi (by norm_num)
    have hstep2 : (4 * Q) • (⨍ x in I, (W x)⁻¹)⁻¹ ≤
        (4 * Q) • ((4 : ℝ) • (⨍ x in J, (W x)⁻¹)⁻¹) :=
      smul_le_smul_of_nonneg_left hWinv_inv_cmp (mul_nonneg (by norm_num) hQ0)
    calc (⨍ x in J, W x) ≤ (4 : ℝ) • (⨍ x in I, W x) := hW_cmp
      _ ≤ (4 * Q) • (⨍ x in I, (W x)⁻¹)⁻¹ := by simpa only [smul_smul] using hstep1
      _ ≤ (16 * Q) • (⨍ x in J, (W x)⁻¹)⁻¹ := by
          simpa only [smul_smul, show (4 * Q) * 4 = 16 * Q by ring] using hstep2
  have hterm : matrixA2PairTerm (⨍ x in J, W x) (⨍ x in J, (W x)⁻¹) ≤ 16 * Q :=
    (matrixA2PairTerm_le_iff hW_J_pd hWinv_J_pd (mul_nonneg (by norm_num) hQ0)).mpr hWJ_lmi
  calc ENNReal.ofReal (matrixA2PairTerm (⨍ x in J, W x) (⨍ x in J, (W x)⁻¹))
      ≤ ENNReal.ofReal (16 * Q) := ENNReal.ofReal_le_ofReal hterm
    _ = 16 * K := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hK]

/-- Real-valued comparison `[W]_{A_2} ≤ 16 [W]_{A_2}^{sd}` when `[W]_{A_2}^{sd} < ∞`. -/
theorem matrixMuckenhouptA2Char_le_sixteen_mul_strongDyadic {W : ℝ → Matrix n n ℝ}
    (hWi : LocallyIntegrable W volume) (hWii : LocallyIntegrable (fun x ↦ (W x)⁻¹) volume)
    (hWp : ∀ x, (W x).PosDef)
    (hK : eStrongDyadicMatrixMuckenhouptA2Char W ≠ ⊤) :
    matrixMuckenhouptA2Char W ≤ 16 * strongDyadicMatrixMuckenhouptA2Char W := by
  have h16 := eMatrixMuckenhouptA2Char_le_sixteen_mul_eStrongDyadic hWi hWii hWp
  have htop : (16 : ℝ≥0∞) * eStrongDyadicMatrixMuckenhouptA2Char W ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK
  simpa only [matrixMuckenhouptA2Char, strongDyadicMatrixMuckenhouptA2Char, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] using ENNReal.toReal_mono htop h16

/-- A weight `W` whose pair `(W⁻¹, W)` lies in `IsStrongDyadicMatrixA2Pair` with
`strongDyadicMatrixMuckenhouptA2Char W ≤ C` belongs to `IsMatrixMuckenhouptA2` with
`matrixMuckenhouptA2Char W ≤ 16 * C`. -/
theorem isMatrixMuckenhouptA2_of_strongDyadic {W : ℝ → Matrix n n ℝ}
    (hS : IsStrongDyadicMatrixA2Pair (fun x ↦ (W x)⁻¹) W) :
    IsMatrixMuckenhouptA2 W ∧
      matrixMuckenhouptA2Char W ≤ 16 * strongDyadicMatrixMuckenhouptA2Char W := by
  have he : eMatrixMuckenhouptA2Char W ≤ 16 * eStrongDyadicMatrixMuckenhouptA2Char W :=
    eMatrixMuckenhouptA2Char_le_sixteen_mul_eStrongDyadic hS.2.2.2.1 hS.2.2.1 hS.2.2.2.2.2.1
  have hfin : eMatrixMuckenhouptA2Char W < ⊤ :=
    he.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hS.2.2.2.2.2.2)
  exact ⟨⟨hS.2.1, hS.2.2.2.1, hS.2.2.1, hS.2.2.2.2.2.1, hfin⟩,
    matrixMuckenhouptA2Char_le_sixteen_mul_strongDyadic hS.2.2.2.1 hS.2.2.1 hS.2.2.2.2.2.1
      hS.2.2.2.2.2.2.ne⟩

/-- In nonempty dimension, every global $A_2$ weight satisfies `1 ≤ matrixMuckenhouptA2Char W`. -/
theorem one_le_matrixMuckenhouptA2Char [Nonempty n] {W : ℝ → Matrix n n ℝ}
    (hW : IsMatrixMuckenhouptA2 W) : 1 ≤ matrixMuckenhouptA2Char W := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hWi : IntegrableOn W (Set.Ico (0 : ℝ) 1) volume :=
    (hW.2.1.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hWii : IntegrableOn (fun x ↦ (W x)⁻¹) (Set.Ico (0 : ℝ) 1) volume :=
    (hW.2.2.1.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have h1 := one_le_matrixA2PairTerm_setAverage hWi hWii
    (by rw [Real.volume_Ico]; simp) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    fun x _ ↦ hW.2.2.2.1 x
  exact h1.trans (matrixA2PairTerm_setAverage_le_char hW.2.2.2.2.ne h01)

/-- In nonempty dimension, every dyadic $A_2$ weight satisfies
`1 ≤ dyadicMatrixMuckenhouptA2Char W`. -/
theorem one_le_dyadicMatrixMuckenhouptA2Char [Nonempty n] {W : ℝ → Matrix n n ℝ}
    (hW : IsDyadicMatrixMuckenhouptA2 W) : 1 ≤ dyadicMatrixMuckenhouptA2Char W := by
  have h1 := one_le_matrixA2PairTerm_setAverage
    (UnitDyadic.toSet_root ▸ hW.2.1) (UnitDyadic.toSet_root ▸ hW.2.2.1)
    UnitDyadic.root.volume_toSet_pos UnitDyadic.root.volume_toSet_ne_top
    fun x hx ↦ hW.2.2.2.1 x (UnitDyadic.root.toSet_subset_Ico hx)
  exact h1.trans (matrixA2PairTerm_unitDyadic_le_char hW.2.2.2.2.ne UnitDyadic.root)

/-- Constant identity weight `fun _ ↦ 1` is in `IsMatrixMuckenhouptA2` with characteristic `1`
(in nonempty dimension). -/
theorem isMatrixMuckenhouptA2_const_one [Nonempty n] :
    IsMatrixMuckenhouptA2 (fun _ : ℝ ↦ (1 : Matrix n n ℝ)) ∧
      matrixMuckenhouptA2Char (fun _ : ℝ ↦ (1 : Matrix n n ℝ)) = 1 := by
  have hQ : ∀ a b : ℝ, a < b →
      matrixA2PairTerm (⨍ _ in Set.Ico a b, (1 : Matrix n n ℝ))
        (⨍ _ in Set.Ico a b, ((1 : Matrix n n ℝ))⁻¹) ≤ 1 := fun a b hab ↦ by
    have hvol : volume.real (Set.Ico a b) ≠ 0 := by
      rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
      exact (sub_pos.mpr hab).ne'
    have h1_avg : (⨍ _ in Set.Ico a b, (1 : Matrix n n ℝ)) = 1 := by
      rw [setAverage_eq, setIntegral_const, smul_smul, inv_mul_cancel₀ hvol, one_smul]
    simp only [inv_one, h1_avg, matrixA2PairTerm_def]
    have h1 : CFC.sqrt (1 : Matrix n n ℝ) = 1 := by simp
    rw [h1, Matrix.mul_one, norm_one, one_pow]
  have ⟨hA2, _, hle⟩ := isMatrixMuckenhouptA2_of_forall_le measurable_const
    (locallyIntegrable_const _) (locallyIntegrable_const _) (fun _ ↦ Matrix.PosDef.one) hQ
  exact ⟨hA2, le_antisymm hle (one_le_matrixMuckenhouptA2Char hA2)⟩

/-- Positive and negative `Fin 2` witnesses for `IsMatrixMuckenhouptA2` on `ℝ`:
`fun _ ↦ 1` has `[W]_{A_2} = 1`, whereas `fun x ↦ (x ^ 2 + 1) • 1` is a locally integrable
everywhere positive-definite matrix weight with locally integrable inverse that fails `A_2`. -/
theorem isMatrixMuckenhouptA2_fin_two_witness :
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (x ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Nontrivial (Fin 2) ∧ IsMatrixMuckenhouptA2 W₁ ∧ matrixMuckenhouptA2Char W₁ = 1 ∧
      IsMatrixWeight W₂ ∧ LocallyIntegrable (fun x ↦ (W₂ x)⁻¹) volume ∧
      ¬ IsMatrixMuckenhouptA2 W₂ := by
  dsimp only
  let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ (x ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 := isMatrixMuckenhouptA2_const_one (n := Fin 2)
  have hW₂_pos : ∀ x : ℝ, 0 < x ^ 2 + 1 := fun x ↦ by positivity
  have hW₂_pd : ∀ x : ℝ, (W₂ x).PosDef := fun x ↦ Matrix.PosDef.one.smul (hW₂_pos x)
  have hW₂_cont : Continuous W₂ := ((continuous_pow 2).add continuous_const).smul continuous_const
  have hW₂_inv : ∀ x : ℝ, (W₂ x)⁻¹ = (x ^ 2 + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      mul_inv_cancel₀ (hW₂_pos x).ne', one_smul]
  have hW₂_inv_cont : Continuous (fun x ↦ (W₂ x)⁻¹) := by
    simp_rw [hW₂_inv]
    exact (((continuous_pow 2).add continuous_const).inv₀ fun x ↦ (hW₂_pos x).ne').smul
      continuous_const
  refine ⟨inferInstance, h1.1, h1.2,
    ⟨hW₂_cont.measurable, hW₂_cont.locallyIntegrable, hW₂_pd⟩,
    hW₂_inv_cont.locallyIntegrable, fun hA2 ↦ ?_⟩
  set K : ℝ := matrixMuckenhouptA2Char W₂
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * max K 0 + 1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) ≤ 6 * max K 0 + 1 := by linarith [le_max_right K 0]
    exact this.trans hN.le
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hW₂_int : IntegrableOn W₂ (Set.Ico 0 (N : ℝ)) volume :=
    hW₂_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hW₂_inv_int : IntegrableOn (fun x ↦ (W₂ x)⁻¹) (Set.Ico 0 (N : ℝ)) volume :=
    hW₂_inv_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hvol : volume.real (Set.Ico (0 : ℝ) (N : ℝ)) = (N : ℝ) := by
    rw [measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hN0.le]
  let A : Matrix (Fin 2) (Fin 2) ℝ := ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), W₂ x
  let B : Matrix (Fin 2) (Fin 2) ℝ := ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), (W₂ x)⁻¹
  have hA_pd : A.PosDef := Matrix.posDef_setAverage hW₂_int
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.mpr hN0)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) fun x _ ↦ hW₂_pd x
  have hB_pd : B.PosDef := Matrix.posDef_setAverage hW₂_inv_int
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_pos.mpr hN0)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) fun x _ ↦ (hW₂_pd x).inv
  have hbound : matrixA2PairTerm A B ≤ K :=
    matrixA2PairTerm_setAverage_le_char hA2.2.2.2.2.ne hN0
  have hlmi' : B ≤ K • A⁻¹ :=
    (matrixA2PairTerm_le_iff_right hA_pd hB_pd ENNReal.toReal_nonneg).mp hbound
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct, e₀]
  have hAe₀ : ⟪e₀, A.toEuclideanLin e₀⟫_ℝ = ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1) := by
    rw [Matrix.inner_setAverage_toEuclideanLin hW₂_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [W₂]
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin_one_apply,
      he₀_inner, mul_one]
  have hBe₀ : ⟪e₀, B.toEuclideanLin e₀⟫_ℝ = ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1)⁻¹ := by
    rw [Matrix.inner_setAverage_toEuclideanLin hW₂_inv_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hW₂_inv, map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toEuclideanLin_one_apply,
      he₀_inner, mul_one]
  have hA_lo : (N : ℝ) ^ 2 / 3 ≤ ⟪e₀, A.toEuclideanLin e₀⟫_ℝ := by
    rw [hAe₀, setAverage_eq, smul_eq_mul, hvol]
    have hsq : ∫ x in Set.Ico (0 : ℝ) (N : ℝ), x ^ 2 = (N : ℝ) ^ 3 / 3 := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN0.le]
      simp [integral_pow]; norm_num
    have hle : ∫ x in Set.Ico (0 : ℝ) (N : ℝ), x ^ 2 ≤
        ∫ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ico fun x _ ↦ by linarith
      · exact (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      · exact ((continuous_pow 2).add continuous_const).continuousOn.integrableOn_Icc.mono_set
          Set.Ico_subset_Icc_self
    calc (N : ℝ) ^ 2 / 3 = (N : ℝ)⁻¹ * ((N : ℝ) ^ 3 / 3) := by field_simp [hN0.ne']
      _ ≤ (N : ℝ)⁻¹ * ∫ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (hsq ▸ hle) (inv_nonneg.mpr hN0.le)
  have hB_lo : (2 * (N : ℝ))⁻¹ ≤ ⟪e₀, B.toEuclideanLin e₀⟫_ℝ := by
    rw [hBe₀, setAverage_eq, smul_eq_mul, hvol]
    have hint1 : (1 / 2 : ℝ) ≤ ∫ x in Set.Ico (0 : ℝ) 1, (x ^ 2 + 1)⁻¹ := by
      have hsub : ∫ x in Set.Ico (0 : ℝ) 1, (1 / 2 : ℝ) ≤
          ∫ x in Set.Ico (0 : ℝ) 1, (x ^ 2 + 1)⁻¹ := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Ico
          fun x hx ↦ ?_
        · exact (((continuous_pow 2).add continuous_const).inv₀
            fun x ↦ (hW₂_pos x).ne').continuousOn.integrableOn_Icc.mono_set
            Set.Ico_subset_Icc_self
        · rw [one_div]
          exact (inv_le_inv₀ two_pos (hW₂_pos x)).mpr (by nlinarith [hx.1, hx.2])
      simpa [Real.volume_Ico] using hsub
    have hmono : ∫ x in Set.Ico (0 : ℝ) 1, (x ^ 2 + 1)⁻¹ ≤
        ∫ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1)⁻¹ :=
      setIntegral_mono_set
        ((((continuous_pow 2).add continuous_const).inv₀
          fun x ↦ (hW₂_pos x).ne').continuousOn.integrableOn_Icc.mono_set
          Set.Ico_subset_Icc_self)
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (hW₂_pos x).le)
        (ae_of_all _ (Set.Ico_subset_Ico_right hN1))
    calc (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ * (1 / 2 : ℝ) := by ring
      _ ≤ (N : ℝ)⁻¹ * ∫ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (hint1.trans hmono) (inv_nonneg.mpr hN0.le)
  let a₀ : ℝ := ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1)
  let b₀ : ℝ := ⨍ x in Set.Ico (0 : ℝ) (N : ℝ), (x ^ 2 + 1)⁻¹
  have ha₀_pos : 0 < a₀ := by linarith [show (0 : ℝ) < (N : ℝ) ^ 2 / 3 by positivity]
  have hA_scalar : A = a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [A, W₂, a₀]
    rw [setAverage_eq, setAverage_eq, integral_smul_const, smul_smul, smul_eq_mul]
  have hB_scalar : B = b₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [B, b₀]
    have heq : (fun x ↦ (W₂ x)⁻¹) = fun x ↦ (x ^ 2 + 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      funext hW₂_inv
    rw [heq, setAverage_eq, setAverage_eq, integral_smul_const, smul_smul, smul_eq_mul]
  have hA_inv : A⁻¹ = a₀⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA_scalar]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      mul_inv_cancel₀ ha₀_pos.ne', one_smul]
  have hAe₀_val : ⟪e₀, A.toEuclideanLin e₀⟫_ℝ = a₀ := by
    rw [hA_scalar, map_smul, LinearMap.smul_apply, inner_smul_right,
      Matrix.toEuclideanLin_one_apply, he₀_inner, mul_one]
  have hBe₀_val : ⟪e₀, B.toEuclideanLin e₀⟫_ℝ = b₀ := by
    rw [hB_scalar, map_smul, LinearMap.smul_apply, inner_smul_right,
      Matrix.toEuclideanLin_one_apply, he₀_inner, mul_one]
  have ha₀_ge : (N : ℝ) ^ 2 / 3 ≤ a₀ := hAe₀_val ▸ hA_lo
  have hb₀_ge : (2 * (N : ℝ))⁻¹ ≤ b₀ := hBe₀_val ▸ hB_lo
  have hquad := (Matrix.le_iff.mp hlmi').dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
  rw [hB_scalar, hA_inv] at hquad
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, Pi.single_eq_same,
    mul_one] at hquad
  have hbK : b₀ ≤ K * a₀⁻¹ := by linarith
  have habK : a₀ * b₀ ≤ K := calc
    a₀ * b₀ ≤ a₀ * (K * a₀⁻¹) := mul_le_mul_of_nonneg_left hbK ha₀_pos.le
    _ = K := by field_simp [ha₀_pos.ne']
  have hN_le : (N : ℝ) / 6 ≤ a₀ * b₀ := by
    calc (N : ℝ) / 6 = ((N : ℝ) ^ 2 / 3) * (2 * (N : ℝ))⁻¹ := by
          field_simp [hN0.ne']; norm_num
      _ ≤ a₀ * b₀ := mul_le_mul ha₀_ge hb₀_ge (by positivity) ha₀_pos.le
  linarith [le_max_left K 0]

end MatrixA2Classes

end MeasureTheory

end
