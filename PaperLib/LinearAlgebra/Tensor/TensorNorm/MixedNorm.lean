module

public import PaperLib.LinearAlgebra.Tensor.TensorNorm.Spectral
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Mixed Induced Norms and Matricization Bounds for `(1, m)`- and `(1, 2)`-Tensors

Mixed operator norms and matricization spectral bounds for real order-`(1, m)` and order-`(1, 2)`
tensors `PaperLib.TensorNorm.Tensor1M d m n ℝ`: the `(∞, 2)`-induced norm
`PaperLib.TensorNorm.Tensor1M.infL2Norm` and its exact slice spectral characterization under
covariant symmetry, the general `(Frobenius, b)`-norm
`PaperLib.TensorNorm.Tensor1M.frobContractNorm` and its Euclidean and supremum specializations
`PaperLib.TensorNorm.Tensor1M.frobL2Norm` and `PaperLib.TensorNorm.Tensor1M.frobInfNorm`, mode-3
and mode-1 unfoldings and Gram matrices, the fiber-`ℓ₁` matrix bound for `(Frobenius, ∞)`-norms,
and concrete `2 × 2` comparison witnesses.

## Main declarations

* `PaperLib.TensorNorm.Tensor1M.infL2Norm`,
  `PaperLib.TensorNorm.Tensor1M.norm_contractVec_le_infL2Norm`,
  `PaperLib.TensorNorm.Tensor1M.abs_contractVec_apply_le_infL2Norm`,
  `PaperLib.TensorNorm.Tensor1M.exists_dot_eq_one_infL2Norm`,
  `PaperLib.TensorNorm.Tensor1M.infL2Norm_eq_zero_iff`,
  `PaperLib.TensorNorm.Tensor1M.infL2Norm_le_sup_maxSingularValue_sliceMatrix`,
  `PaperLib.TensorNorm.Tensor1M.IsCovSymmetric.infL2Norm_eq_sup_maxSingularValue_sliceMatrix`,
  `PaperLib.TensorNorm.Tensor1M.skewSliceWitness`: `(∞, 2)`-induced norm, sphere attainment,
  symmetry definiteness, general slice spectral upper bound, exact equality under covariant
  symmetry, and skew-symmetric sharpness witness.
* `PaperLib.TensorNorm.Tensor1M.frobContractNorm`, `PaperLib.TensorNorm.Tensor1M.frobL2Norm`,
  `PaperLib.TensorNorm.Tensor1M.frobInfNorm`,
  `PaperLib.TensorNorm.Tensor1M.frobNorm_contractMat_le_frobContractNorm`,
  `PaperLib.TensorNorm.Tensor1M.exists_coord_norm_eq_one_frobContractNorm`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_le_frobL2Norm`: `(Frobenius, b)`-norm of `B.contractMat x`,
  homogeneity, seminorm laws, sphere attainment, and dominance over
  `PaperLib.TensorNorm.Tensor1M.l2Norm`.
* `PaperLib.TensorNorm.Tensor1M.mode3Unfolding`, `PaperLib.TensorNorm.Tensor1M.mode3Gram`,
  `PaperLib.TensorNorm.Tensor1M.transpose_mul_mode3Unfolding`,
  `PaperLib.TensorNorm.Tensor1M.posSemidef_mode3Gram`,
  `PaperLib.TensorNorm.Tensor1M.frobNorm_contractMat_sq_eq_quadForm_mode3Gram`,
  `PaperLib.TensorNorm.Tensor1M.frobL2Norm_eq_maxSingularValue_mode3Unfolding`,
  `PaperLib.TensorNorm.Tensor1M.frobL2Norm_eq_sqrt_eigenvalues₀_mode3Gram`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_le_maxSingularValue_mode3Unfolding`: mode-3 unfolding, Gram
  matrix, quadratic form identity, exact spectral characterization of `frobL2Norm`, and mode-3
  `2`-norm upper bound.
* `PaperLib.TensorNorm.Tensor1M.mode1Unfolding`, `PaperLib.TensorNorm.Tensor1M.outerVec`,
  `PaperLib.TensorNorm.Tensor1M.contractVec_eq_mode1Unfolding_mulVec`,
  `PaperLib.TensorNorm.Tensor1M.norm_toLp_outerVec`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_le_maxSingularValue_mode1Unfolding`,
  `PaperLib.TensorNorm.Tensor1M.l2Norm_le_min_maxSingularValue_unfoldings`: mode-1 unfolding,
  outer-product vectorization, and mode-1 and combined `2`-norm upper bounds.
* `PaperLib.TensorNorm.Tensor1M.fiberL1Matrix`,
  `PaperLib.TensorNorm.Tensor1M.frobInfNorm_le_frobNorm_fiberL1Matrix`,
  `PaperLib.TensorNorm.Tensor1M.frobInfNorm_eq_frobNorm_fiberL1Matrix_of_nonneg`: fiber-`ℓ₁` matrix
  upper bound for `frobInfNorm` and exact attainment under entrywise nonnegativity (or row-fiber
  sign coherence).
* `PaperLib.TensorNorm.Tensor1M.mode3TighterWitness`,
  `PaperLib.TensorNorm.Tensor1M.mode1TighterWitness`,
  `PaperLib.TensorNorm.Tensor1M.frobInfStrictWitness`: concrete comparison witnesses separating
  mode-3 and mode-1 unfolding bounds and witnessing strictness of the fiber-`ℓ₁`
  `(Frobenius, ∞)` bound.
-/

public section

open scoped Matrix InnerProductSpace ComplexOrder
open PaperLib.TensorNorm
open PaperLib.Matrix

/-! ### Section 1: `(∞, 2)`-induced norm and slice spectral characterization -/

namespace PaperLib.TensorNorm

namespace Tensor1M

section InfL2Norm

variable {d m n : ℕ}

/-- Induced `(∞, 2)`-norm `sup_{‖x‖₂ ≤ 1} ‖B x^m‖_∞` of a real `(1, m)`-tensor `B`. -/
noncomputable def infL2Norm (B : Tensor1M d m n ℝ) : ℝ :=
  B.inducedNorm (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n)

/-- Definitional formula for `Tensor1M.infL2Norm`. -/
theorem infL2Norm_def (B : Tensor1M d m n ℝ) :
    B.infL2Norm = B.inducedNorm (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) := by rfl

/-- `Tensor1M.infL2Norm` is nonnegative. -/
theorem infL2Norm_nonneg (B : Tensor1M d m n ℝ) : 0 ≤ B.infL2Norm :=
  inducedNorm_nonneg (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B

/-- Homogeneous `(∞, 2)` bound `‖B.contractVec x‖ ≤ B.infL2Norm * ‖e2 n x‖ ^ m`. -/
theorem norm_contractVec_le_infL2Norm (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    ‖B.contractVec x‖ ≤ B.infL2Norm * ‖e2 n x‖ ^ m :=
  norm_contractVec_le_inducedNorm (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B x

/-- Unit-ball `(∞, 2)` bound: if `‖e2 n x‖ ≤ 1`, then `‖B.contractVec x‖ ≤ B.infL2Norm`. -/
theorem norm_contractVec_le_infL2Norm_of_norm_le_one (B : Tensor1M d m n ℝ) {x : Fin n → ℝ}
    (hx : ‖e2 n x‖ ≤ 1) : ‖B.contractVec x‖ ≤ B.infL2Norm :=
  norm_contractVec_le_inducedNorm_of_norm_le_one (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B hx

/-- Coordinatewise `(∞, 2)` bound `|B.contractVec x i| ≤ B.infL2Norm * ‖e2 n x‖ ^ m`. -/
theorem abs_contractVec_apply_le_infL2Norm (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) (i : Fin d) :
    |B.contractVec x i| ≤ B.infL2Norm * ‖e2 n x‖ ^ m := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (B.contractVec x) i).trans (B.norm_contractVec_le_infL2Norm x)

/-- Unit-ball coordinatewise `(∞, 2)` bound: if `‖e2 n x‖ ≤ 1`, then
`|B.contractVec x i| ≤ B.infL2Norm`. -/
theorem abs_contractVec_apply_le_infL2Norm_of_norm_le_one (B : Tensor1M d m n ℝ)
    {x : Fin n → ℝ} (hx : ‖e2 n x‖ ≤ 1) (i : Fin d) : |B.contractVec x i| ≤ B.infL2Norm := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (B.contractVec x) i).trans
    (B.norm_contractVec_le_infL2Norm_of_norm_le_one hx)

/-- Unit-ball supremum formula for `Tensor1M.infL2Norm`. -/
theorem infL2Norm_eq_sSup (B : Tensor1M d m n ℝ) :
    B.infL2Norm = sSup { ‖B.contractVec x‖ | (x : Fin n → ℝ) (_ : ‖e2 n x‖ ≤ 1) } :=
  inducedNorm_eq_sSup (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B

/-- Unit-sphere supremum formula for `Tensor1M.infL2Norm` when `0 < m` and `0 < n`. -/
theorem infL2Norm_eq_sSup_sphere (hm : 0 < m) (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    B.infL2Norm = sSup { ‖B.contractVec x‖ | (x : Fin n → ℝ) (_ : ‖e2 n x‖ = 1) } :=
  inducedNorm_eq_sSup_sphere (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B hm hn

/-- Sphere attainment for `Tensor1M.infL2Norm`: when `0 < n`, there exists `x : Fin n → ℝ` with
`‖e2 n x‖ = 1` attaining `‖B.contractVec x‖ = B.infL2Norm`. -/
theorem exists_norm_eq_one_infL2Norm (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    ∃ x : Fin n → ℝ, ‖e2 n x‖ = 1 ∧ ‖B.contractVec x‖ = B.infL2Norm := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let x₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have hx₀ : ‖e2 n x₀‖ = 1 := by
      rw [norm_e2_eq_one_iff]; simp [x₀]
    have hconst (y : Fin n → ℝ) : B.contractVec y = B.contractVec x₀ := by
      have h1 : B.contractVec 0 = B.contractVec y := by simpa using B.contractVec_smul_right 0 y
      have h2 : B.contractVec 0 = B.contractVec x₀ := by simpa using B.contractVec_smul_right 0 x₀
      exact h1.symm.trans h2
    refine ⟨x₀, hx₀, le_antisymm (B.norm_contractVec_le_infL2Norm_of_norm_le_one hx₀.le) ?_⟩
    exact inducedNorm_le_of_unit_bound _ _ B fun y _ ↦
      le_of_eq (by rw [LinearEquiv.refl_apply, hconst])
  · exact exists_coord_norm_eq_one_inducedNorm (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B hm hn

/-- Dot-product sphere attainment for `Tensor1M.infL2Norm`: when `0 < n`, there exists `x` with
`x ⬝ᵥ x = 1` attaining `‖B.contractVec x‖ = B.infL2Norm`. -/
theorem exists_dot_eq_one_infL2Norm (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ ‖B.contractVec x‖ = B.infL2Norm := by
  obtain ⟨x, hx1, hx⟩ := B.exists_norm_eq_one_infL2Norm hn
  exact ⟨x, (norm_e2_eq_one_iff n x).mp hx1, hx⟩

/-- Definiteness of `Tensor1M.infL2Norm` under covariant symmetry: `B.infL2Norm = 0 ↔ B = 0`. -/
theorem infL2Norm_eq_zero_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    B.infL2Norm = 0 ↔ B = 0 :=
  inducedNorm_eq_zero_iff (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) hB

/-- Positivity of `Tensor1M.infL2Norm` on nonzero covariantly symmetric `(1, m)`-tensors. -/
theorem infL2Norm_pos_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric) :
    0 < B.infL2Norm ↔ B ≠ 0 :=
  inducedNorm_pos_iff (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) hB

/-- The `(∞, 2)`-norm of the zero `(1, m)`-tensor is zero. -/
@[simp] theorem infL2Norm_zero : (0 : Tensor1M d m n ℝ).infL2Norm = 0 :=
  inducedNorm_zero (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n)

/-- Triangle inequality for `Tensor1M.infL2Norm`. -/
theorem infL2Norm_add_le (B C : Tensor1M d m n ℝ) :
    (B + C).infL2Norm ≤ B.infL2Norm + C.infL2Norm :=
  inducedNorm_add_le (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B C

/-- Positive homogeneity of `Tensor1M.infL2Norm` under real scalar multiplication. -/
theorem infL2Norm_smul (c : ℝ) (B : Tensor1M d m n ℝ) :
    (c • B).infL2Norm = ‖c‖ * B.infL2Norm :=
  inducedNorm_smul (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) c B

/-- Negation invariance of `Tensor1M.infL2Norm`. -/
@[simp] theorem infL2Norm_neg (B : Tensor1M d m n ℝ) : (-B).infL2Norm = B.infL2Norm :=
  inducedNorm_neg (LinearEquiv.refl ℝ (Fin d → ℝ)) (e2 n) B

end InfL2Norm

section InfL2SliceCharacterization

private lemma toEuclideanLin_e2 {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    A.toEuclideanLin (e2 q x) = e2 p (A *ᵥ x) := by
  rw [e2_def, e2_def]; rfl

private lemma maxSingularValue_eq_sqrt_of_transpose_mul_self {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] [Nonempty β] {A : Matrix α β ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : Aᵀ * A = c • (1 : Matrix β β ℝ)) : maxSingularValue A = Real.sqrt c := by
  open scoped Matrix.Norms.L2Operator in
  have hconj : Aᴴ = Aᵀ := Matrix.conjTranspose_eq_transpose_of_trivial A
  have hsq : maxSingularValue A ^ 2 = c := by
    rw [maxSingularValue_eq_l2OpNorm, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      hconj, h, norm_smul, Real.norm_of_nonneg hc, norm_one, mul_one]
  rw [← hsq, Real.sqrt_sq (maxSingularValue_nonneg A)]

/-- For an order-`(1, 2)` tensor `B`, each coordinate `|B.contractVec x i|` is bounded by
`(B.sliceMatrix i).maxSingularValue * ‖e2 n x‖ ^ 2`. -/
theorem abs_contractVec_two_apply_le_maxSingularValue {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) (i : Fin d) :
    |B.contractVec x i| ≤ maxSingularValue (B.sliceMatrix i) * ‖e2 n x‖ ^ 2 := by
  rw [B.contractVec_two_apply x i, ← inner_e2 n x (B.sliceMatrix i *ᵥ x),
    ← toEuclideanLin_e2 (B.sliceMatrix i) x, sq, ← mul_assoc]
  exact abs_inner_toEuclideanLin_le_maxSingularValue (B.sliceMatrix i) (e2 n x) (e2 n x)

/-- General slice spectral upper bound: when `0 < d`,
`B.infL2Norm ≤ max_{i : Fin d} (B.sliceMatrix i).maxSingularValue`. -/
theorem infL2Norm_le_sup_maxSingularValue_sliceMatrix {d n : ℕ} (hd : 0 < d)
    (B : Tensor1M d 2 n ℝ) :
    B.infL2Norm ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      fun i : Fin d ↦ maxSingularValue (B.sliceMatrix i) := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  let M : ℝ := Finset.univ.sup' hne fun i : Fin d ↦ maxSingularValue (B.sliceMatrix i)
  have hM_nn : 0 ≤ M := (maxSingularValue_nonneg (B.sliceMatrix ⟨0, hd⟩)).trans
    (Finset.le_sup' (fun i : Fin d ↦ maxSingularValue (B.sliceMatrix i)) (Finset.mem_univ _))
  refine inducedNorm_le_of_unit_bound _ _ B fun x hx ↦
    (pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ ?_
  rw [LinearEquiv.refl_apply, Real.norm_eq_abs]
  calc |B.contractVec x i|
      ≤ maxSingularValue (B.sliceMatrix i) * ‖e2 n x‖ ^ 2 :=
        B.abs_contractVec_two_apply_le_maxSingularValue x i
    _ ≤ maxSingularValue (B.sliceMatrix i) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx)
          (maxSingularValue_nonneg (B.sliceMatrix i))
    _ = maxSingularValue (B.sliceMatrix i) := mul_one _
    _ ≤ M :=
        Finset.le_sup' (fun j : Fin d ↦ maxSingularValue (B.sliceMatrix j)) (Finset.mem_univ i)

/-- Under covariant symmetry, each slice's spectral norm is bounded above by `B.infL2Norm`. -/
theorem IsCovSymmetric.maxSingularValue_sliceMatrix_le_infL2Norm {d n : ℕ}
    {B : Tensor1M d 2 n ℝ} (hB : B.IsCovSymmetric) (i : Fin d) :
    maxSingularValue (B.sliceMatrix i) ≤ B.infL2Norm := by
  open scoped Matrix.Norms.L2Operator in
  have hS : (B.sliceMatrix i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isCovSymmetric_two_iff B).mp hB i
  rw [maxSingularValue_eq_l2OpNorm, hS.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg B.infL2Norm_nonneg).mpr fun k ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := hS.eigenvectorBasis k
  let x : Fin n → ℝ := (e2 n).symm u
  have hx_norm : ‖e2 n x‖ = 1 := by
    rw [LinearEquiv.apply_symm_apply]; exact hS.eigenvectorBasis.norm_eq_one k
  have hx_ofLp : x = u.ofLp := funext fun j ↦ e2_symm_apply n u j
  have hmul : B.sliceMatrix i *ᵥ x = hS.eigenvalues k • x := by
    rw [hx_ofLp]; exact hS.mulVec_eigenvectorBasis k
  have hval : B.contractVec x i = hS.eigenvalues k := by
    rw [B.contractVec_two_apply x i, hmul, dotProduct_smul, smul_eq_mul,
      (norm_e2_eq_one_iff n x).mp hx_norm, mul_one]
  rw [Real.norm_eq_abs, ← hval]
  exact B.abs_contractVec_apply_le_infL2Norm_of_norm_le_one hx_norm.le i

/-- **Exact `(∞, 2)`-norm formula under covariant symmetry**: when `0 < d` and `B.IsCovSymmetric`,
`B.infL2Norm` equals the maximum largest singular value among the slices `B.sliceMatrix i`. -/
theorem IsCovSymmetric.infL2Norm_eq_sup_maxSingularValue_sliceMatrix {d n : ℕ} (hd : 0 < d)
    {B : Tensor1M d 2 n ℝ} (hB : B.IsCovSymmetric) :
    B.infL2Norm = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      fun i : Fin d ↦ maxSingularValue (B.sliceMatrix i) :=
  le_antisymm (B.infL2Norm_le_sup_maxSingularValue_sliceMatrix hd)
    (Finset.sup'_le _ _ fun i _ ↦ hB.maxSingularValue_sliceMatrix_le_infL2Norm i)

/-- Skew-symmetric `(1, 2)`-tensor `B : Tensor1M 1 2 2 ℝ` with single slice
`Matrix.of ![![0, 1], ![-1, 0]]`, witnessing necessity of covariant symmetry in
`IsCovSymmetric.infL2Norm_eq_sup_maxSingularValue_sliceMatrix`. -/
def skewSliceWitness : Tensor1M 1 2 2 ℝ :=
  fun _ ↦ CubicTensor.ofMatrix (Matrix.of ![![0, 1], ![-1, 0]])

/-- Definitional formula for `Tensor1M.skewSliceWitness`. -/
theorem skewSliceWitness_def :
    skewSliceWitness = fun _ ↦ CubicTensor.ofMatrix (Matrix.of ![![0, 1], ![-1, 0]]) := by rfl

/-- Slice matrix of `Tensor1M.skewSliceWitness`. -/
@[simp, grind =] theorem skewSliceWitness_sliceMatrix (i : Fin 1) :
    skewSliceWitness.sliceMatrix i = Matrix.of ![![0, 1], ![-1, 0]] := by
  rw [sliceMatrix_def, skewSliceWitness_def, CubicTensor.toMatrix_ofMatrix]

/-- `skewSliceWitness` is not covariantly symmetric. -/
theorem not_isCovSymmetric_skewSliceWitness : ¬ skewSliceWitness.IsCovSymmetric := by
  rw [isCovSymmetric_two_iff]; intro h
  have h01 := congrFun (congrFun (h 0) 0) 1
  norm_num [Matrix.transpose_apply, skewSliceWitness_def] at h01

/-- The `(∞, 2)`-norm of `skewSliceWitness` vanishes (`skewSliceWitness.infL2Norm = 0`). -/
theorem infL2Norm_skewSliceWitness : skewSliceWitness.infL2Norm = 0 := by
  refine le_antisymm ?_ skewSliceWitness.infL2Norm_nonneg
  refine inducedNorm_le_of_unit_bound _ _ skewSliceWitness fun x _ ↦ ?_
  have h0 : skewSliceWitness.contractVec x = 0 := by
    funext i; fin_cases i
    rw [contractVec_two_apply, skewSliceWitness_sliceMatrix]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    ring
  simp [h0]

/-- The single slice of `skewSliceWitness` has largest singular value `1`. -/
theorem maxSingularValue_sliceMatrix_skewSliceWitness :
    maxSingularValue (skewSliceWitness.sliceMatrix 0) = 1 := by
  have hgram : (skewSliceWitness.sliceMatrix 0)ᵀ * skewSliceWitness.sliceMatrix 0 =
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [skewSliceWitness_sliceMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  simpa using maxSingularValue_eq_sqrt_of_transpose_mul_self zero_le_one hgram

/-- Strict gap `skewSliceWitness.infL2Norm < (skewSliceWitness.sliceMatrix 0).maxSingularValue`. -/
theorem infL2Norm_lt_maxSingularValue_skewSliceWitness :
    skewSliceWitness.infL2Norm < maxSingularValue (skewSliceWitness.sliceMatrix 0) := by
  rw [infL2Norm_skewSliceWitness, maxSingularValue_sliceMatrix_skewSliceWitness]
  exact zero_lt_one

end InfL2SliceCharacterization

/-! ### Section 2: `(Frobenius, b)`-norm, `(Frobenius, 2)`-norm, and mode-3 unfolding -/

section FrobContractNorm

section Seminormed

variable {d m n : ℕ} {EB : Type*} [SeminormedAddCommGroup EB] [NormedSpace ℝ EB]

/-- Induced `(Frobenius, b)`-norm `sup_{‖v‖ ≤ 1} ‖B (eB⁻¹ v)^{m-1}‖_F` of `B.contractMat`
relative to a coordinate linear equivalence `eB : (Fin n → ℝ) ≃ₗ[ℝ] EB`. -/
noncomputable def frobContractNorm (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) : ℝ :=
  sSup { frobNorm (B.contractMat (eB.symm v)) | (v : EB) (_ : ‖v‖ ≤ 1) }

/-- Definitional formula for `Tensor1M.frobContractNorm`. -/
theorem frobContractNorm_def (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    B.frobContractNorm eB =
      sSup { frobNorm (B.contractMat (eB.symm v)) | (v : EB) (_ : ‖v‖ ≤ 1) } := by rfl

private theorem nonempty_frobUnitBall (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    { frobNorm (B.contractMat (eB.symm v)) | (v : EB) (_ : ‖v‖ ≤ 1) }.Nonempty :=
  ⟨frobNorm (B.contractMat (eB.symm 0)), 0, by simp, rfl⟩

/-- `Tensor1M.frobContractNorm` is always nonnegative. -/
theorem frobContractNorm_nonneg (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    0 ≤ B.frobContractNorm eB :=
  Real.sSup_nonneg <| by rintro - ⟨_, _, rfl⟩; exact frobNorm_nonneg _

/-- Upper bound on `frobContractNorm` from a uniform bound on `{x : Fin n → ℝ | ‖eB x‖ ≤ 1}`. -/
theorem frobContractNorm_le_of_unit_bound (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    {C : ℝ} (hB : ∀ x : Fin n → ℝ, ‖eB x‖ ≤ 1 → frobNorm (B.contractMat x) ≤ C) :
    B.frobContractNorm eB ≤ C :=
  csSup_le (nonempty_frobUnitBall B eB) fun _ ⟨v, hv, hr⟩ ↦
    hr ▸ hB (eB.symm v) (by simpa using hv)

/-- The `(Frobenius, b)`-norm of the zero tensor is zero. -/
@[simp] theorem frobContractNorm_zero (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (0 : Tensor1M d m n ℝ).frobContractNorm eB = 0 :=
  le_antisymm (frobContractNorm_le_of_unit_bound 0 eB fun _ _ ↦ by simp)
    (frobContractNorm_nonneg 0 eB)

/-- Negation invariance of `Tensor1M.frobContractNorm`. -/
@[simp] theorem frobContractNorm_neg (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (-B).frobContractNorm eB = B.frobContractNorm eB := by
  rw [frobContractNorm_def, frobContractNorm_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, contractMat_neg]
  have hneg (M : Matrix (Fin d) (Fin n) ℝ) : frobNorm (-M) = frobNorm M := by
    simpa using frobNorm_smul (-1 : ℝ) M
  simp_rw [hneg]

end Seminormed

section NormedDomain

variable {d m n : ℕ} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]

private lemma continuous_frobNorm_contractMat (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    Continuous fun v : EB ↦ frobNorm (B.contractMat (eB.symm v)) := by
  let eBC := eB.toContinuousLinearEquiv
  have _hvc : ∀ i : Fin d, Continuous (B i).vecContract := fun i ↦ (B i).continuous_vecContract
  have hfun : (fun v : EB ↦ frobNorm (B.contractMat (eB.symm v))) =
      fun v : EB ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin n,
        ((B i).vecContract (eBC.symm v) j) ^ 2) := by
    funext v
    rw [frobNorm_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [contractMat_apply]; rfl
  rw [hfun]
  fun_prop

private theorem bddAbove_frobUnitBall (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    BddAbove { frobNorm (B.contractMat (eB.symm v)) | (v : EB) (_ : ‖v‖ ≤ 1) } := by
  have : FiniteDimensional ℝ EB := eB.finiteDimensional
  have : ProperSpace EB := FiniteDimensional.proper ℝ EB
  have hcomp : IsCompact ((fun v : EB ↦ frobNorm (B.contractMat (eB.symm v))) ''
      Metric.closedBall (0 : EB) 1) :=
    (isCompact_closedBall (0 : EB) 1).image (continuous_frobNorm_contractMat B eB)
  refine hcomp.bddAbove.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, by simpa [Metric.mem_closedBall] using hv, rfl⟩

/-- Homogeneous `(Frobenius, b)` bound
`(B.contractMat x).frobNorm ≤ B.frobContractNorm eB * ‖eB x‖ ^ (m - 1)`. -/
theorem frobNorm_contractMat_le_frobContractNorm (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ≤ B.frobContractNorm eB * ‖eB x‖ ^ (m - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases hm : 2 ≤ m
    · rw [contractMat_zero_right hm B, frobNorm_zero, map_zero, norm_zero,
        zero_pow (by omega), mul_zero]
    · have hm1 : m - 1 = 0 := by omega
      rw [hm1, pow_zero, mul_one, ← eB.symm.map_zero]
      exact le_csSup (bddAbove_frobUnitBall B eB) ⟨0, by simp, rfl⟩
  · have hpos : 0 < ‖eB x‖ := norm_pos_iff.mpr fun h0 ↦ hx (eB.injective (by simpa using h0))
    let v : EB := ‖eB x‖⁻¹ • eB x
    have hv : ‖v‖ ≤ 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne', le_rfl]
    have hx_eq : x = ‖eB x‖ • eB.symm v := by
      simp [v, map_smul, smul_smul, mul_inv_cancel₀ hpos.ne']
    conv_lhs => rw [hx_eq, contractMat_smul_right]
    rw [frobNorm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_frobUnitBall B eB) ⟨v, hv, rfl⟩) (pow_nonneg (norm_nonneg _) _)

/-- Unit-ball `(Frobenius, b)` bound: if `‖eB x‖ ≤ 1`, then
`(B.contractMat x).frobNorm ≤ B.frobContractNorm eB`. -/
theorem frobNorm_contractMat_le_frobContractNorm_of_norm_le_one (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) {x : Fin n → ℝ} (hx : ‖eB x‖ ≤ 1) :
    frobNorm (B.contractMat x) ≤ B.frobContractNorm eB :=
  (B.frobNorm_contractMat_le_frobContractNorm eB x).trans
    (mul_le_of_le_one_right (B.frobContractNorm_nonneg eB) (pow_le_one₀ (norm_nonneg _) hx))

/-- Upper bound on `frobContractNorm` from a homogeneous bound
`(B.contractMat x).frobNorm ≤ C * ‖eB x‖ ^ (m - 1)` with `0 ≤ C`. -/
theorem frobContractNorm_le_of_bound (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x : Fin n → ℝ, frobNorm (B.contractMat x) ≤ C * ‖eB x‖ ^ (m - 1)) :
    B.frobContractNorm eB ≤ C :=
  B.frobContractNorm_le_of_unit_bound eB fun x hx ↦
    (hB x).trans (mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg _) hx))

/-- Coordinate unit-ball supremum formula for `Tensor1M.frobContractNorm`. -/
theorem frobContractNorm_eq_sSup (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    B.frobContractNorm eB =
      sSup { frobNorm (B.contractMat x) | (x : Fin n → ℝ) (_ : ‖eB x‖ ≤ 1) } := by
  rw [frobContractNorm_def]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨eB.symm v, by simpa using hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨eB x, hx, by simp⟩

/-- Coordinate unit-sphere supremum formula for `Tensor1M.frobContractNorm` when `0 < n`. -/
theorem frobContractNorm_eq_sSup_sphere (hn : 0 < n) (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    B.frobContractNorm eB =
      sSup { frobNorm (B.contractMat x) | (x : Fin n → ℝ) (_ : ‖eB x‖ = 1) } := by
  have : Nontrivial EB := ⟨⟨eB 0, eB (fun _ ↦ 1),
    fun h ↦ zero_ne_one (congrFun (eB.injective h) ⟨0, hn⟩)⟩⟩
  let S₁ : Set ℝ := { frobNorm (B.contractMat x) | (x : Fin n → ℝ) (_ : ‖eB x‖ ≤ 1) }
  let S₂ : Set ℝ := { frobNorm (B.contractMat x) | (x : Fin n → ℝ) (_ : ‖eB x‖ = 1) }
  have hS₁_eq : { frobNorm (B.contractMat (eB.symm v)) | (v : EB) (_ : ‖v‖ ≤ 1) } = S₁ := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨eB.symm v, by simpa using hv, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨eB x, hx, by simp⟩
  have hS₁_bdd : BddAbove S₁ := hS₁_eq ▸ bddAbove_frobUnitBall B eB
  have hsub : S₂ ⊆ S₁ := by rintro - ⟨x, hx, rfl⟩; exact ⟨x, hx.le, rfl⟩
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : EB)) (r := 1).mpr zero_le_one
  have hu_norm : ‖eB (eB.symm u)‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hu
  have hS₂_ne : S₂.Nonempty := ⟨frobNorm (B.contractMat (eB.symm u)), eB.symm u, hu_norm, rfl⟩
  have hS₂_bdd : BddAbove S₂ := hS₁_bdd.mono hsub
  rw [frobContractNorm_eq_sSup]
  refine le_antisymm ?_ (csSup_le_csSup hS₁_bdd hS₂_ne hsub)
  have hM : 0 ≤ sSup S₂ :=
    Real.sSup_nonneg <| by rintro - ⟨_, _, rfl⟩; exact frobNorm_nonneg _
  rw [← frobContractNorm_eq_sSup]
  refine B.frobContractNorm_le_of_bound eB hM fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · by_cases hm : 2 ≤ m
    · rw [contractMat_zero_right hm B, frobNorm_zero, map_zero, norm_zero,
        zero_pow (by omega), mul_zero]
    · have hm1 : m - 1 = 0 := by omega
      have h0u : B.contractMat 0 = B.contractMat (eB.symm u) := by
        simpa [hm1] using B.contractMat_smul_right 0 (eB.symm u)
      rw [hm1, pow_zero, mul_one, h0u]
      exact le_csSup hS₂_bdd ⟨eB.symm u, hu_norm, rfl⟩
  · have hpos : 0 < ‖eB x‖ := norm_pos_iff.mpr fun h0 ↦ hx (eB.injective (by simpa using h0))
    let y : Fin n → ℝ := ‖eB x‖⁻¹ • x
    have hy : ‖eB y‖ = 1 := by
      simp only [y, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hx_eq : x = ‖eB x‖ • y := by simp [y, smul_smul, mul_inv_cancel₀ hpos.ne']
    conv_lhs => rw [hx_eq, contractMat_smul_right]
    rw [frobNorm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_csSup hS₂_bdd ⟨y, hy, rfl⟩) (pow_nonneg (norm_nonneg _) _)

/-- Compactness attainment in `EB`: when `0 < n`, there exists `v : EB` with `‖v‖ = 1` attaining
`(B.contractMat (eB.symm v)).frobNorm = B.frobContractNorm eB`. -/
theorem exists_norm_eq_one_frobContractNorm (hn : 0 < n) (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    ∃ v : EB, ‖v‖ = 1 ∧ frobNorm (B.contractMat (eB.symm v)) = B.frobContractNorm eB := by
  have : FiniteDimensional ℝ EB := eB.finiteDimensional
  have : Nontrivial EB := ⟨⟨eB 0, eB (fun _ ↦ 1),
    fun h ↦ zero_ne_one (congrFun (eB.injective h) ⟨0, hn⟩)⟩⟩
  obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_sphere (0 : EB) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (continuous_frobNorm_contractMat B eB).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀
  refine ⟨v₀, hv₀_norm, le_antisymm ?_ ?_⟩
  · exact B.frobNorm_contractMat_le_frobContractNorm_of_norm_le_one eB
      (by simpa using hv₀_norm.le)
  · rw [B.frobContractNorm_eq_sSup_sphere hn eB]
    refine csSup_le ⟨frobNorm (B.contractMat (eB.symm v₀)), eB.symm v₀, by simpa using hv₀_norm,
      rfl⟩ fun _ ⟨x, hx, hr⟩ ↦ ?_
    rw [← hr, ← eB.symm_apply_apply x]
    exact hmax (mem_sphere_zero_iff_norm.mpr hx)

/-- Coordinate sphere attainment: when `0 < n`, there exists `x : Fin n → ℝ` with `‖eB x‖ = 1`
attaining `(B.contractMat x).frobNorm = B.frobContractNorm eB`. -/
theorem exists_coord_norm_eq_one_frobContractNorm (hn : 0 < n) (B : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    ∃ x : Fin n → ℝ, ‖eB x‖ = 1 ∧ frobNorm (B.contractMat x) = B.frobContractNorm eB := by
  obtain ⟨v, hv1, hv⟩ := B.exists_norm_eq_one_frobContractNorm hn eB
  exact ⟨eB.symm v, by simpa using hv1, hv⟩

private lemma frobNorm_add_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact norm_add_le A B

/-- Triangle inequality for `Tensor1M.frobContractNorm`. -/
theorem frobContractNorm_add_le (B C : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (B + C).frobContractNorm eB ≤ B.frobContractNorm eB + C.frobContractNorm eB := by
  refine (B + C).frobContractNorm_le_of_bound eB
    (add_nonneg (B.frobContractNorm_nonneg eB) (C.frobContractNorm_nonneg eB)) fun x ↦ ?_
  rw [contractMat_add, add_mul]
  exact (frobNorm_add_le _ _).trans (add_le_add
    (B.frobNorm_contractMat_le_frobContractNorm eB x)
    (C.frobNorm_contractMat_le_frobContractNorm eB x))

/-- Positive homogeneity of `Tensor1M.frobContractNorm` under real scalar multiplication. -/
theorem frobContractNorm_smul (c : ℝ) (B : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (c • B).frobContractNorm eB = ‖c‖ * B.frobContractNorm eB := by
  refine le_antisymm ?_ ?_
  · refine (c • B).frobContractNorm_le_of_bound eB
      (mul_nonneg (norm_nonneg c) (B.frobContractNorm_nonneg eB)) fun x ↦ ?_
    rw [contractMat_smul_left, frobNorm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.frobNorm_contractMat_le_frobContractNorm eB x) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · calc ‖c‖ * B.frobContractNorm eB
          = ‖c‖ * (c⁻¹ • (c • B)).frobContractNorm eB := by rw [inv_smul_smul₀ hc]
        _ ≤ ‖c‖ * (‖c⁻¹‖ * (c • B).frobContractNorm eB) := by
            gcongr
            refine (c⁻¹ • (c • B)).frobContractNorm_le_of_bound eB
              (mul_nonneg (norm_nonneg c⁻¹) ((c • B).frobContractNorm_nonneg eB)) fun x ↦ ?_
            rw [contractMat_smul_left, frobNorm_smul, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((c • B).frobNorm_contractMat_le_frobContractNorm eB x) (abs_nonneg c⁻¹)
        _ = (c • B).frobContractNorm eB := by
            rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Subadditivity of `Tensor1M.frobContractNorm` on differences. -/
theorem frobContractNorm_sub_le (B C : Tensor1M d m n ℝ) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    (B - C).frobContractNorm eB ≤ B.frobContractNorm eB + C.frobContractNorm eB := by
  simpa [sub_eq_add_neg] using frobContractNorm_add_le B (-C) eB

/-- Reverse triangle inequality for `Tensor1M.frobContractNorm`. -/
theorem abs_frobContractNorm_sub_frobContractNorm_le (B C : Tensor1M d m n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    |B.frobContractNorm eB - C.frobContractNorm eB| ≤ (B - C).frobContractNorm eB := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := frobContractNorm_add_le (B - C) C eB; rw [sub_add_cancel] at h; linarith
  · have h := frobContractNorm_add_le (C - B) B eB
    rw [sub_add_cancel, ← neg_sub B C, frobContractNorm_neg] at h; linarith

/-- Definiteness of `Tensor1M.frobContractNorm` when `0 < m` and `B.IsCovSymmetric`:
`B.frobContractNorm eB = 0 ↔ B = 0`. -/
theorem IsCovSymmetric.frobContractNorm_eq_zero_iff (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) :
    B.frobContractNorm eB = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ hB.eq_zero_of_forall_contractVec_eq_zero fun x ↦ ?_,
    fun h ↦ by subst h; exact frobContractNorm_zero eB⟩
  have hle := B.frobNorm_contractMat_le_frobContractNorm eB x
  rw [h0, zero_mul] at hle
  have hmat : B.contractMat x = 0 :=
    (frobNorm_eq_zero_iff _).mp (le_antisymm hle (frobNorm_nonneg _))
  rw [← contractMat_mulVec hm B x, hmat, Matrix.zero_mulVec]

/-- Unconditional definiteness of `Tensor1M.frobContractNorm` for order `m = 2`:
`B.frobContractNorm eB = 0 ↔ B = 0` without requiring covariant symmetry. -/
theorem frobContractNorm_two_eq_zero_iff (B : Tensor1M d 2 n ℝ)
    (eB : (Fin n → ℝ) ≃ₗ[ℝ] EB) : B.frobContractNorm eB = 0 ↔ B = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact frobContractNorm_zero eB⟩
  have hmat (x : Fin n → ℝ) : B.contractMat x = 0 := by
    have hle := B.frobNorm_contractMat_le_frobContractNorm eB x
    rw [h0, zero_mul] at hle
    exact (frobNorm_eq_zero_iff _).mp (le_antisymm hle (frobNorm_nonneg _))
  funext i; rw [← CubicTensor.ofMatrix_toMatrix (B i), ← sliceMatrix_def]
  have hslice : B.sliceMatrix i = 0 := by
    ext j k
    have hjk := congrFun (congrFun (hmat (Pi.single k 1)) i) j
    rw [contractMat_two_apply, Matrix.mulVec_single_one] at hjk; exact hjk
  rw [hslice]; ext; simp

end NormedDomain

section Specializations

variable {d m n : ℕ}

/-- Euclidean `(Frobenius, 2)`-norm `sup_{‖x‖₂ ≤ 1} ‖B x^{m-1}‖_F` of a real `(1, m)`-tensor `B`. -/
noncomputable def frobL2Norm (B : Tensor1M d m n ℝ) : ℝ := B.frobContractNorm (e2 n)

/-- Definitional formula for `Tensor1M.frobL2Norm`. -/
theorem frobL2Norm_def (B : Tensor1M d m n ℝ) : B.frobL2Norm = B.frobContractNorm (e2 n) := by rfl

/-- `Tensor1M.frobL2Norm` is nonnegative. -/
theorem frobL2Norm_nonneg (B : Tensor1M d m n ℝ) : 0 ≤ B.frobL2Norm :=
  B.frobContractNorm_nonneg (e2 n)

/-- Homogeneous `(Frobenius, 2)` bound
`(B.contractMat x).frobNorm ≤ B.frobL2Norm * ‖e2 n x‖ ^ (m - 1)`. -/
theorem frobNorm_contractMat_le_frobL2Norm (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ≤ B.frobL2Norm * ‖e2 n x‖ ^ (m - 1) :=
  B.frobNorm_contractMat_le_frobContractNorm (e2 n) x

/-- Unit-ball `(Frobenius, 2)` bound: if `‖e2 n x‖ ≤ 1`, then
`(B.contractMat x).frobNorm ≤ B.frobL2Norm`. -/
theorem frobNorm_contractMat_le_frobL2Norm_of_norm_le_one (B : Tensor1M d m n ℝ)
    {x : Fin n → ℝ} (hx : ‖e2 n x‖ ≤ 1) : frobNorm (B.contractMat x) ≤ B.frobL2Norm :=
  B.frobNorm_contractMat_le_frobContractNorm_of_norm_le_one (e2 n) hx

/-- Sphere attainment for `Tensor1M.frobL2Norm`: when `0 < n`, there exists `x` with `x ⬝ᵥ x = 1`
attaining `(B.contractMat x).frobNorm = B.frobL2Norm`. -/
theorem exists_dot_eq_one_frobL2Norm (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ frobNorm (B.contractMat x) = B.frobL2Norm := by
  obtain ⟨x, hx1, hx⟩ := B.exists_coord_norm_eq_one_frobContractNorm hn (e2 n)
  exact ⟨x, (norm_e2_eq_one_iff n x).mp hx1, hx⟩

/-- The `(Frobenius, 2)`-norm of the zero tensor is zero. -/
@[simp] theorem frobL2Norm_zero : (0 : Tensor1M d m n ℝ).frobL2Norm = 0 :=
  frobContractNorm_zero (e2 n)

/-- Triangle inequality for `Tensor1M.frobL2Norm`. -/
theorem frobL2Norm_add_le (B C : Tensor1M d m n ℝ) :
    (B + C).frobL2Norm ≤ B.frobL2Norm + C.frobL2Norm := frobContractNorm_add_le B C (e2 n)

/-- Positive homogeneity of `Tensor1M.frobL2Norm` under real scalar multiplication. -/
theorem frobL2Norm_smul (c : ℝ) (B : Tensor1M d m n ℝ) :
    (c • B).frobL2Norm = ‖c‖ * B.frobL2Norm := frobContractNorm_smul c B (e2 n)

/-- Negation invariance of `Tensor1M.frobL2Norm`. -/
@[simp] theorem frobL2Norm_neg (B : Tensor1M d m n ℝ) : (-B).frobL2Norm = B.frobL2Norm :=
  frobContractNorm_neg B (e2 n)

/-- Supremum `(Frobenius, ∞)`-norm `sup_{‖x‖_∞ ≤ 1} ‖B x^{m-1}‖_F` of a real `(1, m)`-tensor `B`. -/
noncomputable def frobInfNorm (B : Tensor1M d m n ℝ) : ℝ :=
  B.frobContractNorm (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Definitional formula for `Tensor1M.frobInfNorm`. -/
theorem frobInfNorm_def (B : Tensor1M d m n ℝ) :
    B.frobInfNorm = B.frobContractNorm (LinearEquiv.refl ℝ (Fin n → ℝ)) := by rfl

/-- `Tensor1M.frobInfNorm` is nonnegative. -/
theorem frobInfNorm_nonneg (B : Tensor1M d m n ℝ) : 0 ≤ B.frobInfNorm :=
  B.frobContractNorm_nonneg (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Homogeneous `(Frobenius, ∞)` bound
`(B.contractMat x).frobNorm ≤ B.frobInfNorm * ‖x‖ ^ (m - 1)`. -/
theorem frobNorm_contractMat_le_frobInfNorm (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ≤ B.frobInfNorm * ‖x‖ ^ (m - 1) :=
  B.frobNorm_contractMat_le_frobContractNorm (LinearEquiv.refl ℝ (Fin n → ℝ)) x

/-- Unit-ball `(Frobenius, ∞)` bound: if `‖x‖ ≤ 1`, then
`(B.contractMat x).frobNorm ≤ B.frobInfNorm`. -/
theorem frobNorm_contractMat_le_frobInfNorm_of_norm_le_one (B : Tensor1M d m n ℝ)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) : frobNorm (B.contractMat x) ≤ B.frobInfNorm :=
  B.frobNorm_contractMat_le_frobContractNorm_of_norm_le_one (LinearEquiv.refl ℝ (Fin n → ℝ)) hx

/-- Sphere attainment for `Tensor1M.frobInfNorm`: when `0 < n`, there exists `x` with `‖x‖ = 1`
attaining `(B.contractMat x).frobNorm = B.frobInfNorm`. -/
theorem exists_norm_eq_one_frobInfNorm (hn : 0 < n) (B : Tensor1M d m n ℝ) :
    ∃ x : Fin n → ℝ, ‖x‖ = 1 ∧ frobNorm (B.contractMat x) = B.frobInfNorm :=
  B.exists_coord_norm_eq_one_frobContractNorm hn (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- The `(Frobenius, ∞)`-norm of the zero tensor is zero. -/
@[simp] theorem frobInfNorm_zero : (0 : Tensor1M d m n ℝ).frobInfNorm = 0 :=
  frobContractNorm_zero (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Triangle inequality for `Tensor1M.frobInfNorm`. -/
theorem frobInfNorm_add_le (B C : Tensor1M d m n ℝ) :
    (B + C).frobInfNorm ≤ B.frobInfNorm + C.frobInfNorm :=
  frobContractNorm_add_le B C (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Positive homogeneity of `Tensor1M.frobInfNorm` under real scalar multiplication. -/
theorem frobInfNorm_smul (c : ℝ) (B : Tensor1M d m n ℝ) :
    (c • B).frobInfNorm = ‖c‖ * B.frobInfNorm :=
  frobContractNorm_smul c B (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Negation invariance of `Tensor1M.frobInfNorm`. -/
@[simp] theorem frobInfNorm_neg (B : Tensor1M d m n ℝ) : (-B).frobInfNorm = B.frobInfNorm :=
  frobContractNorm_neg B (LinearEquiv.refl ℝ (Fin n → ℝ))

/-- Contraction Cauchy–Schwarz inequality for `0 < m`:
`‖e2 d (B.contractVec x)‖ ≤ (B.contractMat x).frobNorm * ‖e2 n x‖`. -/
theorem norm_contractVec_le_frobNorm_contractMat (hm : 0 < m) (B : Tensor1M d m n ℝ)
    (x : Fin n → ℝ) :
    ‖e2 d (B.contractVec x)‖ ≤ frobNorm (B.contractMat x) * ‖e2 n x‖ := by
  rw [← contractMat_mulVec hm B x, ← toEuclideanLin_e2 (B.contractMat x) x]
  exact (norm_toEuclideanLin_le_maxSingularValue (B.contractMat x) (e2 n x)).trans
    (mul_le_mul_of_nonneg_right (maxSingularValue_le_frobNorm (B.contractMat x)) (norm_nonneg _))

/-- For `0 < m`, the induced Euclidean `2`-norm never exceeds the `(Frobenius, 2)`-norm:
`B.l2Norm ≤ B.frobL2Norm`. -/
theorem l2Norm_le_frobL2Norm (hm : 0 < m) (B : Tensor1M d m n ℝ) :
    B.l2Norm ≤ B.frobL2Norm := by
  rw [l2Norm_def]
  refine inducedNorm_le_of_unit_bound _ _ B fun x hx ↦ ?_
  calc ‖e2 d (B.contractVec x)‖
      ≤ frobNorm (B.contractMat x) * ‖e2 n x‖ := B.norm_contractVec_le_frobNorm_contractMat hm x
    _ ≤ B.frobL2Norm * 1 :=
        mul_le_mul (B.frobNorm_contractMat_le_frobL2Norm_of_norm_le_one hx) hx
          (norm_nonneg _) B.frobL2Norm_nonneg
    _ = B.frobL2Norm := mul_one _

end Specializations

end FrobContractNorm

section Mode3Unfolding

/-- Mode-3 unfolding `(dn) × n` matrix of an order-`(1, 2)` tensor `B`, stacking its slices
`B.sliceMatrix i` vertically with `(i, j), k`-entry `B i ![j, k]`. -/
def mode3Unfolding {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R) :
    Matrix (Fin d × Fin n) (Fin n) R := Matrix.of fun p k ↦ B p.1 ![p.2, k]

/-- Definitional formula for `Tensor1M.mode3Unfolding`. -/
theorem mode3Unfolding_def {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R) :
    B.mode3Unfolding = Matrix.of fun p k ↦ B p.1 ![p.2, k] := by rfl

/-- Entrywise evaluation of `Tensor1M.mode3Unfolding`. -/
@[simp, grind =] theorem mode3Unfolding_apply {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R)
    (p : Fin d × Fin n) (k : Fin n) : B.mode3Unfolding p k = B p.1 ![p.2, k] := by rfl

/-- The standard `n × (dn)` mode-3 matricization `(B.mode3Unfolding)ᵀ` has the same largest
singular value as `B.mode3Unfolding`. -/
theorem maxSingularValue_transpose_mode3Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    maxSingularValue (B.mode3Unfolding)ᵀ = maxSingularValue B.mode3Unfolding :=
  maxSingularValue_transpose B.mode3Unfolding

/-- Mode-3 Gram matrix `∑ i : Fin d, (B.sliceMatrix i)ᵀ * B.sliceMatrix i` of an order-`(1, 2)`
tensor `B`. -/
def mode3Gram {d n : ℕ} {R : Type*} [CommSemiring R] (B : Tensor1M d 2 n R) :
    Matrix (Fin n) (Fin n) R := ∑ i : Fin d, (B.sliceMatrix i)ᵀ * B.sliceMatrix i

/-- Definitional formula for `Tensor1M.mode3Gram`. -/
theorem mode3Gram_def {d n : ℕ} {R : Type*} [CommSemiring R] (B : Tensor1M d 2 n R) :
    B.mode3Gram = ∑ i : Fin d, (B.sliceMatrix i)ᵀ * B.sliceMatrix i := by rfl

/-- Entrywise formula for `Tensor1M.mode3Gram`. -/
@[simp, grind =] theorem mode3Gram_apply {d n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d 2 n R) (k l : Fin n) :
    B.mode3Gram k l = ∑ i : Fin d, ∑ j : Fin n, B i ![j, k] * B i ![j, l] := by
  simp [mode3Gram_def, Matrix.sum_apply, Matrix.mul_apply]

/-- Gram factorization `(B.mode3Unfolding)ᵀ * B.mode3Unfolding = B.mode3Gram`. -/
theorem transpose_mul_mode3Unfolding {d n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d 2 n R) : (B.mode3Unfolding)ᵀ * B.mode3Unfolding = B.mode3Gram := by
  ext k l; rw [Matrix.mul_apply, Fintype.sum_prod_type, mode3Gram_apply]; rfl

/-- Real conjugate-transpose Gram factorization
`(B.mode3Unfolding)ᴴ * B.mode3Unfolding = B.mode3Gram`. -/
theorem conjTranspose_mul_mode3Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    (B.mode3Unfolding)ᴴ * B.mode3Unfolding = B.mode3Gram := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_mode3Unfolding]

/-- `B.mode3Gram` is positive semidefinite for every real `(1, 2)`-tensor `B`. -/
theorem posSemidef_mode3Gram {d n : ℕ} (B : Tensor1M d 2 n ℝ) : (B.mode3Gram).PosSemidef := by
  rw [← conjTranspose_mul_mode3Unfolding]
  exact Matrix.posSemidef_conjTranspose_mul_self B.mode3Unfolding

/-- `B.mode3Gram` is Hermitian (real symmetric) for every real `(1, 2)`-tensor `B`. -/
theorem isHermitian_mode3Gram {d n : ℕ} (B : Tensor1M d 2 n ℝ) : (B.mode3Gram).IsHermitian :=
  B.posSemidef_mode3Gram.isHermitian

/-- Squared Frobenius norm of `B.contractMat x` equals
`‖B.mode3Unfolding.toEuclideanLin (e2 n x)‖ ^ 2`. -/
theorem frobNorm_contractMat_sq_eq_norm_mode3Unfolding_sq {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ^ 2 = ‖B.mode3Unfolding.toEuclideanLin (e2 n x)‖ ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : (B.mode3Unfolding.toEuclideanLin (e2 n x)) (i, j) = B.contractMat x i j := by
    rw [contractMat_two_apply, e2_def]
    change (B.mode3Unfolding *ᵥ x) (i, j) = (B.sliceMatrix i *ᵥ x) j
    simp [Matrix.mulVec, dotProduct]
  rw [hval, Real.norm_eq_abs, sq_abs]

/-- Frobenius norm of `B.contractMat x` equals `‖B.mode3Unfolding.toEuclideanLin (e2 n x)‖`. -/
theorem frobNorm_contractMat_eq_norm_mode3Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) = ‖B.mode3Unfolding.toEuclideanLin (e2 n x)‖ :=
  (sq_eq_sq₀ (frobNorm_nonneg _) (norm_nonneg _)).mp
    (B.frobNorm_contractMat_sq_eq_norm_mode3Unfolding_sq x)

/-- Quadratic-form identity `(B.contractMat x).frobNorm ^ 2 = x ⬝ᵥ (B.mode3Gram *ᵥ x)`. -/
theorem frobNorm_contractMat_sq_eq_quadForm_mode3Gram {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ^ 2 = x ⬝ᵥ (B.mode3Gram *ᵥ x) := by
  rw [frobNorm_contractMat_sq_eq_norm_mode3Unfolding_sq, EuclideanSpace.norm_sq_eq,
    ← transpose_mul_mode3Unfolding, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [e2_def]
  change ‖(B.mode3Unfolding *ᵥ x) p‖ ^ 2 = (B.mode3Unfolding *ᵥ x) p * (B.mode3Unfolding *ᵥ x) p
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- **Exact `(Frobenius, 2)`-norm characterization**: for any real `(1, 2)`-tensor `B`,
`B.frobL2Norm = (B.mode3Unfolding).maxSingularValue`. -/
theorem frobL2Norm_eq_maxSingularValue_mode3Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.frobL2Norm = maxSingularValue B.mode3Unfolding := by
  refine le_antisymm ?_ ?_
  · refine B.frobContractNorm_le_of_unit_bound (e2 n) fun x hx ↦ ?_
    rw [B.frobNorm_contractMat_eq_norm_mode3Unfolding x]
    exact (norm_toEuclideanLin_le_maxSingularValue B.mode3Unfolding (e2 n x)).trans
      (mul_le_of_le_one_right (maxSingularValue_nonneg B.mode3Unfolding) hx)
  · by_cases h0 : B.mode3Unfolding = 0
    · rw [h0, maxSingularValue_zero]; exact B.frobL2Norm_nonneg
    · have hdn : Nonempty (Fin d × Fin n) := by
        by_contra he; have : IsEmpty (Fin d × Fin n) := not_nonempty_iff.mp he
        exact h0 (by ext p k; exact isEmptyElim p)
      have hn : Nonempty (Fin n) := by
        by_contra he; have : IsEmpty (Fin n) := not_nonempty_iff.mp he
        exact h0 (by ext p k; exact isEmptyElim k)
      obtain ⟨_, v, huv⟩ := exists_isMaxSingularVecPair B.mode3Unfolding
      rw [← huv.norm_toEuclideanLin_right]
      have hv_eq : ‖B.mode3Unfolding.toEuclideanLin v‖ =
          frobNorm (B.contractMat ((e2 n).symm v)) := by
        simpa using (B.frobNorm_contractMat_eq_norm_mode3Unfolding ((e2 n).symm v)).symm
      rw [hv_eq]
      exact B.frobNorm_contractMat_le_frobL2Norm_of_norm_le_one
        (by simpa using ((isMaxSingularVecPair_def _ _ _).mp huv).2.1.le)

/-- When `0 < n`, `B.frobL2Norm ^ 2` equals the largest eigenvalue of `B.mode3Gram`. -/
theorem frobL2Norm_sq_eq_eigenvalues₀_mode3Gram {d n : ℕ} (hn : 0 < n) (B : Tensor1M d 2 n ℝ) :
    B.frobL2Norm ^ 2 = (B.isHermitian_mode3Gram).eigenvalues₀ ⟨0, by simp [hn]⟩ := by
  open scoped Matrix.Norms.L2Operator in
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [B.frobL2Norm_eq_maxSingularValue_mode3Unfolding, maxSingularValue_eq_l2OpNorm, sq,
    ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_mul_mode3Unfolding]
  exact B.posSemidef_mode3Gram.l2_opNorm_eq_eigenvalues₀_zero

/-- **Exact spectral formula for `frobL2Norm`**: when `0 < n`, `B.frobL2Norm` equals the square
root of the largest eigenvalue of `B.mode3Gram`. -/
theorem frobL2Norm_eq_sqrt_eigenvalues₀_mode3Gram {d n : ℕ} (hn : 0 < n)
    (B : Tensor1M d 2 n ℝ) :
    B.frobL2Norm = Real.sqrt ((B.isHermitian_mode3Gram).eigenvalues₀ ⟨0, by simp [hn]⟩) := by
  rw [← B.frobL2Norm_sq_eq_eigenvalues₀_mode3Gram hn, Real.sqrt_sq B.frobL2Norm_nonneg]

/-- When `0 < n`, `B.frobL2Norm ^ 2` is the greatest element of `spectrum ℝ B.mode3Gram`. -/
theorem isGreatest_spectrum_mode3Gram_frobL2Norm_sq {d n : ℕ} (hn : 0 < n)
    (B : Tensor1M d 2 n ℝ) : IsGreatest (spectrum ℝ B.mode3Gram) (B.frobL2Norm ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [B.frobL2Norm_eq_maxSingularValue_mode3Unfolding, maxSingularValue_eq_l2OpNorm,
    ← conjTranspose_mul_mode3Unfolding]
  exact B.mode3Unfolding.isGreatest_spectrum_conjTranspose_mul_self

/-- Omitting `Real.sqrt` in `frobL2Norm_eq_sqrt_eigenvalues₀_mode3Gram` holds if and only if
`B.frobL2Norm = 0` or `B.frobL2Norm = 1`. -/
theorem frobL2Norm_eq_eigenvalues₀_mode3Gram_iff {d n : ℕ} (hn : 0 < n)
    (B : Tensor1M d 2 n ℝ) :
    B.frobL2Norm = (B.isHermitian_mode3Gram).eigenvalues₀ ⟨0, by simp [hn]⟩ ↔
      B.frobL2Norm = 0 ∨ B.frobL2Norm = 1 := by
  rw [← B.frobL2Norm_sq_eq_eigenvalues₀_mode3Gram hn]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : B.frobL2Norm * (B.frobL2Norm - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  · rintro (h | h) <;> simp [h]

/-- **Mode-3 matricization upper bound**: for any real `(1, 2)`-tensor `B`,
`B.l2Norm ≤ (B.mode3Unfolding).maxSingularValue`. -/
theorem l2Norm_le_maxSingularValue_mode3Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.l2Norm ≤ maxSingularValue B.mode3Unfolding :=
  B.frobL2Norm_eq_maxSingularValue_mode3Unfolding ▸ B.l2Norm_le_frobL2Norm zero_lt_two

/-- When `0 < n`, `B.l2Norm ≤ √(λ_max(B.mode3Gram))`. -/
theorem l2Norm_le_sqrt_eigenvalues₀_mode3Gram {d n : ℕ} (hn : 0 < n) (B : Tensor1M d 2 n ℝ) :
    B.l2Norm ≤ Real.sqrt ((B.isHermitian_mode3Gram).eigenvalues₀ ⟨0, by simp [hn]⟩) :=
  B.frobL2Norm_eq_sqrt_eigenvalues₀_mode3Gram hn ▸ B.l2Norm_le_frobL2Norm zero_lt_two

end Mode3Unfolding

/-! ### Section 3: Mode-1 unfolding and outer-product vectorization bound -/

section Mode1Unfolding

/-- Mode-1 unfolding `d × n²` matrix of an order-`(1, 2)` tensor `B`, with `i, (j, k)`-entry
`B i ![j, k]`. -/
def mode1Unfolding {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R) :
    Matrix (Fin d) (Fin n × Fin n) R := Matrix.of fun i p ↦ B i ![p.1, p.2]

/-- Definitional formula for `Tensor1M.mode1Unfolding`. -/
theorem mode1Unfolding_def {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R) :
    B.mode1Unfolding = Matrix.of fun i p ↦ B i ![p.1, p.2] := by rfl

/-- Entrywise evaluation of `Tensor1M.mode1Unfolding`. -/
@[simp, grind =] theorem mode1Unfolding_apply {d n : ℕ} {R : Type*} (B : Tensor1M d 2 n R)
    (i : Fin d) (p : Fin n × Fin n) : B.mode1Unfolding i p = B i ![p.1, p.2] := by rfl

/-- Outer-product vectorization `vec(x ⊗ x) : Fin n × Fin n → R` with `(j, k)`-entry `x j * x k`. -/
def outerVec {n : ℕ} {R : Type*} [Mul R] (x : Fin n → R) : Fin n × Fin n → R :=
  fun p ↦ x p.1 * x p.2

/-- Definitional formula for `Tensor1M.outerVec`. -/
theorem outerVec_def {n : ℕ} {R : Type*} [Mul R] (x : Fin n → R) :
    outerVec x = fun p ↦ x p.1 * x p.2 := by rfl

/-- Entrywise evaluation of `Tensor1M.outerVec`. -/
@[simp, grind =] theorem outerVec_apply {n : ℕ} {R : Type*} [Mul R] (x : Fin n → R)
    (p : Fin n × Fin n) : outerVec x p = x p.1 * x p.2 := by rfl

/-- Mode-1 vectorization identity: `B.contractVec x = B.mode1Unfolding *ᵥ outerVec x`. -/
theorem contractVec_eq_mode1Unfolding_mulVec {d n : ℕ} {R : Type*} [CommSemiring R]
    (B : Tensor1M d 2 n R) (x : Fin n → R) :
    B.contractVec x = B.mode1Unfolding *ᵥ outerVec x := by
  funext i
  rw [contractVec_apply, CubicTensor.homogForm_def, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [finTwoArrowEquiv, Fin.prod_univ_two]

/-- Sum of squared entries of `outerVec x` equals `(x ⬝ᵥ x) ^ 2`. -/
theorem sum_outerVec_sq {n : ℕ} (x : Fin n → ℝ) :
    ∑ p : Fin n × Fin n, (outerVec x p) ^ 2 = (x ⬝ᵥ x) ^ 2 := by
  rw [Fintype.sum_prod_type, dotProduct, sq]
  simp_rw [outerVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Euclidean `ℓ₂` norm of `outerVec x` equals `‖e2 n x‖ ^ 2`. -/
theorem norm_toLp_outerVec {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (outerVec x) : EuclideanSpace ℝ (Fin n × Fin n))‖ = ‖e2 n x‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, norm_e2_sq, ← sum_outerVec_sq]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Homogeneous mode-1 spectral bound:
`‖e2 d (B.contractVec x)‖ ≤ (B.mode1Unfolding).maxSingularValue * ‖e2 n x‖ ^ 2`. -/
theorem norm_contractVec_le_maxSingularValue_mode1Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) :
    ‖e2 d (B.contractVec x)‖ ≤ maxSingularValue B.mode1Unfolding * ‖e2 n x‖ ^ 2 := by
  have heq : e2 d (B.contractVec x) =
      B.mode1Unfolding.toEuclideanLin (WithLp.toLp 2 (outerVec x)) := by
    rw [contractVec_eq_mode1Unfolding_mulVec, e2_def]; rfl
  rw [heq, ← norm_toLp_outerVec x]
  exact norm_toEuclideanLin_le_maxSingularValue B.mode1Unfolding (WithLp.toLp 2 (outerVec x))

/-- **Mode-1 matricization upper bound**: for any real `(1, 2)`-tensor `B`,
`B.l2Norm ≤ (B.mode1Unfolding).maxSingularValue`. -/
theorem l2Norm_le_maxSingularValue_mode1Unfolding {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.l2Norm ≤ maxSingularValue B.mode1Unfolding := by
  rw [l2Norm_def]
  exact inducedNorm_le_of_bound (e2 d) (e2 n) B (maxSingularValue_nonneg B.mode1Unfolding)
    B.norm_contractVec_le_maxSingularValue_mode1Unfolding

/-- **Combined mode-3 and mode-1 `2`-norm upper bound**:
`B.l2Norm ≤ min (B.mode3Unfolding).maxSingularValue (B.mode1Unfolding).maxSingularValue`. -/
theorem l2Norm_le_min_maxSingularValue_unfoldings {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.l2Norm ≤ min (maxSingularValue B.mode3Unfolding) (maxSingularValue B.mode1Unfolding) :=
  le_min B.l2Norm_le_maxSingularValue_mode3Unfolding B.l2Norm_le_maxSingularValue_mode1Unfolding

end Mode1Unfolding

/-! ### Section 4: Fiber-`ℓ₁` matrix and `(Frobenius, ∞)`-norm upper bound -/

section FiberL1Bound

/-- Fiber-`ℓ₁` matrix `B^∞ : Matrix (Fin d) (Fin n) ℝ` of an order-`(1, 2)` tensor `B`, with
`(i, j)`-entry `∑ k : Fin n, |B i ![j, k]|`. -/
def fiberL1Matrix {d n : ℕ} (B : Tensor1M d 2 n ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin n, |B i ![j, k]|

/-- Definitional formula for `Tensor1M.fiberL1Matrix`. -/
theorem fiberL1Matrix_def {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.fiberL1Matrix = Matrix.of fun i j ↦ ∑ k : Fin n, |B i ![j, k]| := by rfl

/-- Entrywise evaluation of `Tensor1M.fiberL1Matrix`. -/
@[simp, grind =] theorem fiberL1Matrix_apply {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (i : Fin d) (j : Fin n) : B.fiberL1Matrix i j = ∑ k : Fin n, |B i ![j, k]| := by rfl

/-- Every entry of `B.fiberL1Matrix` is nonnegative. -/
theorem fiberL1Matrix_entry_nonneg {d n : ℕ} (B : Tensor1M d 2 n ℝ) (i : Fin d) (j : Fin n) :
    0 ≤ B.fiberL1Matrix i j := by
  rw [fiberL1Matrix_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Entrywise fiber-`ℓ₁` bound `|B.contractMat x i j| ≤ B.fiberL1Matrix i j * ‖x‖`. -/
theorem abs_contractMat_two_apply_le_fiberL1Matrix {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) (i : Fin d) (j : Fin n) :
    |B.contractMat x i j| ≤ B.fiberL1Matrix i j * ‖x‖ := by
  rw [contractMat_two_apply, Matrix.mulVec, dotProduct, fiberL1Matrix_apply, Finset.sum_mul]
  calc |∑ k : Fin n, B.sliceMatrix i j k * x k|
      ≤ ∑ k : Fin n, |B.sliceMatrix i j k * x k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |B i ![j, k]| * |x k| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [sliceMatrix_apply, abs_mul]
    _ ≤ ∑ k : Fin n, |B i ![j, k]| * ‖x‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x k) (abs_nonneg _)

/-- Homogeneous Frobenius bound `(B.contractMat x).frobNorm ≤ (B.fiberL1Matrix).frobNorm * ‖x‖`. -/
theorem frobNorm_contractMat_le_frobNorm_fiberL1Matrix_mul_norm {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    (x : Fin n → ℝ) :
    frobNorm (B.contractMat x) ≤ frobNorm B.fiberL1Matrix * ‖x‖ := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (frobNorm_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow, ← sq_abs (B.contractMat x i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (B.abs_contractMat_two_apply_le_fiberL1Matrix x i j) 2

/-- For every `x : Fin n → ℝ` with `‖x‖ ≤ 1`,
`(B.contractMat x).frobNorm ≤ (B.fiberL1Matrix).frobNorm`. -/
theorem frobNorm_contractMat_le_frobNorm_fiberL1Matrix {d n : ℕ} (B : Tensor1M d 2 n ℝ)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) :
    frobNorm (B.contractMat x) ≤ frobNorm B.fiberL1Matrix :=
  (B.frobNorm_contractMat_le_frobNorm_fiberL1Matrix_mul_norm x).trans
    (mul_le_of_le_one_right (frobNorm_nonneg _) hx)

/-- **Fiber-`ℓ₁` upper bound for the `(Frobenius, ∞)`-norm**:
`B.frobInfNorm ≤ (B.fiberL1Matrix).frobNorm`. -/
theorem frobInfNorm_le_frobNorm_fiberL1Matrix {d n : ℕ} (B : Tensor1M d 2 n ℝ) :
    B.frobInfNorm ≤ frobNorm B.fiberL1Matrix :=
  B.frobContractNorm_le_of_unit_bound (LinearEquiv.refl ℝ (Fin n → ℝ)) fun _ hx ↦
    B.frobNorm_contractMat_le_frobNorm_fiberL1Matrix hx

/-- When each fiber `k ↦ B i ![j, k]` has coherent sign, the all-ones vector `fun _ ↦ 1` attains
`(B.contractMat (fun _ ↦ 1)).frobNorm = (B.fiberL1Matrix).frobNorm`. -/
theorem frobNorm_contractMat_ones_eq_of_sameSign {d n : ℕ} {B : Tensor1M d 2 n ℝ}
    (hB : ∀ (i : Fin d) (j : Fin n), (∀ k, 0 ≤ B i ![j, k]) ∨ (∀ k, B i ![j, k] ≤ 0)) :
    frobNorm (B.contractMat (fun _ ↦ 1)) = frobNorm B.fiberL1Matrix := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have habs : |B.contractMat (fun _ ↦ 1) i j| = B.fiberL1Matrix i j := by
    rw [contractMat_two_apply, Matrix.mulVec, dotProduct, fiberL1Matrix_apply]
    simp only [sliceMatrix_apply, mul_one]
    rcases hB i j with hpos | hneg
    · rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k)]
      exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (hpos k)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun k _ ↦ hneg k), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonpos (hneg k)).symm
  rw [← sq_abs (B.contractMat (fun _ ↦ 1) i j), habs]

/-- **Exact `(Frobenius, ∞)`-norm under fiber sign coherence**: whenever for each `(i, j)` all
entries `B i ![j, k]` share a common sign, `B.frobInfNorm = (B.fiberL1Matrix).frobNorm`. -/
theorem frobInfNorm_eq_frobNorm_fiberL1Matrix_of_sameSign {d n : ℕ} {B : Tensor1M d 2 n ℝ}
    (hB : ∀ (i : Fin d) (j : Fin n), (∀ k, 0 ≤ B i ![j, k]) ∨ (∀ k, B i ![j, k] ≤ 0)) :
    B.frobInfNorm = frobNorm B.fiberL1Matrix := by
  refine le_antisymm B.frobInfNorm_le_frobNorm_fiberL1Matrix ?_
  have hones : ‖(fun _ : Fin n ↦ (1 : ℝ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  rw [← frobNorm_contractMat_ones_eq_of_sameSign hB]
  exact B.frobNorm_contractMat_le_frobInfNorm_of_norm_le_one hones

/-- **Exact `(Frobenius, ∞)`-norm under entrywise nonnegativity**: if `0 ≤ B i ![j, k]` for all
`i, j, k`, then `B.frobInfNorm = (B.fiberL1Matrix).frobNorm`. -/
theorem frobInfNorm_eq_frobNorm_fiberL1Matrix_of_nonneg {d n : ℕ} {B : Tensor1M d 2 n ℝ}
    (hB : ∀ (i : Fin d) (j k : Fin n), 0 ≤ B i ![j, k]) :
    B.frobInfNorm = frobNorm B.fiberL1Matrix :=
  frobInfNorm_eq_frobNorm_fiberL1Matrix_of_sameSign fun i j ↦ Or.inl (hB i j)

end FiberL1Bound

/-! ### Section 5: Concrete comparison witnesses -/

section ComparisonWitnesses

/-- Witness 1 (`d = 1, n = 2`, single slice `I₂`): mode-3 unfolding bound is exact (`1`) whereas
mode-1 unfolding bound is strictly looser (`√2`). -/
def mode3TighterWitness : Tensor1M 1 2 2 ℝ := fun _ ↦ CubicTensor.ofMatrix 1

/-- Definitional formula for `Tensor1M.mode3TighterWitness`. -/
theorem mode3TighterWitness_def :
    mode3TighterWitness = fun _ ↦ CubicTensor.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Slice matrix of `Tensor1M.mode3TighterWitness`. -/
@[simp, grind =] theorem mode3TighterWitness_sliceMatrix (i : Fin 1) :
    mode3TighterWitness.sliceMatrix i = 1 := by
  rw [sliceMatrix_def, mode3TighterWitness_def, CubicTensor.toMatrix_ofMatrix]

/-- `mode3TighterWitness` is covariantly symmetric. -/
theorem isCovSymmetric_mode3TighterWitness : mode3TighterWitness.IsCovSymmetric := by
  rw [isCovSymmetric_two_iff]; intro i
  rw [mode3TighterWitness_sliceMatrix]; exact Matrix.isSymm_one

/-- Mode-3 unfolding of `mode3TighterWitness` has largest singular value `1`. -/
theorem maxSingularValue_mode3Unfolding_mode3TighterWitness :
    maxSingularValue mode3TighterWitness.mode3Unfolding = 1 := by
  have hgram : (mode3TighterWitness.mode3Unfolding)ᵀ * mode3TighterWitness.mode3Unfolding =
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [transpose_mul_mode3Unfolding, mode3Gram_def, Fin.sum_univ_one,
      mode3TighterWitness_sliceMatrix, Matrix.transpose_one, mul_one, one_smul]
  simpa using maxSingularValue_eq_sqrt_of_transpose_mul_self zero_le_one hgram

/-- Exact Euclidean `2`-norm `mode3TighterWitness.l2Norm = 1`. -/
theorem l2Norm_mode3TighterWitness : mode3TighterWitness.l2Norm = 1 := by
  refine le_antisymm
    (mode3TighterWitness.l2Norm_le_maxSingularValue_mode3Unfolding.trans_eq
      maxSingularValue_mode3Unfolding_mode3TighterWitness) ?_
  have hx : ‖e2 2 ![1, 0]‖ ≤ 1 := by rw [norm_e2_le_one_iff]; simp [dotProduct, Fin.sum_univ_two]
  have hcv : mode3TighterWitness.contractVec ![1, 0] = ![1] := by
    funext i; fin_cases i
    rw [contractVec_two_apply, mode3TighterWitness_sliceMatrix, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  have hn1 : ‖e2 1 (![1] : Fin 1 → ℝ)‖ = 1 := by rw [norm_e2_eq_one_iff]; simp [dotProduct]
  calc (1 : ℝ) = ‖e2 1 (mode3TighterWitness.contractVec ![1, 0])‖ := by rw [hcv, hn1]
    _ ≤ mode3TighterWitness.l2Norm :=
        mode3TighterWitness.norm_contractVec_le_l2Norm_of_norm_le_one hx

/-- Mode-1 unfolding of `mode3TighterWitness` has largest singular value `√2`. -/
theorem maxSingularValue_mode1Unfolding_mode3TighterWitness :
    maxSingularValue mode3TighterWitness.mode1Unfolding = Real.sqrt 2 := by
  rw [← maxSingularValue_transpose]
  have hgram : ((mode3TighterWitness.mode1Unfolding)ᵀ)ᵀ * (mode3TighterWitness.mode1Unfolding)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.transpose_transpose, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [mode1Unfolding_apply, mode3TighterWitness_def, Matrix.one_apply]
  exact maxSingularValue_eq_sqrt_of_transpose_mul_self (by norm_num) hgram

/-- Complete comparison summary for `mode3TighterWitness`:
`l2Norm = (mode3Unfolding).maxSingularValue = 1 < √2 = (mode1Unfolding).maxSingularValue`. -/
theorem mode3TighterWitness_comparisons :
    mode3TighterWitness.l2Norm = 1 ∧
      maxSingularValue mode3TighterWitness.mode3Unfolding = 1 ∧
      maxSingularValue mode3TighterWitness.mode1Unfolding = Real.sqrt 2 ∧
      maxSingularValue mode3TighterWitness.mode3Unfolding <
        maxSingularValue mode3TighterWitness.mode1Unfolding := by
  refine ⟨l2Norm_mode3TighterWitness, maxSingularValue_mode3Unfolding_mode3TighterWitness,
    maxSingularValue_mode1Unfolding_mode3TighterWitness, ?_⟩
  rw [maxSingularValue_mode3Unfolding_mode3TighterWitness,
    maxSingularValue_mode1Unfolding_mode3TighterWitness]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Witness 2 (`d = 3, n = 2`, slices `[[1, 0], [0, 0]]`, `(1/√2)[[0, 1], [1, 0]]`,
`[[0, 0], [0, 1]]`): mode-1 unfolding bound is exact (`1`) whereas mode-3 unfolding bound is
strictly looser (`√(3 / 2)`). -/
noncomputable def mode1TighterWitness : Tensor1M 3 2 2 ℝ :=
  ![CubicTensor.ofMatrix (Matrix.of ![![1, 0], ![0, 0]]),
    CubicTensor.ofMatrix ((Real.sqrt 2)⁻¹ • Matrix.of ![![0, 1], ![1, 0]]),
    CubicTensor.ofMatrix (Matrix.of ![![0, 0], ![0, 1]])]

/-- Definitional formula for `Tensor1M.mode1TighterWitness`. -/
theorem mode1TighterWitness_def :
    mode1TighterWitness =
      ![CubicTensor.ofMatrix (Matrix.of ![![1, 0], ![0, 0]]),
        CubicTensor.ofMatrix ((Real.sqrt 2)⁻¹ • Matrix.of ![![0, 1], ![1, 0]]),
        CubicTensor.ofMatrix (Matrix.of ![![0, 0], ![0, 1]])] := by rfl

/-- `mode1TighterWitness` is covariantly symmetric. -/
theorem isCovSymmetric_mode1TighterWitness : mode1TighterWitness.IsCovSymmetric := by
  rw [isCovSymmetric_two_iff]; intro i; fin_cases i <;>
    (ext j k; fin_cases j <;> fin_cases k <;> simp [mode1TighterWitness_def, sliceMatrix_def])

/-- Mode-3 Gram matrix of `mode1TighterWitness` equals `(3 / 2) • I₂`. -/
theorem mode3Gram_mode1TighterWitness :
    mode1TighterWitness.mode3Gram = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  ext j k; rw [mode3Gram_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, mode1TighterWitness_def, hsq] <;> norm_num

/-- Mode-3 unfolding of `mode1TighterWitness` has largest singular value `√(3 / 2)`. -/
theorem maxSingularValue_mode3Unfolding_mode1TighterWitness :
    maxSingularValue mode1TighterWitness.mode3Unfolding = Real.sqrt (3 / 2) := by
  have hgram : (mode1TighterWitness.mode3Unfolding)ᵀ * mode1TighterWitness.mode3Unfolding =
      (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [transpose_mul_mode3Unfolding, mode3Gram_mode1TighterWitness]
  exact maxSingularValue_eq_sqrt_of_transpose_mul_self (by norm_num) hgram

/-- Mode-1 unfolding of `mode1TighterWitness` has orthonormal rows and singular value `1`. -/
theorem maxSingularValue_mode1Unfolding_mode1TighterWitness :
    maxSingularValue mode1TighterWitness.mode1Unfolding = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  rw [← maxSingularValue_transpose]
  have hgram : ((mode1TighterWitness.mode1Unfolding)ᵀ)ᵀ * (mode1TighterWitness.mode1Unfolding)ᵀ =
      (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext r s; rw [Matrix.transpose_transpose, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;>
      norm_num [mode1Unfolding_apply, mode1TighterWitness_def, hsq]
  simpa using maxSingularValue_eq_sqrt_of_transpose_mul_self zero_le_one hgram

/-- Exact Euclidean `2`-norm `mode1TighterWitness.l2Norm = 1`. -/
theorem l2Norm_mode1TighterWitness : mode1TighterWitness.l2Norm = 1 := by
  refine le_antisymm
    (mode1TighterWitness.l2Norm_le_maxSingularValue_mode1Unfolding.trans_eq
      maxSingularValue_mode1Unfolding_mode1TighterWitness) ?_
  have hx : ‖e2 2 ![1, 0]‖ ≤ 1 := by rw [norm_e2_le_one_iff]; simp [dotProduct, Fin.sum_univ_two]
  have hcv : mode1TighterWitness.contractVec ![1, 0] = ![1, 0, 0] := by
    funext i; fin_cases i <;>
      (rw [contractVec_two_apply];
        simp [mode1TighterWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hn3 : ‖e2 3 (![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [norm_e2_eq_one_iff]; simp [dotProduct, Fin.sum_univ_three]
  calc (1 : ℝ) = ‖e2 3 (mode1TighterWitness.contractVec ![1, 0])‖ := by rw [hcv, hn3]
    _ ≤ mode1TighterWitness.l2Norm :=
        mode1TighterWitness.norm_contractVec_le_l2Norm_of_norm_le_one hx

/-- Complete comparison summary for `mode1TighterWitness`:
`l2Norm = (mode1Unfolding).maxSingularValue = 1 < √(3 / 2) = (mode3Unfolding).maxSingularValue`. -/
theorem mode1TighterWitness_comparisons :
    mode1TighterWitness.l2Norm = 1 ∧
      maxSingularValue mode1TighterWitness.mode1Unfolding = 1 ∧
      maxSingularValue mode1TighterWitness.mode3Unfolding = Real.sqrt (3 / 2) ∧
      maxSingularValue mode1TighterWitness.mode1Unfolding <
        maxSingularValue mode1TighterWitness.mode3Unfolding := by
  refine ⟨l2Norm_mode1TighterWitness, maxSingularValue_mode1Unfolding_mode1TighterWitness,
    maxSingularValue_mode3Unfolding_mode1TighterWitness, ?_⟩
  rw [maxSingularValue_mode1Unfolding_mode1TighterWitness,
    maxSingularValue_mode3Unfolding_mode1TighterWitness]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Witness 3 (`d = 1, n = 2`, single slice `[[1, -1], [1, 1]]`): sign cancellation yields
`frobInfNorm = 2 < 2 * √2 = (fiberL1Matrix).frobNorm`. -/
def frobInfStrictWitness : Tensor1M 1 2 2 ℝ :=
  fun _ ↦ CubicTensor.ofMatrix (Matrix.of ![![1, -1], ![1, 1]])

/-- Definitional formula for `Tensor1M.frobInfStrictWitness`. -/
theorem frobInfStrictWitness_def :
    frobInfStrictWitness = fun _ ↦ CubicTensor.ofMatrix (Matrix.of ![![1, -1], ![1, 1]]) := by rfl

/-- Slice matrix of `Tensor1M.frobInfStrictWitness`. -/
@[simp, grind =] theorem frobInfStrictWitness_sliceMatrix (i : Fin 1) :
    frobInfStrictWitness.sliceMatrix i = Matrix.of ![![1, -1], ![1, 1]] := by
  rw [sliceMatrix_def, frobInfStrictWitness_def, CubicTensor.toMatrix_ofMatrix]

/-- Exact `(Frobenius, ∞)`-norm `frobInfStrictWitness.frobInfNorm = 2`. -/
theorem frobInfNorm_frobInfStrictWitness : frobInfStrictWitness.frobInfNorm = 2 := by
  have hsq_eq (x : Fin 2 → ℝ) :
      frobNorm (frobInfStrictWitness.contractMat x) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [frobNorm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [contractMat_two_apply, frobInfStrictWitness_sliceMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    dsimp; ring
  refine le_antisymm ?_ ?_
  · refine frobInfStrictWitness.frobContractNorm_le_of_unit_bound _ fun x hx ↦ ?_
    have hx0 : x 0 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hx)
    have hx1 : x 1 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans hx)
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
    rw [hsq_eq]; linarith
  · have hones : ‖(![1, 1] : Fin 2 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp
    have hval : frobNorm (frobInfStrictWitness.contractMat ![1, 1]) = 2 := by
      refine (sq_eq_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
      rw [hsq_eq]; norm_num
    rw [← hval]
    exact frobInfStrictWitness.frobNorm_contractMat_le_frobInfNorm_of_norm_le_one hones

/-- Exact Frobenius norm of `frobInfStrictWitness.fiberL1Matrix` is `2 * √2`. -/
theorem frobNorm_fiberL1Matrix_frobInfStrictWitness :
    frobNorm frobInfStrictWitness.fiberL1Matrix = 2 * Real.sqrt 2 := by
  have hsum : ∑ i : Fin 1, ∑ j : Fin 2, (frobInfStrictWitness.fiberL1Matrix i j) ^ 2 =
      (2 * Real.sqrt 2) ^ 2 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [fiberL1Matrix_apply, Fin.sum_univ_two, frobInfStrictWitness_def,
      CubicTensor.ofMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [frobNorm_def, hsum, Real.sqrt_sq (by positivity)]

/-- Complete comparison summary for `frobInfStrictWitness`:
`frobInfNorm = 2 < 2 * √2 = (fiberL1Matrix).frobNorm`. -/
theorem frobInfStrictWitness_comparisons :
    frobInfStrictWitness.frobInfNorm = 2 ∧
      frobNorm frobInfStrictWitness.fiberL1Matrix = 2 * Real.sqrt 2 ∧
      frobInfStrictWitness.frobInfNorm < frobNorm frobInfStrictWitness.fiberL1Matrix := by
  refine ⟨frobInfNorm_frobInfStrictWitness, frobNorm_fiberL1Matrix_frobInfStrictWitness, ?_⟩
  rw [frobInfNorm_frobInfStrictWitness, frobNorm_fiberL1Matrix_frobInfStrictWitness]
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end ComparisonWitnesses

end Tensor1M

end PaperLib.TensorNorm
