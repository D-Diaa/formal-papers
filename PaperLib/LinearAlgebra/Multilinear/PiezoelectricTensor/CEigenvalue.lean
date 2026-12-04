module

public import PaperLib.LinearAlgebra.Multilinear.PiezoelectricTensor.Basic
public import PaperLib.LinearAlgebra.Multilinear.PiezoelectricTensor.SphereMax

import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# C-Eigenvalues, Variational Characterization, and Best Rank-One Approximation

Coupled eigenvalue (C-eigenvalue) theory for real third-order tensors
`PaperLib.ThirdOrderTensor I ℝ`: Frobenius norm and Cauchy–Schwarz bounds, C-eigenpairs and
sign-orbit symmetries, scaling and single-sphere reduction of `maxCEigenvalue`, definiteness on
piezoelectric tensors, the calculus-free Chen–Jákli–Qi existence and variational characterization
theorem, best rank-one piezoelectric-type Frobenius approximation, orthogonal invariance under
`congrMat`, and explicit non-vacuity and sharpness witnesses.

## Main declarations

* `PaperLib.ThirdOrderTensor.frobNorm`,
  `PaperLib.ThirdOrderTensor.sq_frobInner_le_frobNormSq_mul`,
  `PaperLib.ThirdOrderTensor.abs_frobInner_le_frobNorm_mul`,
  `PaperLib.ThirdOrderTensor.abs_eval_le_frobNorm_mul`,
  `PaperLib.ThirdOrderTensor.frobNorm_congrMat`: Frobenius norm and Cauchy–Schwarz API.
* `PaperLib.ThirdOrderTensor.IsCEigenpair`, `PaperLib.ThirdOrderTensor.IsCEigenvalue`,
  `PaperLib.ThirdOrderTensor.cRayleighSet`, `PaperLib.ThirdOrderTensor.maxCEigenvalue`,
  `PaperLib.ThirdOrderTensor.IsCEigenpair.eq_eval`,
  `PaperLib.ThirdOrderTensor.IsCEigenpair.neg_right`,
  `PaperLib.ThirdOrderTensor.IsCEigenpair.neg_left`,
  `PaperLib.ThirdOrderTensor.IsCEigenpair.neg_both`,
  `PaperLib.ThirdOrderTensor.IsCEigenvalue.neg`,
  `PaperLib.ThirdOrderTensor.IsCEigenpair.smul`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_smul`,
  `PaperLib.ThirdOrderTensor.isGreatest_image_sqrt_dotProduct_contractRight`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_eq_of_forall_eval_le_of_exists`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_eq_of_forall_sqrt_le_of_exists`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.maxCEigenvalue_eq_zero_iff`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.maxCEigenvalue_pos_iff`.
* `PaperLib.ThirdOrderTensor.IsPiezoelectric.isCEigenpair_of_eval_eq_maxCEigenvalue`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.isCEigenpair_maxCEigenvalue_iff`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.exists_isCEigenpair_maxCEigenvalue`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.isGreatest_cEigenvalues`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.isLeast_cEigenvalues`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.isGreatest_abs_cEigenvalues`.
* `PaperLib.ThirdOrderTensor.frobNormSq_sub_smul_rankOneOuter_unit`,
  `PaperLib.ThirdOrderTensor.frobNormSq_sub_rankOneOuter_ge`,
  `PaperLib.ThirdOrderTensor.frobNormSq_sub_rankOneOuter_eq_iff`,
  `PaperLib.ThirdOrderTensor.isLeast_frobNormSq_sub_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.isLeast_frobNormSq_sub_unnormalized_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.isLeast_frobNorm_sub_unnormalized_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.isCEigenpair_of_best_rankOne_approx`,
  `PaperLib.ThirdOrderTensor.IsPiezoelectric.exists_maximal_cEigenpair_eq_best_rankOne_approx`.
* `PaperLib.ThirdOrderTensor.isCEigenpair_congrMat_iff`,
  `PaperLib.ThirdOrderTensor.isCEigenvalue_congrMat_iff`,
  `PaperLib.ThirdOrderTensor.cRayleighSet_congrMat`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_congrMat`,
  `PaperLib.ThirdOrderTensor.sInf_frobNorm_sub_rankOneOuter_congrMat`.
* `PaperLib.ThirdOrderTensor.isCEigenpair_smul_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_smul_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.maxCEigenvalue_rankOneOuter`,
  `PaperLib.ThirdOrderTensor.exists_strictly_pos_rankOne_error_fin_three`.

## References

* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
* H. Che, H. Chen, and Y. Wang, *C-eigenvalue inclusion theorems for piezoelectric-type
  tensors*, Appl. Math. Lett. 87 (2018), `doi:10.1016/j.aml.2018.09.014`.
* L. Qi, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. 40 (2005), 1302–1324,
  `doi:10.1016/j.jsc.2005.05.007`.
-/

public section

open scoped _root_.Matrix

namespace PaperLib.ThirdOrderTensor

section FrobeniusNorm
variable {I : Type*} [Fintype I]

private lemma dotProduct_self_pos_of_ne_zero {v : I → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using (_root_.Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv

private lemma eq_zero_of_dotProduct_self_le_zero {v : I → ℝ} (hv : v ⬝ᵥ v ≤ 0) : v = 0 := by
  by_contra hne; exact (dotProduct_self_pos_of_ne_zero hne).not_ge hv

private lemma unitDotSphere_eq_empty_of_isEmpty (hI : ¬ Nonempty I) :
    PaperLib.Matrix.unitDotSphere I = ∅ := Set.eq_empty_of_forall_notMem fun _ hy ↦ by
  have : IsEmpty I := not_nonempty_iff.mp hI
  rw [PaperLib.Matrix.mem_unitDotSphere_iff, dotProduct, Finset.univ_eq_empty,
    Finset.sum_empty] at hy
  exact zero_ne_one hy

/-- Frobenius norm `√(T.frobNormSq)` of a real third-order tensor. -/
noncomputable def frobNorm (T : ThirdOrderTensor I ℝ) : ℝ := Real.sqrt T.frobNormSq

/-- Definitional formula for `frobNorm`. -/
theorem frobNorm_def (T : ThirdOrderTensor I ℝ) : T.frobNorm = Real.sqrt T.frobNormSq := by rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg (T : ThirdOrderTensor I ℝ) : 0 ≤ T.frobNorm := Real.sqrt_nonneg _

/-- Squaring the Frobenius norm recovers `frobNormSq`. -/
@[simp] theorem frobNorm_sq (T : ThirdOrderTensor I ℝ) : T.frobNorm ^ 2 = T.frobNormSq :=
  Real.sq_sqrt T.frobNormSq_nonneg

/-- The Frobenius norm of the zero tensor is zero. -/
@[simp] theorem frobNorm_zero : (0 : ThirdOrderTensor I ℝ).frobNorm = 0 := by
  rw [frobNorm_def, frobNormSq_zero, Real.sqrt_zero]

/-- The Frobenius norm vanishes if and only if the tensor is zero. -/
theorem frobNorm_eq_zero_iff (T : ThirdOrderTensor I ℝ) : T.frobNorm = 0 ↔ T = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero T.frobNormSq_nonneg, frobNormSq_eq_zero_iff]

/-- Scaling a real third-order tensor scales its Frobenius norm by `|c|`. -/
theorem frobNorm_smul (c : ℝ) (T : ThirdOrderTensor I ℝ) :
    (c • T).frobNorm = |c| * T.frobNorm := by
  rw [frobNorm_def, frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← frobNorm_def]

/-- The Frobenius norm of a rank-1 outer product factors as the product of Euclidean norms. -/
theorem frobNorm_rankOneOuter (u v w : I → ℝ) :
    (rankOneOuter u v w).frobNorm =
      Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) * Real.sqrt (w ⬝ᵥ w) := by
  rw [frobNorm_def, frobNormSq_rankOneOuter,
    Real.sqrt_mul (mul_nonneg (_root_.Matrix.dotProduct_self_nonneg u)
      (_root_.Matrix.dotProduct_self_nonneg v)),
    Real.sqrt_mul (_root_.Matrix.dotProduct_self_nonneg u)]

/-- If `Qᵀ * Q = 1`, congruence by `Q` preserves the Frobenius norm. -/
theorem frobNorm_congrMat [DecidableEq I] {Q : _root_.Matrix I I ℝ} (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I ℝ) : (T.congrMat Q).frobNorm = T.frobNorm :=
  congrArg Real.sqrt (frobNormSq_congrMat hQ T)

/-- Squared Cauchy–Schwarz inequality for the Frobenius inner product. -/
theorem sq_frobInner_le_frobNormSq_mul (T S : ThirdOrderTensor I ℝ) :
    (T.frobInner S) ^ 2 ≤ T.frobNormSq * S.frobNormSq := by
  simpa only [dotProduct, frobNormSq_def, frobInner_apply, Fintype.sum_prod_type] using
    PaperLib.Matrix.sq_dotProduct_le_dotProduct_mul
      (fun p : I × I × I ↦ T p.1 p.2.1 p.2.2) (fun p : I × I × I ↦ S p.1 p.2.1 p.2.2)

/-- Cauchy–Schwarz inequality for the Frobenius inner product of real third-order tensors. -/
theorem abs_frobInner_le_frobNorm_mul (T S : ThirdOrderTensor I ℝ) :
    |T.frobInner S| ≤ T.frobNorm * S.frobNorm := by
  rw [← Real.sqrt_sq_eq_abs, frobNorm_def, frobNorm_def, ← Real.sqrt_mul T.frobNormSq_nonneg]
  exact Real.sqrt_le_sqrt (sq_frobInner_le_frobNormSq_mul T S)

/-- Trilinear Frobenius Cauchy–Schwarz bound on arbitrary vectors. -/
theorem abs_eval_le_frobNorm_mul (T : ThirdOrderTensor I ℝ) (x y z : I → ℝ) :
    |T.eval x y z| ≤
      T.frobNorm * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) * Real.sqrt (z ⬝ᵥ z) := by
  simpa only [frobInner_rankOneOuter, frobNorm_rankOneOuter, mul_assoc] using
    abs_frobInner_le_frobNorm_mul T (rankOneOuter x y z)

/-- On unit vectors `x, y, z ∈ PaperLib.Matrix.unitDotSphere I`,
`|T.eval x y z| ≤ T.frobNorm`. -/
theorem abs_eval_le_frobNorm_of_mem_unitDotSphere {T : ThirdOrderTensor I ℝ} {x y z : I → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I)
    (hz : z ∈ PaperLib.Matrix.unitDotSphere I) : |T.eval x y z| ≤ T.frobNorm := by
  simpa only [PaperLib.Matrix.mem_unitDotSphere_iff.mp hx,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp hy,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp hz, Real.sqrt_one, mul_one] using
    abs_eval_le_frobNorm_mul T x y z

end FrobeniusNorm

/-! ### C-Eigenpairs, C-Eigenvalues, and Maximal C-Rayleigh Value -/

section DefsAndBasic
variable {I : Type*} [Fintype I]

/-- A triple `(μ, x, y)` is a **C-eigenpair** of `T` if
`x, y ∈ PaperLib.Matrix.unitDotSphere I` and `T.contractRight y = μ • x`,
`T.contractLeft x y = μ • y`. -/
def IsCEigenpair (T : ThirdOrderTensor I ℝ) (μ : ℝ) (x y : I → ℝ) : Prop :=
  x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere I ∧
    T.contractRight y = μ • x ∧ T.contractLeft x y = μ • y

/-- Definitional formula for `IsCEigenpair`. -/
theorem isCEigenpair_def (T : ThirdOrderTensor I ℝ) (μ : ℝ) (x y : I → ℝ) :
    T.IsCEigenpair μ x y = (x ∈ PaperLib.Matrix.unitDotSphere I ∧
      y ∈ PaperLib.Matrix.unitDotSphere I ∧
      T.contractRight y = μ • x ∧ T.contractLeft x y = μ • y) := by rfl

/-- Characterization of `IsCEigenpair`. -/
@[grind =] theorem isCEigenpair_iff {T : ThirdOrderTensor I ℝ} {μ : ℝ} {x y : I → ℝ} :
    T.IsCEigenpair μ x y ↔ x ∈ PaperLib.Matrix.unitDotSphere I ∧
      y ∈ PaperLib.Matrix.unitDotSphere I ∧
      T.contractRight y = μ • x ∧ T.contractLeft x y = μ • y := by exact Iff.rfl

/-- A real scalar `μ` is a **C-eigenvalue** of `T` if some unit vectors form a C-eigenpair. -/
def IsCEigenvalue (T : ThirdOrderTensor I ℝ) (μ : ℝ) : Prop := ∃ x y, T.IsCEigenpair μ x y

/-- Characterization of `IsCEigenvalue`. -/
@[grind =] theorem isCEigenvalue_iff {T : ThirdOrderTensor I ℝ} {μ : ℝ} :
    T.IsCEigenvalue μ ↔ ∃ x y, T.IsCEigenpair μ x y := by exact Iff.rfl

/-- The image of `(x, y) ↦ T.eval x y y` on
`PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere I`. -/
def cRayleighSet (T : ThirdOrderTensor I ℝ) : Set ℝ :=
  (fun p : (I → ℝ) × (I → ℝ) ↦ T.eval p.1 p.2 p.2) ''
    (PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere I)

/-- Definitional formula for `cRayleighSet`. -/
theorem cRayleighSet_def (T : ThirdOrderTensor I ℝ) :
    T.cRayleighSet = (fun p : (I → ℝ) × (I → ℝ) ↦ T.eval p.1 p.2 p.2) ''
      (PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere I) := by rfl

/-- Membership characterization for `cRayleighSet`. -/
@[grind =] theorem mem_cRayleighSet_iff {T : ThirdOrderTensor I ℝ} {r : ℝ} :
    r ∈ T.cRayleighSet ↔
      ∃ x ∈ PaperLib.Matrix.unitDotSphere I, ∃ y ∈ PaperLib.Matrix.unitDotSphere I,
        T.eval x y y = r :=
  ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, h⟩⟩

/-- The **maximal C-Rayleigh value** `ρ_C(T) = sSup T.cRayleighSet` (`0` when `I` is empty). -/
noncomputable def maxCEigenvalue (T : ThirdOrderTensor I ℝ) : ℝ := sSup T.cRayleighSet

/-- Definitional formula for `maxCEigenvalue`. -/
theorem maxCEigenvalue_def (T : ThirdOrderTensor I ℝ) :
    T.maxCEigenvalue = sSup T.cRayleighSet := by rfl

variable {T : ThirdOrderTensor I ℝ} {μ : ℝ} {x y : I → ℝ}

/-- Rayleigh identity: every C-eigenpair `(μ, x, y)` satisfies `μ = T.eval x y y`. -/
theorem IsCEigenpair.eq_eval (h : T.IsCEigenpair μ x y) : μ = T.eval x y y := by
  rw [← dotProduct_contractRight, h.2.2.1, dotProduct_smul, smul_eq_mul,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp h.1, mul_one]

/-- Squared norm of the right contraction at a C-eigenpair equals `μ ^ 2`. -/
theorem IsCEigenpair.dotProduct_contractRight_self (h : T.IsCEigenpair μ x y) :
    T.contractRight y ⬝ᵥ T.contractRight y = μ ^ 2 := by
  rw [h.2.2.1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp h.1, mul_one, sq]

/-- Euclidean norm of the right contraction at a C-eigenpair equals `|μ|`. -/
theorem IsCEigenpair.sqrt_dotProduct_contractRight (h : T.IsCEigenpair μ x y) :
    Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y) = |μ| := by
  rw [h.dotProduct_contractRight_self, Real.sqrt_sq_eq_abs]

/-- Squared norm of the left contraction at a C-eigenpair equals `μ ^ 2`. -/
theorem IsCEigenpair.dotProduct_contractLeft_self (h : T.IsCEigenpair μ x y) :
    T.contractLeft x y ⬝ᵥ T.contractLeft x y = μ ^ 2 := by
  rw [h.2.2.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp h.2.1, mul_one, sq]

/-- Euclidean norm of the left contraction at a C-eigenpair equals `|μ|`. -/
theorem IsCEigenpair.sqrt_dotProduct_contractLeft (h : T.IsCEigenpair μ x y) :
    Real.sqrt (T.contractLeft x y ⬝ᵥ T.contractLeft x y) = |μ| := by
  rw [h.dotProduct_contractLeft_self, Real.sqrt_sq_eq_abs]

/-- Every C-eigenpair satisfies `|μ| ≤ T.frobNorm`. -/
theorem IsCEigenpair.abs_le_frobNorm (h : T.IsCEigenpair μ x y) : |μ| ≤ T.frobNorm :=
  h.eq_eval ▸ abs_eval_le_frobNorm_of_mem_unitDotSphere h.1 h.2.1 h.2.1

/-- Every C-eigenvalue satisfies `|μ| ≤ T.frobNorm`. -/
theorem IsCEigenvalue.abs_le_frobNorm (h : T.IsCEigenvalue μ) : |μ| ≤ T.frobNorm :=
  let ⟨_, _, hxy⟩ := h; hxy.abs_le_frobNorm

/-- Sign-orbit symmetry: `(μ, x, -y)` is a C-eigenpair whenever `(μ, x, y)` is. -/
theorem IsCEigenpair.neg_right (h : T.IsCEigenpair μ x y) : T.IsCEigenpair μ x (-y) :=
  ⟨h.1, PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr h.2.1,
    by rw [contractRight_neg_vec, h.2.2.1],
    by rw [contractLeft_neg_right, h.2.2.2, smul_neg]⟩

/-- Sign-orbit symmetry: `(-μ, -x, y)` is a C-eigenpair whenever `(μ, x, y)` is. -/
theorem IsCEigenpair.neg_left (h : T.IsCEigenpair μ x y) : T.IsCEigenpair (-μ) (-x) y :=
  ⟨PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr h.1, h.2.1,
    by rw [h.2.2.1, neg_smul, smul_neg, neg_neg],
    by rw [contractLeft_neg_left, h.2.2.2, neg_smul]⟩

/-- Sign-orbit symmetry: `(-μ, -x, -y)` is a C-eigenpair whenever `(μ, x, y)` is. -/
theorem IsCEigenpair.neg_both (h : T.IsCEigenpair μ x y) : T.IsCEigenpair (-μ) (-x) (-y) :=
  h.neg_left.neg_right

/-- Negation symmetry of the C-spectrum: if `μ` is a C-eigenvalue, so is `-μ`. -/
theorem IsCEigenvalue.neg (h : T.IsCEigenvalue μ) : T.IsCEigenvalue (-μ) :=
  let ⟨x, y, hxy⟩ := h; ⟨-x, y, hxy.neg_left⟩

/-- A real scalar `-μ` is a C-eigenvalue of `T` if and only if `μ` is. -/
theorem isCEigenvalue_neg_iff : T.IsCEigenvalue (-μ) ↔ T.IsCEigenvalue μ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsCEigenvalue.neg⟩

/-- Scaling homogeneity of C-eigenpairs: `(c * μ, x, y)` is a C-eigenpair of `c • T`. -/
theorem IsCEigenpair.smul (h : T.IsCEigenpair μ x y) (c : ℝ) : (c • T).IsCEigenpair (c * μ) x y :=
  ⟨h.1, h.2.1, by rw [contractRight_smul_tensor, h.2.2.1, mul_smul],
    by rw [contractLeft_smul_tensor, h.2.2.2, mul_smul]⟩

/-- Scaling homogeneity of C-eigenvalues: `c * μ` is a C-eigenvalue of `c • T`. -/
theorem IsCEigenvalue.smul (h : T.IsCEigenvalue μ) (c : ℝ) : (c • T).IsCEigenvalue (c * μ) :=
  let ⟨x, y, hxy⟩ := h; ⟨x, y, hxy.smul c⟩

end DefsAndBasic

/-! ### Variational Attainment, Single-Sphere Reduction, and Definiteness -/

section VariationalAndReduction
variable {I : Type*} [Fintype I]

/-- `cRayleighSet T` is compact as the continuous image of `S × S`. -/
theorem isCompact_cRayleighSet (T : ThirdOrderTensor I ℝ) : IsCompact T.cRayleighSet := by
  refine (PaperLib.Matrix.isCompact_unitDotSphere.prod
    PaperLib.Matrix.isCompact_unitDotSphere).image ?_
  rw [show (fun p : (I → ℝ) × (I → ℝ) ↦ T.eval p.1 p.2 p.2) =
    fun p ↦ ∑ i, ∑ j, ∑ k, T i j k * p.1 i * p.2 j * p.2 k from funext fun p ↦ eval_apply T ..]
  fun_prop

/-- `cRayleighSet T` is bounded above. -/
theorem bddAbove_cRayleighSet (T : ThirdOrderTensor I ℝ) : BddAbove T.cRayleighSet :=
  T.isCompact_cRayleighSet.bddAbove

/-- `cRayleighSet T` is nonempty whenever `I` is nonempty. -/
theorem nonempty_cRayleighSet [Nonempty I] (T : ThirdOrderTensor I ℝ) : T.cRayleighSet.Nonempty :=
  (PaperLib.Matrix.nonempty_unitDotSphere.prod
    PaperLib.Matrix.nonempty_unitDotSphere).image _

/-- Every unit-sphere evaluation `T.eval x y y` is bounded above by `T.maxCEigenvalue`. -/
theorem eval_le_maxCEigenvalue {T : ThirdOrderTensor I ℝ} {x y : I → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    T.eval x y y ≤ T.maxCEigenvalue :=
  le_csSup T.bddAbove_cRayleighSet (mem_cRayleighSet_iff.mpr ⟨x, hx, y, hy, rfl⟩)

/-- Every unit-sphere evaluation satisfies `|T.eval x y y| ≤ T.maxCEigenvalue`. -/
theorem abs_eval_le_maxCEigenvalue {T : ThirdOrderTensor I ℝ} {x y : I → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    |T.eval x y y| ≤ T.maxCEigenvalue := by
  refine abs_le.mpr ⟨?_, eval_le_maxCEigenvalue hx hy⟩
  have hneg := eval_le_maxCEigenvalue (T := T)
    (PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr hx) hy
  rw [eval_neg_first] at hneg; linarith

/-- The maximal C-Rayleigh value is always nonnegative (including when `I` is empty). -/
theorem maxCEigenvalue_nonneg (T : ThirdOrderTensor I ℝ) : 0 ≤ T.maxCEigenvalue := by
  by_cases hI : Nonempty I
  · obtain ⟨x, hx⟩ := PaperLib.Matrix.nonempty_unitDotSphere (I := I)
    exact (abs_nonneg _).trans (abs_eval_le_maxCEigenvalue hx hx)
  · simp [maxCEigenvalue_def, cRayleighSet_def, unitDotSphere_eq_empty_of_isEmpty hI]

/-- Upper-bound characterization of `maxCEigenvalue` via a nonnegative uniform bound on `S × S`. -/
theorem maxCEigenvalue_le_of_forall_eval_le {T : ThirdOrderTensor I ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ PaperLib.Matrix.unitDotSphere I, ∀ y ∈ PaperLib.Matrix.unitDotSphere I,
      T.eval x y y ≤ M) :
    T.maxCEigenvalue ≤ M := Real.sSup_le
  (fun _ hr ↦ let ⟨u, hu, v, hv, he⟩ := mem_cRayleighSet_iff.mp hr; he ▸ h u hu v hv) hM

/-- The maximal C-Rayleigh value is bounded above by the Frobenius norm. -/
theorem maxCEigenvalue_le_frobNorm (T : ThirdOrderTensor I ℝ) : T.maxCEigenvalue ≤ T.frobNorm :=
  maxCEigenvalue_le_of_forall_eval_le T.frobNorm_nonneg fun _ hx _ hy ↦
    (le_abs_self _).trans (abs_eval_le_frobNorm_of_mem_unitDotSphere hx hy hy)

/-- The maximal C-Rayleigh value of the zero tensor is zero. -/
@[simp] theorem maxCEigenvalue_zero : (0 : ThirdOrderTensor I ℝ).maxCEigenvalue = 0 :=
  le_antisymm (maxCEigenvalue_le_of_forall_eval_le le_rfl fun _ _ _ _ ↦ by rw [eval_zero])
    (maxCEigenvalue_nonneg _)

private lemma maxCEigenvalue_smul_le (c : ℝ) (T : ThirdOrderTensor I ℝ) :
    (c • T).maxCEigenvalue ≤ |c| * T.maxCEigenvalue :=
  maxCEigenvalue_le_of_forall_eval_le (mul_nonneg (abs_nonneg c) T.maxCEigenvalue_nonneg)
    fun x hx y hy ↦ by rw [eval_smul]; exact (le_abs_self _).trans <| (abs_mul c _).le.trans <|
      mul_le_mul_of_nonneg_left (abs_eval_le_maxCEigenvalue hx hy) (abs_nonneg c)

/-- Absolute homogeneity of `maxCEigenvalue`: `(c • T).maxCEigenvalue = |c| * T.maxCEigenvalue`. -/
theorem maxCEigenvalue_smul (c : ℝ) (T : ThirdOrderTensor I ℝ) :
    (c • T).maxCEigenvalue = |c| * T.maxCEigenvalue := by
  by_cases hc : c = 0; · subst hc; simp
  refine le_antisymm (maxCEigenvalue_smul_le c T) ?_
  have hinv := maxCEigenvalue_smul_le c⁻¹ (c • T); rw [inv_smul_smul₀ hc, abs_inv] at hinv
  have hpos : 0 < |c| := abs_pos.mpr hc
  exact (mul_le_mul_of_nonneg_left hinv hpos.le).trans_eq (by field_simp [hpos.ne'])

/-- When `I` is nonempty, `T.maxCEigenvalue` is the greatest element of `T.cRayleighSet`. -/
theorem exists_isGreatest_cRayleighSet [Nonempty I] (T : ThirdOrderTensor I ℝ) :
    IsGreatest T.cRayleighSet T.maxCEigenvalue :=
  ⟨T.isCompact_cRayleighSet.sSup_mem T.nonempty_cRayleighSet,
    fun _ ↦ le_csSup T.bddAbove_cRayleighSet⟩

/-- When `I` is nonempty, `T.maxCEigenvalue` is attained on `S × S`. -/
theorem exists_eval_eq_maxCEigenvalue [Nonempty I] (T : ThirdOrderTensor I ℝ) :
    ∃ x ∈ PaperLib.Matrix.unitDotSphere I, ∃ y ∈ PaperLib.Matrix.unitDotSphere I,
      T.eval x y y = T.maxCEigenvalue :=
  mem_cRayleighSet_iff.mp T.exists_isGreatest_cRayleighSet.1

/-- For every unit vector `y`, `√(T.contractRight y ⬝ᵥ T.contractRight y) ≤ T.maxCEigenvalue`. -/
theorem sqrt_dotProduct_contractRight_le_maxCEigenvalue {T : ThirdOrderTensor I ℝ} {y : I → ℝ}
    (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y) ≤ T.maxCEigenvalue := by
  set w := T.contractRight y
  by_cases hw : w = 0
  · simp only [hw, zero_dotProduct, Real.sqrt_zero]; exact T.maxCEigenvalue_nonneg
  · have hpos := dotProduct_self_pos_of_ne_zero hw; set r := Real.sqrt (w ⬝ᵥ w)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    exact (show T.eval (r⁻¹ • w) y y = r by
      rw [← dotProduct_contractRight, smul_dotProduct, smul_eq_mul,
        show w ⬝ᵥ w = r ^ 2 from (Real.sq_sqrt hpos.le).symm]; field_simp [hr]) ▸
      eval_le_maxCEigenvalue (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hw) hy

/-- Single-sphere reduction: `T.maxCEigenvalue` is the max of `√(T y y ⬝ᵥ T y y)` on `S`. -/
theorem isGreatest_image_sqrt_dotProduct_contractRight [Nonempty I] (T : ThirdOrderTensor I ℝ) :
    IsGreatest ((fun y ↦ Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y)) ''
      PaperLib.Matrix.unitDotSphere I) T.maxCEigenvalue := by
  refine ⟨?_, fun _ ⟨y, hy, h⟩ ↦ h ▸ sqrt_dotProduct_contractRight_le_maxCEigenvalue hy⟩
  obtain ⟨x, hx, y, hy, hval⟩ := T.exists_eval_eq_maxCEigenvalue
  exact ⟨y, hy, le_antisymm (sqrt_dotProduct_contractRight_le_maxCEigenvalue hy)
    (by rw [← hval, ← dotProduct_contractRight, dotProduct_comm]
        exact PaperLib.Matrix.dotProduct_le_sqrt_of_mem_unitDotSphere hx)⟩

/-- Unconditional single-sphere supremum formula for `maxCEigenvalue` (including empty `I`). -/
theorem maxCEigenvalue_eq_sSup_sqrt_dotProduct_contractRight (T : ThirdOrderTensor I ℝ) :
    T.maxCEigenvalue = sSup ((fun y ↦ Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y)) ''
      PaperLib.Matrix.unitDotSphere I) := by
  by_cases hI : Nonempty I
  · exact T.isGreatest_image_sqrt_dotProduct_contractRight.csSup_eq.symm
  · simp [maxCEigenvalue_def, cRayleighSet_def, unitDotSphere_eq_empty_of_isEmpty hI]

variable {T : ThirdOrderTensor I ℝ} {μ M : ℝ} {x y : I → ℝ}

/-- Every C-eigenpair satisfies `μ ≤ T.maxCEigenvalue`. -/
theorem le_maxCEigenvalue_of_isCEigenpair (h : T.IsCEigenpair μ x y) : μ ≤ T.maxCEigenvalue :=
  h.eq_eval ▸ eval_le_maxCEigenvalue h.1 h.2.1

/-- Every C-eigenvalue satisfies `|μ| ≤ T.maxCEigenvalue`. -/
theorem abs_le_maxCEigenvalue_of_isCEigenvalue (h : T.IsCEigenvalue μ) : |μ| ≤ T.maxCEigenvalue :=
  let ⟨_, _, hxy⟩ := h; hxy.eq_eval ▸ abs_eval_le_maxCEigenvalue hxy.1 hxy.2.1

/-- Any scalar exceeding `T.maxCEigenvalue` in absolute value is not a C-eigenvalue of `T`. -/
theorem not_isCEigenvalue_of_maxCEigenvalue_lt (hμ : T.maxCEigenvalue < |μ|) :
    ¬ T.IsCEigenvalue μ := fun h ↦ hμ.not_ge (abs_le_maxCEigenvalue_of_isCEigenvalue h)

/-- Equality criterion for `maxCEigenvalue` via a uniform upper bound and an attaining pair. -/
theorem maxCEigenvalue_eq_of_forall_eval_le_of_exists
    (hub : ∀ x ∈ PaperLib.Matrix.unitDotSphere I, ∀ y ∈ PaperLib.Matrix.unitDotSphere I,
      T.eval x y y ≤ M)
    (hw : ∃ x ∈ PaperLib.Matrix.unitDotSphere I, ∃ y ∈ PaperLib.Matrix.unitDotSphere I,
      T.eval x y y = M) :
    T.maxCEigenvalue = M :=
  let ⟨x, hx, y, hy, hval⟩ := hw
  le_antisymm (csSup_le ⟨T.eval x y y, mem_cRayleighSet_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩
    fun _ hr ↦ let ⟨u, hu, v, hv, he⟩ := mem_cRayleighSet_iff.mp hr; he ▸ hub u hu v hv)
    (hval ▸ eval_le_maxCEigenvalue hx hy)

/-- Equality criterion for `maxCEigenvalue` via a uniform upper bound on `√(T y y ⬝ᵥ T y y)`. -/
theorem maxCEigenvalue_eq_of_forall_sqrt_le_of_exists
    (hub : ∀ y ∈ PaperLib.Matrix.unitDotSphere I,
      Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y) ≤ M)
    (hw : ∃ y ∈ PaperLib.Matrix.unitDotSphere I,
      Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y) = M) :
    T.maxCEigenvalue = M :=
  let ⟨y₀, hy₀, hval⟩ := hw
  le_antisymm (maxCEigenvalue_le_of_forall_eval_le (hval ▸ Real.sqrt_nonneg _) fun _ hx y hy ↦ by
    rw [← dotProduct_contractRight, dotProduct_comm]
    exact (PaperLib.Matrix.dotProduct_le_sqrt_of_mem_unitDotSphere hx).trans (hub y hy))
    (hval ▸ sqrt_dotProduct_contractRight_le_maxCEigenvalue hy₀)

/-- Definiteness on piezoelectric tensors: `T.maxCEigenvalue = 0` if and only if `T = 0`. -/
theorem IsPiezoelectric.maxCEigenvalue_eq_zero_iff (hT : T.IsPiezoelectric) :
    T.maxCEigenvalue = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ hT.eq_zero_of_forall_eval_eq_zero (isUnit_iff_ne_zero.mpr two_ne_zero)
    fun x y ↦ ?_, fun h0 ↦ h0 ▸ maxCEigenvalue_zero⟩
  by_cases hx : x = 0; · subst hx; exact eval_zero_first T y y
  by_cases hy : y = 0; · subst hy; exact eval_zero_second T x 0
  have hrx : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hx)
  have hry : 0 < Real.sqrt (y ⬝ᵥ y) := Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hy)
  have hunit0 := abs_nonpos_iff.mp <| h0 ▸ abs_eval_le_maxCEigenvalue (T := T)
    (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hx)
    (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hy)
  rw [eval_smul_first, eval_smul_second, eval_smul_third] at hunit0
  exact (mul_eq_zero.mp (by linarith : (Real.sqrt (x ⬝ᵥ x))⁻¹ * ((Real.sqrt (y ⬝ᵥ y))⁻¹ *
    (Real.sqrt (y ⬝ᵥ y))⁻¹) * T.eval x y y = 0)).resolve_left (by positivity)

/-- Positivity on piezoelectric tensors: `0 < T.maxCEigenvalue` if and only if `T ≠ 0`. -/
theorem IsPiezoelectric.maxCEigenvalue_pos_iff (hT : T.IsPiezoelectric) :
    0 < T.maxCEigenvalue ↔ T ≠ 0 := by
  rw [ne_eq, ← hT.maxCEigenvalue_eq_zero_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne T.maxCEigenvalue_nonneg (Ne.symm h)⟩

end VariationalAndReduction

/-! ### Chen–Jákli–Qi Existence and Variational Characterization -/

section ChenJakliQi
variable {I : Type*} [Fintype I] {T : ThirdOrderTensor I ℝ}

private lemma eq_zero_of_forall_quad_nonpos {p q : ℝ}
    (h : ∀ t : ℝ, 2 * p * t + q * t ^ 2 ≤ 0) : p = 0 := by
  have hq : q ≤ 0 := by linarith [h 1, h (-1)]
  have hden : 0 < 1 - q := by linarith
  have hval := h (p / (1 - q))
  rw [show 2 * p * (p / (1 - q)) + q * (p / (1 - q)) ^ 2 = p ^ 2 * (2 - q) / (1 - q) ^ 2 by
    field_simp [hden.ne']; ring, div_nonpos_iff] at hval
  have hsq : p ^ 2 * (2 - q) ≤ 0 :=
    hval.elim (fun ⟨_, hle⟩ ↦ by linarith [sq_pos_of_pos hden, hle]) (·.1)
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hsq (by linarith)) (sq_nonneg p))

/-- **Chen–Jákli–Qi variational characterization** (calculus-free algebraic proof): every global
maximizer `(x, y) ∈ S × S` of `T.eval x y y` for a piezoelectric tensor `T` forms a C-eigenpair
with eigenvalue `T.maxCEigenvalue`. -/
theorem IsPiezoelectric.isCEigenpair_of_eval_eq_maxCEigenvalue (hT : T.IsPiezoelectric)
    {x y : I → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere I)
    (hmax : T.eval x y y = T.maxCEigenvalue) : T.IsCEigenpair T.maxCEigenvalue x y := by
  set μ := T.maxCEigenvalue
  refine ⟨hx, hy, ?_, ?_⟩
  · set w := T.contractRight y
    have hw_sq : w ⬝ᵥ w ≤ μ ^ 2 := Real.sq_sqrt (_root_.Matrix.dotProduct_self_nonneg w) ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (sqrt_dotProduct_contractRight_le_maxCEigenvalue hy) 2
    have hxw : x ⬝ᵥ w = μ := by rw [dotProduct_contractRight, hmax]
    exact sub_eq_zero.mp <| eq_zero_of_dotProduct_self_le_zero <| by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm w x, hxw, PaperLib.Matrix.mem_unitDotSphere_iff.mp hx]; nlinarith
  · have horth (v : I → ℝ) (hv : y ⬝ᵥ v = 0) : T.eval x y v = 0 := by
      refine eq_zero_of_forall_quad_nonpos (q := T.eval x v v - μ * (v ⬝ᵥ v)) fun t ↦ ?_
      set yt := y + t • v
      have hyt_dot : yt ⬝ᵥ yt = 1 + t ^ 2 * (v ⬝ᵥ v) := by
        simp only [yt, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm v y, hv, PaperLib.Matrix.mem_unitDotSphere_iff.mp hy]; ring
      have hyt_pos : 0 < yt ⬝ᵥ yt :=
        hyt_dot ▸ by linarith [mul_nonneg (sq_nonneg t) (_root_.Matrix.dotProduct_self_nonneg v)]
      have hyt_ne : yt ≠ 0 := fun h0 ↦ by
        rw [h0, zero_dotProduct] at hyt_pos; exact lt_irrefl _ hyt_pos
      have hle := eval_le_maxCEigenvalue (T := T) hx
        (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hyt_ne)
      rw [eval_smul_second, eval_smul_third] at hle
      set r := Real.sqrt (yt ⬝ᵥ yt); have hr : r ≠ 0 := (Real.sqrt_pos.mpr hyt_pos).ne'
      have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
      rw [show r ^ 2 * (r⁻¹ * (r⁻¹ * T.eval x yt yt)) = T.eval x yt yt by field_simp [hr],
        show r ^ 2 = yt ⬝ᵥ yt from Real.sq_sqrt hyt_pos.le,
        hyt_dot, hT.eval_add_right_pert, hmax] at h1; linarith
    set v := T.contractLeft x y - μ • y
    have hyv : y ⬝ᵥ v = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_contractLeft, hmax,
        PaperLib.Matrix.mem_unitDotSphere_iff.mp hy, mul_one, sub_self]
    exact sub_eq_zero.mp <| eq_zero_of_dotProduct_self_le_zero <| le_of_eq <| by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_contractLeft, horth v hyv,
        dotProduct_comm v y, hyv, mul_zero, sub_zero]

/-- For a piezoelectric tensor `T`, `(T.maxCEigenvalue, x, y)` is a C-eigenpair iff `x, y ∈ S`
and `T.eval x y y = T.maxCEigenvalue`. -/
theorem IsPiezoelectric.isCEigenpair_maxCEigenvalue_iff (hT : T.IsPiezoelectric) {x y : I → ℝ} :
    T.IsCEigenpair T.maxCEigenvalue x y ↔
      x ∈ PaperLib.Matrix.unitDotSphere I ∧ y ∈ PaperLib.Matrix.unitDotSphere I ∧
        T.eval x y y = T.maxCEigenvalue :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.eq_eval.symm⟩,
    fun ⟨hx, hy, he⟩ ↦ hT.isCEigenpair_of_eval_eq_maxCEigenvalue hx hy he⟩

variable [Nonempty I]

/-- **Chen–Jákli–Qi existence**: every piezoelectric tensor admits a maximal C-eigenpair. -/
theorem IsPiezoelectric.exists_isCEigenpair_maxCEigenvalue (hT : T.IsPiezoelectric) :
    ∃ x y, T.IsCEigenpair T.maxCEigenvalue x y :=
  let ⟨x, hx, y, hy, hm⟩ := T.exists_eval_eq_maxCEigenvalue
  ⟨x, y, hT.isCEigenpair_of_eval_eq_maxCEigenvalue hx hy hm⟩

/-- For a piezoelectric tensor on a nonempty index type, `T.maxCEigenvalue` is a C-eigenvalue. -/
theorem IsPiezoelectric.maxCEigenvalue_isCEigenvalue (hT : T.IsPiezoelectric) :
    T.IsCEigenvalue T.maxCEigenvalue := hT.exists_isCEigenpair_maxCEigenvalue

/-- Every piezoelectric tensor on a nonempty finite index type has at least one C-eigenvalue. -/
theorem IsPiezoelectric.exists_isCEigenvalue (hT : T.IsPiezoelectric) : ∃ μ, T.IsCEigenvalue μ :=
  ⟨T.maxCEigenvalue, hT.maxCEigenvalue_isCEigenvalue⟩

/-- For a piezoelectric tensor, `T.maxCEigenvalue` is the greatest element of the C-spectrum. -/
theorem IsPiezoelectric.isGreatest_cEigenvalues (hT : T.IsPiezoelectric) :
    IsGreatest {μ | T.IsCEigenvalue μ} T.maxCEigenvalue :=
  ⟨hT.maxCEigenvalue_isCEigenvalue,
    fun _ hμ ↦ (le_abs_self _).trans (abs_le_maxCEigenvalue_of_isCEigenvalue hμ)⟩

/-- Supremum characterization: `T.maxCEigenvalue = sSup {μ | T.IsCEigenvalue μ}`. -/
theorem IsPiezoelectric.maxCEigenvalue_eq_sSup_isCEigenvalue (hT : T.IsPiezoelectric) :
    T.maxCEigenvalue = sSup {μ | T.IsCEigenvalue μ} := hT.isGreatest_cEigenvalues.csSup_eq.symm

/-- For a piezoelectric tensor, `-T.maxCEigenvalue` is the least element of the C-spectrum. -/
theorem IsPiezoelectric.isLeast_cEigenvalues (hT : T.IsPiezoelectric) :
    IsLeast {μ | T.IsCEigenvalue μ} (-T.maxCEigenvalue) :=
  ⟨hT.maxCEigenvalue_isCEigenvalue.neg,
    fun _ hμ ↦ neg_le_of_abs_le (abs_le_maxCEigenvalue_of_isCEigenvalue hμ)⟩

/-- Infimum characterization: `-T.maxCEigenvalue = sInf {μ | T.IsCEigenvalue μ}`. -/
theorem IsPiezoelectric.neg_maxCEigenvalue_eq_sInf_isCEigenvalue (hT : T.IsPiezoelectric) :
    -T.maxCEigenvalue = sInf {μ | T.IsCEigenvalue μ} := hT.isLeast_cEigenvalues.csInf_eq.symm

/-- The maximal C-Rayleigh value equals the C-spectral radius `max {|μ| : T.IsCEigenvalue μ}`. -/
theorem IsPiezoelectric.isGreatest_abs_cEigenvalues (hT : T.IsPiezoelectric) :
    IsGreatest {r | ∃ μ, T.IsCEigenvalue μ ∧ |μ| = r} T.maxCEigenvalue :=
  ⟨⟨T.maxCEigenvalue, hT.maxCEigenvalue_isCEigenvalue, abs_of_nonneg T.maxCEigenvalue_nonneg⟩,
    fun _ ⟨_, hμ, h⟩ ↦ h ▸ abs_le_maxCEigenvalue_of_isCEigenvalue hμ⟩

end ChenJakliQi

/-! ### Best Rank-One Piezoelectric-Type Frobenius Approximation -/

section BestRankOneApprox
variable {I : Type*} [Fintype I]

private lemma sq_eval_le_maxCEigenvalue_sq {T : ThirdOrderTensor I ℝ} {x y : I → ℝ}
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    (T.eval x y y) ^ 2 ≤ T.maxCEigenvalue ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_eval_le_maxCEigenvalue hx hy) 2

/-- Completing-the-square expansion for `(T - α • rankOneOuter x y y).frobNormSq` on `S × S`. -/
theorem frobNormSq_sub_smul_rankOneOuter_unit (T : ThirdOrderTensor I ℝ) (α : ℝ)
    {x y : I → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    (T - α • rankOneOuter x y y).frobNormSq =
      T.frobNormSq - (T.eval x y y) ^ 2 + (α - T.eval x y y) ^ 2 := by
  rw [frobNormSq_sub_smul_rankOneOuter, PaperLib.Matrix.mem_unitDotSphere_iff.mp hx,
    PaperLib.Matrix.mem_unitDotSphere_iff.mp hy]; ring

/-- Lower bound on the squared Frobenius error of any normalized rank-1 approximation. -/
theorem frobNormSq_sub_rankOneOuter_ge (T : ThirdOrderTensor I ℝ) (α : ℝ)
    {x y : I → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    T.frobNormSq - T.maxCEigenvalue ^ 2 ≤ (T - α • rankOneOuter x y y).frobNormSq := by
  rw [frobNormSq_sub_smul_rankOneOuter_unit T α hx hy]
  nlinarith [sq_eval_le_maxCEigenvalue_sq (T := T) hx hy, sq_nonneg (α - T.eval x y y)]

/-- Equality characterization for the squared Frobenius error against `α • (x ⊗ y ⊗ y)`. -/
theorem frobNormSq_sub_rankOneOuter_eq_iff (T : ThirdOrderTensor I ℝ) (α : ℝ)
    {x y : I → ℝ} (hx : x ∈ PaperLib.Matrix.unitDotSphere I)
    (hy : y ∈ PaperLib.Matrix.unitDotSphere I) :
    (T - α • rankOneOuter x y y).frobNormSq = T.frobNormSq - T.maxCEigenvalue ^ 2 ↔
      α = T.eval x y y ∧ |T.eval x y y| = T.maxCEigenvalue := by
  rw [frobNormSq_sub_smul_rankOneOuter_unit T α hx hy]
  have hsq_le := sq_eval_le_maxCEigenvalue_sq (T := T) hx hy
  have hnn := sq_nonneg (α - T.eval x y y)
  refine ⟨fun heq ↦ ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)), by
      rw [← Real.sqrt_sq_eq_abs, show (T.eval x y y) ^ 2 = T.maxCEigenvalue ^ 2 by nlinarith,
        Real.sqrt_sq T.maxCEigenvalue_nonneg]⟩,
    fun ⟨hα, habs⟩ ↦ by
      subst hα; linarith [(sq_abs (T.eval x y y)).symm.trans (congrArg (· ^ 2) habs)]⟩

private lemma rankOneOuter_eq_smul_normalized {u v : I → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    rankOneOuter u v v = (Real.sqrt (u ⬝ᵥ u) * (v ⬝ᵥ v)) •
      rankOneOuter ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u)
        ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) := by
  have hvpos := dotProduct_self_pos_of_ne_zero hv
  set ru := Real.sqrt (u ⬝ᵥ u); set rv := Real.sqrt (v ⬝ᵥ v)
  have hru : ru ≠ 0 := (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hu)).ne'
  have hrv : rv ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  funext i j k; simp only [Pi.smul_apply, smul_eq_mul, rankOneOuter_apply]
  rw [show v ⬝ᵥ v = rv ^ 2 from (Real.sq_sqrt hvpos.le).symm]; field_simp [hru, hrv]

/-- Lower bound on the squared Frobenius error of any unnormalized rank-1 approximation. -/
theorem frobNormSq_sub_unnormalized_rankOneOuter_ge (T : ThirdOrderTensor I ℝ) (u v : I → ℝ) :
    T.frobNormSq - T.maxCEigenvalue ^ 2 ≤ (T - rankOneOuter u v v).frobNormSq := by
  by_cases hu : u = 0
  · subst hu; rw [rankOneOuter_zero_left, sub_zero]; linarith [sq_nonneg T.maxCEigenvalue]
  by_cases hv : v = 0
  · subst hv; rw [rankOneOuter_zero_mid, sub_zero]; linarith [sq_nonneg T.maxCEigenvalue]
  rw [rankOneOuter_eq_smul_normalized hu hv]
  exact frobNormSq_sub_rankOneOuter_ge T _
    (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hu)
    (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hv)

/-- Lower bound on the Frobenius error of any unnormalized rank-1 approximation `u ⊗ v ⊗ v`. -/
theorem frobNorm_sub_unnormalized_rankOneOuter_ge (T : ThirdOrderTensor I ℝ) (u v : I → ℝ) :
    Real.sqrt (T.frobNormSq - T.maxCEigenvalue ^ 2) ≤ (T - rankOneOuter u v v).frobNorm :=
  Real.sqrt_le_sqrt (frobNormSq_sub_unnormalized_rankOneOuter_ge T u v)

/-- Minimum squared Frobenius error over normalized triples `(α, x, y) ∈ ℝ × S × S`. -/
theorem isLeast_frobNormSq_sub_rankOneOuter [Nonempty I] (T : ThirdOrderTensor I ℝ) :
    IsLeast
      ((fun p : ℝ × (I → ℝ) × (I → ℝ) ↦
          (T - p.1 • rankOneOuter p.2.1 p.2.2 p.2.2).frobNormSq) ''
        (Set.univ ×ˢ PaperLib.Matrix.unitDotSphere I ×ˢ PaperLib.Matrix.unitDotSphere I))
      (T.frobNormSq - T.maxCEigenvalue ^ 2) := by
  refine ⟨?_, fun _ ⟨⟨α, x, y⟩, ⟨_, hx, hy⟩, h⟩ ↦ h ▸ frobNormSq_sub_rankOneOuter_ge T α hx hy⟩
  obtain ⟨x, hx, y, hy, hval⟩ := T.exists_eval_eq_maxCEigenvalue
  exact ⟨(T.maxCEigenvalue, x, y), ⟨Set.mem_univ _, hx, hy⟩, by
    dsimp only; rw [frobNormSq_sub_smul_rankOneOuter_unit T T.maxCEigenvalue hx hy, hval]; ring⟩

/-- Minimum squared Frobenius error over all unnormalized rank-1 tensors `u ⊗ v ⊗ v`. -/
theorem isLeast_frobNormSq_sub_unnormalized_rankOneOuter [Nonempty I]
    (T : ThirdOrderTensor I ℝ) :
    IsLeast (Set.range fun p : (I → ℝ) × (I → ℝ) ↦ (T - rankOneOuter p.1 p.2 p.2).frobNormSq)
      (T.frobNormSq - T.maxCEigenvalue ^ 2) := by
  refine ⟨?_, fun _ ⟨⟨u, v⟩, h⟩ ↦ h ▸ frobNormSq_sub_unnormalized_rankOneOuter_ge T u v⟩
  obtain ⟨⟨α, x, y⟩, _, h⟩ := T.isLeast_frobNormSq_sub_rankOneOuter.1
  exact ⟨(α • x, y), by simpa only [← smul_rankOneOuter] using h⟩

/-- Minimum Frobenius error over all unnormalized rank-1 tensors `u ⊗ v ⊗ v`. -/
theorem isLeast_frobNorm_sub_unnormalized_rankOneOuter [Nonempty I] (T : ThirdOrderTensor I ℝ) :
    IsLeast (Set.range fun p : (I → ℝ) × (I → ℝ) ↦ (T - rankOneOuter p.1 p.2 p.2).frobNorm)
      (Real.sqrt (T.frobNormSq - T.maxCEigenvalue ^ 2)) :=
  ⟨let ⟨p, hp⟩ := T.isLeast_frobNormSq_sub_unnormalized_rankOneOuter.1
   ⟨p, by dsimp only at hp ⊢; rw [frobNorm_def, hp]⟩,
    fun _ ⟨⟨u, v⟩, h⟩ ↦ h ▸ frobNorm_sub_unnormalized_rankOneOuter_ge T u v⟩

variable {T : ThirdOrderTensor I ℝ} {α : ℝ} {x y : I → ℝ}

/-- Every best normalized rank-1 approximation `(α, x, y)` of a piezoelectric tensor `T` yields a
C-eigenpair `(α, x, y)` with `|α| = T.maxCEigenvalue`. -/
theorem IsPiezoelectric.isCEigenpair_of_best_rankOne_approx (hT : T.IsPiezoelectric)
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I)
    (hmin : (T - α • rankOneOuter x y y).frobNormSq = T.frobNormSq - T.maxCEigenvalue ^ 2) :
    T.IsCEigenpair α x y ∧ |α| = T.maxCEigenvalue := by
  obtain ⟨rfl, habs⟩ := (frobNormSq_sub_rankOneOuter_eq_iff T α hx hy).mp hmin
  refine ⟨?_, habs⟩
  rcases eq_or_eq_neg_of_abs_eq habs with heq | hneg
  · rw [heq]; exact hT.isCEigenpair_of_eval_eq_maxCEigenvalue hx hy heq
  · have hpair := hT.isCEigenpair_of_eval_eq_maxCEigenvalue
      (PaperLib.Matrix.neg_mem_unitDotSphere_iff.mpr hx) hy
      (by rw [eval_neg_first, hneg, neg_neg])
    rw [hneg]; simpa only [neg_neg] using hpair.neg_left

/-- Every best normalized rank-1 approximation `α • (x ⊗ y ⊗ y)` of a piezoelectric tensor `T`
equals `T.maxCEigenvalue • (x' ⊗ y ⊗ y)` for a maximal C-eigenpair with `x' = ±x`. -/
theorem IsPiezoelectric.exists_maximal_cEigenpair_eq_best_rankOne_approx (hT : T.IsPiezoelectric)
    (hx : x ∈ PaperLib.Matrix.unitDotSphere I) (hy : y ∈ PaperLib.Matrix.unitDotSphere I)
    (hmin : (T - α • rankOneOuter x y y).frobNormSq = T.frobNormSq - T.maxCEigenvalue ^ 2) :
    ∃ x' : I → ℝ, (x' = x ∨ x' = -x) ∧ T.IsCEigenpair T.maxCEigenvalue x' y ∧
      α • rankOneOuter x y y = T.maxCEigenvalue • rankOneOuter x' y y := by
  obtain ⟨hpair, habs⟩ := hT.isCEigenpair_of_best_rankOne_approx hx hy hmin
  rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
  · exact ⟨x, Or.inl rfl, hpair, rfl⟩
  · refine ⟨-x, Or.inr rfl, by simpa only [neg_neg] using hpair.neg_left, ?_⟩
    funext i j k; simp only [Pi.smul_apply, smul_eq_mul, rankOneOuter_apply, Pi.neg_apply]; ring

end BestRankOneApprox

/-! ### Orthogonal Invariance of C-Eigenvalues and Approximation Error -/

section OrthogonalInvariance
variable {I : Type*} [Fintype I] [DecidableEq I] {Q : _root_.Matrix I I ℝ}

private lemma mulVec_injective_of_transpose_mul_self (hQ : Qᵀ * Q = 1) :
    Function.Injective (Q *ᵥ ·) := fun _ _ h ↦ by
  simpa only [_root_.Matrix.mulVec_mulVec, hQ, _root_.Matrix.one_mulVec] using
    congrArg (Qᵀ *ᵥ ·) h

private lemma transpose_mul_transpose_self (hQ : Qᵀ * Q = 1) : (Qᵀ)ᵀ * Qᵀ = 1 := by
  simpa only [_root_.Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ

/-- Orthogonal invariance of C-eigenpairs under congruence `congrMat Q` (`Qᵀ * Q = 1`). -/
theorem isCEigenpair_congrMat_iff (hQ : Qᵀ * Q = 1) (T : ThirdOrderTensor I ℝ) (μ : ℝ)
    (x y : I → ℝ) :
    (T.congrMat Q).IsCEigenpair μ (Q *ᵥ x) (Q *ᵥ y) ↔ T.IsCEigenpair μ x y := by
  have hinj := mulVec_injective_of_transpose_mul_self hQ
  simp only [isCEigenpair_iff,
    PaperLib.Matrix.mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQ,
    contractRight_congrMat_mulVec hQ, contractLeft_congrMat_mulVec hQ, ← _root_.Matrix.mulVec_smul,
    hinj.eq_iff]

/-- Orthogonal invariance of C-eigenvalues under congruence `congrMat Q` (`Qᵀ * Q = 1`). -/
theorem isCEigenvalue_congrMat_iff (hQ : Qᵀ * Q = 1) (T : ThirdOrderTensor I ℝ) (μ : ℝ) :
    (T.congrMat Q).IsCEigenvalue μ ↔ T.IsCEigenvalue μ := by
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦
    ⟨Q *ᵥ x, Q *ᵥ y, (isCEigenpair_congrMat_iff hQ T μ x y).mpr hxy⟩⟩
  have hback :=
    (isCEigenpair_congrMat_iff (transpose_mul_transpose_self hQ) (T.congrMat Q) μ x y).mpr hxy
  rw [congrMat_mul, hQ, congrMat_one] at hback; exact ⟨Qᵀ *ᵥ x, Qᵀ *ᵥ y, hback⟩

/-- Orthogonal invariance of `cRayleighSet` under congruence `congrMat Q` (`Qᵀ * Q = 1`). -/
theorem cRayleighSet_congrMat (hQ : Qᵀ * Q = 1) (T : ThirdOrderTensor I ℝ) :
    (T.congrMat Q).cRayleighSet = T.cRayleighSet := by
  have hQT := transpose_mul_transpose_self hQ; ext r; simp only [mem_cRayleighSet_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨Qᵀ *ᵥ x,
      (PaperLib.Matrix.mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQT x).mpr hx,
      Qᵀ *ᵥ y,
      (PaperLib.Matrix.mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQT y).mpr hy,
      h ▸ (eval_congrMat Q T x y y).symm⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨Q *ᵥ x,
      (PaperLib.Matrix.mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQ x).mpr hx, Q *ᵥ y,
      (PaperLib.Matrix.mulVec_mem_unitDotSphere_iff_of_transpose_mul_self hQ y).mpr hy,
      h ▸ eval_congrMat_mulVec hQ T x y y⟩⟩

/-- Orthogonal invariance of `maxCEigenvalue` under congruence `congrMat Q` (`Qᵀ * Q = 1`). -/
theorem maxCEigenvalue_congrMat (hQ : Qᵀ * Q = 1) (T : ThirdOrderTensor I ℝ) :
    (T.congrMat Q).maxCEigenvalue = T.maxCEigenvalue := congrArg sSup (cRayleighSet_congrMat hQ T)

/-- Orthogonal invariance of the optimal rank-1 Frobenius approximation error under `congrMat Q`. -/
theorem sInf_frobNorm_sub_rankOneOuter_congrMat [Nonempty I] (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I ℝ) :
    sInf (Set.range fun p : (I → ℝ) × (I → ℝ) ↦
        (T.congrMat Q - rankOneOuter p.1 p.2 p.2).frobNorm)
      = sInf (Set.range fun p : (I → ℝ) × (I → ℝ) ↦ (T - rankOneOuter p.1 p.2 p.2).frobNorm) := by
  rw [(T.congrMat Q).isLeast_frobNorm_sub_unnormalized_rankOneOuter.csInf_eq,
    T.isLeast_frobNorm_sub_unnormalized_rankOneOuter.csInf_eq,
    frobNormSq_congrMat hQ, maxCEigenvalue_congrMat hQ]

end OrthogonalInvariance

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses
variable {I : Type*} [Fintype I]

/-- For unit `u, v ∈ PaperLib.Matrix.unitDotSphere I`, `(c, u, v)` is a C-eigenpair of
`c • (u ⊗ v ⊗ v)`. -/
theorem isCEigenpair_smul_rankOneOuter {c : ℝ} {u v : I → ℝ}
    (hu : u ∈ PaperLib.Matrix.unitDotSphere I) (hv : v ∈ PaperLib.Matrix.unitDotSphere I) :
    (c • rankOneOuter u v v).IsCEigenpair c u v := by
  have hu1 := PaperLib.Matrix.mem_unitDotSphere_iff.mp hu
  have hv1 := PaperLib.Matrix.mem_unitDotSphere_iff.mp hv
  refine ⟨hu, hv, ?_, ?_⟩
  · rw [contractRight_smul_tensor, rankOneOuter_contractRight, hv1, mul_one, one_smul]
  · rw [contractLeft_smul_tensor]; funext k
    simp only [Pi.smul_apply, smul_eq_mul, contractLeft_apply, rankOneOuter_apply]
    have hsum : ∑ i, ∑ j, u i * v j * v k * u i * v j = (u ⬝ᵥ u) * (v ⬝ᵥ v) * v k := by
      rw [dotProduct, dotProduct, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        show u _ * v _ * v k * u _ * v _ = (u _ * u _) * (v _ * v _) * v k by ring]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, hu1, hv1, one_mul, one_mul]

/-- The maximal C-Rayleigh value of `c • rankOneOuter u v v` for unit `u, v` equals `|c|`. -/
theorem maxCEigenvalue_smul_rankOneOuter {c : ℝ} {u v : I → ℝ}
    (hu : u ∈ PaperLib.Matrix.unitDotSphere I) (hv : v ∈ PaperLib.Matrix.unitDotSphere I) :
    (c • rankOneOuter u v v).maxCEigenvalue = |c| := by
  rw [maxCEigenvalue_smul, maxCEigenvalue_eq_of_forall_eval_le_of_exists (M := 1)
    (fun x hx y hy ↦ by
      rw [rankOneOuter_eval]
      have hux : |u ⬝ᵥ x| ≤ 1 := by simpa [PaperLib.Matrix.mem_unitDotSphere_iff.mp hu] using
        PaperLib.Matrix.abs_dotProduct_le_sqrt_of_mem_unitDotSphere (v := u) hx
      have hvy : |v ⬝ᵥ y| ≤ 1 := by simpa [PaperLib.Matrix.mem_unitDotSphere_iff.mp hv] using
        PaperLib.Matrix.abs_dotProduct_le_sqrt_of_mem_unitDotSphere (v := v) hy
      nlinarith [sq_abs (v ⬝ᵥ y), le_abs_self (u ⬝ᵥ x), mul_self_nonneg (v ⬝ᵥ y),
        abs_nonneg (v ⬝ᵥ y)])
    ⟨u, hu, v, hv, by rw [rankOneOuter_eval, PaperLib.Matrix.mem_unitDotSphere_iff.mp hu,
      PaperLib.Matrix.mem_unitDotSphere_iff.mp hv, one_mul, one_mul]⟩, mul_one]

/-- Closed-form maximal C-Rayleigh value of any unnormalized `rankOneOuter u v v`. -/
theorem maxCEigenvalue_rankOneOuter (u v : I → ℝ) :
    (rankOneOuter u v v).maxCEigenvalue = Real.sqrt (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hu : u = 0; · subst hu; simp
  by_cases hv : v = 0; · subst hv; simp
  rw [rankOneOuter_eq_smul_normalized hu hv,
    maxCEigenvalue_smul_rankOneOuter
      (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hu)
      (PaperLib.Matrix.smul_inv_sqrt_dotProduct_mem_unitDotSphere hv),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (_root_.Matrix.dotProduct_self_nonneg v))]

/-- Nontrivial `Fin 3` Kleinman-symmetric witness (`T i j k = c` when `i, j, k` are pairwise
distinct, `0` otherwise) with `frobNormSq = 6 * c ^ 2`, `maxCEigenvalue = 2 * √3 / 3 * c`,
explicit C-eigenpair at `y = (1 / √3, 1 / √3, 1 / √3)`, and error `14 / 3 * c ^ 2 > 0`. -/
theorem exists_strictly_pos_rankOne_error_fin_three (c : ℝ) (hc : 0 < c) :
    ∃ (T : ThirdOrderTensor (Fin 3) ℝ) (y : Fin 3 → ℝ),
      T.IsKleinmanSymmetric ∧ T.frobNormSq = 6 * c ^ 2 ∧
      T.maxCEigenvalue = 2 * Real.sqrt 3 / 3 * c ∧
      T.IsCEigenpair (2 * Real.sqrt 3 / 3 * c) y y ∧
      0 < T.frobNormSq - T.maxCEigenvalue ^ 2 ∧
      T.frobNormSq - T.maxCEigenvalue ^ 2 = 14 / 3 * c ^ 2 := by
  let T : ThirdOrderTensor (Fin 3) ℝ := fun i j k ↦ if i ≠ j ∧ j ≠ k ∧ i ≠ k then c else 0
  let y₀ : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlam_sq : (2 * Real.sqrt 3 / 3 * c) ^ 2 = 4 / 3 * c ^ 2 := by
    linear_combination 4 / 9 * c ^ 2 * hsq3
  have hsym : T.IsKleinmanSymmetric :=
    (isKleinmanSymmetric_iff T).mpr
      ⟨fun _ _ _ ↦ if_congr (by tauto) rfl rfl, fun _ _ _ ↦ if_congr (by tauto) rfl rfl⟩
  have hfrob : T.frobNormSq = 6 * c ^ 2 := by
    rw [frobNormSq_eq_sum_sq]; simp only [Fin.sum_univ_three, T]; norm_num; ring
  have hcr (y : Fin 3 → ℝ) : T.contractRight y ⬝ᵥ T.contractRight y =
      4 * c ^ 2 * (y 0 ^ 2 * y 1 ^ 2 + y 0 ^ 2 * y 2 ^ 2 + y 1 ^ 2 * y 2 ^ 2) := by
    simp only [dotProduct, contractRight_apply, Fin.sum_univ_three, T]; norm_num; ring
  have hcr_le (y : Fin 3 → ℝ) (hy : y ∈ PaperLib.Matrix.unitDotSphere (Fin 3)) :
      Real.sqrt (T.contractRight y ⬝ᵥ T.contractRight y) ≤ 2 * Real.sqrt 3 / 3 * c := by
    have hineq : 3 * (y 0 ^ 2 * y 1 ^ 2 + y 0 ^ 2 * y 2 ^ 2 + y 1 ^ 2 * y 2 ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg (y 0 ^ 2 - y 1 ^ 2), sq_nonneg (y 1 ^ 2 - y 2 ^ 2),
        sq_nonneg (y 2 ^ 2 - y 0 ^ 2), PaperLib.Matrix.mem_unitDotSphere_fin_three_iff.mp hy]
    exact (Real.sqrt_le_sqrt (by rw [hcr y, hlam_sq]; nlinarith [sq_nonneg c])).trans_eq
      (Real.sqrt_sq (by positivity))
  have hy0_mem : y₀ ∈ PaperLib.Matrix.unitDotSphere (Fin 3) := by
    rw [PaperLib.Matrix.mem_unitDotSphere_fin_three_iff]
    simp only [y₀, one_div, inv_pow, hsq3]; norm_num
  have hcr_y0 : Real.sqrt (T.contractRight y₀ ⬝ᵥ T.contractRight y₀) =
      2 * Real.sqrt 3 / 3 * c := by
    rw [hcr y₀,
      show 4 * c ^ 2 * (y₀ 0 ^ 2 * y₀ 1 ^ 2 + y₀ 0 ^ 2 * y₀ 2 ^ 2 + y₀ 1 ^ 2 * y₀ 2 ^ 2) =
          (2 * Real.sqrt 3 / 3 * c) ^ 2 by
        rw [hlam_sq]; simp only [y₀, one_div, inv_pow, hsq3]; ring,
      Real.sqrt_sq (by positivity)]
  have hmax := maxCEigenvalue_eq_of_forall_sqrt_le_of_exists hcr_le ⟨y₀, hy0_mem, hcr_y0⟩
  have heval_y0 : T.eval y₀ y₀ y₀ = T.maxCEigenvalue := by
    rw [hmax]; simp only [eval_apply, Fin.sum_univ_three, T, y₀]; norm_num
    field_simp [hsqrt_ne]; linear_combination -2 * (Real.sqrt 3 ^ 2 + 3) * hsq3
  have herr : T.frobNormSq - T.maxCEigenvalue ^ 2 = 14 / 3 * c ^ 2 := by
    rw [hfrob, hmax, hlam_sq]; ring
  exact ⟨T, y₀, hsym, hfrob, hmax,
    hmax ▸ hsym.isPiezoelectric.isCEigenpair_of_eval_eq_maxCEigenvalue hy0_mem hy0_mem heval_y0,
    by rw [herr]; positivity, herr⟩

-- Sharpness witness on `Fin 2`: `W` (`W 0 0 1 = 1`, `W 0 1 0 = -1`) is non-piezoelectric,
-- nonzero (`frobNormSq = 2`), satisfies `∀ x y, W.eval x y y = 0` and `W.maxCEigenvalue = 0`,
-- and attains `0` at `(e₀, e₀)` while `¬ W.IsCEigenpair 0 e₀ e₀`.
example :
    ∃ (W : ThirdOrderTensor (Fin 2) ℝ) (e₀ : Fin 2 → ℝ),
      ¬ W.IsPiezoelectric ∧ W ≠ 0 ∧ W.frobNormSq = 2 ∧
      (∀ x y, W.eval x y y = 0) ∧ W.maxCEigenvalue = 0 ∧
      e₀ ∈ PaperLib.Matrix.unitDotSphere (Fin 2) ∧
      W.eval e₀ e₀ e₀ = W.maxCEigenvalue ∧ ¬ W.IsCEigenpair 0 e₀ e₀ := by
  let W : ThirdOrderTensor (Fin 2) ℝ :=
    fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 0 then -1 else 0
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  have heval (x y : Fin 2 → ℝ) : W.eval x y y = 0 := by
    simp only [eval_apply, Fin.sum_univ_two, W]; norm_num; ring
  have he0 : e₀ ∈ PaperLib.Matrix.unitDotSphere (Fin 2) :=
    PaperLib.Matrix.single_one_mem_unitDotSphere 0
  have hmax : W.maxCEigenvalue = 0 := maxCEigenvalue_eq_of_forall_eval_le_of_exists
    (fun x _ y _ ↦ (heval x y).le) ⟨e₀, he0, e₀, he0, heval e₀ e₀⟩
  refine ⟨W, e₀,
    fun h ↦ by
      have h0 := (isPiezoelectric_iff W).mp h 0 0 1
      simp [W] at h0
      norm_num at h0,
    fun h0 ↦ by have hv := congrFun (congrFun (congrFun h0 0) 0) 1; simp [W] at hv,
    by rw [frobNormSq_eq_sum_sq]; simp only [Fin.sum_univ_two, W]; norm_num,
    heval, hmax, he0, by rw [heval, hmax], fun h ↦ by
      have h1 := congrFun (isCEigenpair_iff.mp h).2.2.2 1
      simp only [contractLeft_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        zero_mul, W, e₀, Pi.single_apply] at h1; norm_num at h1⟩

end Witnesses

end PaperLib.ThirdOrderTensor
