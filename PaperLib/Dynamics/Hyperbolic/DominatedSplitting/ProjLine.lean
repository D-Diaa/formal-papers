module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Projective Line, Chordal Metric, and Projective Matrix Actions

This module develops the geometry of the complex projective line
$\mathbb{C}\mathbb{P}^1 = \mathbb{P}(\mathbb{C}^2)$ equipped with its stereographic Bloch-sphere
embedding and chordal metric, together with 2D Euclidean column determinants, adjugate/inverse
operator norms, and projective and Möbius actions of $2 \times 2$ complex matrices. All results are
proved under standard Lean axioms.

## Main declarations

- **2D Euclidean vectors, determinants, and column matrices**:
  `PaperLib.DominatedSplitting.euclidVec`, `PaperLib.DominatedSplitting.detCols`,
  `PaperLib.DominatedSplitting.colMatrix`, together with `detCols_mulVec`, `norm_detCols_le`,
  `detCols_eq_zero_iff`, `cramer_expansion`, `det_colMatrix`, `norm_colMatrix_le`,
  `l2_opNorm_adjugate`, `l2_opNorm_inv_eq`, `norm_colMatrix_inv_le`, `norm_det_le_sq_norm`, and
  `norm_toEuclideanCLM_ge_of_det_ne_zero`.
- **Stereographic Bloch map and chordal metric on $\mathbb{C}\mathbb{P}^1$**:
  `PaperLib.DominatedSplitting.stereoSphere`, `PaperLib.DominatedSplitting.chordalDist`,
  `PaperLib.DominatedSplitting.chordalDist_eq_dist_stereoSphere`,
  `PaperLib.DominatedSplitting.chordalDist_triangle`,
  `PaperLib.DominatedSplitting.chordalDist_eq_zero_iff`,
  `PaperLib.DominatedSplitting.continuous_chordalDist`,
  `PaperLib.DominatedSplitting.isCompact_univ_projCP1`,
  `PaperLib.DominatedSplitting.exists_subseq_tendsto_projCP1`,
  `PaperLib.DominatedSplitting.tendsto_iff_tendsto_chordalDist`,
  `PaperLib.DominatedSplitting.projOfComplex`, `PaperLib.DominatedSplitting.projInfty`,
  `PaperLib.DominatedSplitting.mobiusAct`, `PaperLib.DominatedSplitting.mobiusActBar`,
  `PaperLib.DominatedSplitting.projAct`, `PaperLib.DominatedSplitting.chordalDist_projAct_eq`, and
  `PaperLib.DominatedSplitting.chordalDist_projAct_bounds`.

## References

- M. Viana, *Lectures on Lyapunov Exponents*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139976602`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
- C. Bonatti, L. J. Díaz, and M. Viana, *Dynamics Beyond Uniform Hyperbolicity*,
  Springer-Verlag, Berlin, 2005, `doi:10.1007/b138174`.
- A. Avila, J. Bochi, and J.-C. Yoccoz, *Uniformly hyperbolic finite-valued SL(2, R)-cocycles*,
  Commentarii Mathematici Helvetici (2010), `doi:10.4171/cmh/212`.
- J. Bochi and N. Gourmelon, *Some characterizations of domination*, Mathematische Zeitschrift
  (2009), `doi:10.1007/s00209-009-0494-y`.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace PaperLib.DominatedSplitting

local notation "Vec2ℂ" => EuclideanSpace ℂ (Fin 2)
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "CP1" => ℙ ℂ (EuclideanSpace ℂ (Fin 2))
local notation "op2" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-! ### Section 1: 2D Euclidean vectors, determinants, column matrices, and operator norms -/

/-- Construct a vector in `EuclideanSpace ℂ (Fin 2)` from its two complex coordinates. -/
noncomputable def euclidVec (z₁ z₂ : ℂ) : Vec2ℂ := WithLp.toLp 2 ![z₁, z₂]

lemma euclidVec_def (z₁ z₂ : ℂ) : euclidVec z₁ z₂ = WithLp.toLp 2 ![z₁, z₂] := by rfl

@[simp, grind =] lemma euclidVec_zero (z₁ z₂ : ℂ) : euclidVec z₁ z₂ 0 = z₁ := by rfl

@[simp, grind =] lemma euclidVec_one (z₁ z₂ : ℂ) : euclidVec z₁ z₂ 1 = z₂ := by rfl

/-- Squared Euclidean norm of `euclidVec z₁ z₂`. -/
theorem norm_euclidVec_sq (z₁ z₂ : ℂ) : ‖euclidVec z₁ z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- Euclidean norm of `euclidVec z₁ z₂`. -/
theorem norm_euclidVec (z₁ z₂ : ℂ) : ‖euclidVec z₁ z₂‖ = Real.sqrt (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

@[simp, grind =]
lemma euclidVec_ne_zero_iff (z₁ z₂ : ℂ) : euclidVec z₁ z₂ ≠ 0 ↔ z₁ ≠ 0 ∨ z₂ ≠ 0 := by
  rw [ne_eq, ← norm_eq_zero, ← sq_eq_zero_iff, norm_euclidVec_sq]
  have h1 : 0 ≤ ‖z₁‖ ^ 2 := sq_nonneg _; have h2 : 0 ≤ ‖z₂‖ ^ 2 := sq_nonneg _
  refine ⟨fun h ↦ by by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2]), ?_⟩
  rintro (h | h) hsum <;> exact h (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- Determinant of the $2 \times 2$ matrix with columns `v` and `w`. -/
def detCols (v w : Vec2ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

lemma detCols_def (v w : Vec2ℂ) : detCols v w = v 0 * w 1 - v 1 * w 0 := by rfl

@[simp, grind =]
lemma detCols_smul_left (c : ℂ) (v w : Vec2ℂ) : detCols (c • v) w = c * detCols v w := by
  simp only [detCols, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
lemma detCols_smul_right (c : ℂ) (v w : Vec2ℂ) : detCols v (c • w) = c * detCols v w := by
  simp only [detCols, PiLp.smul_apply, smul_eq_mul]; ring

lemma detCols_add_left (u v w : Vec2ℂ) : detCols (u + v) w = detCols u w + detCols v w := by
  simp only [detCols, PiLp.add_apply]; ring

lemma detCols_add_right (u v w : Vec2ℂ) : detCols u (v + w) = detCols u v + detCols u w := by
  simp only [detCols, PiLp.add_apply]; ring

lemma detCols_swap (v w : Vec2ℂ) : detCols w v = -detCols v w := by simp only [detCols]; ring

@[simp, grind =]
lemma detCols_self (v : Vec2ℂ) : detCols v v = 0 := by simp only [detCols]; ring

/-- Action of a $2 \times 2$ matrix on column determinants: $\det(Av, Aw) = (\det A)\det(v, w)$. -/
theorem detCols_mulVec (A : Mat2ℂ) (v w : Vec2ℂ) :
    detCols (op2 A v) (op2 A w) = A.det * detCols v w := by
  simp only [detCols, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- Hadamard inequality in $\mathbb{C}^2$: $|\det(v, w)| \le \|v\|\,\|w\|$. -/
theorem norm_detCols_le (v w : Vec2ℂ) : ‖detCols v w‖ ≤ ‖v‖ * ‖w‖ := by
  have hv : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hw : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have h1 : ‖v 0 * w 1 - v 1 * w 0‖ ≤ ‖v 0‖ * ‖w 1‖ + ‖v 1‖ * ‖w 0‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
  have hsq : ‖detCols v w‖ ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, hv, hw]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by nlinarith [sq_nonneg (‖v 0‖ * ‖w 0‖ - ‖v 1‖ * ‖w 1‖)])
  nlinarith [norm_nonneg (detCols v w), mul_nonneg (norm_nonneg v) (norm_nonneg w)]

/-- For $w \ne 0$, $\det(v, w) = 0$ if and only if $v$ is a scalar multiple of $w$. -/
theorem detCols_eq_zero_iff {v w : Vec2ℂ} (hw : w ≠ 0) :
    detCols v w = 0 ↔ ∃ c : ℂ, v = c • w := by
  refine ⟨fun hdet ↦ ?_, fun ⟨c, hc⟩ ↦ by simp [hc]⟩
  have hrel : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hdet
  by_cases h0 : w 0 ≠ 0
  · refine ⟨v 0 / w 0, ?_⟩
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    · exact (div_mul_cancel₀ _ h0).symm
    · rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination -hrel
  · have h1 : w 1 ≠ 0 := fun h1 ↦ hw (by ext i; fin_cases i <;> simp [not_ne_iff.mp h0, h1])
    refine ⟨v 1 / w 1, ?_⟩
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination hrel
    · exact (div_mul_cancel₀ _ h1).symm

/-- Cramer's expansion of any vector $x \in \mathbb{C}^2$ in a basis $(u, s)$ with
$\det(u, s) \ne 0$. -/
theorem cramer_expansion {u s : Vec2ℂ} (hdet : detCols u s ≠ 0) (x : Vec2ℂ) :
    x = (detCols x s / detCols u s) • u + (detCols u x / detCols u s) • s := by
  have hdet' : u 0 * s 1 - u 1 * s 0 ≠ 0 := hdet
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, detCols] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet'] <;> ring

/-- The $2 \times 2$ matrix whose columns are `v` and `w`. -/
def colMatrix (v w : Vec2ℂ) : Mat2ℂ := Matrix.of fun i j ↦ if j = 0 then v i else w i

lemma colMatrix_def (v w : Vec2ℂ) :
    colMatrix v w = Matrix.of fun i j ↦ if j = 0 then v i else w i := by rfl

@[simp, grind =] lemma colMatrix_apply_zero (v w : Vec2ℂ) (i : Fin 2) :
    colMatrix v w i 0 = v i := by rfl

@[simp, grind =] lemma colMatrix_apply_one (v w : Vec2ℂ) (i : Fin 2) :
    colMatrix v w i 1 = w i := by rfl

/-- The determinant of `colMatrix v w` is `detCols v w`. -/
@[simp, grind =]
theorem det_colMatrix (v w : Vec2ℂ) : (colMatrix v w).det = detCols v w := by
  simp only [Matrix.det_fin_two, colMatrix_apply_zero, colMatrix_apply_one, detCols]; ring

/-- `colMatrix v w` sends the first standard basis vector `euclidVec 1 0` to `v`. -/
theorem colMatrix_mulVec_e0 (v w : Vec2ℂ) : op2 (colMatrix v w) (euclidVec 1 0) = v := by
  ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]

/-- `colMatrix v w` sends the second standard basis vector `euclidVec 0 1` to `w`. -/
theorem colMatrix_mulVec_e1 (v w : Vec2ℂ) : op2 (colMatrix v w) (euclidVec 0 1) = w := by
  ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]

/-- Euclidean operator-norm bound $\|\mathrm{colMatrix}(v, w)\| \le \sqrt{\|v\|^2 + \|w\|^2}$. -/
theorem norm_colMatrix_le (v w : Vec2ℂ) : ‖colMatrix v w‖ ≤ Real.sqrt (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hmul : op2 (colMatrix v w) x = x 0 • v + x 1 • w := by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two, mul_comm]
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hsq : (‖x 0‖ * ‖v‖ + ‖x 1‖ * ‖w‖) ^ 2 ≤ (Real.sqrt (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hx]
    nlinarith [sq_nonneg (‖x 0‖ * ‖w‖ - ‖x 1‖ * ‖v‖)]
  refine (hmul ▸ (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])).trans ?_
  nlinarith [mul_nonneg (Real.sqrt_nonneg (‖v‖ ^ 2 + ‖w‖ ^ 2)) (norm_nonneg x),
    add_nonneg (mul_nonneg (norm_nonneg (x 0)) (norm_nonneg v))
      (mul_nonneg (norm_nonneg (x 1)) (norm_nonneg w))]

private lemma l2_opNorm_map_conj_le (A : Mat2ℂ) : ‖A.map (starRingEnd ℂ)‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xb : Vec2ℂ := WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i)
  have hxb : ‖xb‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [xb])
  have hcoord : ∀ i : Fin 2, op2 (A.map (starRingEnd ℂ)) x i = starRingEnd ℂ (op2 A xb i) :=
    fun i ↦ by
      rw [Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [xb, Fin.sum_univ_two]
  have hnorm : ‖op2 (A.map (starRingEnd ℂ)) x‖ = ‖op2 A xb‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, RingHomIsometric.norm_map])
  rw [hnorm, ← hxb, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A]
  exact ContinuousLinearMap.le_opNorm _ xb

private lemma l2_opNorm_unitary_mul {U : Mat2ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Mat2ℂ) : ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- For every $2 \times 2$ complex matrix $A$, the adjugate has the same Euclidean operator norm
as $A$. -/
theorem l2_opNorm_adjugate (A : Mat2ℂ) : ‖A.adjugate‖ = ‖A‖ := by
  let J₀ : Mat2ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then (-1 : ℂ) else 0
  have hJ₀ : J₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₀, Matrix.mul_apply]
  have hJ₀_s : J₀ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Unitary.star_mem hJ₀
  have hconj : ‖A.map (starRingEnd ℂ)‖ = ‖A‖ := le_antisymm (l2_opNorm_map_conj_le A) <| by
    simpa [show (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A by ext; simp] using
      l2_opNorm_map_conj_le (A.map (starRingEnd ℂ))
  have hid : A.adjugateᴴ = J₀ᴴ * (A.map (starRingEnd ℂ) * J₀) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J₀, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ‖A.map (starRingEnd ℂ) * J₀‖ = ‖A.map (starRingEnd ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose (A.map (starRingEnd ℂ) * J₀), Matrix.conjTranspose_mul,
      l2_opNorm_unitary_mul hJ₀_s, Matrix.l2_opNorm_conjTranspose]
  rw [← Matrix.l2_opNorm_conjTranspose A.adjugate, hid, l2_opNorm_unitary_mul hJ₀_s, h1, hconj]

/-- Exact Euclidean operator norm of the inverse of a nonsingular $2 \times 2$ complex matrix:
$\|A^{-1}\| = \|A\| / |\det A|$. -/
theorem l2_opNorm_inv_eq {A : Mat2ℂ} (hA : A.det ≠ 0) : ‖A⁻¹‖ = ‖A‖ / ‖A.det‖ := by
  rw [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hA),
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, norm_smul, norm_inv, l2_opNorm_adjugate,
    inv_mul_eq_div]

/-- Operator-norm bound for the inverse of `colMatrix v w` when `detCols v w ≠ 0`. -/
theorem norm_colMatrix_inv_le {v w : Vec2ℂ} (hdet : detCols v w ≠ 0) :
    ‖(colMatrix v w)⁻¹‖ ≤ Real.sqrt (‖v‖ ^ 2 + ‖w‖ ^ 2) / ‖detCols v w‖ := by
  rw [l2_opNorm_inv_eq (by rwa [det_colMatrix]), det_colMatrix]
  exact div_le_div_of_nonneg_right (norm_colMatrix_le v w) (norm_nonneg _)

/-- Determinant bound for $2 \times 2$ complex matrices: $|\det A| \le \|A\|^2$. -/
theorem norm_det_le_sq_norm (A : Mat2ℂ) : ‖A.det‖ ≤ ‖A‖ ^ 2 := by
  have h1 : A.det = detCols (op2 A (euclidVec 1 0)) (op2 A (euclidVec 0 1)) := by
    rw [detCols_mulVec]; simp [detCols]
  have hle : ∀ v : Vec2ℂ, ‖v‖ = 1 → ‖op2 A v‖ ≤ ‖A‖ := fun v hv ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; simpa [hv] using ContinuousLinearMap.le_opNorm (op2 A) v
  rw [h1, sq]
  exact (norm_detCols_le _ _).trans (mul_le_mul (hle _ (by simp [norm_euclidVec]))
    (hle _ (by simp [norm_euclidVec])) (norm_nonneg _) (norm_nonneg _))

/-- Lower bound on $\|Av\|$ for a nonsingular $2 \times 2$ matrix $A$:
$(|\det A| / \|A\|) \|v\| \le \|Av\|$. -/
theorem norm_toEuclideanCLM_ge_of_det_ne_zero {A : Mat2ℂ} (hA : A.det ≠ 0) (v : Vec2ℂ) :
    (‖A.det‖ / ‖A‖) * ‖v‖ ≤ ‖op2 A v‖ := by
  have hdet_pos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  have hnorm_pos : 0 < ‖A‖ := by
    have : 0 < ‖A‖ ^ 2 := hdet_pos.trans_le (norm_det_le_sq_norm A); nlinarith [norm_nonneg A]
  have hinv : op2 A⁻¹ (op2 A v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), map_one, one_apply_eq_self]
  have hle : ‖v‖ ≤ ‖A⁻¹‖ * ‖op2 A v‖ := by
    conv_lhs => rw [← hinv]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A⁻¹]
    exact ContinuousLinearMap.le_opNorm _ _
  rw [l2_opNorm_inv_eq hA] at hle; rw [div_mul_eq_mul_div, div_le_iff₀ hnorm_pos]
  have hle' := mul_le_mul_of_nonneg_left hle hdet_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hdet_pos.ne'] at hle'; linarith

/-! ### Section 2: Stereographic Bloch sphere, chordal metric, and projective actions -/

private noncomputable def stereoVec (v : Vec2ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (‖v‖ ^ 2)⁻¹ • WithLp.toLp 2
    ![2 * (v 0 * conj (v 1)).re, 2 * (v 0 * conj (v 1)).im, ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2]

private lemma stereoVec_smul {v : Vec2ℂ} {t : ℂ} (ht : t ≠ 0) :
    stereoVec (t • v) = stereoVec v := by
  have ht2 : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
  have hprod : t * v 0 * starRingEnd ℂ (t * v 1) =
      ((‖t‖ ^ 2 : ℝ) : ℂ) * (v 0 * starRingEnd ℂ (v 1)) := by
    rw [map_mul, show t * v 0 * (starRingEnd ℂ t * starRingEnd ℂ (v 1)) =
      (t * starRingEnd ℂ t) * (v 0 * starRingEnd ℂ (v 1)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext i
  simp only [stereoVec, PiLp.smul_apply, smul_eq_mul, norm_smul, mul_pow, mul_inv]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hprod, Complex.re_ofReal_mul]
    field_simp [ht2]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hprod, Complex.im_ofReal_mul]; field_simp [ht2]
  · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_mul, mul_pow]; field_simp [ht2]

private lemma norm_stereoVec {v : Vec2ℂ} (hv : v ≠ 0) : ‖stereoVec v‖ = 1 := by
  have hv2 : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsq : ‖stereoVec v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [stereoVec, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hreim : (v 0 * conj (v 1)).re ^ 2 + (v 0 * conj (v 1)).im ^ 2 = ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by
      have h := Complex.normSq_apply (v 0 * conj (v 1))
      rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj, mul_pow] at h; nlinarith
    field_simp [hpos.ne']; rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hv2]
    linear_combination 4 * hreim
  nlinarith [norm_nonneg (stereoVec v)]

/-- Stereographic Bloch-sphere embedding $\mathbb{C}\mathbb{P}^1 \to S^2 \subset \mathbb{R}^3$,
sending $[v]$ to $\|v\|^{-2}(2\,\mathrm{Re}(v_0 \overline{v_1}),\,
2\,\mathrm{Im}(v_0 \overline{v_1}),\, |v_1|^2 - |v_0|^2)$. -/
noncomputable def stereoSphere (p : CP1) : EuclideanSpace ℝ (Fin 3) :=
  Projectivization.lift (fun v ↦ stereoVec v.1)
    (fun a _ _ h ↦ h ▸ stereoVec_smul fun ht0 ↦ a.2 (by rw [h, ht0, zero_smul])) p

/-- Definitional representative formula for `stereoSphere`. -/
lemma stereoSphere_def (p : CP1) :
    stereoSphere p = (‖p.rep‖ ^ 2)⁻¹ • WithLp.toLp 2
      ![2 * (p.rep 0 * conj (p.rep 1)).re, 2 * (p.rep 0 * conj (p.rep 1)).im,
        ‖p.rep 1‖ ^ 2 - ‖p.rep 0‖ ^ 2] := by
  conv_lhs => rw [← p.mk_rep]
  rfl

@[simp, grind =]
lemma stereoSphere_mk (v : Vec2ℂ) (hv : v ≠ 0) :
    stereoSphere (Projectivization.mk ℂ v hv) =
      (‖v‖ ^ 2)⁻¹ • WithLp.toLp 2
        ![2 * (v 0 * conj (v 1)).re, 2 * (v 0 * conj (v 1)).im, ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2] := by rfl

/-- Every image point of `stereoSphere` lies on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
@[simp, grind =]
theorem norm_stereoSphere (p : CP1) : ‖stereoSphere p‖ = 1 := by
  induction p using Projectivization.ind with | h _ hv => exact norm_stereoVec hv

/-- The stereographic Bloch-sphere map `stereoSphere` is continuous on $\mathbb{C}\mathbb{P}^1$. -/
theorem continuous_stereoSphere : Continuous stereoSphere := by
  rw [Projectivization.continuous_iff]
  have h0 : Continuous (fun v : {v : Vec2ℂ // v ≠ 0} ↦ v.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp continuous_subtype_val
  have h1 : Continuous (fun v : {v : Vec2ℂ // v ≠ 0} ↦ v.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).comp continuous_subtype_val
  have hprod := h0.mul (Complex.continuous_conj.comp h1)
  have hinv : Continuous (fun v : {v : Vec2ℂ // v ≠ 0} ↦ (‖v.1‖ ^ 2)⁻¹) :=
    (continuous_subtype_val.norm.pow 2).inv₀ fun v ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr v.2)
  refine hinv.smul <| (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul (Complex.continuous_re.comp hprod)
  · exact continuous_const.mul (Complex.continuous_im.comp hprod)
  · exact (h1.norm.pow 2).sub (h0.norm.pow 2)

private lemma chordalExpr_smul_right (v : Vec2ℂ) {w₁ w₂ : Vec2ℂ} {t : ℂ} (ht : t ≠ 0)
    (hw : w₁ = t • w₂) : 2 * ‖detCols v w₁‖ / (‖v‖ * ‖w₁‖) = 2 * ‖detCols v w₂‖ / (‖v‖ * ‖w₂‖) := by
  rw [hw, detCols_smul_right, norm_mul, norm_smul,
    show 2 * (‖t‖ * ‖detCols v w₂‖) / (‖v‖ * (‖t‖ * ‖w₂‖)) =
      (‖t‖ * (2 * ‖detCols v w₂‖)) / (‖t‖ * (‖v‖ * ‖w₂‖)) by ring,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht)]

private lemma chordalExpr_smul_left {v₁ v₂ : Vec2ℂ} {t : ℂ} (ht : t ≠ 0) (hv : v₁ = t • v₂)
    (w : Vec2ℂ) : 2 * ‖detCols v₁ w‖ / (‖v₁‖ * ‖w‖) = 2 * ‖detCols v₂ w‖ / (‖v₂‖ * ‖w‖) := by
  rw [hv, detCols_smul_left, norm_mul, norm_smul,
    show 2 * (‖t‖ * ‖detCols v₂ w‖) / (‖t‖ * ‖v₂‖ * ‖w‖) =
      (‖t‖ * (2 * ‖detCols v₂ w‖)) / (‖t‖ * (‖v₂‖ * ‖w‖)) by ring,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht)]

/-- Chordal metric on $\mathbb{C}\mathbb{P}^1$, given on representatives by
$d([v], [w]) = 2|\det(v, w)| / (\|v\|\,\|w\|)$. -/
noncomputable def chordalDist (p q : CP1) : ℝ :=
  Projectivization.lift
    (fun v ↦ Projectivization.lift (fun w ↦ 2 * ‖detCols v.1 w.1‖ / (‖v.1‖ * ‖w.1‖))
      (fun a _ _ h ↦ chordalExpr_smul_right v.1 (fun ht0 ↦ a.2 (by rw [h, ht0, zero_smul])) h) q)
    (fun a _ _ h ↦ by
      induction q using Projectivization.ind with
      | h w _ => exact chordalExpr_smul_left (fun ht0 ↦ a.2 (by rw [h, ht0, zero_smul])) h w) p

/-- Definitional representative formula for `chordalDist`. -/
lemma chordalDist_def (p q : CP1) :
    chordalDist p q = 2 * ‖detCols p.rep q.rep‖ / (‖p.rep‖ * ‖q.rep‖) := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rfl

@[simp, grind =]
lemma chordalDist_mk (v w : Vec2ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    chordalDist (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw) =
      2 * ‖detCols v w‖ / (‖v‖ * ‖w‖) := by rfl

private lemma dist_stereoVec_eq (v w : Vec2ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    dist (stereoVec v) (stereoVec w) = 2 * ‖detCols v w‖ / (‖v‖ * ‖w‖) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hv_sq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hw_sq : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  let zv : ℂ := v 0 * starRingEnd ℂ (v 1); let zw : ℂ := w 0 * starRingEnd ℂ (w 1)
  have hsq : dist (stereoVec v) (stereoVec w) ^ 2 = (2 * ‖detCols v w‖ / (‖v‖ * ‖w‖)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, stereoVec, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hdet_sq : ‖detCols v w‖ ^ 2 = ‖v 0‖ ^ 2 * ‖w 1‖ ^ 2 + ‖v 1‖ ^ 2 * ‖w 0‖ ^ 2 -
        2 * (zv.re * zw.re + zv.im * zw.im) := by
      rw [← Complex.normSq_eq_norm_sq, detCols, Complex.normSq_sub, Complex.normSq_mul,
        Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hcross : (v 0 * w 1) * starRingEnd ℂ (v 1 * w 0) = zv * starRingEnd ℂ zw := by
        simp only [zv, zw, map_mul, starRingEnd_self_apply]; ring
      rw [hcross, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hreim_v : zv.re ^ 2 + zv.im ^ 2 = ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by
      have h := Complex.normSq_apply zv; rw [Complex.normSq_eq_norm_sq] at h
      have hzv : ‖zv‖ ^ 2 = ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by simp [zv, mul_pow]
      nlinarith
    have hreim_w : zw.re ^ 2 + zw.im ^ 2 = ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2 := by
      have h := Complex.normSq_apply zw; rw [Complex.normSq_eq_norm_sq] at h
      have hzw : ‖zw‖ ^ 2 = ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2 := by simp [zw, mul_pow]
      nlinarith
    change ((‖v‖ ^ 2)⁻¹ * (2 * zv.re) - (‖w‖ ^ 2)⁻¹ * (2 * zw.re)) ^ 2 +
        ((‖v‖ ^ 2)⁻¹ * (2 * zv.im) - (‖w‖ ^ 2)⁻¹ * (2 * zw.im)) ^ 2 +
        ((‖v‖ ^ 2)⁻¹ * (‖v 1‖ ^ 2 - ‖v 0‖ ^ 2) - (‖w‖ ^ 2)⁻¹ * (‖w 1‖ ^ 2 - ‖w 0‖ ^ 2)) ^ 2 =
      (2 * ‖detCols v w‖ / (‖v‖ * ‖w‖)) ^ 2
    field_simp [hv_pos.ne', hw_pos.ne', pow_ne_zero 2 hv_pos.ne', pow_ne_zero 2 hw_pos.ne']
    rw [hdet_sq, hv_sq, hw_sq]
    linear_combination 4 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) ^ 2 * hreim_v +
      4 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ^ 2 * hreim_w
  nlinarith [dist_nonneg (x := stereoVec v) (y := stereoVec w),
    show 0 ≤ 2 * ‖detCols v w‖ / (‖v‖ * ‖w‖) by positivity]

/-- The chordal distance on $\mathbb{C}\mathbb{P}^1$ coincides with the Euclidean distance between
stereographic Bloch vectors in $\mathbb{R}^3$. -/
theorem chordalDist_eq_dist_stereoSphere (p q : CP1) :
    chordalDist p q = dist (stereoSphere p) (stereoSphere q) := by
  induction p using Projectivization.ind with
  | h v hv => induction q using Projectivization.ind with
    | h w hw => exact (dist_stereoVec_eq v w hv hw).symm

theorem chordalDist_nonneg (p q : CP1) : 0 ≤ chordalDist p q := by
  rw [chordalDist_eq_dist_stereoSphere]; exact dist_nonneg

@[simp, grind =]
theorem chordalDist_self (p : CP1) : chordalDist p p = 0 := by
  rw [chordalDist_eq_dist_stereoSphere, dist_self]

theorem chordalDist_comm (p q : CP1) : chordalDist p q = chordalDist q p := by
  rw [chordalDist_eq_dist_stereoSphere, chordalDist_eq_dist_stereoSphere, dist_comm]

/-- Triangle inequality for the chordal metric on $\mathbb{C}\mathbb{P}^1$. -/
theorem chordalDist_triangle (p q r : CP1) :
    chordalDist p r ≤ chordalDist p q + chordalDist q r := by
  simp only [chordalDist_eq_dist_stereoSphere]; exact dist_triangle _ _ _

/-- Universal diameter bound $d(p, q) \le 2$ on $\mathbb{C}\mathbb{P}^1$. -/
theorem chordalDist_le_two (p q : CP1) : chordalDist p q ≤ 2 := by
  rw [chordalDist_eq_dist_stereoSphere, dist_eq_norm]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_stereoSphere, norm_stereoSphere]; norm_num)

/-- Two projective points have chordal distance zero if and only if they coincide. -/
@[simp, grind =]
theorem chordalDist_eq_zero_iff (p q : CP1) : chordalDist p q = 0 ↔ p = q := by
  induction p using Projectivization.ind with
  | h v hv => induction q using Projectivization.ind with
    | h w hw =>
      rw [chordalDist_mk, div_eq_zero_iff, Projectivization.mk_eq_mk_iff']
      have hden : ‖v‖ * ‖w‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hw)
      simp only [hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, norm_eq_zero]
      exact (detCols_eq_zero_iff hw).trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- `stereoSphere` is injective on $\mathbb{C}\mathbb{P}^1$. -/
theorem stereoSphere_injective : Function.Injective stereoSphere := fun p q h ↦ by
  rw [← chordalDist_eq_zero_iff, chordalDist_eq_dist_stereoSphere, h, dist_self]

/-- The chordal distance is jointly continuous on $\mathbb{C}\mathbb{P}^1 \times
\mathbb{C}\mathbb{P}^1$. -/
theorem continuous_chordalDist : Continuous fun pq : CP1 × CP1 ↦ chordalDist pq.1 pq.2 := by
  have h : (fun pq : CP1 × CP1 ↦ chordalDist pq.1 pq.2) =
      fun pq ↦ dist (stereoSphere pq.1) (stereoSphere pq.2) :=
    funext fun pq ↦ chordalDist_eq_dist_stereoSphere pq.1 pq.2
  rw [h]; exact (continuous_stereoSphere.comp continuous_fst).dist
    (continuous_stereoSphere.comp continuous_snd)

/-- The complex projective line $\mathbb{C}\mathbb{P}^1$ is compact. -/
theorem isCompact_univ_projCP1 : IsCompact (Set.univ : Set CP1) := by
  let S : Set Vec2ℂ := Metric.sphere 0 1
  have hS_ne : ∀ v : S, v.1 ≠ 0 := fun v h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp v.2; simp [h0] at h1
  have hsurj : (fun v : S ↦ Projectivization.mk ℂ v.1 (hS_ne v)) '' Set.univ = Set.univ := by
    ext p; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    induction p using Projectivization.ind with
    | h v hv =>
      let u : Vec2ℂ := ((‖v‖ : ℂ)⁻¹) • v
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
      change Projectivization.mk ℂ u _ = Projectivization.mk ℂ v hv
      rw [Projectivization.mk_eq_mk_iff']; exact ⟨(‖v‖ : ℂ)⁻¹, rfl⟩
  rw [← hsurj]
  exact (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Vec2ℂ) 1)).image
    (Projectivization.continuous_mk continuous_subtype_val hS_ne)

/-- Sequential compactness of $\mathbb{C}\mathbb{P}^1$: every sequence admits a convergent
subsequence. -/
theorem exists_subseq_tendsto_projCP1 (x : ℕ → CP1) :
    ∃ p : CP1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p) := by
  let v : ℕ → Vec2ℂ := fun n ↦ ((‖(x n).rep‖ : ℂ)⁻¹) • (x n).rep
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (x n).rep_ne_zero)]
  have hv_ne : ∀ n, v n ≠ 0 := fun n h0 ↦ by have := hv_norm n; simp [h0] at this
  have hmk : ∀ n, Projectivization.mk ℂ (v n) (hv_ne n) = x n := fun n ↦ by
    rw [← Projectivization.mk_rep (x n), Projectivization.mk_eq_mk_iff']
    exact ⟨(‖(x n).rep‖ : ℂ)⁻¹, rfl⟩
  obtain ⟨v₀, hv₀_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : Vec2ℂ) 1).tendsto_subseq fun n ↦ mem_sphere_zero_iff_norm.mpr (hv_norm n)
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp hv₀_mem; simp [h0] at this
  refine ⟨Projectivization.mk ℂ v₀ hv₀, φ, hφ_mono, ?_⟩
  have hcont : Continuous (fun u : {w : Vec2ℂ // w ≠ 0} ↦ Projectivization.mk ℂ u.1 u.2) :=
    Projectivization.continuous_mk continuous_subtype_val fun u ↦ u.2
  exact (hcont.continuousAt.tendsto.comp
    (tendsto_subtype_rng.mpr hφ_tend :
      Tendsto (fun k ↦ (⟨v (φ k), hv_ne (φ k)⟩ : {w : Vec2ℂ // w ≠ 0})) atTop (𝓝 ⟨v₀, hv₀⟩))).congr
    fun k ↦ hmk (φ k)

/-- Convergence in the quotient topology on $\mathbb{C}\mathbb{P}^1$ is equivalent to convergence
to zero in the chordal metric. -/
theorem tendsto_iff_tendsto_chordalDist {ι : Type*} {l : Filter ι} {f : ι → CP1} {p : CP1} :
    Tendsto f l (𝓝 p) ↔ Tendsto (fun i ↦ chordalDist (f i) p) l (𝓝 0) := by
  have : CompactSpace CP1 := ⟨isCompact_univ_projCP1⟩
  have hemb : Topology.IsClosedEmbedding stereoSphere :=
    continuous_stereoSphere.isClosedEmbedding stereoSphere_injective
  rw [hemb.isInducing.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  exact tendsto_congr fun i ↦ (chordalDist_eq_dist_stereoSphere (f i) p).symm

/-- Standard affine chart $\mathbb{C} \hookrightarrow \mathbb{C}\mathbb{P}^1$,
$z \mapsto [(1, z)]$. -/
noncomputable def projOfComplex (z : ℂ) : CP1 :=
  Projectivization.mk ℂ (euclidVec 1 z) (by simp)

/-- Definitional equality for `projOfComplex`. -/
lemma projOfComplex_def (z : ℂ) :
    projOfComplex z = Projectivization.mk ℂ (euclidVec 1 z) (by simp) := by rfl

/-- The point at infinity $\infty = [(0, 1)] \in \mathbb{C}\mathbb{P}^1$. -/
noncomputable def projInfty : CP1 :=
  Projectivization.mk ℂ (euclidVec 0 1) (by simp)

/-- Definitional equality for `projInfty`. -/
lemma projInfty_def :
    projInfty = Projectivization.mk ℂ (euclidVec 0 1) (by simp) := by rfl

/-- Chordal distance formula on the affine chart $\mathbb{C} \hookrightarrow
\mathbb{C}\mathbb{P}^1$:
$d([1, z], [1, w]) = 2|z - w| / \sqrt{(1 + |z|^2)(1 + |w|^2)}$. -/
theorem chordalDist_projOfComplex (z w : ℂ) :
    chordalDist (projOfComplex z) (projOfComplex w) =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [projOfComplex, projOfComplex, chordalDist_mk, norm_euclidVec, norm_euclidVec,
    ← Real.sqrt_mul (by positivity)]
  simp only [detCols, euclidVec_zero, euclidVec_one, one_mul, mul_one, norm_one, one_pow]
  rw [norm_sub_rev]

/-- Chordal distance from an affine point $z \in \mathbb{C}$ to $\infty$:
$d([1, z], \infty) = 2 / \sqrt{1 + |z|^2}$. -/
theorem chordalDist_projOfComplex_projInfty (z : ℂ) :
    chordalDist (projOfComplex z) projInfty = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  rw [projOfComplex, projInfty, chordalDist_mk, norm_euclidVec, norm_euclidVec]; simp [detCols]

/-- Lipschitz comparison $d([1, z], [1, w]) \le 2|z - w|$ on the affine chart. -/
theorem chordalDist_projOfComplex_le_two_mul (z w : ℂ) :
    chordalDist (projOfComplex z) (projOfComplex w) ≤ 2 * ‖z - w‖ := by
  rw [chordalDist_projOfComplex]
  have h1 : 1 ≤ Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖])
  exact div_le_self (by positivity) h1

/-- Every point of $\mathbb{C}\mathbb{P}^1$ is either $\infty$ or `projOfComplex z` for some
$z \in \mathbb{C}$. -/
theorem eq_projInfty_or_exists_projOfComplex (p : CP1) :
    p = projInfty ∨ ∃ z : ℂ, p = projOfComplex z := by
  induction p using Projectivization.ind with
  | h v hv =>
    by_cases h0 : v 0 = 0
    · left
      rw [projInfty, Projectivization.mk_eq_mk_iff']
      exact ⟨v 1, by ext i; fin_cases i <;> simp [h0]⟩
    · right
      refine ⟨v 1 / v 0, ?_⟩
      rw [projOfComplex, Projectivization.mk_eq_mk_iff']
      exact ⟨v 0, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h0]⟩

/-- Affine Möbius action associated to the chart $\pi(z_1, z_2) = z_2 / z_1$:
$A \cdot z = (A_{10} + A_{11} z) / (A_{00} + A_{01} z)$. -/
noncomputable def mobiusAct (A : Mat2ℂ) (z : ℂ) : ℂ :=
  (A 1 0 + A 1 1 * z) / (A 0 0 + A 0 1 * z)

/-- Definitional equality for `mobiusAct`. -/
lemma mobiusAct_def (A : Mat2ℂ) (z : ℂ) :
    mobiusAct A z = (A 1 0 + A 1 1 * z) / (A 0 0 + A 0 1 * z) := by rfl

/-- Standard Möbius action associated to the chart $\bar\pi(z_1, z_2) = z_1 / z_2$:
$\bar A(z) = (A_{00} z + A_{01}) / (A_{10} z + A_{11})$. -/
noncomputable def mobiusActBar (A : Mat2ℂ) (z : ℂ) : ℂ :=
  (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)

/-- Definitional equality for `mobiusActBar`. -/
lemma mobiusActBar_def (A : Mat2ℂ) (z : ℂ) :
    mobiusActBar A z = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) := by rfl

/-- Projective action of a matrix $A \in \mathrm{M}(2, \mathbb{C})$ on a line $p \in
\mathbb{C}\mathbb{P}^1$ not contained in $\ker A$. -/
noncomputable def projAct (A : Mat2ℂ) (p : CP1)
    (hp : ∀ v ∈ p.submodule, v ≠ 0 → op2 A v ≠ 0) : CP1 :=
  Projectivization.mk ℂ (op2 A p.rep)
    (hp p.rep (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
      p.rep_ne_zero)

/-- Definitional equality for `projAct`. -/
lemma projAct_def (A : Mat2ℂ) (p : CP1) (hp : ∀ v ∈ p.submodule, v ≠ 0 → op2 A v ≠ 0) :
    projAct A p hp = Projectivization.mk ℂ (op2 A p.rep)
      (hp p.rep (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
        p.rep_ne_zero) := by rfl

/-- Evaluation of `projAct` on a representative `mk ℂ v hv`. -/
@[simp, grind =]
theorem projAct_mk (A : Mat2ℂ) (v : Vec2ℂ) (hv : v ≠ 0)
    (hp : ∀ w ∈ (Projectivization.mk ℂ v hv).submodule, w ≠ 0 → op2 A w ≠ 0) :
    projAct A (Projectivization.mk ℂ v hv) hp =
      Projectivization.mk ℂ (op2 A v)
        (hp v (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
          hv) := by
  rw [projAct, Projectivization.mk_eq_mk_iff']
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  refine ⟨(c : ℂ), ?_⟩
  rw [← map_smul, Units.smul_def] at *
  exact congrArg (op2 A) hc

/-- Non-vanishing criterion on a line `mk ℂ v hv` from a single vector `v`. -/
lemma projAct_cond_of_mk {A : Mat2ℂ} {v : Vec2ℂ} {hv : v ≠ 0} (hAv : op2 A v ≠ 0) :
    ∀ w ∈ (Projectivization.mk ℂ v hv).submodule, w ≠ 0 → op2 A w ≠ 0 := by
  intro w hw hw0
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  exact (map_smul (op2 A) c v).symm ▸ smul_ne_zero (fun hc0 ↦ hw0 (by simp [hc0])) hAv

/-- Any nonsingular matrix satisfies the `projAct` non-vanishing condition on every line. -/
lemma projAct_cond_of_det_ne_zero {A : Mat2ℂ} (hA : A.det ≠ 0) (p : CP1) :
    ∀ v ∈ p.submodule, v ≠ 0 → op2 A v ≠ 0 := by
  intro v _ hv h0
  have hge := norm_toEuclideanCLM_ge_of_det_ne_zero hA v
  rw [h0, norm_zero] at hge
  have hdet_pos : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  have hnorm_pos : 0 < ‖A‖ := by
    have : 0 < ‖A‖ ^ 2 := hdet_pos.trans_le (norm_det_le_sq_norm A)
    nlinarith [norm_nonneg A]
  linarith [mul_pos (div_pos hdet_pos hnorm_pos) (norm_pos_iff.mpr hv)]

/-- Compatibility of `projAct` with the affine chart `projOfComplex` and `mobiusAct`. -/
theorem projAct_projOfComplex (A : Mat2ℂ) (z : ℂ) (hz : A 0 0 + A 0 1 * z ≠ 0)
    (hp : ∀ w ∈ (projOfComplex z).submodule, w ≠ 0 → op2 A w ≠ 0) :
    projAct A (projOfComplex z) hp = projOfComplex (mobiusAct A z) := by
  simp only [projOfComplex_def] at hp ⊢
  rw [projAct_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨A 0 0 + A 0 1 * z, ?_⟩
  ext i; fin_cases i
  · rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]
  · rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two, mobiusAct, mul_div_cancel₀ _ hz]

private noncomputable def unitVec (p : CP1) : Vec2ℂ := ((‖p.rep‖ : ℂ)⁻¹) • p.rep

private lemma unitVec_norm (p : CP1) : ‖unitVec p‖ = 1 := by
  simp [unitVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_ne_zero)]

private lemma unitVec_ne_zero (p : CP1) : unitVec p ≠ 0 := fun h ↦ by
  have := unitVec_norm p; simp [h] at this

private lemma unitVec_mem (p : CP1) : unitVec p ∈ p.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma mk_eq_of_mem_submodule {p : CP1} {v : Vec2ℂ} (hv_mem : v ∈ p.submodule)
    (hv : v ≠ 0) : Projectivization.mk ℂ v hv = p := by
  apply Projectivization.submodule_injective
  rw [Projectivization.submodule_mk]
  exact Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
    (by rw [finrank_span_singleton hv, p.finrank_submodule])

private lemma two_mul_norm_detCols_unitVec (p q : CP1) :
    2 * ‖detCols (unitVec p) (unitVec q)‖ = chordalDist p q := by
  have hp := mk_eq_of_mem_submodule (unitVec_mem p) (unitVec_ne_zero p)
  have hq := mk_eq_of_mem_submodule (unitVec_mem q) (unitVec_ne_zero q)
  conv_rhs => rw [← hp, ← hq]
  rw [chordalDist_mk, unitVec_norm, unitVec_norm, mul_one, div_one]

private lemma norm_apply_comp_of_mem (A B : Mat2ℂ) {p : CP1} {v w : Vec2ℂ}
    (hAv : op2 A v ∈ p.submodule) (hw_mem : w ∈ p.submodule) (hw : ‖w‖ = 1) :
    ‖op2 (B * A) v‖ = ‖op2 A v‖ * ‖op2 B w‖ := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hp : p.submodule = ℂ ∙ w := by
    rw [← mk_eq_of_mem_submodule hw_mem hw0, Projectivization.submodule_mk]
  rw [hp, Submodule.mem_span_singleton] at hAv
  obtain ⟨c, hc⟩ := hAv
  rw [map_mul, mul_apply_eq_comp, ← hc, map_smul, norm_smul, norm_smul, hw, mul_one]

/-- Exact distortion formula for the chordal metric under a projective matrix action: for unit
representatives $v \in p$ and $w \in q$,
$d(A \cdot p, A \cdot q) = \frac{|\det A|}{\|Av\|\,\|Aw\|}\,d(p, q)$. -/
theorem chordalDist_projAct_eq (A : Mat2ℂ) {p q : CP1}
    (hp : ∀ u ∈ p.submodule, u ≠ 0 → op2 A u ≠ 0) (hq : ∀ u ∈ q.submodule, u ≠ 0 → op2 A u ≠ 0)
    {v w : Vec2ℂ} (hv_mem : v ∈ p.submodule) (hv : ‖v‖ = 1)
    (hw_mem : w ∈ q.submodule) (hw : ‖w‖ = 1) :
    chordalDist (projAct A p hp) (projAct A q hq) =
      (‖A.det‖ / (‖op2 A v‖ * ‖op2 A w‖)) * chordalDist p q := by
  have hp_eq := (mk_eq_of_mem_submodule hv_mem (fun h ↦ by simp [h] at hv)).symm
  have hq_eq := (mk_eq_of_mem_submodule hw_mem (fun h ↦ by simp [h] at hw)).symm
  subst hp_eq hq_eq
  rw [projAct_mk, projAct_mk, chordalDist_mk, chordalDist_mk, detCols_mulVec, norm_mul, hv, hw]
  ring

/-- Uniform bi-Lipschitz bounds for the projective action of a matrix $A \in \mathrm{M}(2,
\mathbb{C})$ satisfying $0 < \delta \le |\det A|$ and $\|A\| \le M$:
$\frac{\delta}{M^2} d(p, q) \le d(A \cdot p, A \cdot q) \le \frac{M^2}{\delta} d(p, q)$. -/
theorem chordalDist_projAct_bounds {A : Mat2ℂ} {δ M : ℝ} (hδ : 0 < δ) (hdet : δ ≤ ‖A.det‖)
    (hM : ‖A‖ ≤ M) (p q : CP1)
    (hp : ∀ u ∈ p.submodule, u ≠ 0 → op2 A u ≠ 0) (hq : ∀ u ∈ q.submodule, u ≠ 0 → op2 A u ≠ 0) :
    (δ / M ^ 2) * chordalDist p q ≤ chordalDist (projAct A p hp) (projAct A q hq) ∧
      chordalDist (projAct A p hp) (projAct A q hq) ≤ (M ^ 2 / δ) * chordalDist p q := by
  have hdet0 : A.det ≠ 0 := norm_pos_iff.mp (hδ.trans_le hdet)
  have hA_pos : 0 < ‖A‖ := by
    have : 0 < ‖A‖ ^ 2 := (hδ.trans_le hdet).trans_le (norm_det_le_sq_norm A)
    nlinarith [norm_nonneg A]
  have hM_pos : 0 < M := hA_pos.trans_le hM
  rw [chordalDist_projAct_eq A hp hq (unitVec_mem p) (unitVec_norm p)
    (unitVec_mem q) (unitVec_norm q)]
  have hle : ∀ r : CP1, ‖op2 A (unitVec r)‖ ≤ M := fun r ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [Matrix.l2_opNorm_toEuclideanCLM, unitVec_norm, mul_one]; exact hM)
  have hge : ∀ r : CP1, ‖A.det‖ / ‖A‖ ≤ ‖op2 A (unitVec r)‖ := fun r ↦ by
    simpa [unitVec_norm] using norm_toEuclideanCLM_ge_of_det_ne_zero hdet0 (unitVec r)
  have hpos : ∀ r : CP1, 0 < ‖op2 A (unitVec r)‖ :=
    fun r ↦ (div_pos (hδ.trans_le hdet) hA_pos).trans_le (hge r)
  refine ⟨mul_le_mul_of_nonneg_right ?_ (chordalDist_nonneg p q),
    mul_le_mul_of_nonneg_right ?_ (chordalDist_nonneg p q)⟩
  · calc δ / M ^ 2 ≤ ‖A.det‖ / M ^ 2 := div_le_div_of_nonneg_right hdet (sq_nonneg M)
      _ ≤ ‖A.det‖ / (‖op2 A (unitVec p)‖ * ‖op2 A (unitVec q)‖) :=
        div_le_div_of_nonneg_left (hδ.le.trans hdet) (mul_pos (hpos p) (hpos q))
          (by rw [sq]; exact mul_le_mul (hle p) (hle q) (hpos q).le hM_pos.le)
  · have hprod_ge : (‖A.det‖ / ‖A‖) ^ 2 ≤ ‖op2 A (unitVec p)‖ * ‖op2 A (unitVec q)‖ := by
      rw [sq]
      exact mul_le_mul (hge p) (hge q) (div_nonneg (hδ.le.trans hdet) hA_pos.le) (hpos p).le
    calc ‖A.det‖ / (‖op2 A (unitVec p)‖ * ‖op2 A (unitVec q)‖)
        ≤ ‖A.det‖ / (‖A.det‖ / ‖A‖) ^ 2 := div_le_div_of_nonneg_left (hδ.le.trans hdet)
            (pow_pos (div_pos (hδ.trans_le hdet) hA_pos) 2) hprod_ge
      _ = ‖A‖ ^ 2 / ‖A.det‖ := by field_simp [hA_pos.ne', (hδ.trans_le hdet).ne']
      _ ≤ M ^ 2 / δ :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hA_pos.le hM 2) (hδ.le.trans hdet)).trans
          (div_le_div_of_nonneg_left (sq_nonneg M) hδ hdet)

end PaperLib.DominatedSplitting
