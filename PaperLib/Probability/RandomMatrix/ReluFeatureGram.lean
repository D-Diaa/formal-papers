module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Deep Rectified Linear Feature Matrices: Perturbation, Moments, and Spectrum

Under standard Lean axioms, deterministic perturbation inequalities, Gaussian spectral-norm tail
bounds, exact multi-layer Frobenius second-moment propagation, and single-sample singular-value
concentration for deep rectified linear (`max 0`) feature matrices:

1. **Deterministic rectified feature propagation and perturbation (`namespace Matrix`)**:
   entrywise positive-part `Matrix.reluMatrix`, multi-layer hidden propagation
   `Matrix.reluFeatureLayer` and linear output `Matrix.reluNetOutput`, Frobenius contraction and
   `1`-Lipschitzness, Nguyen's layerwise Frobenius perturbation bound in terms of weight spectral
   norms, duplicate-row rank/singular-value collapse, and the `1 × p` singular-value identity
   `A.singularValue 0 = ‖A‖`.
2. **Scaled Gaussian spectral tail and exact rectified second-moment propagation
   (`namespace ProbabilityTheory`)**: one-sided `exp (-u ^ 2 / 2)` spectral-norm deviation bound
   for `scaledGaussianMatrix r k σ`, product hidden-chain measure `reluHiddenChainMeasure`, exact
   single-step and `L`-layer Frobenius second moments, and Markov's output tail inequality.
3. **Pairwise non-parallel data hypothesis and unconditional `n = 1` singular-value theorem
   (`namespace ProbabilityTheory`)**: `HasNonDegenerateDataRows` (with explicit `2 × 2` witness),
   `NguyenReluFeatureSingularValueHypothesis`, and unconditional single-sample (`n = 1`)
   concentration via Gaussian fourth moments and Chebyshev's inequality across `L` layers.

## Main declarations

* `Matrix.reluMatrix`, `Matrix.frobenius_norm_reluMatrix_le`,
  `Matrix.frobenius_norm_reluMatrix_sub_le`, `Matrix.reluFeatureLayer`, `Matrix.reluNetOutput`.
* `Matrix.frobenius_norm_reluFeatureLayer_le`, `Matrix.frobenius_norm_reluFeatureLayer_sub_le`,
  `Matrix.frobenius_norm_reluNetOutput_sub_le_left`,
  `Matrix.singularValue_reluFeatureLayer_eq_zero_of_row_eq`,
  `Matrix.singularValue_zero_fin_one_row`.
* `ProbabilityTheory.measureReal_spectralNorm_scaledGaussianMatrix_gt_add_le`,
  `ProbabilityTheory.reluHiddenChainMeasure`,
  `ProbabilityTheory.integral_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix`,
  `ProbabilityTheory.integral_frobenius_norm_sq_reluFeatureLayer`,
  `ProbabilityTheory.integral_frobenius_norm_sq_reluNetOutput`,
  `ProbabilityTheory.measureReal_frobenius_norm_sq_reluNetOutput_ge_le`.
* `ProbabilityTheory.HasNonDegenerateDataRows`,
  `ProbabilityTheory.exists_hasNonDegenerateDataRows_fin_two`,
  `ProbabilityTheory.NguyenReluFeatureSingularValueHypothesis`,
  `ProbabilityTheory.measureReal_frobenius_norm_sq_reluMatrix_lt_le_scaledGaussianMatrix`,
  `ProbabilityTheory.measureReal_frobenius_norm_sq_reluFeatureLayer_lt_le_sum`,
  `ProbabilityTheory.measureReal_singularValue_zero_reluFeatureLayer_lt_le`,
  `ProbabilityTheory.nguyenReluFeatureSingularValue_one`.
-/

public section

open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### Part 1. Deterministic Deep ReLU Feature Propagation and Perturbation -/

namespace Matrix

section EntrywiseRelu

variable {m n : Type*}

/-- Entrywise rectified linear activation `A.map (max 0)` of a real matrix `A`. -/
def reluMatrix (A : Matrix m n ℝ) : Matrix m n ℝ := A.map (max 0)

/-- Definitional expansion of `Matrix.reluMatrix`. -/
theorem reluMatrix_def (A : Matrix m n ℝ) : A.reluMatrix = A.map (max 0) := by rfl

@[simp, grind =]
theorem reluMatrix_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    A.reluMatrix i j = max 0 (A i j) := by rfl

/-- Every entry of `A.reluMatrix` is nonnegative. -/
theorem reluMatrix_apply_nonneg (A : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ A.reluMatrix i j := le_max_left 0 (A i j)

@[simp]
theorem reluMatrix_zero : (0 : Matrix m n ℝ).reluMatrix = 0 := by ext i j; simp

/-- Nonnegative scalar multiplication commutes with `Matrix.reluMatrix`. -/
theorem reluMatrix_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℝ) :
    (c • A).reluMatrix = c • A.reluMatrix := by
  ext i j; simp [reluMatrix_apply, mul_max_of_nonneg _ _ hc]

/-- Pointwise magnitude contraction `|A.reluMatrix i j| ≤ |A i j|`. -/
theorem abs_reluMatrix_apply_le (A : Matrix m n ℝ) (i : m) (j : n) :
    |A.reluMatrix i j| ≤ |A i j| := by
  rw [abs_of_nonneg (reluMatrix_apply_nonneg A i j), reluMatrix_apply]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- Pointwise `1`-Lipschitz bound `|A.reluMatrix i j - B.reluMatrix i j| ≤ |A i j - B i j|`. -/
theorem abs_reluMatrix_sub_apply_le (A B : Matrix m n ℝ) (i : m) (j : n) :
    |A.reluMatrix i j - B.reluMatrix i j| ≤ |A i j - B i j| := by
  simp only [reluMatrix_apply]
  rcases le_total 0 (A i j) with hA | hA <;> rcases le_total 0 (B i j) with hB | hB
  · rw [max_eq_right hA, max_eq_right hB]
  · rw [max_eq_right hA, max_eq_left hB, sub_zero, abs_of_nonneg hA, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hA, max_eq_right hB, zero_sub, abs_neg, abs_of_nonneg hB,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hA, max_eq_left hB, sub_self, abs_zero]; exact abs_nonneg _

private theorem measurable_reluMatrix : Measurable (reluMatrix : Matrix m n ℝ → Matrix m n ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.max (Matrix.measurable_apply (i := i) (j := j))

private theorem measurable_mul_pair {p : Type*} [Fintype n] :
    Measurable (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum Finset.univ fun a _ ↦
      ((Matrix.measurable_apply (i := i) (j := a)).comp measurable_fst).mul
        ((Matrix.measurable_apply (i := a) (j := j)).comp measurable_snd)

end EntrywiseRelu

section FrobeniusContraction

variable {m n : Type*} [Fintype m] [Fintype n]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_sum_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
private theorem measurable_frobenius_norm_sq : Measurable (fun A : Matrix m n ℝ ↦ ‖A‖ ^ 2) := by
  simp_rw [frobenius_norm_sq_eq_sum_sq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).pow_const 2

open scoped Matrix.Norms.Frobenius in
/-- Entrywise rectification contracts the Frobenius norm: `‖A.reluMatrix‖ ≤ ‖A‖`. -/
theorem frobenius_norm_reluMatrix_le (A : Matrix m n ℝ) : ‖A.reluMatrix‖ ≤ ‖A‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq_abs (A.reluMatrix i j), ← sq_abs (A i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_reluMatrix_apply_le A i j) 2

open scoped Matrix.Norms.Frobenius in
/-- Entrywise rectification is `1`-Lipschitz in the Frobenius norm. -/
theorem frobenius_norm_reluMatrix_sub_le (A B : Matrix m n ℝ) :
    ‖A.reluMatrix - B.reluMatrix‖ ≤ ‖A - B‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    change (A.reluMatrix i j - B.reluMatrix i j) ^ 2 ≤ (A i j - B i j) ^ 2
    rw [← sq_abs (A.reluMatrix i j - B.reluMatrix i j), ← sq_abs (A i j - B i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_reluMatrix_sub_apply_le A B i j) 2

end FrobeniusContraction

section FinMeasurableSpectral

open scoped Matrix.Norms.Frobenius in
private theorem spectralNorm_of_le_norm {m n : ℕ} (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    (Matrix.of fun i j ↦ z.ofLp (i, j)).spectralNorm ≤ ‖z‖ := by
  let D : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ z.ofLp (i, j)
  refine (spectralNorm_le_frobenius_norm D).trans_eq <|
    (sq_eq_sq₀ (norm_nonneg D) (norm_nonneg z)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq D, EuclideanSpace.norm_sq_eq z, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [D, Real.norm_eq_abs, sq_abs]

private theorem measurable_singularValue {m n : ℕ} (k : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) := by
  let toEuc : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun A ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ A p.1 p.2
  have htoEuc : Measurable toEuc := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2))
  let svEuc : EuclideanSpace ℝ (Fin m × Fin n) → ℝ :=
    fun x ↦ (Matrix.of fun i j ↦ x.ofLp (i, j)).singularValue k
  have hlip : LipschitzWith 1 svEuc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, svEuc]
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_singularValue_sub_le _ _ k).trans ?_
    rw [show (Matrix.of fun i j ↦ x.ofLp (i, j)) - (Matrix.of fun i j ↦ y.ofLp (i, j)) =
        Matrix.of fun i j ↦ (x - y).ofLp (i, j) by ext i j; rfl]
    exact spectralNorm_of_le_norm (x - y)
  have hfn : (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) = svEuc ∘ toEuc := by
    funext A; dsimp only [Function.comp_apply, svEuc, toEuc]; congr 1
  rw [hfn]
  exact hlip.continuous.measurable.comp htoEuc

private theorem measurable_spectralNorm {m n : ℕ} :
    Measurable (spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  rw [show (spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) = fun A ↦ A.singularValue 0 from
    funext fun A ↦ (singularValue_zero_eq_spectralNorm A).symm]
  exact measurable_singularValue 0

end FinMeasurableSpectral

section FeaturePropagation

/-- Multi-layer rectified feature propagation `F_0 = X`, `F_{ℓ+1} = (F_ℓ * W_ℓ).reluMatrix` across
`L` hidden layers with dimension tuple `dims : Fin (L + 1) → ℕ` and sample count `n`. -/
def reluFeatureLayer :
    {L : ℕ} → {n : ℕ} → {dims : Fin (L + 1) → ℕ} →
    Matrix (Fin n) (Fin (dims 0)) ℝ →
    ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) →
    Matrix (Fin n) (Fin (dims (Fin.last L))) ℝ
  | 0, _, _, X, _ => X
  | L + 1, _, dims, X, W =>
    ((reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc)) *
      W (Fin.last L)).reluMatrix

@[simp, grind =]
theorem reluFeatureLayer_zero {n : ℕ} {dims : Fin 1 → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin 0) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    reluFeatureLayer X W = X := by rfl

@[simp, grind =]
theorem reluFeatureLayer_succ {L n : ℕ} {dims : Fin (L + 2) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin (L + 1)) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    reluFeatureLayer X W =
      ((reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc)) *
        W (Fin.last L)).reluMatrix := by rfl

@[simp]
theorem reluFeatureLayer_zero_left {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    reluFeatureLayer (0 : Matrix (Fin n) (Fin (dims 0)) ℝ) W = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h0 : reluFeatureLayer (dims := fun l ↦ dims l.castSucc)
        (0 : Matrix (Fin n) (Fin (dims 0)) ℝ) (fun l ↦ W l.castSucc) = 0 :=
      ih (dims := fun l ↦ dims l.castSucc) (fun l ↦ W l.castSucc)
    rw [reluFeatureLayer_succ, h0, Matrix.zero_mul, reluMatrix_zero]

/-- Deep rectified linear network output `reluFeatureLayer X W * WOut` with linear output layer
`WOut`. -/
def reluNetOutput {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) :
    Matrix (Fin n) (Fin dOut) ℝ :=
  reluFeatureLayer X W * WOut

/-- Definitional expansion of `Matrix.reluNetOutput`. -/
theorem reluNetOutput_def {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) :
    reluNetOutput X W WOut = reluFeatureLayer X W * WOut := by rfl

@[simp, grind =]
theorem reluNetOutput_apply {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ) (i : Fin n) (j : Fin dOut) :
    reluNetOutput X W WOut i j = (reluFeatureLayer X W * WOut) i j := by rfl

private theorem measurable_reluFeatureLayer {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    Measurable (fun W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
      reluFeatureLayer X W) := by
  induction L with
  | zero => exact measurable_const
  | succ L ih =>
    have hinit : Measurable
        (fun W : (l : Fin (L + 1)) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
          reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc)) :=
      (ih (dims := fun l ↦ dims l.castSucc) X).comp
        (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc)
    exact measurable_reluMatrix.comp
      (measurable_mul_pair.comp (hinit.prodMk (measurable_pi_apply (Fin.last L))))

open scoped Matrix.Norms.Frobenius in
/-- Layerwise Frobenius-to-spectral norm bound on `Matrix.reluFeatureLayer`:
`‖reluFeatureLayer X W‖ ≤ ‖X‖ * ∏ l, (W l).spectralNorm`. -/
theorem frobenius_norm_reluFeatureLayer_le {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :
    ‖reluFeatureLayer X W‖ ≤ ‖X‖ * ∏ l : Fin L, (W l).spectralNorm := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [reluFeatureLayer_succ, Fin.prod_univ_castSucc, ← mul_assoc]
    exact (frobenius_norm_reluMatrix_le _).trans <|
      (frobenius_norm_mul_le_mul_spectralNorm _ _).trans <|
        mul_le_mul_of_nonneg_right
          (ih (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc))
          (spectralNorm_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Upper bound `‖reluFeatureLayer X W‖ ≤ ‖X‖ * ∏ l, lam l` when `(W l).spectralNorm ≤ lam l` for
all layers `l`. -/
theorem frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {lam : Fin L → ℝ} (hW : ∀ l, (W l).spectralNorm ≤ lam l) :
    ‖reluFeatureLayer X W‖ ≤ ‖X‖ * ∏ l : Fin L, lam l :=
  (frobenius_norm_reluFeatureLayer_le X W).trans <|
    mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun l _ ↦ spectralNorm_nonneg (W l)) (fun l _ ↦ hW l))
      (norm_nonneg X)

open scoped Matrix.Norms.Frobenius in
/-- **Layerwise Frobenius perturbation inequality** for deep rectified feature matrices: if
`0 < lam l`, `(W l).spectralNorm ≤ lam l`, and `(W' l).spectralNorm ≤ lam l` for every `l`, then
`‖reluFeatureLayer X W - reluFeatureLayer X W'‖ ≤
  ‖X‖ * (∏ l, lam l) * ∑ l, (lam l)⁻¹ * ‖W l - W' l‖₂`. -/
theorem frobenius_norm_reluFeatureLayer_sub_le {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    {W W' : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {lam : Fin L → ℝ} (hlam : ∀ l, 0 < lam l)
    (hW : ∀ l, (W l).spectralNorm ≤ lam l) (hW' : ∀ l, (W' l).spectralNorm ≤ lam l) :
    ‖reluFeatureLayer X W - reluFeatureLayer X W'‖ ≤
      ‖X‖ * (∏ l : Fin L, lam l) * ∑ l : Fin L, (lam l)⁻¹ * (W l - W' l).spectralNorm := by
  induction L with
  | zero => simp
  | succ L ih =>
    let F := reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W l.castSucc)
    let F' := reluFeatureLayer (dims := fun l ↦ dims l.castSucc) X (fun l ↦ W' l.castSucc)
    let M := W (Fin.last L)
    let M' := W' (Fin.last L)
    have hstep1 : ‖reluFeatureLayer X W - reluFeatureLayer X W'‖ ≤
        ‖F - F'‖ * M.spectralNorm + ‖F'‖ * (M - M').spectralNorm := by
      rw [reluFeatureLayer_succ, reluFeatureLayer_succ]
      refine (frobenius_norm_reluMatrix_sub_le (F * M) (F' * M')).trans ?_
      rw [show F * M - F' * M' = (F - F') * M + F' * (M - M') by
        rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]]
      exact (norm_add_le _ _).trans <| add_le_add
        (frobenius_norm_mul_le_mul_spectralNorm _ _)
        (frobenius_norm_mul_le_mul_spectralNorm _ _)
    have hih := ih (dims := fun l ↦ dims l.castSucc) X
      (hlam := fun l ↦ hlam l.castSucc) (hW := fun l ↦ hW l.castSucc)
      (hW' := fun l ↦ hW' l.castSucc)
    have hF' : ‖F'‖ ≤ ‖X‖ * ∏ l : Fin L, lam l.castSucc :=
      frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le
        (dims := fun l ↦ dims l.castSucc) X fun l ↦ hW' l.castSucc
    have hprod_nn : 0 ≤ ‖X‖ * ∏ l : Fin L, lam l.castSucc :=
      mul_nonneg (norm_nonneg X) (Finset.prod_nonneg fun l _ ↦ (hlam l.castSucc).le)
    have hsum_nn : 0 ≤ ∑ l : Fin L, (lam l.castSucc)⁻¹ *
        (W l.castSucc - W' l.castSucc).spectralNorm :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (inv_nonneg.mpr (hlam l.castSucc).le)
        (spectralNorm_nonneg _)
    calc ‖reluFeatureLayer X W - reluFeatureLayer X W'‖
        ≤ ‖F - F'‖ * M.spectralNorm + ‖F'‖ * (M - M').spectralNorm := hstep1
      _ ≤ (‖X‖ * (∏ l : Fin L, lam l.castSucc) *
            ∑ l : Fin L, (lam l.castSucc)⁻¹ * (W l.castSucc - W' l.castSucc).spectralNorm) *
            lam (Fin.last L) +
          (‖X‖ * ∏ l : Fin L, lam l.castSucc) * (M - M').spectralNorm :=
        add_le_add
          (mul_le_mul hih (hW (Fin.last L)) (spectralNorm_nonneg M) (mul_nonneg hprod_nn hsum_nn))
          (mul_le_mul_of_nonneg_right hF' (spectralNorm_nonneg _))
      _ = ‖X‖ * (∏ l : Fin (L + 1), lam l) *
            ∑ l : Fin (L + 1), (lam l)⁻¹ * (W l - W' l).spectralNorm := by
        dsimp only [M, M']
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
        have hne : lam (Fin.last L) ≠ 0 := (hlam (Fin.last L)).ne'
        field_simp [hne]

open scoped Matrix.Norms.Frobenius in
/-- Output Frobenius perturbation bound under hidden-weight perturbations at fixed output matrix
`WOut`. -/
theorem frobenius_norm_reluNetOutput_sub_le_left {L n dOut : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ)
    {W W' : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (WOut : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ)
    {lam : Fin L → ℝ} (hlam : ∀ l, 0 < lam l)
    (hW : ∀ l, (W l).spectralNorm ≤ lam l) (hW' : ∀ l, (W' l).spectralNorm ≤ lam l) :
    ‖reluNetOutput X W WOut - reluNetOutput X W' WOut‖ ≤
      ‖X‖ * ((∏ l : Fin L, lam l) * WOut.spectralNorm) *
        ∑ l : Fin L, (lam l)⁻¹ * (W l - W' l).spectralNorm := by
  have hfeat := frobenius_norm_reluFeatureLayer_sub_le X hlam hW hW'
  rw [reluNetOutput_def, reluNetOutput_def, ← Matrix.sub_mul]
  exact (frobenius_norm_mul_le_mul_spectralNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hfeat (spectralNorm_nonneg WOut)).trans_eq (by ring))

/-- Equal input rows remain equal at every rectified feature layer. -/
theorem reluFeatureLayer_row_eq_of_row_eq {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ}
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    {i j : Fin n} (hrow : X i = X j) :
    reluFeatureLayer X W i = reluFeatureLayer X W j := by
  induction L with
  | zero => exact hrow
  | succ L ih =>
    have hprev := ih (dims := fun l ↦ dims l.castSucc) (fun l ↦ W l.castSucc) hrow
    ext k; simp [reluFeatureLayer_succ, Matrix.mul_apply, congrFun hprev]

/-- **Duplicate-row singular-value collapse**: if `X` has two distinct identical rows `X i = X j`
(`i ≠ j`), then `(reluFeatureLayer X W).rank < n` and
`(reluFeatureLayer X W).singularValue (n - 1) = 0`. -/
theorem singularValue_reluFeatureLayer_eq_zero_of_row_eq {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ}
    (W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    {i j : Fin n} (hij : i ≠ j) (hrow : X i = X j) :
    (reluFeatureLayer X W).rank < n ∧ (reluFeatureLayer X W).singularValue (n - 1) = 0 := by
  let F := reluFeatureLayer X W
  have hFrow : F i = F j := reluFeatureLayer_row_eq_of_row_eq W hrow
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hle : LinearMap.range F.toEuclideanLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    change (F.toEuclideanLin x).ofLp i - (F.toEuclideanLin x).ofLp j = 0
    have hmul : (F.toEuclideanLin x).ofLp i = (F.toEuclideanLin x).ofLp j := by
      change (F *ᵥ x.ofLp) i = (F *ᵥ x.ofLp) j
      simp only [Matrix.mulVec, dotProduct, hFrow]
    exact sub_eq_zero.mpr hmul
  have hne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    change (EuclideanSpace.single i (1 : ℝ)).ofLp i -
        (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 at hmem
    simp [EuclideanSpace.single, hij.symm] at hmem
  have hrank : F.rank < n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_mono hle).trans_lt
      ((Submodule.finrank_lt hne_top).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
  exact ⟨hrank, singularValue_eq_zero_of_rank_le (by dsimp only [F] at hrank; omega)⟩

open scoped Matrix.Norms.Frobenius in
/-- For any single-row real matrix `A : Matrix (Fin 1) p ℝ`, `A.singularValue 0` coincides with the
Frobenius norm `‖A‖`. -/
theorem singularValue_zero_fin_one_row {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix (Fin 1) p ℝ) : A.singularValue 0 = ‖A‖ := by
  rw [singularValue_zero_eq_spectralNorm]
  refine le_antisymm (spectralNorm_le_frobenius_norm A) ?_
  by_cases hA : ‖A‖ = 0
  · rw [hA]; exact spectralNorm_nonneg A
  · have hpos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
    let x : EuclideanSpace ℝ p := WithLp.toLp 2 (A 0)
    have hx_norm : ‖x‖ = ‖A‖ := (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg A)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]; simp [x]
    have hAx : ‖A.toEuclideanLin x‖ = ‖A‖ ^ 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        have h0 : (A.toEuclideanLin x).ofLp 0 = ‖A‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]
          simp [x, Matrix.mulVec, dotProduct, sq]
        rw [Real.norm_eq_abs, sq_abs, h0]
    have hle := norm_toEuclideanLin_le_spectralNorm A x
    rw [hAx, hx_norm, sq] at hle
    exact le_of_mul_le_mul_right hle hpos

end FeaturePropagation

end Matrix

/-! ### Part 2. Scaled Gaussian Spectral Tail, Second Moments, and Single-Sample Spectrum -/

namespace ProbabilityTheory

open MeasureTheory Real TauCeti.Probability

section PrivateMeasureHelpers

private theorem markov_measureReal_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    {t : ℝ} (ht : 0 < t) (hs : MeasurableSet {ω | t ≤ f ω}) :
    μ.real {ω | t ≤ f ω} ≤ t⁻¹ * ∫ ω, f ω ∂μ := by
  refine (le_inv_mul_iff₀ ht).mpr ?_
  calc t * μ.real {ω | t ≤ f ω}
      = ∫ _ in {ω | t ≤ f ω}, t ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | t ≤ f ω}, f ω ∂μ :=
      setIntegral_mono_on (integrable_const t).integrableOn hf_int.integrableOn hs fun _ hω ↦ hω
    _ ≤ ∫ ω, f ω ∂μ := setIntegral_le_integral hf_int (ae_of_all μ hf_nn)

private theorem chebyshev_measureReal_sq_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hXm : Measurable X)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ^ 2 ≤ (X ω - ∫ x, X x ∂μ) ^ 2} ≤ (c ^ 2)⁻¹ * Var[X; μ] := by
  rw [variance_eq_integral hX.aemeasurable]
  exact markov_measureReal_ge_le (fun _ ↦ sq_nonneg _) (hX.sub (memLp_const _)).integrable_sq
    (sq_pos_of_pos hc) (measurableSet_le measurable_const ((hXm.sub measurable_const).pow_const 2))

private theorem measurable_fin_snoc {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] :
    Measurable (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
      Fin.snoc (α := α) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
  · rw [show (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
        Fin.snoc (α := α) p.1 p.2 (Fin.last L)) = Prod.snd by
      funext p; exact Fin.snoc_last p.2 p.1]
    exact measurable_snd
  · intro l
    rw [show (fun p : ((a : Fin L) → α a.castSucc) × α (Fin.last L) ↦
        Fin.snoc (α := α) p.1 p.2 l.castSucc) = (Function.eval l ∘ Prod.fst) by
      funext p; exact Fin.snoc_castSucc p.2 p.1 l]
    exact (measurable_pi_apply l).comp measurable_fst

private def splitLastEquiv {L : ℕ} (α : Fin (L + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    ((i : Fin (L + 1)) → α i) ≃ᵐ ((l : Fin L) → α l.castSucc) × α (Fin.last L) where
  toFun W := (fun l ↦ W l.castSucc, W (Fin.last L))
  invFun p := Fin.snoc (α := α) p.1 p.2
  left_inv W := Fin.snoc_init_self W
  right_inv p := Prod.ext (funext fun l ↦ Fin.snoc_castSucc p.2 p.1 l) (Fin.snoc_last p.2 p.1)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc).prodMk
      (measurable_pi_apply (Fin.last L))
  measurable_invFun := measurable_fin_snoc

private theorem measurePreserving_splitLast_pi {L : ℕ} {α : Fin (L + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (splitLastEquiv α) (Measure.pi μ)
      ((Measure.pi fun l : Fin L ↦ μ l.castSucc).prod (μ (Fin.last L))) := by
  let e := (splitLastEquiv α).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun l : Fin L ↦ s l.castSucc) ×ˢ s (Fin.last L) := by
    ext ⟨w, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    rw [Fin.forall_fin_succ']
    change (∀ l : Fin L, Fin.snoc (α := α) w z l.castSucc ∈ s l.castSucc) ∧
        Fin.snoc (α := α) w z (Fin.last L) ∈ s (Fin.last L) ↔ _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

private theorem measurable_smul_matrix {r k : ℕ} (c : ℝ) :
    Measurable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ c • G) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.mul (Matrix.measurable_apply (i := i) (j := j))

private theorem measurable_neg_matrix {r k : ℕ} :
    Measurable (Neg.neg : Matrix (Fin r) (Fin k) ℝ → Matrix (Fin r) (Fin k) ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (Matrix.measurable_apply (i := i) (j := j)).neg

private theorem measurable_mul_left_matrix {n r k : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ A * W) :=
  Matrix.measurable_mul_pair.comp (measurable_const.prodMk measurable_id)

end PrivateMeasureHelpers

section SpectralTailAndMoments

/-- **Scaled Gaussian matrix spectral-norm tail bound**: for `W ~ scaledGaussianMatrix r k σ` with
`0 ≤ σ` and `0 ≤ u`, `ℙ(W.spectralNorm > σ * (√r + √k + u)) ≤ exp (-u ^ 2 / 2)`. -/
theorem measureReal_spectralNorm_scaledGaussianMatrix_gt_add_le (r k : ℕ) {σ u : ℝ}
    (hσ : 0 ≤ σ) (hu : 0 ≤ u) :
    (scaledGaussianMatrix r k σ).real
        {W | σ * (Real.sqrt r + Real.sqrt k + u) < W.spectralNorm} ≤
      Real.exp (-u ^ 2 / 2) := by
  let T : Matrix (Fin r) (Fin r) ℝ := σ • 1
  let S : Matrix (Fin k) (Fin k) ℝ := 1
  have h1_le (m : ℕ) :
      ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr fun x ↦ by
      have hid : ((1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap) x = x := by
        ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
      rw [hid, one_mul]
  have hT_le : ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ σ := by
    change ‖(σ • (1 : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin.toContinuousLinearMap‖ ≤ σ
    rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact mul_le_of_le_one_right hσ (h1_le r)
  have hS_le : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := h1_le k
  have hStr : Real.sqrt (Sᵀ * S).trace = Real.sqrt k := by simp [S, Matrix.trace]
  have hTtr : Real.sqrt (Tᵀ * T).trace = σ * Real.sqrt r := by
    have htr : (Tᵀ * T).trace = σ ^ 2 * (r : ℝ) := by
      simp only [T, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, sq]
    rw [htr, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
  have hms : MeasurableSet
      {W : Matrix (Fin r) (Fin k) ℝ | σ * (Real.sqrt r + Real.sqrt k + u) < W.spectralNorm} :=
    measurableSet_lt measurable_const Matrix.measurable_spectralNorm
  rw [scaledGaussianMatrix_def, Measure.real_def,
    Measure.map_apply (measurable_smul_matrix σ) hms, ← Measure.real_def]
  refine (measureReal_mono ?_).trans (measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T S hu)
  intro G hG
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hG ⊢
  have hTGS : ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖ = (σ • G).spectralNorm := by
    rw [show T * G * S = σ • G by simp [T, S, Matrix.smul_mul], Matrix.spectralNorm_def]
  rw [hTGS, hStr, hTtr]
  have h1 := mul_le_mul_of_nonneg_right hT_le (Real.sqrt_nonneg k)
  have h2 := mul_le_of_le_one_right (mul_nonneg hσ (Real.sqrt_nonneg r)) hS_le
  have h3 : u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
      ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ u * σ :=
    (mul_le_of_le_one_right (mul_nonneg hu (norm_nonneg _)) hS_le).trans
      (mul_le_mul_of_nonneg_left hT_le hu)
  linarith

/-- Product law `⨂ l : Fin L, scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l)` of `L`
independent Gaussian hidden weight matrices. -/
noncomputable def reluHiddenChainMeasure {L : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) :
    Measure ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) :=
  Measure.pi fun l ↦ scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l)

/-- Definitional expansion of `ProbabilityTheory.reluHiddenChainMeasure`. -/
theorem reluHiddenChainMeasure_def {L : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) :
    reluHiddenChainMeasure dims σ =
      Measure.pi fun l ↦ scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l) := by rfl

instance isProbabilityMeasure_reluHiddenChainMeasure {L : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) :
    IsProbabilityMeasure (reluHiddenChainMeasure dims σ) := by
  rw [reluHiddenChainMeasure_def]; infer_instance

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_mul_eq_sum_dotProduct {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin r) (Fin k) ℝ) :
    ‖A * G‖ ^ 2 = ∑ i : Fin n, (A i) ⬝ᵥ ((G * Gᵀ) *ᵥ (A i)) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, sq, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Matrix.Norms.Frobenius in
private theorem integrable_frobenius_norm_sq_mul_stdGaussianMatrix {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * G‖ ^ 2) (stdGaussianMatrix r k) := by
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.mul_apply]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact (memLp_finsetSum Finset.univ fun a _ ↦ by
    simpa [stdGaussianMatrix_def] using
      (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ) 1 1 a j 2).const_mul (A i a)
  ).integrable_sq

open scoped Matrix.Norms.Frobenius in
private theorem integrable_frobenius_norm_sq_mul_scaledGaussianMatrix {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (σ : ℝ) :
    Integrable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * W‖ ^ 2)
      (scaledGaussianMatrix r k σ) := by
  have hm : Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * W‖ ^ 2) :=
    Matrix.measurable_frobenius_norm_sq.comp (measurable_mul_left_matrix (k := k) A)
  rw [scaledGaussianMatrix_def,
    integrable_map_measure hm.aestronglyMeasurable (measurable_smul_matrix σ).aemeasurable]
  rw [show ((fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * W‖ ^ 2) ∘ fun G ↦ σ • G) =
      fun G ↦ σ ^ 2 * ‖A * G‖ ^ 2 by funext G; simp [Matrix.mul_smul, norm_smul, mul_pow]]
  exact (integrable_frobenius_norm_sq_mul_stdGaussianMatrix A).const_mul (σ ^ 2)

open scoped Matrix.Norms.Frobenius in
/-- Exact linear Frobenius second moment `𝔼[‖A * W‖²] = k * σ² * ‖A‖²` under
`W ~ scaledGaussianMatrix r k σ`. -/
theorem integral_frobenius_norm_sq_mul_scaledGaussianMatrix {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (σ : ℝ) :
    ∫ W, ‖A * W‖ ^ 2 ∂(scaledGaussianMatrix r k σ) = ((k : ℝ) * σ ^ 2) * ‖A‖ ^ 2 := by
  have hm : Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * W‖ ^ 2) :=
    Matrix.measurable_frobenius_norm_sq.comp (measurable_mul_left_matrix (k := k) A)
  rw [scaledGaussianMatrix_def,
    integral_map (measurable_smul_matrix σ).aemeasurable hm.aestronglyMeasurable]
  simp_rw [show (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖A * (σ • G)‖ ^ 2) =
      fun G ↦ σ ^ 2 * ‖A * G‖ ^ 2 by funext G; simp [Matrix.mul_smul, norm_smul, mul_pow],
    integral_const_mul, frobenius_norm_sq_mul_eq_sum_dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have hrow := integrable_frobenius_norm_sq_mul_stdGaussianMatrix (k := k)
      (Matrix.of fun _ : Fin 1 ↦ A i)
    simp_rw [frobenius_norm_sq_mul_eq_sum_dotProduct, Fin.sum_univ_one] at hrow
    exact hrow]
  simp_rw [integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix, ← Finset.mul_sum,
    Matrix.frobenius_norm_sq_eq_sum_sq, dotProduct, sq]
  ring

private theorem max_zero_sq_add_neg (z : ℝ) : max 0 z ^ 2 + max 0 (-z) ^ 2 = z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]; ring
  · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz)]; ring

open scoped Matrix.Norms.Frobenius in
private theorem integrable_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (σ : ℝ) :
    Integrable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖(A * W).reluMatrix‖ ^ 2)
      (scaledGaussianMatrix r k σ) := by
  have hm : Measurable (fun W : Matrix (Fin r) (Fin k) ℝ ↦ ‖(A * W).reluMatrix‖ ^ 2) :=
    Matrix.measurable_frobenius_norm_sq.comp
      (Matrix.measurable_reluMatrix.comp (measurable_mul_left_matrix (k := k) A))
  refine (integrable_frobenius_norm_sq_mul_scaledGaussianMatrix A σ).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun W ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_reluMatrix_le _) 2

open scoped Matrix.Norms.Frobenius in
/-- **Single-step ReLU Frobenius second moment**: for `W ~ scaledGaussianMatrix r k σ`,
`𝔼[‖(A * W).reluMatrix‖²] = (k * σ² / 2) * ‖A‖²`. -/
theorem integral_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix {n r k : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (σ : ℝ) :
    ∫ W, ‖(A * W).reluMatrix‖ ^ 2 ∂(scaledGaussianMatrix r k σ) =
      ((k : ℝ) * σ ^ 2 / 2) * ‖A‖ ^ 2 := by
  let μ := scaledGaussianMatrix r k σ
  let f : Matrix (Fin r) (Fin k) ℝ → ℝ := fun W ↦ ‖(A * W).reluMatrix‖ ^ 2
  have hf_meas : Measurable f :=
    Matrix.measurable_frobenius_norm_sq.comp
      (Matrix.measurable_reluMatrix.comp (measurable_mul_left_matrix (k := k) A))
  have hf_int : Integrable f μ :=
    integrable_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix A σ
  have hneg_map : μ.map Neg.neg = μ := by
    dsimp only [μ]
    nth_rw 1 [scaledGaussianMatrix_def]
    rw [show (Neg.neg : Matrix (Fin r) (Fin k) ℝ → Matrix (Fin r) (Fin k) ℝ) =
        fun W ↦ (-1 : ℝ) • W by funext W; simp,
      Measure.map_map (measurable_smul_matrix _) (measurable_smul_matrix _),
      show ((fun W : Matrix (Fin r) (Fin k) ℝ ↦ (-1 : ℝ) • W) ∘ fun G ↦ σ • G) =
        fun G ↦ (-σ) • G by funext G; simp,
      ← scaledGaussianMatrix_def, scaledGaussianMatrix_neg]
  have hneg_int : Integrable (fun W ↦ f (-W)) μ := by
    have hf_map : Integrable f (μ.map Neg.neg) := by rwa [hneg_map]
    exact hf_map.comp_measurable measurable_neg_matrix
  have hsymm : ∫ W, f (-W) ∂μ = ∫ W, f W ∂μ := by
    calc ∫ W, f (-W) ∂μ
        = ∫ W, f W ∂(μ.map Neg.neg) :=
          (integral_map measurable_neg_matrix.aemeasurable hf_meas.aestronglyMeasurable).symm
      _ = ∫ W, f W ∂μ := by rw [hneg_map]
  have htwo : 2 * ∫ W, f W ∂μ = ((k : ℝ) * σ ^ 2) * ‖A‖ ^ 2 := by
    calc 2 * ∫ W, f W ∂μ
        = (∫ W, f W ∂μ) + ∫ W, f (-W) ∂μ := by rw [hsymm]; ring
      _ = ∫ W, (f W + f (-W)) ∂μ := (integral_add hf_int hneg_int).symm
      _ = ∫ W, ‖A * W‖ ^ 2 ∂μ := integral_congr_ae (ae_of_all _ fun W ↦ by
          simp only [f, Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.reluMatrix_apply,
            Matrix.mul_neg, Matrix.neg_apply, ← Finset.sum_add_distrib, max_zero_sq_add_neg])
      _ = ((k : ℝ) * σ ^ 2) * ‖A‖ ^ 2 := integral_frobenius_norm_sq_mul_scaledGaussianMatrix A σ
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `Matrix.reluFeatureLayer X W` is integrable under
`reluHiddenChainMeasure dims σ`. -/
theorem integrable_frobenius_norm_sq_reluFeatureLayer {L n : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    Integrable (fun W ↦ ‖Matrix.reluFeatureLayer X W‖ ^ 2) (reluHiddenChainMeasure dims σ) := by
  induction L with
  | zero =>
    simp only [Matrix.reluFeatureLayer_zero]
    exact integrable_const _
  | succ L ih =>
    let dimsInit : Fin (L + 1) → ℕ := fun l ↦ dims l.castSucc
    let σInit : Fin L → ℝ := fun l ↦ σ l.castSucc
    let μInit := reluHiddenChainMeasure dimsInit σInit
    let μLast := scaledGaussianMatrix (dims (Fin.last L).castSucc)
      (dims (Fin.last L).succ) (σ (Fin.last L))
    let g : ((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
        Matrix (Fin (dims (Fin.last L).castSucc)) (Fin (dims (Fin.last L).succ)) ℝ → ℝ :=
      fun p ↦ ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2
    have hmp := measurePreserving_splitLast_pi
      (fun l : Fin (L + 1) ↦ scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l))
    have hg_meas : Measurable g :=
      Matrix.measurable_frobenius_norm_sq.comp <| Matrix.measurable_reluMatrix.comp <|
        Matrix.measurable_mul_pair.comp <|
          ((Matrix.measurable_reluFeatureLayer (dims := dimsInit) X).comp measurable_fst).prodMk
            measurable_snd
    have hg_int : Integrable g (μInit.prod μLast) := by
      rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun WInit ↦
        integrable_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix
          (Matrix.reluFeatureLayer (dims := dimsInit) X WInit) (σ (Fin.last L)), ?_⟩
      refine ((ih dimsInit σInit X).const_mul
        ((dims (Fin.last L).succ : ℝ) * (σ (Fin.last L)) ^ 2 / 2)).congr
        (ae_of_all _ fun WInit ↦ ?_)
      calc ((dims (Fin.last L).succ : ℝ) * (σ (Fin.last L)) ^ 2 / 2) *
            ‖Matrix.reluFeatureLayer (dims := dimsInit) X WInit‖ ^ 2
          = ∫ WLast, ‖(Matrix.reluFeatureLayer (dims := dimsInit) X WInit * WLast).reluMatrix‖ ^ 2
              ∂μLast :=
            (integral_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix
              (Matrix.reluFeatureLayer (dims := dimsInit) X WInit) (σ (Fin.last L))).symm
        _ = ∫ WLast, ‖g (WInit, WLast)‖ ∂μLast :=
            integral_congr_ae (ae_of_all _ fun WLast ↦
              (Real.norm_of_nonneg (sq_nonneg
                ‖(Matrix.reluFeatureLayer (dims := dimsInit) X WInit * WLast).reluMatrix‖)).symm)
    exact (hmp.integrable_comp hg_meas.aestronglyMeasurable).mpr hg_int

open scoped Matrix.Norms.Frobenius in
/-- **Exact multi-layer ReLU Frobenius second moment**:
`𝔼[‖reluFeatureLayer X W‖²] = (∏ l, (dims l.succ * (σ l)² / 2)) * ‖X‖²`. -/
theorem integral_frobenius_norm_sq_reluFeatureLayer {L n : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    ∫ W, ‖Matrix.reluFeatureLayer X W‖ ^ 2 ∂(reluHiddenChainMeasure dims σ) =
      (∏ l : Fin L, ((dims l.succ : ℝ) * (σ l) ^ 2 / 2)) * ‖X‖ ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    let dimsInit : Fin (L + 1) → ℕ := fun l ↦ dims l.castSucc
    let σInit : Fin L → ℝ := fun l ↦ σ l.castSucc
    let μInit := reluHiddenChainMeasure dimsInit σInit
    let μLast := scaledGaussianMatrix (dims (Fin.last L).castSucc)
      (dims (Fin.last L).succ) (σ (Fin.last L))
    let g : ((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
        Matrix (Fin (dims (Fin.last L).castSucc)) (Fin (dims (Fin.last L).succ)) ℝ → ℝ :=
      fun p ↦ ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2
    have hmp := measurePreserving_splitLast_pi
      (fun l : Fin (L + 1) ↦ scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l))
    have hg_meas : Measurable g :=
      Matrix.measurable_frobenius_norm_sq.comp <| Matrix.measurable_reluMatrix.comp <|
        Matrix.measurable_mul_pair.comp <|
          ((Matrix.measurable_reluFeatureLayer (dims := dimsInit) X).comp measurable_fst).prodMk
            measurable_snd
    have hg_int : Integrable g (μInit.prod μLast) :=
      (hmp.integrable_comp hg_meas.aestronglyMeasurable).mp
        (integrable_frobenius_norm_sq_reluFeatureLayer dims σ X)
    have hmap_eq : (reluHiddenChainMeasure dims σ).map
        (splitLastEquiv fun l : Fin (L + 1) ↦
          Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) = μInit.prod μLast := by
      rw [reluHiddenChainMeasure_def]; exact hmp.map_eq
    have him : ∫ p, g p ∂(μInit.prod μLast) =
        ∫ W, g (splitLastEquiv _ W) ∂(reluHiddenChainMeasure dims σ) :=
      (congrArg (fun ν ↦ ∫ p, g p ∂ν) hmap_eq.symm).trans
        (integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable)
    change ∫ W, g (splitLastEquiv _ W) ∂(reluHiddenChainMeasure dims σ) = _
    rw [← him, integral_prod g hg_int]
    have hinner : (∫ WInit, ∫ WLast, g (WInit, WLast) ∂μLast ∂μInit) =
        ((dims (Fin.last L).succ : ℝ) * (σ (Fin.last L)) ^ 2 / 2) *
          ∫ WInit, ‖Matrix.reluFeatureLayer (dims := dimsInit) X WInit‖ ^ 2 ∂μInit := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun WInit ↦
        integral_frobenius_norm_sq_reluMatrix_mul_scaledGaussianMatrix
          (Matrix.reluFeatureLayer (dims := dimsInit) X WInit) (σ (Fin.last L)))
    have hih_eq : ∫ WInit, ‖Matrix.reluFeatureLayer (dims := dimsInit) X WInit‖ ^ 2 ∂μInit =
        (∏ l : Fin L, ((dims l.castSucc.succ : ℝ) * (σ l.castSucc) ^ 2 / 2)) * ‖X‖ ^ 2 :=
      ih dimsInit σInit X
    rw [hinner, hih_eq, Fin.prod_univ_castSucc]
    ring

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of `Matrix.reluNetOutput X p.1 p.2` is integrable under the product
hidden-and-output Gaussian law. -/
theorem integrable_frobenius_norm_sq_reluNetOutput {L n dOut : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) (σOut : ℝ)
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    Integrable (fun p ↦ ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2)
      ((reluHiddenChainMeasure dims σ).prod
        (scaledGaussianMatrix (dims (Fin.last L)) dOut σOut)) := by
  have hm : Measurable
      (fun p : ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
          Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ ↦
        ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2) :=
    Matrix.measurable_frobenius_norm_sq.comp <| Matrix.measurable_mul_pair.comp <|
      ((Matrix.measurable_reluFeatureLayer X).comp measurable_fst).prodMk measurable_snd
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun W ↦
    integrable_frobenius_norm_sq_mul_scaledGaussianMatrix (Matrix.reluFeatureLayer X W) σOut, ?_⟩
  refine ((integrable_frobenius_norm_sq_reluFeatureLayer dims σ X).const_mul
    ((dOut : ℝ) * σOut ^ 2)).congr (ae_of_all _ fun W ↦ ?_)
  calc ((dOut : ℝ) * σOut ^ 2) * ‖Matrix.reluFeatureLayer X W‖ ^ 2
      = ∫ WOut, ‖Matrix.reluFeatureLayer X W * WOut‖ ^ 2
          ∂(scaledGaussianMatrix (dims (Fin.last L)) dOut σOut) :=
        (integral_frobenius_norm_sq_mul_scaledGaussianMatrix
          (Matrix.reluFeatureLayer X W) σOut).symm
    _ = ∫ WOut, ‖‖Matrix.reluNetOutput X W WOut‖ ^ 2‖
          ∂(scaledGaussianMatrix (dims (Fin.last L)) dOut σOut) :=
        integral_congr_ae (ae_of_all _ fun WOut ↦
          (Real.norm_of_nonneg (sq_nonneg ‖Matrix.reluNetOutput X W WOut‖)).symm)

open scoped Matrix.Norms.Frobenius in
/-- **Exact deep ReLU network output Frobenius second moment**:
`𝔼[‖reluNetOutput X W WOut‖²] = dOut * σOut² * (∏ l, (dims l.succ * (σ l)² / 2)) * ‖X‖²`. -/
theorem integral_frobenius_norm_sq_reluNetOutput {L n dOut : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) (σOut : ℝ)
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    ∫ p, ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2
        ∂((reluHiddenChainMeasure dims σ).prod
          (scaledGaussianMatrix (dims (Fin.last L)) dOut σOut)) =
      (dOut : ℝ) * σOut ^ 2 *
        (∏ l : Fin L, ((dims l.succ : ℝ) * (σ l) ^ 2 / 2)) * ‖X‖ ^ 2 := by
  rw [integral_prod _ (integrable_frobenius_norm_sq_reluNetOutput dims σ σOut X)]
  have hinner : (∫ W, ∫ WOut, ‖Matrix.reluNetOutput X W WOut‖ ^ 2
        ∂(scaledGaussianMatrix (dims (Fin.last L)) dOut σOut) ∂(reluHiddenChainMeasure dims σ)) =
      ((dOut : ℝ) * σOut ^ 2) *
        ∫ W, ‖Matrix.reluFeatureLayer X W‖ ^ 2 ∂(reluHiddenChainMeasure dims σ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun W ↦
      integral_frobenius_norm_sq_mul_scaledGaussianMatrix (Matrix.reluFeatureLayer X W) σOut)
  rw [hinner, integral_frobenius_norm_sq_reluFeatureLayer]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Markov deviation inequality for the squared Frobenius norm of `Matrix.reluNetOutput`. -/
theorem measureReal_frobenius_norm_sq_reluNetOutput_ge_le {L n dOut : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ) (σOut : ℝ)
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) {t : ℝ} (ht : 0 < t) :
    ((reluHiddenChainMeasure dims σ).prod
        (scaledGaussianMatrix (dims (Fin.last L)) dOut σOut)).real
        {p | t ≤ ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2} ≤
      t⁻¹ * ((dOut : ℝ) * σOut ^ 2 *
        (∏ l : Fin L, ((dims l.succ : ℝ) * (σ l) ^ 2 / 2)) * ‖X‖ ^ 2) := by
  have hm : Measurable
      (fun p : ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
          Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ ↦
        ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2) :=
    Matrix.measurable_frobenius_norm_sq.comp <| Matrix.measurable_mul_pair.comp <|
      ((Matrix.measurable_reluFeatureLayer X).comp measurable_fst).prodMk measurable_snd
  rw [← integral_frobenius_norm_sq_reluNetOutput dims σ σOut X]
  exact markov_measureReal_ge_le (fun _ ↦ sq_nonneg _)
    (integrable_frobenius_norm_sq_reluNetOutput dims σ σOut X) ht
    (measurableSet_le measurable_const hm)

end SpectralTailAndMoments

section NguyenFeatureHypothesis

/-- Input data matrix `X : Matrix (Fin n) (Fin d₀) ℝ` with row Euclidean norms in
`[cMin * √d₀, cMax * √d₀]` and unit-normalized rows pairwise separated by `δX` up to sign. -/
def HasNonDegenerateDataRows {n d₀ : ℕ} (cMin cMax δX : ℝ)
    (X : Matrix (Fin n) (Fin d₀) ℝ) : Prop :=
  (0 < cMin ∧ cMin ≤ cMax ∧ 0 < δX) ∧
    (∀ i : Fin n,
      cMin * Real.sqrt d₀ ≤ ‖WithLp.toLp 2 (X i)‖ ∧
        ‖WithLp.toLp 2 (X i)‖ ≤ cMax * Real.sqrt d₀) ∧
    ∀ i j : Fin n, i ≠ j →
      δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) -
          (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖ ∧
        δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) +
          (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖

/-- Definitional expansion of `ProbabilityTheory.HasNonDegenerateDataRows`. -/
theorem hasNonDegenerateDataRows_def {n d₀ : ℕ} (cMin cMax δX : ℝ)
    (X : Matrix (Fin n) (Fin d₀) ℝ) :
    HasNonDegenerateDataRows cMin cMax δX X =
      ((0 < cMin ∧ cMin ≤ cMax ∧ 0 < δX) ∧
        (∀ i : Fin n,
          cMin * Real.sqrt d₀ ≤ ‖WithLp.toLp 2 (X i)‖ ∧
            ‖WithLp.toLp 2 (X i)‖ ≤ cMax * Real.sqrt d₀) ∧
        ∀ i j : Fin n, i ≠ j →
          δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) -
              (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖ ∧
            δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) +
              (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖) := by rfl

@[simp, grind =]
theorem hasNonDegenerateDataRows_iff {n d₀ : ℕ} {cMin cMax δX : ℝ}
    {X : Matrix (Fin n) (Fin d₀) ℝ} :
    HasNonDegenerateDataRows cMin cMax δX X ↔
      (0 < cMin ∧ cMin ≤ cMax ∧ 0 < δX) ∧
        (∀ i : Fin n,
          cMin * Real.sqrt d₀ ≤ ‖WithLp.toLp 2 (X i)‖ ∧
            ‖WithLp.toLp 2 (X i)‖ ≤ cMax * Real.sqrt d₀) ∧
        ∀ i j : Fin n, i ≠ j →
          δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) -
              (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖ ∧
            δX ≤ ‖(‖WithLp.toLp 2 (X i)‖⁻¹ • WithLp.toLp 2 (X i)) +
              (‖WithLp.toLp 2 (X j)‖⁻¹ • WithLp.toLp 2 (X j))‖ := by rfl

/-- Non-vacuity witness on `Fin 2 × Fin 2`: the scaled identity `√2 • 1` satisfies
`HasNonDegenerateDataRows 1 1 (Real.sqrt 2) (Real.sqrt 2 • 1)`. -/
theorem exists_hasNonDegenerateDataRows_fin_two :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, HasNonDegenerateDataRows 1 1 (Real.sqrt 2) X := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • 1
  refine ⟨X₀, ?_⟩
  have hrow (i : Fin 2) : ‖WithLp.toLp 2 (X₀ i)‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (X₀ i)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;> simp [X₀, Matrix.one_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
      (hsq.trans (Real.sq_sqrt zero_le_two).symm)
  rw [hasNonDegenerateDataRows_iff]
  refine ⟨⟨zero_lt_one, le_rfl, Real.sqrt_pos.mpr two_pos⟩, fun i ↦ by simp [hrow i], ?_⟩
  intro i j hij
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsub : ‖(‖WithLp.toLp 2 (X₀ i)‖⁻¹ • WithLp.toLp 2 (X₀ i)) -
        (‖WithLp.toLp 2 (X₀ j)‖⁻¹ • WithLp.toLp 2 (X₀ j))‖ ^ 2 = 2 := by
    rw [hrow i, hrow j, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> simp_all [X₀, Matrix.one_apply] <;> norm_num
  have hadd : ‖(‖WithLp.toLp 2 (X₀ i)‖⁻¹ • WithLp.toLp 2 (X₀ i)) +
        (‖WithLp.toLp 2 (X₀ j)‖⁻¹ • WithLp.toLp 2 (X₀ j))‖ ^ 2 = 2 := by
    rw [hrow i, hrow j, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> simp_all [X₀, Matrix.one_apply] <;> norm_num
  exact ⟨(sq_le_sq₀ (Real.sqrt_nonneg 2) (norm_nonneg _)).mp
      ((Real.sq_sqrt zero_le_two).trans_le hsub.ge),
    (sq_le_sq₀ (Real.sqrt_nonneg 2) (norm_nonneg _)).mp
      ((Real.sq_sqrt zero_le_two).trans_le hadd.ge)⟩

/-- **Rectified feature minimum-singular-value hypothesis** (Quynh Nguyen, *On the Proof of Global
Convergence of Gradient Descent for Deep ReLU Networks with Linear Widths*, 2021): for `1 ≤ L`,
there exist a sample-indexed spectral constant `cAlpha : ℕ → ℝ` (`0 < cAlpha n`) and a width
threshold `WMin : ℕ → ℝ → ℕ` such that for every `1 ≤ n`, `1 ≤ d₀`, `δ ∈ (0, 1)`, data matrix
`X` satisfying `HasNonDegenerateDataRows cMin cMax δX X`, and dimension tuple `dims` with
`hd₀ : dims 0 = d₀` and `WMin n δ ≤ dims l.succ`, the terminal rectified feature matrix under
`(√(dims l.castSucc))⁻¹` Gaussian initialization has `(n - 1)`-st singular value at least
`cAlpha n * √(dims (Fin.last L))` with probability at least `1 - δ`. -/
def NguyenReluFeatureSingularValueHypothesis (L : ℕ) (cMin cMax δX : ℝ) : Prop :=
  1 ≤ L → ∃ (cAlpha : ℕ → ℝ) (WMin : ℕ → ℝ → ℕ), (∀ n, 0 < cAlpha n) ∧
    ∀ (n d₀ : ℕ), 1 ≤ n → 1 ≤ d₀ → ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (X : Matrix (Fin n) (Fin d₀) ℝ), HasNonDegenerateDataRows cMin cMax δX X →
    ∀ (dims : Fin (L + 1) → ℕ) (hd₀ : dims 0 = d₀), (∀ l : Fin L, WMin n δ ≤ dims l.succ) →
      1 - δ ≤ (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
        {W | cAlpha n * Real.sqrt (dims (Fin.last L)) ≤
          (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀)) W).singularValue (n - 1)}

/-- Definitional expansion of `ProbabilityTheory.NguyenReluFeatureSingularValueHypothesis`. -/
theorem nguyenReluFeatureSingularValueHypothesis_def (L : ℕ) (cMin cMax δX : ℝ) :
    NguyenReluFeatureSingularValueHypothesis L cMin cMax δX =
      (1 ≤ L → ∃ (cAlpha : ℕ → ℝ) (WMin : ℕ → ℝ → ℕ), (∀ n, 0 < cAlpha n) ∧
        ∀ (n d₀ : ℕ), 1 ≤ n → 1 ≤ d₀ → ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (X : Matrix (Fin n) (Fin d₀) ℝ), HasNonDegenerateDataRows cMin cMax δX X →
        ∀ (dims : Fin (L + 1) → ℕ) (hd₀ : dims 0 = d₀), (∀ l : Fin L, WMin n δ ≤ dims l.succ) →
          1 - δ ≤ (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
            {W | cAlpha n * Real.sqrt (dims (Fin.last L)) ≤
              (Matrix.reluFeatureLayer
                (X.submatrix id (finCongr hd₀)) W).singularValue (n - 1)}) := by rfl

@[simp, grind =]
theorem nguyenReluFeatureSingularValueHypothesis_iff {L : ℕ} {cMin cMax δX : ℝ} :
    NguyenReluFeatureSingularValueHypothesis L cMin cMax δX ↔
      (1 ≤ L → ∃ (cAlpha : ℕ → ℝ) (WMin : ℕ → ℝ → ℕ), (∀ n, 0 < cAlpha n) ∧
        ∀ (n d₀ : ℕ), 1 ≤ n → 1 ≤ d₀ → ∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∀ (X : Matrix (Fin n) (Fin d₀) ℝ), HasNonDegenerateDataRows cMin cMax δX X →
        ∀ (dims : Fin (L + 1) → ℕ) (hd₀ : dims 0 = d₀), (∀ l : Fin L, WMin n δ ≤ dims l.succ) →
          1 - δ ≤ (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
            {W | cAlpha n * Real.sqrt (dims (Fin.last L)) ≤
              (Matrix.reluFeatureLayer
                (X.submatrix id (finCongr hd₀)) W).singularValue (n - 1)}) := by rfl

end NguyenFeatureHypothesis

section SingleSampleUnconditional

private theorem memLp_relu_sq_gaussianReal_zero_one :
    MemLp (fun t : ℝ ↦ max 0 t ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hsq : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by simpa [sq] using h4.fun_mul h4
  have hcont : Continuous (fun t : ℝ ↦ max 0 t ^ 2) :=
    ((continuous_const (y := (0 : ℝ))).max continuous_id).pow 2
  refine hsq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht]
  · rw [max_eq_left ht, zero_pow two_ne_zero]; exact sq_nonneg t

private theorem integral_relu_sq_gaussianReal_zero_one :
    ∫ t : ℝ, max 0 t ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  let φ : ℝ → ℝ := fun t ↦ max 0 t ^ 2
  have hcont : Continuous φ := ((continuous_const (y := (0 : ℝ))).max continuous_id).pow 2
  have hf_int : Integrable φ (gaussianReal 0 1) :=
    memLp_relu_sq_gaussianReal_zero_one.integrable one_le_two
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_int : Integrable (fun t : ℝ ↦ φ (-t)) (gaussianReal 0 1) := by
    have hf_map : Integrable φ ((gaussianReal 0 1).map Neg.neg) := by rwa [hsym]
    exact hf_map.comp_measurable continuous_neg.measurable
  have hneg : ∫ t : ℝ, φ (-t) ∂gaussianReal 0 1 = ∫ t : ℝ, φ t ∂gaussianReal 0 1 := by
    calc ∫ t : ℝ, φ (-t) ∂gaussianReal 0 1
        = ∫ t : ℝ, φ t ∂((gaussianReal 0 1).map Neg.neg) :=
          (integral_map continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ t : ℝ, φ t ∂gaussianReal 0 1 := by rw [hsym]
  have htwo : 2 * ∫ t : ℝ, φ t ∂gaussianReal 0 1 = 1 := by
    calc 2 * ∫ t : ℝ, φ t ∂gaussianReal 0 1
        = (∫ t : ℝ, φ t ∂gaussianReal 0 1) + ∫ t : ℝ, φ (-t) ∂gaussianReal 0 1 := by
          rw [hneg]; ring
      _ = ∫ t : ℝ, (φ t + φ (-t)) ∂gaussianReal 0 1 := (integral_add hf_int hneg_int).symm
      _ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := integral_congr_ae (ae_of_all _ max_zero_sq_add_neg)
      _ = 1 := by simpa using integral_sq_gaussianReal 0 1
  linarith

private theorem variance_relu_sq_gaussianReal_zero_one :
    Var[fun t : ℝ ↦ max 0 t ^ 2; gaussianReal 0 1] = 5 / 4 := by
  rw [variance_eq_sub memLp_relu_sq_gaussianReal_zero_one]
  let ψ : ℝ → ℝ := fun t ↦ (max 0 t ^ 2) ^ 2
  have hcont : Continuous ψ := (((continuous_const (y := (0 : ℝ))).max continuous_id).pow 2).pow 2
  have hf4_int : Integrable ψ (gaussianReal 0 1) :=
    memLp_relu_sq_gaussianReal_zero_one.integrable_sq
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_int : Integrable (fun t : ℝ ↦ ψ (-t)) (gaussianReal 0 1) := by
    have hf_map : Integrable ψ ((gaussianReal 0 1).map Neg.neg) := by rwa [hsym]
    exact hf_map.comp_measurable continuous_neg.measurable
  have hneg : ∫ t : ℝ, ψ (-t) ∂gaussianReal 0 1 = ∫ t : ℝ, ψ t ∂gaussianReal 0 1 := by
    calc ∫ t : ℝ, ψ (-t) ∂gaussianReal 0 1
        = ∫ t : ℝ, ψ t ∂((gaussianReal 0 1).map Neg.neg) :=
          (integral_map continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ t : ℝ, ψ t ∂gaussianReal 0 1 := by rw [hsym]
  have htwo : 2 * ∫ t : ℝ, ψ t ∂gaussianReal 0 1 = 3 := by
    calc 2 * ∫ t : ℝ, ψ t ∂gaussianReal 0 1
        = (∫ t : ℝ, ψ t ∂gaussianReal 0 1) + ∫ t : ℝ, ψ (-t) ∂gaussianReal 0 1 := by
          rw [hneg]; ring
      _ = ∫ t : ℝ, (ψ t + ψ (-t)) ∂gaussianReal 0 1 := (integral_add hf4_int hneg_int).symm
      _ = ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 := integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only [ψ]
          rcases le_total 0 t with ht | ht
          · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht)]; ring
          · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht)]; ring)
      _ = 3 := by simpa using integral_sub_pow_four_gaussianReal 0 1
  have h4 : ∫ t : ℝ, (max 0 t ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 / 2 := by
    dsimp only [ψ] at htwo; linarith
  simp only [Pi.pow_apply, h4, integral_relu_sq_gaussianReal_zero_one]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- **Single-sample single-layer ReLU Chebyshev concentration**: for `1 ≤ r`, `1 ≤ k`, and any
`A : Matrix (Fin 1) (Fin r) ℝ`, under `W ~ scaledGaussianMatrix r k (Real.sqrt r)⁻¹`,
`ℙ(‖(A * W).reluMatrix‖² < (k / (4 * r)) * ‖A‖²) ≤ 32 / k`. -/
theorem measureReal_frobenius_norm_sq_reluMatrix_lt_le_scaledGaussianMatrix
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (A : Matrix (Fin 1) (Fin r) ℝ) :
    (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
        {W | ‖(A * W).reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} ≤
      32 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_cases hA : ‖A‖ = 0
  · have hempty : {W : Matrix (Fin r) (Fin k) ℝ |
        ‖(A * W).reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} = ∅ := by ext W; simp [hA]
    rw [hempty, measureReal_empty]; positivity
  · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
    let s : ℝ := (Real.sqrt r)⁻¹ * ‖A‖
    have hs_pos : 0 < s := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr_pos)) hA_pos
    have hs_sq : s ^ 2 = ‖A‖ ^ 2 / r := by
      simp only [s, mul_pow, inv_pow, Real.sq_sqrt hr_pos.le]; ring
    have hAA : ((Real.sqrt r)⁻¹ • A) * ((Real.sqrt r)⁻¹ • A)ᵀ =
        (s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Fin.mk_zero, ↓reduceIte, mul_one, hs_sq,
        Matrix.frobenius_norm_sq_eq_sum_sq A, Fin.sum_univ_one]
      have hinv : ((Real.sqrt r)⁻¹) ^ 2 = (r : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hr_pos.le]
      calc ∑ a : Fin r, (Real.sqrt r)⁻¹ * A 0 a * ((Real.sqrt r)⁻¹ * A 0 a)
          = ∑ a : Fin r, ((Real.sqrt r)⁻¹) ^ 2 * (A 0 a) ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : Fin r, (A 0 a) ^ 2) / r := by rw [← Finset.mul_sum, hinv]; ring
    have hmap_AW : (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).map (fun W ↦ A * W) =
        scaledGaussianMatrix 1 k s := by
      let Iₖ : Matrix (Fin k) (Fin k) ℝ := 1
      have hfn : ((fun W : Matrix (Fin r) (Fin k) ℝ ↦ A * W) ∘
          fun G : Matrix (Fin r) (Fin k) ℝ ↦ (Real.sqrt r)⁻¹ • G) =
          fun G ↦ ((Real.sqrt r)⁻¹ • A) * G * Iₖ + 0 := by
        funext G; simp [Iₖ, Matrix.mul_smul, Matrix.smul_mul]
      rw [scaledGaussianMatrix_def,
        Measure.map_map (measurable_mul_left_matrix (k := k) A) (measurable_smul_matrix _),
        hfn, stdGaussianMatrix_def,
        map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
          ((Real.sqrt r)⁻¹ • A) Iₖ 0]
      simp only [Iₖ, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.transpose_one, hAA,
        scaledGaussianMatrix_eq_matrixNormalMeasure]
    let μπ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
    have hmp_row : MeasurePreserving (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun j : Fin k ↦ H 0 j)
        (stdGaussianMatrix 1 k) μπ :=
      ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussianReal 0 1)
          (Equiv.uniqueProd (Fin k) (Fin 1))).comp
        (measurePreserving_entry_stdGaussianMatrix 1 k)).congr
        (measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply (i := 0) (j := j))
        (ae_of_all _ fun H ↦ by
          funext j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
    let S : (Fin k → ℝ) → ℝ := fun x ↦ ∑ j : Fin k, max 0 (x j) ^ 2
    have hS_meas : Measurable S :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_const.max (measurable_pi_apply j)).pow_const 2)
    have hS_mem : MemLp S 2 μπ :=
      memLp_finsetSum Finset.univ fun j _ ↦
        memLp_relu_sq_gaussianReal_zero_one.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j)
    have hS_mean : ∫ x, S x ∂μπ = (k : ℝ) / 2 := by
      have hterm (j : Fin k) : ∫ x : Fin k → ℝ, max 0 (x j) ^ 2 ∂μπ = 1 / 2 := by
        have hmj := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j
        have hcont : Continuous (fun t : ℝ ↦ max 0 t ^ 2) :=
          ((continuous_const (y := (0 : ℝ))).max continuous_id).pow 2
        calc ∫ x : Fin k → ℝ, max 0 (x j) ^ 2 ∂μπ
            = ∫ t : ℝ, max 0 t ^ 2 ∂(μπ.map (Function.eval j)) :=
              (integral_map hmj.measurable.aemeasurable hcont.aestronglyMeasurable).symm
          _ = 1 / 2 := by rw [hmj.map_eq, integral_relu_sq_gaussianReal_zero_one]
      calc ∫ x, S x ∂μπ
          = ∑ j : Fin k, ∫ x : Fin k → ℝ, max 0 (x j) ^ 2 ∂μπ :=
            integral_finsetSum Finset.univ (f := fun j (x : Fin k → ℝ) ↦ max 0 (x j) ^ 2) fun j _ ↦
              (memLp_relu_sq_gaussianReal_zero_one.comp_measurePreserving
                (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) j)).integrable
                one_le_two
        _ = ∑ _ : Fin k, (1 / 2 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = (k : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hS_var : Var[S; μπ] = (5 / 4 : ℝ) * k := by
      rw [show S = ∑ j : Fin k, fun x : Fin k → ℝ ↦ max 0 (x j) ^ 2 by funext x; simp [S],
        variance_sum_pi (fun _ ↦ memLp_relu_sq_gaussianReal_zero_one)]
      simp [variance_relu_sq_gaussianReal_zero_one, mul_comm]
    have hms_H : MeasurableSet
        {H : Matrix (Fin 1) (Fin k) ℝ | ‖H.reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} :=
      measurableSet_lt (Matrix.measurable_frobenius_norm_sq.comp Matrix.measurable_reluMatrix)
        measurable_const
    have hms_S : MeasurableSet {x : Fin k → ℝ | S x < (k : ℝ) / 4} :=
      measurableSet_lt hS_meas measurable_const
    have hpre_S : ((fun G : Matrix (Fin 1) (Fin k) ℝ ↦ s • G) ⁻¹'
          {H : Matrix (Fin 1) (Fin k) ℝ | ‖H.reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2}) =
        (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun j : Fin k ↦ H 0 j) ⁻¹'
          {x : Fin k → ℝ | S x < (k : ℝ) / 4} := by
      ext G
      change ‖(s • G).reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2 ↔
        ∑ j : Fin k, max 0 (G 0 j) ^ 2 < (k : ℝ) / 4
      rw [Matrix.reluMatrix_smul_of_nonneg hs_pos.le, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs_pos.le, mul_pow, hs_sq,
        Matrix.frobenius_norm_sq_eq_sum_sq G.reluMatrix, Fin.sum_univ_one]
      have hrow_eq : (∑ j : Fin k, (G.reluMatrix 0 j) ^ 2) = ∑ j : Fin k, max 0 (G 0 j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.reluMatrix_apply]
      rw [hrow_eq, show ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2 = (‖A‖ ^ 2 / r) * ((k : ℝ) / 4) by ring]
      have hc_pos : 0 < ‖A‖ ^ 2 / r := div_pos (sq_pos_of_pos hA_pos) hr_pos
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hc_pos.le, fun h ↦ mul_lt_mul_of_pos_left h hc_pos⟩
    have hpull : (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
          {W | ‖(A * W).reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} =
        μπ.real {x | S x < (k : ℝ) / 4} := by
      have h1 : (scaledGaussianMatrix r k (Real.sqrt r)⁻¹).real
            {W | ‖(A * W).reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} =
          (scaledGaussianMatrix 1 k s).real
            {H | ‖H.reluMatrix‖ ^ 2 < ((k : ℝ) / (4 * r)) * ‖A‖ ^ 2} := by
        rw [← hmap_AW, Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_mul_left_matrix (k := k) A) hms_H]
        rfl
      rw [h1, scaledGaussianMatrix_def, Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_smul_matrix s) hms_H, ← hmp_row.map_eq,
        Measure.map_apply hmp_row.measurable hms_S, hpre_S]
    rw [hpull]
    have hsub : {x : Fin k → ℝ | S x < (k : ℝ) / 4} ⊆
        {x : Fin k → ℝ | ((k : ℝ) / 4) ^ 2 ≤ (S x - ∫ y, S y ∂μπ) ^ 2} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, hS_mean] at hx ⊢
      nlinarith
    refine (measureReal_mono hsub).trans ?_
    refine (chebyshev_measureReal_sq_ge_le hS_mem hS_meas (by positivity)).trans ?_
    rw [hS_var]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    rw [show (((k : ℝ) / 4) ^ 2)⁻¹ * (5 / 4 * (k : ℝ)) = 20 / (k : ℝ) by
      field_simp [hk_ne]; ring]
    exact div_le_div_of_nonneg_right (by norm_num) hk_pos.le

open scoped Matrix.Norms.Frobenius in
/-- **Multi-layer single-sample ReLU Frobenius lower-tail union bound**: if `1 ≤ dims i` for all
`i : Fin (L + 1)`, then under `(√(dims l.castSucc))⁻¹` Gaussian initialization,
`ℙ(‖reluFeatureLayer X W‖² < (dims (Fin.last L) / dims 0) * (1 / 4) ^ L * ‖X‖²) ≤
  ∑ l, 32 / dims l.succ`. -/
theorem measureReal_frobenius_norm_sq_reluFeatureLayer_lt_le_sum {L : ℕ}
    (dims : Fin (L + 1) → ℕ) (hdims : ∀ i : Fin (L + 1), 1 ≤ dims i)
    (X : Matrix (Fin 1) (Fin (dims 0)) ℝ) :
    (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
        {W | ‖Matrix.reluFeatureLayer X W‖ ^ 2 <
          ((dims (Fin.last L) : ℝ) / dims 0) * (1 / 4 : ℝ) ^ L * ‖X‖ ^ 2} ≤
      ∑ l : Fin L, 32 / (dims l.succ : ℝ) := by
  induction L with
  | zero =>
    have hd0 : (dims 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdims 0; omega)
    have hempty : {W : (l : Fin 0) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
        ‖Matrix.reluFeatureLayer X W‖ ^ 2 <
          ((dims (Fin.last 0) : ℝ) / dims 0) * (1 / 4 : ℝ) ^ 0 * ‖X‖ ^ 2} = ∅ := by
      ext W; simp [Fin.last, div_self hd0]
    rw [hempty, measureReal_empty]; simp
  | succ L ih =>
    let dimsInit : Fin (L + 1) → ℕ := fun l ↦ dims l.castSucc
    let σInit : Fin L → ℝ := fun l ↦ (Real.sqrt (dimsInit l.castSucc))⁻¹
    let μInit := reluHiddenChainMeasure dimsInit σInit
    let r := dims (Fin.last L).castSucc
    let k := dims (Fin.last (L + 1))
    let μLast := scaledGaussianMatrix r k (Real.sqrt r)⁻¹
    have hr : 1 ≤ r := hdims (Fin.last L).castSucc
    have hk : 1 ≤ k := hdims (Fin.last (L + 1))
    have hmp := measurePreserving_splitLast_pi (fun l : Fin (L + 1) ↦
      scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (Real.sqrt (dims l.castSucc))⁻¹)
    let BInit : Set
        ((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) :=
      {WInit | ‖Matrix.reluFeatureLayer (dims := dimsInit) X WInit‖ ^ 2 <
        ((r : ℝ) / dims 0) * (1 / 4 : ℝ) ^ L * ‖X‖ ^ 2}
    let SStep : Set
        (((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
          Matrix (Fin r) (Fin k) ℝ) :=
      {p | ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2 <
        ((k : ℝ) / (4 * r)) * ‖Matrix.reluFeatureLayer (dims := dimsInit) X p.1‖ ^ 2}
    let BAll : Set
        (((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
          Matrix (Fin r) (Fin k) ℝ) :=
      {p | ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2 <
        ((k : ℝ) / dims 0) * (1 / 4 : ℝ) ^ (L + 1) * ‖X‖ ^ 2}
    have hstep_norm_meas : Measurable
        (fun p : ((l : Fin L) → Matrix (Fin (dimsInit l.castSucc)) (Fin (dimsInit l.succ)) ℝ) ×
            Matrix (Fin r) (Fin k) ℝ ↦
          ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2) :=
      Matrix.measurable_frobenius_norm_sq.comp <| Matrix.measurable_reluMatrix.comp <|
        Matrix.measurable_mul_pair.comp <|
          ((Matrix.measurable_reluFeatureLayer (dims := dimsInit) X).comp measurable_fst).prodMk
            measurable_snd
    have hBAll_meas : MeasurableSet BAll := measurableSet_lt hstep_norm_meas measurable_const
    have hSStep_meas : MeasurableSet SStep := measurableSet_lt hstep_norm_meas <|
      measurable_const.mul <| Matrix.measurable_frobenius_norm_sq.comp <|
        (Matrix.measurable_reluFeatureLayer (dims := dimsInit) X).comp measurable_fst
    have hsub : BAll ⊆ (BInit ×ˢ Set.univ) ∪ SStep := by
      intro p hp
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hnot
      rcases hnot with ⟨hp1, hp2⟩
      simp only [BInit, SStep, BAll, Set.mem_ofPred_eq, not_lt] at hp1 hp2 hp
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hcomb : ((k : ℝ) / dims 0) * (1 / 4 : ℝ) ^ (L + 1) * ‖X‖ ^ 2 ≤
          ‖(Matrix.reluFeatureLayer (dims := dimsInit) X p.1 * p.2).reluMatrix‖ ^ 2 := by
        rw [show ((k : ℝ) / dims 0) * (1 / 4 : ℝ) ^ (L + 1) * ‖X‖ ^ 2 =
            ((k : ℝ) / (4 * r)) * (((r : ℝ) / dims 0) * (1 / 4 : ℝ) ^ L * ‖X‖ ^ 2) by
          field_simp [hr_pos.ne']; ring]
        exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans hp2
      linarith
    have hmap_eq : (reluHiddenChainMeasure dims
        (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).map
          (splitLastEquiv fun l : Fin (L + 1) ↦
            Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) = μInit.prod μLast := by
      rw [reluHiddenChainMeasure_def]; exact hmp.map_eq
    have hpull : (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
          {W | ‖Matrix.reluFeatureLayer X W‖ ^ 2 <
            ((dims (Fin.last (L + 1)) : ℝ) / dims 0) * (1 / 4 : ℝ) ^ (L + 1) * ‖X‖ ^ 2} =
        (μInit.prod μLast).real BAll := by
      rw [← hmap_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hmp.measurable hBAll_meas]
      rfl
    have hprod_SStep : (μInit.prod μLast).real SStep ≤ 32 / (k : ℝ) := by
      have hle_enn : (μInit.prod μLast) SStep ≤ ENNReal.ofReal (32 / (k : ℝ)) := by
        rw [Measure.prod_apply hSStep_meas]
        refine (lintegral_mono fun WInit ↦ ?_).trans
          (by rw [lintegral_const, measure_univ, mul_one])
        rw [← ENNReal.ofReal_toReal (measure_ne_top μLast _), ← Measure.real_def]
        exact ENNReal.ofReal_le_ofReal
          (measureReal_frobenius_norm_sq_reluMatrix_lt_le_scaledGaussianMatrix hr hk
            (Matrix.reluFeatureLayer (dims := dimsInit) X WInit))
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [hpull, Fin.sum_univ_castSucc]
    refine (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans ?_
    rw [show (μInit.prod μLast).real (BInit ×ˢ Set.univ) = μInit.real BInit by
      simp [Measure.real_def, Measure.prod_prod]]
    exact add_le_add (ih dimsInit (fun i ↦ hdims i.castSucc) X) hprod_SStep

open scoped Matrix.Norms.Frobenius in
/-- **Single-sample quantitative singular-value tail bound**: for `1 ≤ d₀`, `0 < δ`,
`X : Matrix (Fin 1) (Fin d₀) ℝ`, `hd₀_eq : dims 0 = d₀`, and
`Nat.ceil (32 * L / δ) + 1 ≤ dims l.succ`, the single singular value
`(reluFeatureLayer (X.submatrix id (finCongr hd₀_eq)) W).singularValue 0` falls below
`‖X‖ * 2 ^ (-L) * √(dims (Fin.last L) / d₀)` with probability at most `δ`. -/
theorem measureReal_singularValue_zero_reluFeatureLayer_lt_le {L d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    {δ : ℝ} (hδ : 0 < δ) (X : Matrix (Fin 1) (Fin d₀) ℝ)
    {dims : Fin (L + 1) → ℕ} (hd₀_eq : dims 0 = d₀)
    (hWMin : ∀ l : Fin L, Nat.ceil (32 * (L : ℝ) / δ) + 1 ≤ dims l.succ) :
    (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
        {W | (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀_eq)) W).singularValue 0 <
          ‖X‖ * (2 : ℝ) ^ (-(L : ℝ)) * Real.sqrt ((dims (Fin.last L) : ℝ) / d₀)} ≤ δ := by
  let X₀ : Matrix (Fin 1) (Fin (dims 0)) ℝ := X.submatrix id (finCongr hd₀_eq)
  have hX₀_norm : ‖X₀‖ = ‖X‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.frobenius_norm_sq_eq_sum_sq,
      Fin.sum_univ_one, Fin.sum_univ_one]
    exact Fintype.sum_equiv (finCongr hd₀_eq) _ _ fun _ ↦ rfl
  have hdims : ∀ i : Fin (L + 1), 1 ≤ dims i :=
    fun i ↦ Fin.cases (by omega) (fun l ↦ by have := hWMin l; omega) i
  have hpow : ((2 : ℝ) ^ (-(L : ℝ))) ^ 2 = (1 / 4 : ℝ) ^ L := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm L 2, pow_mul,
      ← inv_pow]
    norm_num
  have hd0_pos : (0 : ℝ) < dims 0 := by rw [hd₀_eq]; exact Nat.cast_pos.mpr hd₀
  have hsub : {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
        (Matrix.reluFeatureLayer X₀ W).singularValue 0 <
          ‖X‖ * (2 : ℝ) ^ (-(L : ℝ)) * Real.sqrt ((dims (Fin.last L) : ℝ) / d₀)} ⊆
      {W | ‖Matrix.reluFeatureLayer X₀ W‖ ^ 2 <
        ((dims (Fin.last L) : ℝ) / dims 0) * (1 / 4 : ℝ) ^ L * ‖X₀‖ ^ 2} := by
    intro W hW
    simp only [Set.mem_ofPred_eq, Matrix.singularValue_zero_fin_one_row] at hW ⊢
    refine (pow_lt_pow_left₀ hW (norm_nonneg _) two_ne_zero).trans_eq ?_
    rw [mul_pow, mul_pow, hpow, Real.sq_sqrt (by positivity), hX₀_norm, hd₀_eq]
    ring
  refine (measureReal_mono hsub).trans <|
    (measureReal_frobenius_norm_sq_reluFeatureLayer_lt_le_sum dims hdims X₀).trans ?_
  by_cases hL : L = 0
  · subst hL; simp [hδ.le]
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hterm (l : Fin L) : 32 / (dims l.succ : ℝ) ≤ δ / L := by
      have hceil : 32 * (L : ℝ) / δ ≤ (dims l.succ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (hWMin l))
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hdims l.succ)) hL_pos]
      have hmul := (div_le_iff₀ hδ).mp hceil
      linarith
    calc ∑ l : Fin L, 32 / (dims l.succ : ℝ)
        ≤ ∑ _ : Fin L, δ / (L : ℝ) := Finset.sum_le_sum fun l _ ↦ hterm l
      _ = δ := by simp [mul_div_cancel₀ _ hL_pos.ne']

/-- **Unconditional single-sample (`n = 1`) rectified feature singular-value concentration**: for
every `L : ℕ` and `(cMin, cMax, δX)`, there exist `cAlpha > 0` and `WMin : ℝ → ℕ` such that for
all `1 ≤ d₀`, `δ ∈ (0, 1)`, single-sample `X : Matrix (Fin 1) (Fin d₀) ℝ` satisfying
`HasNonDegenerateDataRows cMin cMax δX X`, and `dims` with `hd₀ : dims 0 = d₀` and
`WMin δ ≤ dims l.succ`, the feature singular value is at least `cAlpha * √(dims (Fin.last L))`
with probability at least `1 - δ`. -/
theorem nguyenReluFeatureSingularValue_one (L : ℕ) (cMin cMax δX : ℝ) :
    ∃ (cAlpha : ℝ) (WMin : ℝ → ℕ), 0 < cAlpha ∧
      ∀ (d₀ : ℕ), 1 ≤ d₀ →
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (X : Matrix (Fin 1) (Fin d₀) ℝ), HasNonDegenerateDataRows cMin cMax δX X →
      ∀ (dims : Fin (L + 1) → ℕ) (hd₀ : dims 0 = d₀),
        (∀ l : Fin L, WMin δ ≤ dims l.succ) →
        1 - δ ≤
          (reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
            {W | cAlpha * Real.sqrt (dims (Fin.last L)) ≤
              (Matrix.reluFeatureLayer (X.submatrix id (finCongr hd₀)) W).singularValue 0} := by
  by_cases hc : 0 < cMin
  · refine ⟨cMin * (2 : ℝ) ^ (-(L : ℝ)), fun δ ↦ Nat.ceil (32 * (L : ℝ) / δ) + 1,
      mul_pos hc (Real.rpow_pos_of_pos two_pos _), ?_⟩
    intro d₀ hd₀ δ hδ0 _ X hX dims hd₀_eq hWMin
    open scoped Matrix.Norms.Frobenius in
    have hX_norm : cMin * Real.sqrt d₀ ≤ ‖X‖ := by
      have h0 := (hasNonDegenerateDataRows_iff.mp hX).2.1 0 |>.1
      have heq : ‖WithLp.toLp 2 (X 0)‖ = ‖X‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]; simp
      rwa [heq] at h0
    let μ := reluHiddenChainMeasure dims (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)
    let thr := cMin * (2 : ℝ) ^ (-(L : ℝ)) * Real.sqrt (dims (Fin.last L))
    let thrX := ‖X‖ * (2 : ℝ) ^ (-(L : ℝ)) * Real.sqrt ((dims (Fin.last L) : ℝ) / d₀)
    have hthr_le : thr ≤ thrX := by
      dsimp only [thr, thrX]
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      have hd0_pos : (0 : ℝ) < Real.sqrt d₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd₀)
      calc cMin * (2 : ℝ) ^ (-(L : ℝ)) * Real.sqrt (dims (Fin.last L))
          = (cMin * Real.sqrt d₀) * (2 : ℝ) ^ (-(L : ℝ)) *
              (Real.sqrt (dims (Fin.last L)) / Real.sqrt d₀) := by
            field_simp [hd0_pos.ne']
        _ ≤ ‖X‖ * (2 : ℝ) ^ (-(L : ℝ)) *
              (Real.sqrt (dims (Fin.last L)) / Real.sqrt d₀) := by gcongr
    let X₀ := X.submatrix id (finCongr hd₀_eq)
    have hgood_meas : MeasurableSet
        {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
          thr ≤ (Matrix.reluFeatureLayer X₀ W).singularValue 0} :=
      measurableSet_le measurable_const
        ((Matrix.measurable_singularValue 0).comp (Matrix.measurable_reluFeatureLayer X₀))
    have hsub : {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
          (Matrix.reluFeatureLayer X₀ W).singularValue 0 < thr} ⊆
        {W | (Matrix.reluFeatureLayer X₀ W).singularValue 0 < thrX} :=
      fun _ hW ↦ lt_of_lt_of_le hW hthr_le
    have htail : μ.real {W | (Matrix.reluFeatureLayer X₀ W).singularValue 0 < thr} ≤ δ :=
      (measureReal_mono hsub).trans
        (measureReal_singularValue_zero_reluFeatureLayer_lt_le hd₀ hδ0 X hd₀_eq hWMin)
    have hcompl : ({W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
          thr ≤ (Matrix.reluFeatureLayer X₀ W).singularValue 0})ᶜ =
        {W | (Matrix.reluFeatureLayer X₀ W).singularValue 0 < thr} := by ext W; simp [not_le]
    have hsum := measureReal_add_measureReal_compl (μ := μ) hgood_meas
    rw [hcompl] at hsum
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real_def]
    rw [huniv] at hsum
    linarith
  · refine ⟨1, fun _ ↦ 1, zero_lt_one,
      fun _ _ _ _ _ _ hX ↦ False.elim (hc (hasNonDegenerateDataRows_iff.mp hX).1.1)⟩

end SingleSampleUnconditional

end ProbabilityTheory
