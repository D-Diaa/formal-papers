module

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted and Threshold-Masked Discrete $\ell^2$ Grid Norms and Relative Errors

Foundational API for spatially weighted discrete $\ell^2$ norms `NumericalAnalysis.weightedL2Norm`,
threshold-masked discrete $\ell^2$ norms `NumericalAnalysis.maskedL2Norm`, and relative error
metrics `NumericalAnalysis.relativeWeightedL2Error` and `NumericalAnalysis.relativeMaskedL2Error`
on finite grids `Fin I → ℝ`, together with bridges to `NumericalAnalysis.l2GridNorm` and
`NumericalAnalysis.relativeL2Error`, norm/seminorm properties, monotonicity and strict separation
bounds, and a 3-cell non-vacuity witness.

## Main declarations

* **Core functionals and bridges**: `NumericalAnalysis.weightedL2Norm`,
  `NumericalAnalysis.maskedL2Norm`, `NumericalAnalysis.weightedL2Norm_def`,
  `NumericalAnalysis.maskedL2Norm_def`, `NumericalAnalysis.maskedL2Norm_eq_sqrt_sum_filter`,
  `NumericalAnalysis.maskedL2Norm_eq_weightedL2Norm_indicator`,
  `NumericalAnalysis.maskedL2Norm_eq_weightedL2Norm_weights`,
  `NumericalAnalysis.weightedL2Norm_eq_l2GridNorm`, `NumericalAnalysis.maskedL2Norm_eq_l2GridNorm`.
* **Norm and masked-norm properties**: `weightedL2Norm_{nonneg,sq,zero,neg,sub_comm,smul,const_mul,
  add_le,eq_zero_iff,pos_iff,uniform,le_of_sq_le}`, `abs_weightedL2Norm_sub_le`,
  `maskedL2Norm_{nonneg,sq,zero,neg,sub_comm,smul,const_mul,add_le,eq_zero_iff,pos_iff,uniform,
  le_weightedL2Norm,lt_weightedL2Norm,eq_weightedL2Norm_of_lt,eq_zero_of_le,mono,le_of_sq_le}`,
  and `abs_maskedL2Norm_sub_le`.
* **Relative errors and witness**: `NumericalAnalysis.relativeWeightedL2Error`,
  `NumericalAnalysis.relativeMaskedL2Error`, `relativeWeightedL2Error_{def,nonneg,self,zero_left,
  eq_zero_iff,pos_iff,smul,const_mul,eq_relativeL2Error,uniform,triangle_le}`,
  `relativeMaskedL2Error_{def,nonneg,self,zero_left,eq_zero_iff,pos_iff,smul,const_mul,
  eq_relativeL2Error,eq_relativeWeightedL2Error_of_lt}`, and
  `NumericalAnalysis.exists_weightedL2_maskedL2_strict_lt_witness`.
-/

public section

namespace NumericalAnalysis

section DefinitionsAndBridges

/-- Weighted discrete $\ell^2$ norm `√(∑ i, (f i) ^ 2 * w i)` of a real-valued grid profile
`f : Fin I → ℝ` with grid weights `w : Fin I → ℝ`. -/
@[expose]
noncomputable def weightedL2Norm {I : ℕ} (w f : Fin I → ℝ) : ℝ :=
  Real.sqrt (∑ i, (f i) ^ 2 * w i)

/-- Threshold-masked discrete $\ell^2$ norm `√(∑_{i : mask i < thresh} (f i) ^ 2 * w i)`
restricting the weighted $\ell^2$ sum to grid cells where `mask i < thresh`. -/
@[expose]
noncomputable def maskedL2Norm {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) : ℝ :=
  Real.sqrt (∑ i, if mask i < thresh then (f i) ^ 2 * w i else 0)

theorem weightedL2Norm_def {I : ℕ} (w f : Fin I → ℝ) :
    weightedL2Norm w f = Real.sqrt (∑ i, (f i) ^ 2 * w i) := rfl

theorem maskedL2Norm_def {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f =
      Real.sqrt (∑ i, if mask i < thresh then (f i) ^ 2 * w i else 0) := rfl

theorem maskedL2Norm_eq_sqrt_sum_filter {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ mask i < thresh), (f i) ^ 2 * w i) := by
  rw [maskedL2Norm_def, Finset.sum_filter]

theorem maskedL2Norm_eq_weightedL2Norm_indicator {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f =
      weightedL2Norm w (fun i ↦ if mask i < thresh then f i else 0) := by
  rw [maskedL2Norm_def, weightedL2Norm_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

theorem maskedL2Norm_eq_weightedL2Norm_weights {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f =
      weightedL2Norm (fun i ↦ if mask i < thresh then w i else 0) f := by
  rw [maskedL2Norm_def, weightedL2Norm_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- Exact bridge between `weightedL2Norm` and `l2GridNorm` under nonnegative weights `0 ≤ w i`. -/
theorem weightedL2Norm_eq_l2GridNorm {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Fin I → ℝ) :
    weightedL2Norm w f = l2GridNorm (fun i ↦ Real.sqrt (w i) * f i) := by
  rw [weightedL2Norm_def, l2GridNorm_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hw i), mul_comm]

/-- Exact bridge between `maskedL2Norm` and `l2GridNorm` under nonnegative weights `0 ≤ w i`. -/
theorem maskedL2Norm_eq_l2GridNorm {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f =
      l2GridNorm (fun i ↦ if mask i < thresh then Real.sqrt (w i) * f i else 0) := by
  rw [maskedL2Norm_eq_weightedL2Norm_indicator, weightedL2Norm_eq_l2GridNorm hw]
  congr 1; ext i; split_ifs <;> simp

end DefinitionsAndBridges

section WeightedL2NormProperties

theorem weightedL2Norm_nonneg {I : ℕ} (w f : Fin I → ℝ) : 0 ≤ weightedL2Norm w f :=
  Real.sqrt_nonneg _

theorem weightedL2Norm_sq {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Fin I → ℝ) :
    weightedL2Norm w f ^ 2 = ∑ i, (f i) ^ 2 * w i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hw i))

@[simp, grind =]
theorem weightedL2Norm_zero {I : ℕ} (w : Fin I → ℝ) :
    weightedL2Norm w (0 : Fin I → ℝ) = 0 := by simp [weightedL2Norm_def]

@[simp, grind =]
theorem weightedL2Norm_neg {I : ℕ} (w f : Fin I → ℝ) :
    weightedL2Norm w (-f) = weightedL2Norm w f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

theorem weightedL2Norm_sub_comm {I : ℕ} (w f g : Fin I → ℝ) :
    weightedL2Norm w (f - g) = weightedL2Norm w (g - f) := by
  rw [← weightedL2Norm_neg w (f - g), neg_sub]

@[simp, grind =]
theorem weightedL2Norm_smul {I : ℕ} (c : ℝ) (w f : Fin I → ℝ) :
    weightedL2Norm w (c • f) = |c| * weightedL2Norm w f := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  have hsum : ∑ i : Fin I, ((c • f) i) ^ 2 * w i = c ^ 2 * ∑ i : Fin I, (f i) ^ 2 * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem weightedL2Norm_const_mul {I : ℕ} (c : ℝ) (w f : Fin I → ℝ) :
    weightedL2Norm w (fun i ↦ c * f i) = |c| * weightedL2Norm w f :=
  weightedL2Norm_smul c w f

/-- Triangle inequality (subadditivity) for `weightedL2Norm` under nonnegative weights. -/
theorem weightedL2Norm_add_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f g : Fin I → ℝ) :
    weightedL2Norm w (f + g) ≤ weightedL2Norm w f + weightedL2Norm w g := by
  rw [weightedL2Norm_eq_l2GridNorm hw, weightedL2Norm_eq_l2GridNorm hw,
    weightedL2Norm_eq_l2GridNorm hw]
  have hsum : (fun i ↦ Real.sqrt (w i) * (f + g) i) =
      (fun i ↦ Real.sqrt (w i) * f i) + (fun i ↦ Real.sqrt (w i) * g i) := by
    ext i; simp [mul_add]
  rw [hsum]; exact l2GridNorm_add_le _ _

/-- Reverse triangle inequality for `weightedL2Norm` under nonnegative weights. -/
theorem abs_weightedL2Norm_sub_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f g : Fin I → ℝ) :
    |weightedL2Norm w f - weightedL2Norm w g| ≤ weightedL2Norm w (f - g) := by
  rw [weightedL2Norm_eq_l2GridNorm hw, weightedL2Norm_eq_l2GridNorm hw,
    weightedL2Norm_eq_l2GridNorm hw]
  have hsub : (fun i ↦ Real.sqrt (w i) * (f - g) i) =
      (fun i ↦ Real.sqrt (w i) * f i) - (fun i ↦ Real.sqrt (w i) * g i) := by
    ext i; simp [mul_sub]
  rw [hsub]; exact abs_l2GridNorm_sub_le _ _

/-- Definiteness of `weightedL2Norm` under strictly positive weights `0 < w i`. -/
theorem weightedL2Norm_eq_zero_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    (f : Fin I → ℝ) : weightedL2Norm w f = 0 ↔ f = 0 := by
  rw [weightedL2Norm_eq_l2GridNorm (fun i ↦ (hw i).le), l2GridNorm_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left
    (Real.sqrt_pos.mpr (hw i)).ne', fun h ↦ by subst h; ext i; simp⟩

theorem weightedL2Norm_pos_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    (f : Fin I → ℝ) : 0 < weightedL2Norm w f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hf ↦ hne ((weightedL2Norm_eq_zero_iff hw f).mpr hf).symm,
    fun hne ↦ ⟨weightedL2Norm_nonneg w f,
      fun h0 ↦ hne ((weightedL2Norm_eq_zero_iff hw f).mp h0.symm)⟩⟩

/-- Uniform-grid scaling identity: `weightedL2Norm (fun _ ↦ h) f = √h * l2GridNorm f`. -/
theorem weightedL2Norm_uniform {I : ℕ} (h : ℝ) (f : Fin I → ℝ) :
    weightedL2Norm (fun _ ↦ h) f = Real.sqrt h * l2GridNorm f := by
  rw [weightedL2Norm_def, l2GridNorm_def, ← Finset.sum_mul,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]

theorem weightedL2Norm_le_of_sq_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f g : Fin I → ℝ} (hfg : ∀ i, (f i) ^ 2 ≤ (g i) ^ 2) :
    weightedL2Norm w f ≤ weightedL2Norm w g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hfg i) (hw i))

end WeightedL2NormProperties

section MaskedL2NormProperties

theorem maskedL2Norm_nonneg {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    0 ≤ maskedL2Norm w mask thresh f := Real.sqrt_nonneg _

theorem maskedL2Norm_sq {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f ^ 2 =
      ∑ i, if mask i < thresh then (f i) ^ 2 * w i else 0 := by
  rw [maskedL2Norm_def]
  refine Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs; exacts [mul_nonneg (sq_nonneg _) (hw i), le_rfl]

@[simp, grind =]
theorem maskedL2Norm_zero {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) :
    maskedL2Norm w mask thresh (0 : Fin I → ℝ) = 0 := by simp [maskedL2Norm_def]

@[simp, grind =]
theorem maskedL2Norm_neg {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh (-f) = maskedL2Norm w mask thresh f := by
  rw [maskedL2Norm_eq_weightedL2Norm_weights, weightedL2Norm_neg,
    ← maskedL2Norm_eq_weightedL2Norm_weights]

theorem maskedL2Norm_sub_comm {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ) (f g : Fin I → ℝ) :
    maskedL2Norm w mask thresh (f - g) = maskedL2Norm w mask thresh (g - f) := by
  rw [← maskedL2Norm_neg w mask thresh (f - g), neg_sub]

@[simp, grind =]
theorem maskedL2Norm_smul {I : ℕ} (c : ℝ) (w mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh (c • f) = |c| * maskedL2Norm w mask thresh f := by
  rw [maskedL2Norm_eq_weightedL2Norm_weights, weightedL2Norm_smul,
    ← maskedL2Norm_eq_weightedL2Norm_weights]

theorem maskedL2Norm_const_mul {I : ℕ} (c : ℝ) (w mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh (fun i ↦ c * f i) = |c| * maskedL2Norm w mask thresh f :=
  maskedL2Norm_smul c w mask thresh f

/-- Triangle inequality (subadditivity) for `maskedL2Norm` under nonnegative weights. -/
theorem maskedL2Norm_add_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f g : Fin I → ℝ) :
    maskedL2Norm w mask thresh (f + g) ≤
      maskedL2Norm w mask thresh f + maskedL2Norm w mask thresh g := by
  have hw' : ∀ i, 0 ≤ (if mask i < thresh then w i else 0) := fun i ↦ by
    split_ifs; exacts [hw i, le_rfl]
  rw [maskedL2Norm_eq_weightedL2Norm_weights, maskedL2Norm_eq_weightedL2Norm_weights,
    maskedL2Norm_eq_weightedL2Norm_weights]
  exact weightedL2Norm_add_le hw' f g

/-- Reverse triangle inequality for `maskedL2Norm` under nonnegative weights. -/
theorem abs_maskedL2Norm_sub_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f g : Fin I → ℝ) :
    |maskedL2Norm w mask thresh f - maskedL2Norm w mask thresh g| ≤
      maskedL2Norm w mask thresh (f - g) := by
  have hw' : ∀ i, 0 ≤ (if mask i < thresh then w i else 0) := fun i ↦ by
    split_ifs; exacts [hw i, le_rfl]
  rw [maskedL2Norm_eq_weightedL2Norm_weights, maskedL2Norm_eq_weightedL2Norm_weights,
    maskedL2Norm_eq_weightedL2Norm_weights]
  exact abs_weightedL2Norm_sub_le hw' f g

/-- Vanishing characterization for `maskedL2Norm` under strictly positive weights `0 < w i`. -/
theorem maskedL2Norm_eq_zero_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f = 0 ↔ ∀ i, mask i < thresh → f i = 0 := by
  rw [maskedL2Norm_eq_weightedL2Norm_indicator, weightedL2Norm_eq_zero_iff hw]
  refine ⟨fun h i hi ↦ by simpa [hi] using congrFun h i,
    fun h ↦ funext fun i ↦ by split_ifs with hi; exacts [h i hi, rfl]⟩

theorem maskedL2Norm_pos_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    0 < maskedL2Norm w mask thresh f ↔ ∃ i, mask i < thresh ∧ f i ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨i, hi, hfi⟩ ↦ ⟨maskedL2Norm_nonneg w mask thresh f,
    fun h0 ↦ hfi ((maskedL2Norm_eq_zero_iff hw mask thresh f).mp h0.symm i hi)⟩⟩
  by_contra h; push Not at h
  exact hne ((maskedL2Norm_eq_zero_iff hw mask thresh f).mpr h).symm

theorem maskedL2Norm_uniform {I : ℕ} (h : ℝ) (mask : Fin I → ℝ) (thresh : ℝ)
    (f : Fin I → ℝ) :
    maskedL2Norm (fun _ ↦ h) mask thresh f =
      Real.sqrt h * l2GridNorm (fun i ↦ if mask i < thresh then f i else 0) := by
  rw [maskedL2Norm_eq_weightedL2Norm_indicator, weightedL2Norm_uniform]

/-- Domination: `maskedL2Norm` never exceeds `weightedL2Norm` under nonnegative weights. -/
theorem maskedL2Norm_le_weightedL2Norm {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f ≤ weightedL2Norm w f := by
  rw [maskedL2Norm_def, weightedL2Norm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs; exacts [le_rfl, mul_nonneg (sq_nonneg _) (hw i)]

/-- Strict separation `maskedL2Norm w mask thresh f < weightedL2Norm w f` whenever `0 < w i`
and at least one super-threshold cell (`thresh ≤ mask j`) has `f j ≠ 0`. -/
theorem maskedL2Norm_lt_weightedL2Norm {I : ℕ} {w mask : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    (thresh : ℝ) {f : Fin I → ℝ} {j : Fin I} (hj : thresh ≤ mask j) (hfj : f j ≠ 0) :
    maskedL2Norm w mask thresh f < weightedL2Norm w f := by
  refine lt_of_pow_lt_pow_left₀ 2 (weightedL2Norm_nonneg w f) ?_
  rw [maskedL2Norm_sq (fun i ↦ (hw i).le), weightedL2Norm_sq (fun i ↦ (hw i).le)]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · split_ifs; exacts [le_rfl, mul_nonneg (sq_nonneg _) (hw i).le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hj)]
    exact mul_pos (sq_pos_of_ne_zero hfj) (hw j)

theorem maskedL2Norm_eq_weightedL2Norm_of_lt {I : ℕ} (w mask : Fin I → ℝ) {thresh : ℝ}
    (hmask : ∀ i, mask i < thresh) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f = weightedL2Norm w f := by
  rw [maskedL2Norm_def, weightedL2Norm_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [hmask i]

theorem maskedL2Norm_eq_zero_of_le {I : ℕ} (w mask : Fin I → ℝ) {thresh : ℝ}
    (hmask : ∀ i, thresh ≤ mask i) (f : Fin I → ℝ) :
    maskedL2Norm w mask thresh f = 0 := by
  rw [maskedL2Norm_def, Finset.sum_eq_zero fun i _ ↦ by simp [not_lt_of_ge (hmask i)],
    Real.sqrt_zero]

/-- Monotonicity of `maskedL2Norm` with respect to the threshold under nonnegative weights. -/
theorem maskedL2Norm_mono {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (f : Fin I → ℝ) :
    maskedL2Norm w mask t₁ f ≤ maskedL2Norm w mask t₂ f := by
  rw [maskedL2Norm_def, maskedL2Norm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le ht) h2
  · exact mul_nonneg (sq_nonneg _) (hw i)
  · exact le_rfl

theorem maskedL2Norm_le_of_sq_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mask : Fin I → ℝ) (thresh : ℝ) {f g : Fin I → ℝ}
    (hfg : ∀ i, mask i < thresh → (f i) ^ 2 ≤ (g i) ^ 2) :
    maskedL2Norm w mask thresh f ≤ maskedL2Norm w mask thresh g := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs with hi; exacts [mul_le_mul_of_nonneg_right (hfg i hi) (hw i), le_rfl]

end MaskedL2NormProperties

section RelativeErrors

/-- Relative weighted discrete $\ell^2$ error
`weightedL2Norm w (uHat - u) / weightedL2Norm w u` of an approximation `uHat` against a
reference profile `u` (totalized to `0` when `weightedL2Norm w u = 0`). -/
@[expose]
noncomputable def relativeWeightedL2Error {I : ℕ} (w u uHat : Fin I → ℝ) : ℝ :=
  weightedL2Norm w (uHat - u) / weightedL2Norm w u

/-- Relative threshold-masked discrete $\ell^2$ error
`maskedL2Norm w mask thresh (uHat - u) / maskedL2Norm w mask thresh u` of an approximation
`uHat` against a reference profile `u` (totalized to `0` when the masked reference norm
vanishes). -/
@[expose]
noncomputable def relativeMaskedL2Error {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (u uHat : Fin I → ℝ) : ℝ :=
  maskedL2Norm w mask thresh (uHat - u) / maskedL2Norm w mask thresh u

theorem relativeWeightedL2Error_def {I : ℕ} (w u uHat : Fin I → ℝ) :
    relativeWeightedL2Error w u uHat =
      weightedL2Norm w (uHat - u) / weightedL2Norm w u := rfl

theorem relativeMaskedL2Error_def {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (u uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh u uHat =
      maskedL2Norm w mask thresh (uHat - u) / maskedL2Norm w mask thresh u := rfl

theorem relativeWeightedL2Error_nonneg {I : ℕ} (w u uHat : Fin I → ℝ) :
    0 ≤ relativeWeightedL2Error w u uHat :=
  div_nonneg (weightedL2Norm_nonneg _ _) (weightedL2Norm_nonneg _ _)

@[simp, grind =]
theorem relativeWeightedL2Error_self {I : ℕ} (w u : Fin I → ℝ) :
    relativeWeightedL2Error w u u = 0 := by
  rw [relativeWeightedL2Error_def, sub_self, weightedL2Norm_zero, zero_div]

@[simp, grind =]
theorem relativeWeightedL2Error_zero_left {I : ℕ} (w uHat : Fin I → ℝ) :
    relativeWeightedL2Error w (0 : Fin I → ℝ) uHat = 0 := by
  rw [relativeWeightedL2Error_def, weightedL2Norm_zero, div_zero]

/-- Definiteness of `relativeWeightedL2Error` under strictly positive weights `0 < w i`. -/
theorem relativeWeightedL2Error_eq_zero_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    {u uHat : Fin I → ℝ} (hu : u ≠ 0) :
    relativeWeightedL2Error w u uHat = 0 ↔ uHat = u := by
  have hpos := (weightedL2Norm_pos_iff hw u).mpr hu
  rw [relativeWeightedL2Error_def, div_eq_zero_iff, or_iff_left hpos.ne',
    weightedL2Norm_eq_zero_iff hw, sub_eq_zero]

theorem relativeWeightedL2Error_pos_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    {u uHat : Fin I → ℝ} (hu : u ≠ 0) :
    0 < relativeWeightedL2Error w u uHat ↔ uHat ≠ u := by
  have hpos := (weightedL2Norm_pos_iff hw u).mpr hu
  rw [relativeWeightedL2Error_def, div_pos_iff_of_pos_right hpos,
    weightedL2Norm_pos_iff hw, sub_ne_zero]

theorem relativeWeightedL2Error_smul {I : ℕ} {c : ℝ} (hc : c ≠ 0) (w u uHat : Fin I → ℝ) :
    relativeWeightedL2Error w (c • u) (c • uHat) = relativeWeightedL2Error w u uHat := by
  rw [relativeWeightedL2Error_def, ← smul_sub, weightedL2Norm_smul, weightedL2Norm_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relativeWeightedL2Error_def]

theorem relativeWeightedL2Error_const_mul {I : ℕ} {c : ℝ} (hc : c ≠ 0)
    (w u uHat : Fin I → ℝ) :
    relativeWeightedL2Error w (fun i ↦ c * u i) (fun i ↦ c * uHat i) =
      relativeWeightedL2Error w u uHat :=
  relativeWeightedL2Error_smul hc w u uHat

/-- Exact bridge between `relativeWeightedL2Error` and `relativeL2Error` on
`√(w i)`-rescaled profiles under nonnegative weights `0 ≤ w i`. -/
theorem relativeWeightedL2Error_eq_relativeL2Error {I : ℕ} {w : Fin I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u uHat : Fin I → ℝ) :
    relativeWeightedL2Error w u uHat =
      relativeL2Error (fun i ↦ Real.sqrt (w i) * u i)
        (fun i ↦ Real.sqrt (w i) * uHat i) := by
  rw [relativeWeightedL2Error_def, relativeL2Error_def, weightedL2Norm_eq_l2GridNorm hw,
    weightedL2Norm_eq_l2GridNorm hw, l2GridNorm_sub_comm]
  congr 2; ext i; simp [mul_sub]

/-- On a positive uniform grid `w = fun _ ↦ h` (`0 < h`), `relativeWeightedL2Error` coincides
with `relativeL2Error`. -/
theorem relativeWeightedL2Error_uniform {I : ℕ} {h : ℝ} (hh : 0 < h)
    (u uHat : Fin I → ℝ) :
    relativeWeightedL2Error (fun _ ↦ h) u uHat = relativeL2Error u uHat := by
  have hsqrt : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [relativeWeightedL2Error_def, relativeL2Error_def, weightedL2Norm_uniform,
    weightedL2Norm_uniform, l2GridNorm_sub_comm, mul_div_mul_left _ _ hsqrt]

/-- Triangle-type error splitting for `relativeWeightedL2Error` relative to a fixed nonzero
reference profile `u` under strictly positive weights `0 < w i`. -/
theorem relativeWeightedL2Error_triangle_le {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    {u : Fin I → ℝ} (hu : u ≠ 0) (v uHat : Fin I → ℝ) :
    relativeWeightedL2Error w u uHat ≤
      relativeWeightedL2Error w u v + weightedL2Norm w (uHat - v) / weightedL2Norm w u := by
  have hpos := (weightedL2Norm_pos_iff hw u).mpr hu
  rw [relativeWeightedL2Error_def, relativeWeightedL2Error_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc
    weightedL2Norm w (uHat - u)
        = weightedL2Norm w ((v - u) + (uHat - v)) := by congr 1; abel
    _ ≤ weightedL2Norm w (v - u) + weightedL2Norm w (uHat - v) :=
          weightedL2Norm_add_le (fun i ↦ (hw i).le) _ _

theorem relativeMaskedL2Error_nonneg {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (u uHat : Fin I → ℝ) :
    0 ≤ relativeMaskedL2Error w mask thresh u uHat :=
  div_nonneg (maskedL2Norm_nonneg _ _ _ _) (maskedL2Norm_nonneg _ _ _ _)

@[simp, grind =]
theorem relativeMaskedL2Error_self {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (u : Fin I → ℝ) : relativeMaskedL2Error w mask thresh u u = 0 := by
  rw [relativeMaskedL2Error_def, sub_self, maskedL2Norm_zero, zero_div]

@[simp, grind =]
theorem relativeMaskedL2Error_zero_left {I : ℕ} (w mask : Fin I → ℝ) (thresh : ℝ)
    (uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh (0 : Fin I → ℝ) uHat = 0 := by
  rw [relativeMaskedL2Error_def, maskedL2Norm_zero, div_zero]

/-- Sub-threshold agreement characterization for `relativeMaskedL2Error` under strictly
positive weights `0 < w i` and a reference profile nonzero on at least one sub-threshold cell. -/
theorem relativeMaskedL2Error_eq_zero_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    {mask : Fin I → ℝ} {thresh : ℝ} {u uHat : Fin I → ℝ}
    (hu : ∃ i, mask i < thresh ∧ u i ≠ 0) :
    relativeMaskedL2Error w mask thresh u uHat = 0 ↔
      ∀ i, mask i < thresh → uHat i = u i := by
  have hpos := (maskedL2Norm_pos_iff hw mask thresh u).mpr hu
  rw [relativeMaskedL2Error_def, div_eq_zero_iff, or_iff_left hpos.ne',
    maskedL2Norm_eq_zero_iff hw]
  simp [sub_eq_zero]

theorem relativeMaskedL2Error_pos_iff {I : ℕ} {w : Fin I → ℝ} (hw : ∀ i, 0 < w i)
    {mask : Fin I → ℝ} {thresh : ℝ} {u uHat : Fin I → ℝ}
    (hu : ∃ i, mask i < thresh ∧ u i ≠ 0) :
    0 < relativeMaskedL2Error w mask thresh u uHat ↔
      ∃ i, mask i < thresh ∧ uHat i ≠ u i := by
  have hpos := (maskedL2Norm_pos_iff hw mask thresh u).mpr hu
  rw [relativeMaskedL2Error_def, div_pos_iff_of_pos_right hpos, maskedL2Norm_pos_iff hw]
  simp [sub_ne_zero]

theorem relativeMaskedL2Error_smul {I : ℕ} {c : ℝ} (hc : c ≠ 0) (w mask : Fin I → ℝ)
    (thresh : ℝ) (u uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh (c • u) (c • uHat) =
      relativeMaskedL2Error w mask thresh u uHat := by
  rw [relativeMaskedL2Error_def, ← smul_sub, maskedL2Norm_smul, maskedL2Norm_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relativeMaskedL2Error_def]

theorem relativeMaskedL2Error_const_mul {I : ℕ} {c : ℝ} (hc : c ≠ 0)
    (w mask : Fin I → ℝ) (thresh : ℝ) (u uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh (fun i ↦ c * u i) (fun i ↦ c * uHat i) =
      relativeMaskedL2Error w mask thresh u uHat :=
  relativeMaskedL2Error_smul hc w mask thresh u uHat

/-- Exact bridge between `relativeMaskedL2Error` and `relativeL2Error` on threshold-masked
`√(w i)`-rescaled profiles under nonnegative weights `0 ≤ w i`. -/
theorem relativeMaskedL2Error_eq_relativeL2Error {I : ℕ} {w : Fin I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (mask : Fin I → ℝ) (thresh : ℝ) (u uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh u uHat =
      relativeL2Error
        (fun i ↦ if mask i < thresh then Real.sqrt (w i) * u i else 0)
        (fun i ↦ if mask i < thresh then Real.sqrt (w i) * uHat i else 0) := by
  rw [relativeMaskedL2Error_def, relativeL2Error_def, maskedL2Norm_eq_l2GridNorm hw,
    maskedL2Norm_eq_l2GridNorm hw, l2GridNorm_sub_comm]
  congr 2; ext i; simp only [Pi.sub_apply]; split_ifs <;> ring

theorem relativeMaskedL2Error_eq_relativeWeightedL2Error_of_lt {I : ℕ}
    (w mask : Fin I → ℝ) {thresh : ℝ} (hmask : ∀ i, mask i < thresh)
    (u uHat : Fin I → ℝ) :
    relativeMaskedL2Error w mask thresh u uHat = relativeWeightedL2Error w u uHat := by
  rw [relativeMaskedL2Error_def, relativeWeightedL2Error_def,
    maskedL2Norm_eq_weightedL2Norm_of_lt w mask hmask,
    maskedL2Norm_eq_weightedL2Norm_of_lt w mask hmask]

end RelativeErrors

section Witness

private def witnessWeights : Fin 3 → ℝ := ![1, 2, 1]

private noncomputable def witnessMask : Fin 3 → ℝ := ![1 / 4, 1 / 2, 2]

private def witnessRef : Fin 3 → ℝ := ![2, 1, 2]

private def witnessApprox : Fin 3 → ℝ := ![1, 1, 1]

private lemma witnessWeights_pos (i : Fin 3) : 0 < witnessWeights i := by
  fin_cases i <;> norm_num [witnessWeights]

/-- Non-degenerate 3-cell (`Fin 3`) witness with strictly positive non-uniform weights
exhibiting strict separation `0 < maskedL2Norm < weightedL2Norm` on both the reference profile
and the approximation residual, together with strictly positive relative masked and weighted
$\ell^2$ errors. -/
theorem exists_weightedL2_maskedL2_strict_lt_witness :
    ∃ (w mask u uHat : Fin 3 → ℝ) (thresh : ℝ),
      (∀ i, 0 < w i) ∧
      0 < maskedL2Norm w mask thresh u ∧
      maskedL2Norm w mask thresh u < weightedL2Norm w u ∧
      0 < maskedL2Norm w mask thresh (uHat - u) ∧
      maskedL2Norm w mask thresh (uHat - u) < weightedL2Norm w (uHat - u) ∧
      0 < relativeMaskedL2Error w mask thresh u uHat ∧
      0 < relativeWeightedL2Error w u uHat := by
  refine ⟨witnessWeights, witnessMask, witnessRef, witnessApprox, 1, witnessWeights_pos, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [maskedL2Norm_pos_iff witnessWeights_pos]
    exact ⟨0, by norm_num [witnessMask], by norm_num [witnessRef]⟩
  · exact maskedL2Norm_lt_weightedL2Norm witnessWeights_pos 1 (j := 2)
      (by norm_num [witnessMask]) (by norm_num [witnessRef])
  · rw [maskedL2Norm_pos_iff witnessWeights_pos]
    exact ⟨0, by norm_num [witnessMask], by norm_num [witnessApprox, witnessRef]⟩
  · exact maskedL2Norm_lt_weightedL2Norm witnessWeights_pos 1 (j := 2)
      (by norm_num [witnessMask]) (by norm_num [witnessApprox, witnessRef])
  · rw [relativeMaskedL2Error_pos_iff witnessWeights_pos
      ⟨0, by norm_num [witnessMask], by norm_num [witnessRef]⟩]
    exact ⟨0, by norm_num [witnessMask], by norm_num [witnessApprox, witnessRef]⟩
  · refine (relativeWeightedL2Error_pos_iff witnessWeights_pos ?_).mpr ?_
    · intro h0; have hz := congrFun h0 0; norm_num [witnessRef] at hz
    · intro heq; have hz := congrFun heq 0; norm_num [witnessApprox, witnessRef] at hz

end Witness

end NumericalAnalysis
