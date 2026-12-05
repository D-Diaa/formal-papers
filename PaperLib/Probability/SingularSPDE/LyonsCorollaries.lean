module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SingularSPDE.LyonsLimit
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Measure.Support

/-!
# Step-2 Geometric Rough Paths, Wong–Zakai Convergence, and Stroock–Varadhan Support

Extends `RoughVariation` and `LyonsLimit` with (under standard Lean axioms) step-2 truncated tensor
Lie-group theory,
smooth-signature invariances, continuous level-1 path extraction, convergence-in-measure and
topological-support transfer theorems, and `@[megatheorem_corollary]` consequences of
`lyons_universal_limit_theorem`: the continuous level-1 Itô–Lyons map, classical ODE uniqueness,
deterministic and probabilistic Wong–Zakai theorems, Stroock–Varadhan topological support
identities, and additive, zero-field, and trivial-driver rigidity corollaries.

## Main declarations

- `ProbabilityTheory.tensorLevelTwoTranspose`, `ProbabilityTheory.tensorLevelOneOuter`,
  `ProbabilityTheory.truncateToStepTwo`, `ProbabilityTheory.stepTwoTensorInv`,
  `ProbabilityTheory.stepTwoExp`, `ProbabilityTheory.stepTwoLog`,
  `ProbabilityTheory.stepTwoExp_bch`, `ProbabilityTheory.IsStepTwoLieElement`,
  `ProbabilityTheory.IsStepTwoGeometricTensor`,
  `ProbabilityTheory.isStepTwoGeometricTensor_iff_symm`,
  `ProbabilityTheory.isTensorChenMultiplicative_stepTwo_iff`,
  `ProbabilityTheory.isStepTwoGeometricTensor_smoothSignature`,
  `ProbabilityTheory.isStepTwoGeometricTensor_truncateToStepTwo_geometricPRoughPath`,
  `ProbabilityTheory.exists_isStepTwoGeometricTensor_nontrivial`,
  `ProbabilityTheory.exists_not_isStepTwoGeometricTensor_nontrivial`: step-2 Chen–Lévy algebra.
- `ProbabilityTheory.abs_sub_le_dist_pRoughPath`, `ProbabilityTheory.smoothPRoughPath_congr_deriv`,
  `ProbabilityTheory.smoothPRoughPath_add_const`, `ProbabilityTheory.smoothSignatureLevel_smul`,
  `ProbabilityTheory.dense_smoothGeometricPRoughPath`,
  `ProbabilityTheory.geometricRoughPathLevelOnePath`,
  `ProbabilityTheory.dist_geometricRoughPathLevelOnePath_le`,
  `ProbabilityTheory.continuous_geometricRoughPathLevelOnePath`: smooth invariances & level-1 path.
- `ProbabilityTheory.tendstoInMeasure_comp_of_lipschitzOn_ball`,
  `ProbabilityTheory.support_map_eq_closure_image_of_closure`,
  `ProbabilityTheory.support_map_eq_closure_image_of_dense`: proved under standard Lean axioms,
  transfer theorems.
- `ProbabilityTheory.itoLyonsLevelOnePath`, `ProbabilityTheory.itoLyonsLevelOnePath_continuous`,
  `ProbabilityTheory.itoLyonsLevelOnePath_smooth_eq`,
  `ProbabilityTheory.itoLyonsLevelOnePath_lipschitzOn_ball`,
  `ProbabilityTheory.classicalRDESolution_unique_on_Icc`,
  `ProbabilityTheory.tendsto_itoLyonsLevelOnePath_of_smoothApproximation`,
  `ProbabilityTheory.tendstoInMeasure_itoLyonsMap`,
  `ProbabilityTheory.wongZakai_tendstoInMeasure_pVar`,
  `ProbabilityTheory.wongZakai_tendstoInMeasure_supNorm`: level-1 Itô–Lyons & Wong–Zakai.
- `ProbabilityTheory.stroockVaradhan_support_roughPath_of_family`,
  `ProbabilityTheory.stroockVaradhan_support_levelOne_of_family`,
  `ProbabilityTheory.stroockVaradhan_support_roughPath`,
  `ProbabilityTheory.stroockVaradhan_support_levelOne`: Stroock–Varadhan support theorems.
- `ProbabilityTheory.itoLyonsMap_const_eq_geometricPRoughPathLinearMap`,
  `ProbabilityTheory.itoLyonsMap_zero_vf`, `ProbabilityTheory.itoLyonsLevelOnePath_zero_vf`,
  `ProbabilityTheory.itoLyonsMap_trivial_driver`,
  `ProbabilityTheory.itoLyonsLevelOnePath_trivial_driver`: rigidity & specialization corollaries.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Step-2 truncated tensor algebra, exponential/logarithm, and Chen–Lévy characterization -/

section StepTwoAlgebra
variable {d : ℕ}

/-- Transpose $M^\top(i, j) = M(j, i)$ of a level-2 tensor on $\mathrm{Fin}\,d$. -/
def tensorLevelTwoTranspose (M : (Fin 2 → Fin d) → ℝ) : (Fin 2 → Fin d) → ℝ :=
  fun w ↦ M (fun k ↦ if k.1 = 0 then w 1 else w 0)

/-- Definitional unfolding of `tensorLevelTwoTranspose`. -/
lemma tensorLevelTwoTranspose_def (M : (Fin 2 → Fin d) → ℝ) :
    tensorLevelTwoTranspose M = fun w ↦ M (fun k ↦ if k.1 = 0 then w 1 else w 0) := rfl

/-- Coordinate evaluation of `tensorLevelTwoTranspose M` at word $w$. -/
@[simp, grind =]
theorem tensorLevelTwoTranspose_apply (M : (Fin 2 → Fin d) → ℝ) (w : Fin 2 → Fin d) :
    tensorLevelTwoTranspose M w = M (fun k ↦ if k.1 = 0 then w 1 else w 0) := rfl

/-- Involutivity $(M^\top)^\top = M$ of `tensorLevelTwoTranspose`. -/
@[simp, grind =]
theorem tensorLevelTwoTranspose_involutive (M : (Fin 2 → Fin d) → ℝ) :
    tensorLevelTwoTranspose (tensorLevelTwoTranspose M) = M := by
  funext w; exact congrArg M (funext fun k ↦ by fin_cases k <;> rfl)

/-- Outer tensor product $(x \otimes y)(i, j) = x(i) y(j)$ of two level-1 tensors. -/
def tensorLevelOneOuter (x y : (Fin 1 → Fin d) → ℝ) : (Fin 2 → Fin d) → ℝ :=
  fun w ↦ x (fun _ ↦ w 0) * y (fun _ ↦ w 1)

/-- Definitional unfolding of `tensorLevelOneOuter`. -/
lemma tensorLevelOneOuter_def (x y : (Fin 1 → Fin d) → ℝ) :
    tensorLevelOneOuter x y = fun w ↦ x (fun _ ↦ w 0) * y (fun _ ↦ w 1) := rfl

/-- Coordinate evaluation of `tensorLevelOneOuter x y` at word $w$. -/
@[simp, grind =]
theorem tensorLevelOneOuter_apply (x y : (Fin 1 → Fin d) → ℝ) (w : Fin 2 → Fin d) :
    tensorLevelOneOuter x y w = x (fun _ ↦ w 0) * y (fun _ ↦ w 1) := rfl

/-- Transpose of an outer product swaps factors: $(x \otimes y)^\top = y \otimes x$. -/
@[simp, grind =]
theorem tensorLevelTwoTranspose_outer (x y : (Fin 1 → Fin d) → ℝ) :
    tensorLevelTwoTranspose (tensorLevelOneOuter x y) = tensorLevelOneOuter y x := by
  funext w; simp [mul_comm]

/-- Canonical projection $T^{(N)}(\mathbb{R}^d) \to T^{(2)}(\mathbb{R}^d)$ for $N \ge 2$. -/
def truncateToStepTwo {N : ℕ} (hN : 2 ≤ N) (g : TruncatedTensor d N) : TruncatedTensor d 2 :=
  fun k w ↦ g ⟨k.1, by omega⟩ w

/-- Definitional unfolding of `truncateToStepTwo`. -/
lemma truncateToStepTwo_def {N : ℕ} (hN : 2 ≤ N) (g : TruncatedTensor d N) :
    truncateToStepTwo hN g = fun k w ↦ g ⟨k.1, by omega⟩ w := rfl

/-- Coordinate evaluation of `truncateToStepTwo hN g` at level $k$ and word $w$. -/
@[simp, grind =]
theorem truncateToStepTwo_apply {N : ℕ} (hN : 2 ≤ N) (g : TruncatedTensor d N) (k : Fin 3)
    (w : Fin k.1 → Fin d) : truncateToStepTwo hN g k w = g ⟨k.1, by omega⟩ w := rfl

/-- `truncateToStepTwo` maps the unit tensor $\mathbf{1}$ to $\mathbf{1}$. -/
@[simp, grind =]
theorem truncateToStepTwo_tensorOne {N : ℕ} (hN : 2 ≤ N) :
    truncateToStepTwo hN (tensorOne d N) = tensorOne d 2 := by
  funext k w; simp [truncateToStepTwo_apply, tensorOne_apply]

/-- `truncateToStepTwo` is an algebra homomorphism for `tensorMul`. -/
theorem truncateToStepTwo_tensorMul {N : ℕ} (hN : 2 ≤ N) (u v : TruncatedTensor d N) :
    truncateToStepTwo hN (tensorMul u v) =
      tensorMul (truncateToStepTwo hN u) (truncateToStepTwo hN v) :=
  funext fun _ ↦ funext fun _ ↦ rfl

/-- Level-0 component of `tensorMul` at step 2. -/
theorem tensorMul_stepTwo_zero (u v : TruncatedTensor d 2) (w : Fin 0 → Fin d) :
    tensorMul u v 0 w = u 0 Fin.elim0 * v 0 Fin.elim0 := by
  simp only [tensorMul_apply, Fin.sum_univ_succ, Fin.val_zero, Fin.sum_univ_zero, add_zero]
  have h1 : (fun i : Fin 0 ↦ w ⟨i.1, by omega⟩) = Fin.elim0 := Subsingleton.elim _ _
  have h2 : (fun i : Fin 0 ↦ w ⟨0 + i.1, by omega⟩) = Fin.elim0 := Subsingleton.elim _ _
  change u 0 _ * v 0 _ = _; rw [h1, h2]

/-- Level-1 component of `tensorMul` for unital step-2 tensors:
$(u \otimes v)^{(1)} = u^{(1)} + v^{(1)}$. -/
theorem tensorMul_stepTwo_one {u v : TruncatedTensor d 2}
    (hu : ∀ w, u 0 w = 1) (hv : ∀ w, v 0 w = 1) (w : Fin 1 → Fin d) :
    tensorMul u v 1 w = u 1 w + v 1 w := by
  rw [tensorMul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Fin.val_one]
  have hw0 : (fun i : Fin 1 ↦ w ⟨0 + i.1, by omega⟩) = w := by funext i; fin_cases i; rfl
  have hw1 : (fun i : Fin 1 ↦ w ⟨i.1, by omega⟩) = w := by funext i; fin_cases i; rfl
  change u 0 _ * v 1 _ + u 1 _ * v 0 _ = _
  rw [hu, hv, hw0, hw1, one_mul, mul_one, add_comm]

/-- Level-2 component of `tensorMul` for unital step-2 tensors:
$(u \otimes v)^{(2)} = u^{(2)} + u^{(1)} \otimes v^{(1)} + v^{(2)}$. -/
theorem tensorMul_stepTwo_two {u v : TruncatedTensor d 2}
    (hu : ∀ w, u 0 w = 1) (hv : ∀ w, v 0 w = 1) (w : Fin 2 → Fin d) :
    tensorMul u v 2 w = u 2 w + tensorLevelOneOuter (u 1) (v 1) w + v 2 w := by
  rw [tensorMul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Fin.val_two]
  have hw0 : (fun i : Fin 2 ↦ w ⟨0 + i.1, by omega⟩) = w := by funext i; fin_cases i <;> rfl
  have hw2 : (fun i : Fin 2 ↦ w ⟨i.1, by omega⟩) = w := by funext i; fin_cases i <;> rfl
  have h1a : (fun i : Fin 1 ↦ w ⟨i.1, by omega⟩) = fun _ ↦ w 0 := by funext i; fin_cases i; rfl
  have h1b : (fun i : Fin 1 ↦ w ⟨1 + i.1, by omega⟩) = fun _ ↦ w 1 := by funext i; fin_cases i; rfl
  change u 0 _ * v 2 _ + (u 1 _ * v 1 _ + u 2 _ * v 0 _) = _
  rw [hu, hv, hw0, hw2, h1a, h1b, one_mul, mul_one, tensorLevelOneOuter_apply]; ring

/-- Group inverse $(1, x, \mathbb{X})^{-1} = (1, -x, -\mathbb{X} + x \otimes x)$ on
$T_1^{(2)}(\mathbb{R}^d)$. -/
def stepTwoTensorInv (u : TruncatedTensor d 2) : TruncatedTensor d 2
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, w => -u 1 w
  | ⟨2, _⟩, w => -u 2 w + tensorLevelOneOuter (u 1) (u 1) w

/-- Definitional unfolding of `stepTwoTensorInv`. -/
lemma stepTwoTensorInv_def (u : TruncatedTensor d 2) :
    stepTwoTensorInv u = fun k w ↦ match k with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -u 1 w
      | ⟨2, _⟩ => -u 2 w + tensorLevelOneOuter (u 1) (u 1) w := rfl

/-- Level-0 component of `stepTwoTensorInv u` equals $1$. -/
@[simp, grind =]
theorem stepTwoTensorInv_zero (u : TruncatedTensor d 2) (w : Fin 0 → Fin d) :
    stepTwoTensorInv u 0 w = 1 := rfl

/-- Level-1 component of `stepTwoTensorInv u` equals $-u^{(1)}$. -/
@[simp, grind =]
theorem stepTwoTensorInv_one (u : TruncatedTensor d 2) (w : Fin 1 → Fin d) :
    stepTwoTensorInv u 1 w = -u 1 w := rfl

/-- Level-2 component of `stepTwoTensorInv u` equals $-u^{(2)} + u^{(1)} \otimes u^{(1)}$. -/
@[simp, grind =]
theorem stepTwoTensorInv_two (u : TruncatedTensor d 2) (w : Fin 2 → Fin d) :
    stepTwoTensorInv u 2 w = -u 2 w + tensorLevelOneOuter (u 1) (u 1) w := rfl

/-- Right-inverse law $u \otimes u^{-1} = \mathbf{1}$ in $T_1^{(2)}(\mathbb{R}^d)$. -/
theorem tensorMul_stepTwoTensorInv {u : TruncatedTensor d 2} (hu : ∀ w, u 0 w = 1) :
    tensorMul u (stepTwoTensorInv u) = tensorOne d 2 := by
  funext ⟨k, hk⟩ w; match k with
  | 0 => change tensorMul u (stepTwoTensorInv u) 0 w = 1; rw [tensorMul_stepTwo_zero, hu]; simp
  | 1 => change tensorMul u (stepTwoTensorInv u) 1 w = 0
         rw [tensorMul_stepTwo_one hu (stepTwoTensorInv_zero u), stepTwoTensorInv_one]; ring
  | 2 => change tensorMul u (stepTwoTensorInv u) 2 w = 0
         rw [tensorMul_stepTwo_two hu (stepTwoTensorInv_zero u), stepTwoTensorInv_two]
         simp only [tensorLevelOneOuter_apply, stepTwoTensorInv_one]; ring

/-- Left-inverse law $u^{-1} \otimes u = \mathbf{1}$ in $T_1^{(2)}(\mathbb{R}^d)$. -/
theorem stepTwoTensorInv_tensorMul {u : TruncatedTensor d 2} (hu : ∀ w, u 0 w = 1) :
    tensorMul (stepTwoTensorInv u) u = tensorOne d 2 := by
  funext ⟨k, hk⟩ w; match k with
  | 0 => change tensorMul (stepTwoTensorInv u) u 0 w = 1; rw [tensorMul_stepTwo_zero, hu]; simp
  | 1 => change tensorMul (stepTwoTensorInv u) u 1 w = 0
         rw [tensorMul_stepTwo_one (stepTwoTensorInv_zero u) hu, stepTwoTensorInv_one]; ring
  | 2 => change tensorMul (stepTwoTensorInv u) u 2 w = 0
         rw [tensorMul_stepTwo_two (stepTwoTensorInv_zero u) hu, stepTwoTensorInv_two]
         simp only [tensorLevelOneOuter_apply, stepTwoTensorInv_one]; ring

/-- Step-2 truncated exponential $\exp_2(0, x, A) = (1, x, A + \frac{1}{2} x \otimes x)$. -/
noncomputable def stepTwoExp (ξ : TruncatedTensor d 2) : TruncatedTensor d 2
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, w => ξ 1 w
  | ⟨2, _⟩, w => ξ 2 w + (1 / 2 : ℝ) * tensorLevelOneOuter (ξ 1) (ξ 1) w

/-- Definitional unfolding of `stepTwoExp`. -/
lemma stepTwoExp_def (ξ : TruncatedTensor d 2) :
    stepTwoExp ξ = fun k w ↦ match k with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => ξ 1 w
      | ⟨2, _⟩ => ξ 2 w + (1 / 2 : ℝ) * tensorLevelOneOuter (ξ 1) (ξ 1) w := rfl

/-- Level-0 component of `stepTwoExp ξ` equals $1$. -/
@[simp, grind =]
theorem stepTwoExp_zero_level (ξ : TruncatedTensor d 2) (w : Fin 0 → Fin d) :
    stepTwoExp ξ 0 w = 1 := rfl

/-- Level-1 component of `stepTwoExp ξ` equals $\xi^{(1)}$. -/
@[simp, grind =]
theorem stepTwoExp_one_level (ξ : TruncatedTensor d 2) (w : Fin 1 → Fin d) :
    stepTwoExp ξ 1 w = ξ 1 w := rfl

/-- Level-2 component of `stepTwoExp ξ` equals
$\xi^{(2)} + \frac{1}{2} \xi^{(1)} \otimes \xi^{(1)}$. -/
@[simp, grind =]
theorem stepTwoExp_two_level (ξ : TruncatedTensor d 2) (w : Fin 2 → Fin d) :
    stepTwoExp ξ 2 w = ξ 2 w + (1 / 2 : ℝ) * tensorLevelOneOuter (ξ 1) (ξ 1) w := rfl

/-- Step-2 truncated logarithm $\log_2(1, x, \mathbb{X}) = (0, x, \mathbb{X} - \frac{1}{2} x
\otimes x)$. -/
noncomputable def stepTwoLog (g : TruncatedTensor d 2) : TruncatedTensor d 2
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, w => g 1 w
  | ⟨2, _⟩, w => g 2 w - (1 / 2 : ℝ) * tensorLevelOneOuter (g 1) (g 1) w

/-- Definitional unfolding of `stepTwoLog`. -/
lemma stepTwoLog_def (g : TruncatedTensor d 2) :
    stepTwoLog g = fun k w ↦ match k with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => g 1 w
      | ⟨2, _⟩ => g 2 w - (1 / 2 : ℝ) * tensorLevelOneOuter (g 1) (g 1) w := rfl

/-- Level-0 component of `stepTwoLog g` equals $0$. -/
@[simp, grind =]
theorem stepTwoLog_zero_level (g : TruncatedTensor d 2) (w : Fin 0 → Fin d) :
    stepTwoLog g 0 w = 0 := rfl

/-- Level-1 component of `stepTwoLog g` equals $g^{(1)}$. -/
@[simp, grind =]
theorem stepTwoLog_one_level (g : TruncatedTensor d 2) (w : Fin 1 → Fin d) :
    stepTwoLog g 1 w = g 1 w := rfl

/-- Level-2 component of `stepTwoLog g` equals
$g^{(2)} - \frac{1}{2} g^{(1)} \otimes g^{(1)}$. -/
@[simp, grind =]
theorem stepTwoLog_two_level (g : TruncatedTensor d 2) (w : Fin 2 → Fin d) :
    stepTwoLog g 2 w = g 2 w - (1 / 2 : ℝ) * tensorLevelOneOuter (g 1) (g 1) w := rfl

/-- Left inverse $\log_2(\exp_2(\xi)) = \xi$ on $T_0^{(2)}(\mathbb{R}^d)$. -/
theorem stepTwoLog_stepTwoExp {ξ : TruncatedTensor d 2} (hξ : ∀ w, ξ 0 w = 0) :
    stepTwoLog (stepTwoExp ξ) = ξ := by
  funext ⟨k, hk⟩ w; match k with
  | 0 => exact (hξ w).symm
  | 1 => rfl
  | 2 => change stepTwoLog (stepTwoExp ξ) 2 w = ξ 2 w
         rw [stepTwoLog_two_level, stepTwoExp_two_level,
           show stepTwoExp ξ 1 = ξ 1 from funext (stepTwoExp_one_level ξ)]; ring

/-- Right inverse $\exp_2(\log_2(g)) = g$ on $T_1^{(2)}(\mathbb{R}^d)$. -/
theorem stepTwoExp_stepTwoLog {g : TruncatedTensor d 2} (hg : ∀ w, g 0 w = 1) :
    stepTwoExp (stepTwoLog g) = g := by
  funext ⟨k, hk⟩ w; match k with
  | 0 => exact (hg w).symm
  | 1 => rfl
  | 2 => change stepTwoExp (stepTwoLog g) 2 w = g 2 w
         rw [stepTwoExp_two_level, stepTwoLog_two_level,
           show stepTwoLog g 1 = g 1 from funext (stepTwoLog_one_level g)]; ring

/-- **Step-2 Baker–Campbell–Hausdorff formula**:
$\exp_2(\xi) \otimes \exp_2(\eta) = \exp_2\bigl(\xi + \eta + \frac{1}{2}[\xi, \eta]\bigr)$. -/
theorem stepTwoExp_bch (ξ η : TruncatedTensor d 2) :
    tensorMul (stepTwoExp ξ) (stepTwoExp η) =
      stepTwoExp (fun k w ↦ match k with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => ξ 1 w + η 1 w
        | ⟨2, _⟩ => ξ 2 w + η 2 w + (1 / 2 : ℝ) *
            (tensorLevelOneOuter (ξ 1) (η 1) w - tensorLevelOneOuter (η 1) (ξ 1) w)) := by
  funext ⟨k, hk⟩ w; match k with
  | 0 => change tensorMul (stepTwoExp ξ) (stepTwoExp η) 0 w = 1
         rw [tensorMul_stepTwo_zero, stepTwoExp_zero_level, stepTwoExp_zero_level, one_mul]
  | 1 => change tensorMul (stepTwoExp ξ) (stepTwoExp η) 1 w = ξ 1 w + η 1 w
         rw [tensorMul_stepTwo_one (stepTwoExp_zero_level ξ) (stepTwoExp_zero_level η)]; rfl
  | 2 =>
    change tensorMul (stepTwoExp ξ) (stepTwoExp η) 2 w =
      (ξ 2 w + η 2 w + (1 / 2 : ℝ) *
        (tensorLevelOneOuter (ξ 1) (η 1) w - tensorLevelOneOuter (η 1) (ξ 1) w)) +
      (1 / 2 : ℝ) * tensorLevelOneOuter (fun u ↦ ξ 1 u + η 1 u) (fun u ↦ ξ 1 u + η 1 u) w
    rw [tensorMul_stepTwo_two (stepTwoExp_zero_level ξ) (stepTwoExp_zero_level η)]
    simp only [stepTwoExp_two_level, stepTwoExp_one_level, tensorLevelOneOuter_apply]; ring

/-- Free step-2 nilpotent Lie algebra $\mathfrak{g}^{(2)}(\mathbb{R}^d) = \mathbb{R}^d \oplus
\Lambda^2(\mathbb{R}^d)$ inside $T^{(2)}(\mathbb{R}^d)$. -/
def IsStepTwoLieElement (ξ : TruncatedTensor d 2) : Prop :=
  (∀ w, ξ 0 w = 0) ∧ ∀ w, ξ 2 w + tensorLevelTwoTranspose (ξ 2) w = 0

/-- Definitional unfolding of `IsStepTwoLieElement`. -/
lemma isStepTwoLieElement_def (ξ : TruncatedTensor d 2) :
    IsStepTwoLieElement ξ =
      ((∀ w, ξ 0 w = 0) ∧ ∀ w, ξ 2 w + tensorLevelTwoTranspose (ξ 2) w = 0) := rfl

/-- Characterization of `IsStepTwoLieElement` by vanishing level $0$ and skew-symmetric
level $2$. -/
@[simp, grind =]
theorem isStepTwoLieElement_iff {ξ : TruncatedTensor d 2} :
    IsStepTwoLieElement ξ ↔
      (∀ w, ξ 0 w = 0) ∧ ∀ w, ξ 2 w + tensorLevelTwoTranspose (ξ 2) w = 0 := Iff.rfl

/-- Free step-2 nilpotent Lie group
$G^{(2)}(\mathbb{R}^d) = \exp_2(\mathfrak{g}^{(2)}(\mathbb{R}^d))$. -/
def IsStepTwoGeometricTensor (g : TruncatedTensor d 2) : Prop :=
  ∃ ξ : TruncatedTensor d 2, IsStepTwoLieElement ξ ∧ stepTwoExp ξ = g

/-- Definitional unfolding of `IsStepTwoGeometricTensor`. -/
lemma isStepTwoGeometricTensor_def (g : TruncatedTensor d 2) :
    IsStepTwoGeometricTensor g =
      (∃ ξ : TruncatedTensor d 2, IsStepTwoLieElement ξ ∧ stepTwoExp ξ = g) := rfl

/-- Characterization of `IsStepTwoGeometricTensor` as the `stepTwoExp` image of
`IsStepTwoLieElement`. -/
@[simp, grind =]
theorem isStepTwoGeometricTensor_iff {g : TruncatedTensor d 2} :
    IsStepTwoGeometricTensor g ↔
      ∃ ξ : TruncatedTensor d 2, IsStepTwoLieElement ξ ∧ stepTwoExp ξ = g := Iff.rfl

/-- **Step-2 Chen–Lévy area characterization of $G^{(2)}(\mathbb{R}^d)$**: $g = (g^{(0)}, x,
\mathbb{X}) \in G^{(2)}(\mathbb{R}^d)$ iff $g^{(0)} = 1$ and $\mathbb{X} + \mathbb{X}^\top = x
\otimes x$. -/
theorem isStepTwoGeometricTensor_iff_symm {g : TruncatedTensor d 2} :
    IsStepTwoGeometricTensor g ↔
      (∀ w, g 0 w = 1) ∧
        ∀ w, g 2 w + tensorLevelTwoTranspose (g 2) w = tensorLevelOneOuter (g 1) (g 1) w := by
  constructor
  · rintro ⟨ξ, ⟨_, hskew⟩, rfl⟩
    refine ⟨stepTwoExp_zero_level ξ, fun w ↦ ?_⟩
    have h1 := hskew w
    simp only [stepTwoExp_two_level, stepTwoExp_one_level, tensorLevelTwoTranspose_apply,
      tensorLevelOneOuter_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h1 ⊢
    linarith
  · rintro ⟨hg0, hsymm⟩
    refine ⟨stepTwoLog g, ⟨stepTwoLog_zero_level g, fun w ↦ ?_⟩, stepTwoExp_stepTwoLog hg0⟩
    have h1 := hsymm w
    simp only [stepTwoLog_two_level, tensorLevelTwoTranspose_apply, tensorLevelOneOuter_apply,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h1 ⊢
    linarith

/-- The unit tensor $\mathbf{1}$ belongs to $G^{(2)}(\mathbb{R}^d)$. -/
theorem isStepTwoGeometricTensor_tensorOne (d : ℕ) : IsStepTwoGeometricTensor (tensorOne d 2) :=
  isStepTwoGeometricTensor_iff_symm.mpr ⟨fun _ ↦ rfl, fun w ↦ by
    simp [tensorOne_apply, tensorLevelTwoTranspose_apply, tensorLevelOneOuter_apply]⟩

/-- Closure of $G^{(2)}(\mathbb{R}^d)$ under `tensorMul`. -/
theorem IsStepTwoGeometricTensor.mul {g h : TruncatedTensor d 2}
    (hg : IsStepTwoGeometricTensor g) (hh : IsStepTwoGeometricTensor h) :
    IsStepTwoGeometricTensor (tensorMul g h) := by
  rcases isStepTwoGeometricTensor_iff_symm.mp hg with ⟨hg0, hgsymm⟩
  rcases isStepTwoGeometricTensor_iff_symm.mp hh with ⟨hh0, hhsymm⟩
  refine isStepTwoGeometricTensor_iff_symm.mpr ⟨fun w ↦ by
    rw [tensorMul_stepTwo_zero, hg0, hh0, one_mul], fun w ↦ ?_⟩
  have h1 := hgsymm w; have h2 := hhsymm w
  rw [tensorLevelTwoTranspose_apply, tensorMul_stepTwo_two hg0 hh0, tensorMul_stepTwo_two hg0 hh0]
  simp only [tensorLevelTwoTranspose_apply, tensorLevelOneOuter_apply,
    tensorMul_stepTwo_one hg0 hh0, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h1 h2 ⊢
  linarith

/-- Closure of $G^{(2)}(\mathbb{R}^d)$ under `stepTwoTensorInv`. -/
theorem IsStepTwoGeometricTensor.inv {g : TruncatedTensor d 2} (hg : IsStepTwoGeometricTensor g) :
    IsStepTwoGeometricTensor (stepTwoTensorInv g) := by
  rcases isStepTwoGeometricTensor_iff_symm.mp hg with ⟨_, hsymm⟩
  refine isStepTwoGeometricTensor_iff_symm.mpr ⟨stepTwoTensorInv_zero g, fun w ↦ ?_⟩
  have h1 := hsymm w
  simp only [stepTwoTensorInv_two, stepTwoTensorInv_one, tensorLevelTwoTranspose_apply,
    tensorLevelOneOuter_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h1 ⊢
  linarith

/-- **Step-2 Chen relation equivalence** on $T^{(2)}(\mathbb{R}^d)$. -/
theorem isTensorChenMultiplicative_stepTwo_iff {a b : ℝ}
    {X : Set.Icc a b → Set.Icc a b → TruncatedTensor d 2} :
    IsTensorChenMultiplicative X ↔
      (∀ s t w, X s t 0 w = 1) ∧
      (∀ s u t w, X s t 1 w = X s u 1 w + X u t 1 w) ∧
      (∀ s u t w, X s t 2 w =
        X s u 2 w + X u t 2 w + tensorLevelOneOuter (X s u 1) (X u t 1) w) := by
  rw [isTensorChenMultiplicative_iff]
  constructor
  · rintro ⟨h0, hmul⟩
    have h0' : ∀ s t w, X s t 0 w = 1 := fun s t w ↦ congrFun (h0 s t) w
    refine ⟨h0', fun s u t w ↦ ?_, fun s u t w ↦ ?_⟩
    · rw [← hmul s u t, tensorMul_stepTwo_one (h0' s u) (h0' u t)]
    · rw [← hmul s u t, tensorMul_stepTwo_two (h0' s u) (h0' u t)]; ring
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun s t ↦ funext (h0 s t), fun s u t ↦ ?_⟩
    funext ⟨k, hk⟩ w; match k with
    | 0 => change tensorMul (X s u) (X u t) 0 w = X s t 0 w
           rw [tensorMul_stepTwo_zero, h0, h0, h0, one_mul]
    | 1 => change tensorMul (X s u) (X u t) 1 w = X s t 1 w
           rw [tensorMul_stepTwo_one (h0 s u) (h0 u t), h1 s u t w]
    | 2 => change tensorMul (X s u) (X u t) 2 w = X s t 2 w
           rw [tensorMul_stepTwo_two (h0 s u) (h0 u t), h2 s u t w]; ring

/-- Every $C^1$ path's step-2 signature takes values in $G^{(2)}(\mathbb{R}^d)$ for all $s, t$. -/
theorem isStepTwoGeometricTensor_smoothSignature {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (s t : ℝ) : IsStepTwoGeometricTensor (smoothSignature 2 x s t) := by
  refine isStepTwoGeometricTensor_iff_symm.mpr ⟨fun _ ↦ rfl, fun (w : Fin 2 → Fin d) ↦ ?_⟩
  simp only [smoothSignature_apply, Fin.val_two, Fin.val_one, tensorLevelTwoTranspose_apply,
    tensorLevelOneOuter_apply]
  rw [smoothSignatureLevel_one hx s t, smoothSignatureLevel_one hx s t,
    smoothSignatureLevel_succ, smoothSignatureLevel_succ]
  have hf : ∀ u, HasDerivAt (fun r ↦ (x r (w 0) - x s (w 0)) * (x r (w 1) - x s (w 1)))
      ((x u (w 0) - x s (w 0)) * deriv x u (w 1) +
        (x u (w 1) - x s (w 1)) * deriv x u (w 0)) u := fun u ↦
    (((hasDerivAt_coord_of_contDiff hx (w 0) u).sub_const _).mul
      ((hasDerivAt_coord_of_contDiff hx (w 1) u).sub_const _)).congr_deriv (by ring)
  have hc0 : Continuous (fun u ↦ (x u (w 0) - x s (w 0)) * deriv x u (w 1)) :=
    (((continuous_apply (w 0)).comp hx.continuous).sub continuous_const).mul
      ((continuous_apply (w 1)).comp (hx.continuous_deriv le_rfl))
  have hc1 : Continuous (fun u ↦ (x u (w 1) - x s (w 1)) * deriv x u (w 0)) :=
    (((continuous_apply (w 1)).comp hx.continuous).sub continuous_const).mul
      ((continuous_apply (w 0)).comp (hx.continuous_deriv le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf u)
    ((hc0.add hc1).intervalIntegrable s t)
  rw [intervalIntegral.integral_add (hc0.intervalIntegrable s t) (hc1.intervalIntegrable s t),
    sub_self, zero_mul, sub_zero] at hftc
  have hL1 : ∀ u, smoothSignatureLevel x 1 s u (fun i ↦ w i.castSucc) * deriv x u (w (Fin.last 1)) =
      (x u (w 0) - x s (w 0)) * deriv x u (w 1) := fun u ↦ by
    rw [smoothSignatureLevel_one hx]; rfl
  have hL2 : ∀ u, smoothSignatureLevel x 1 s u
      (fun i ↦ (fun k : Fin 2 ↦ if k.1 = 0 then w 1 else w 0) i.castSucc) *
      deriv x u ((fun k : Fin 2 ↦ if k.1 = 0 then w 1 else w 0) (Fin.last 1)) =
      (x u (w 1) - x s (w 1)) * deriv x u (w 0) := fun u ↦ by
    rw [smoothSignatureLevel_one hx]; rfl
  simp_rw [hL1, hL2]; exact hftc

/-- Positive `[Nontrivial]` witness for `IsStepTwoGeometricTensor` on $\mathbb{R}^2$ with nonzero
level-1 component and nonzero antisymmetric Lévy area. -/
theorem exists_isStepTwoGeometricTensor_nontrivial :
    ∃ g : TruncatedTensor 2 2, IsStepTwoGeometricTensor g ∧ g ≠ tensorOne 2 2 ∧
      g 2 ![0, 1] ≠ g 2 ![1, 0] := by
  let ξ : TruncatedTensor 2 2 := fun k w ↦ match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => if w 0 = 0 ∧ w 1 = 1 then 1 else if w 0 = 1 ∧ w 1 = 0 then -1 else 0
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨n, hn⟩ ↦ by interval_cases n <;> simp
  have hlie : IsStepTwoLieElement ξ := ⟨fun _ ↦ rfl, fun (w : Fin 2 → Fin 2) ↦ by
    change ξ 2 w + ξ 2 (fun k : Fin 2 ↦ if k.1 = 0 then w 1 else w 0) = 0
    rcases hfin2 (w 0) with h0 | h0 <;> rcases hfin2 (w 1) with h1 | h1 <;> simp [ξ, h0, h1]⟩
  refine ⟨stepTwoExp ξ, ⟨ξ, hlie, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (congrFun h 1) (fun _ ↦ 0)
    simp [stepTwoExp_one_level, tensorOne_apply, ξ] at h1
  · simp [stepTwoExp_two_level, tensorLevelOneOuter_apply, ξ] at h; norm_num at h

/-- Negative `[Nontrivial]` witness for `IsStepTwoGeometricTensor` on $\mathbb{R}^2$. -/
theorem exists_not_isStepTwoGeometricTensor_nontrivial :
    ∃ g : TruncatedTensor 2 2, (∀ w, g 0 w = 1) ∧ ¬ IsStepTwoGeometricTensor g := by
  let g : TruncatedTensor 2 2 := fun k _ ↦ match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
  refine ⟨g, fun _ ↦ rfl, fun hg ↦ ?_⟩
  have h := (isStepTwoGeometricTensor_iff_symm.mp hg).2 ![0, 0]
  simp [g, tensorLevelTwoTranspose_apply, tensorLevelOneOuter_apply] at h

end StepTwoAlgebra

/-! ### Smooth-signature invariances, density, and continuous level-1 path extraction -/

section SmoothAndLevelOne
variable {d : ℕ}

/-- Pointwise coordinate difference at ordered endpoints $s \le t$ is bounded by the $p$-variation
distance on `PRoughPath d hp a b`. -/
theorem abs_sub_le_dist_pRoughPath {p : ℝ} {hp : 1 ≤ p} {a b : ℝ} (X Y : PRoughPath d hp a b)
    {s t : Set.Icc a b} (hst : s ≤ t) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1) (w : Fin k.1 → Fin d) :
    |X.toFun s t k w - Y.toFun s t k w| ≤ dist X Y := by
  have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
  have hle : ‖X.toFun s t k - Y.toFun s t k‖ₑ ≤ ePVarDist p X.toFun Y.toFun := by
    rw [ePVarDist_def]
    exact (enorm_le_ePVar_of_le hq (fun u v ↦ X.toFun u v k - Y.toFun u v k) hst).trans
      (Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
        ePVar (p / (j.1 : ℝ)) (fun u v ↦ X.toFun u v j - Y.toFun u v j))
        (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  have hnorm : ‖X.toFun s t k - Y.toFun s t k‖ ≤ dist X Y := by
    rw [dist_pRoughPath_eq, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne hle
  exact (show |X.toFun s t k w - Y.toFun s t k w| ≤ ‖X.toFun s t k - Y.toFun s t k‖ from by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (X.toFun s t k - Y.toFun s t k) w).trans hnorm

private lemma exists_smoothPRoughPath_tendsto {p : ℝ} {hp : 1 ≤ p} {a b : ℝ}
    (X : GeometricPRoughPath d hp a b) :
    ∃ (xn : ℕ → ℝ → Fin d → ℝ) (hxn : ∀ n, ContDiff ℝ 1 (xn n)),
      Tendsto (fun n ↦ smoothPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X.1) := by
  have hmem : ∀ n : ℕ, ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x),
      dist X.1 (smoothPRoughPath hp a b x hx) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp X.2 ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨x, hx, hd⟩
  choose xn hxn hd using hmem
  refine ⟨xn, hxn, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : ((n : ℝ) + 1)⁻¹ < ε := by
    rw [inv_lt_comm₀ (by positivity) hε]
    exact hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))
  rw [dist_comm]; exact (hd n).trans hlt

/-- Every geometric $p$-rough path with $p \ge 2$ has step-2 truncation in $G^{(2)}(\mathbb{R}^d)$
at every pair $(s, t) \in [a, b]^2$. -/
theorem isStepTwoGeometricTensor_truncateToStepTwo_geometricPRoughPath {p : ℝ} {hp : 1 ≤ p}
    (hp2 : 2 ≤ p) {a b : ℝ} (X : GeometricPRoughPath d hp a b) (s t : Set.Icc a b) :
    IsStepTwoGeometricTensor (truncateToStepTwo (Nat.le_floor hp2) (X.1.toFun s t)) := by
  have hN : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hle_case : ∀ u v : Set.Icc a b, u ≤ v →
      IsStepTwoGeometricTensor (truncateToStepTwo hN (X.1.toFun u v)) := by
    intro u v huv
    obtain ⟨xn, hxn, htend⟩ := exists_smoothPRoughPath_tendsto X
    have hcoord : ∀ (k : Fin 3) (_ : 1 ≤ k.1) (ξ : Fin k.1 → Fin d),
        Tendsto (fun n ↦ smoothSignature 2 (xn n) u.1 v.1 k ξ) atTop
          (𝓝 (truncateToStepTwo hN (X.1.toFun u v) k ξ)) := fun k hk ξ ↦ by
      rw [Metric.tendsto_nhds] at htend ⊢; intro ε hε
      filter_upwards [htend ε hε] with n hn
      exact (abs_sub_le_dist_pRoughPath (smoothPRoughPath hp a b (xn n) (hxn n)) X.1 huv
        (k := ⟨k.1, by omega⟩) hk ξ).trans_lt hn
    refine isStepTwoGeometricTensor_iff_symm.mpr ⟨fun w ↦ congrFun (X.1.hasFinitePVar.1.1 u v) w,
      fun (w : Fin 2 → Fin d) ↦ ?_⟩
    have hL := (hcoord 2 (by decide) w).add
      (hcoord 2 (by decide) (fun k ↦ if k.1 = 0 then w 1 else w 0))
    have hR := (hcoord 1 (by decide) (fun _ ↦ w 0)).mul (hcoord 1 (by decide) (fun _ ↦ w 1))
    have heq : ∀ n, smoothSignature 2 (xn n) u.1 v.1 2 w +
        smoothSignature 2 (xn n) u.1 v.1 2 (fun k ↦ if k.1 = 0 then w 1 else w 0) =
        smoothSignature 2 (xn n) u.1 v.1 1 (fun _ ↦ w 0) *
          smoothSignature 2 (xn n) u.1 v.1 1 (fun _ ↦ w 1) := fun n ↦
      (isStepTwoGeometricTensor_iff_symm.mp
        (isStepTwoGeometricTensor_smoothSignature (hxn n) u.1 v.1)).2 w
    exact tendsto_nhds_unique hL (hR.congr fun n ↦ (heq n).symm)
  rcases le_total s t with hst | hts
  · exact hle_case s t hst
  · have h0 : ∀ w, truncateToStepTwo hN (X.1.toFun t s) 0 w = 1 :=
      fun w ↦ congrFun (X.1.hasFinitePVar.1.1 t s) w
    have hinv : truncateToStepTwo hN (X.1.toFun s t) =
        stepTwoTensorInv (truncateToStepTwo hN (X.1.toFun t s)) :=
      tensorMul_left_cancel_of_eq_one h0 (by
        rw [← truncateToStepTwo_tensorMul, X.1.hasFinitePVar.1.2 t s t,
          X.1.hasFinitePVar.1.diag_eq_tensorOne t, truncateToStepTwo_tensorOne])
        (tensorMul_stepTwoTensorInv h0)
    rw [hinv]; exact (hle_case t s hts).inv

/-- Two $C^1$ paths whose derivatives agree on $[a, b]$ have identical smooth signatures on
$[a, b]$. -/
theorem smoothSignatureLevel_congr_deriv {a b : ℝ} {x y : ℝ → Fin d → ℝ}
    (hderiv : ∀ u ∈ Set.Icc a b, deriv x u = deriv y u) :
    ∀ (k : ℕ) {s t : ℝ}, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      smoothSignatureLevel x k s t = smoothSignatureLevel y k s t
  | 0, _, _, _, _ => rfl
  | k + 1, s, t, hs, ht => by
    funext w; rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Icc a b := Set.uIcc_subset_Icc hs ht hu
    rw [smoothSignatureLevel_congr_deriv hderiv k hs hu_mem, hderiv u hu_mem]

/-- Two $C^1$ paths whose derivatives agree on $[a, b]$ induce the same `smoothPRoughPath`. -/
theorem smoothPRoughPath_congr_deriv {p : ℝ} (hp : 1 ≤ p) {a b : ℝ}
    {x y : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hderiv : ∀ u ∈ Set.Icc a b, deriv x u = deriv y u) :
    smoothPRoughPath hp a b x hx = smoothPRoughPath hp a b y hy :=
  PRoughPath.ext (funext fun s ↦ funext fun t ↦ funext fun k ↦
    smoothSignatureLevel_congr_deriv hderiv k.1 s.2 t.2)

/-- Adding a constant vector does not change `smoothPRoughPath`. -/
theorem smoothPRoughPath_add_const {p : ℝ} (hp : 1 ≤ p) (a b : ℝ)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (c : Fin d → ℝ) :
    smoothPRoughPath hp a b (fun t ↦ x t + c) (hx.add contDiff_const) =
      smoothPRoughPath hp a b x hx :=
  smoothPRoughPath_congr_deriv hp _ hx fun u _ ↦
    ((hx.differentiable one_ne_zero u).hasDerivAt.add_const c).deriv

/-- Homogeneous degree-$k$ scaling $S^{(k)}(c \cdot x)_{s,t} = c^k S^{(k)}(x)_{s,t}$. -/
theorem smoothSignatureLevel_smul {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) (c : ℝ) :
    ∀ (k : ℕ) (s t : ℝ) (w : Fin k → Fin d),
      smoothSignatureLevel (fun r ↦ c • x r) k s t w = c ^ k * smoothSignatureLevel x k s t w
  | 0, _, _, _ => by simp
  | k + 1, s, t, w => by
    rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hd : deriv (fun r ↦ c • x r) u = c • deriv x u :=
      ((hx.differentiable one_ne_zero u).hasDerivAt.const_smul c).deriv
    rw [smoothSignatureLevel_smul hx c k s u, hd, Pi.smul_apply, smul_eq_mul, pow_succ]; ring

/-- Smooth rough-path lifts are dense in `GeometricPRoughPath d hp a b`. -/
theorem dense_smoothGeometricPRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    Dense { X : GeometricPRoughPath d hp a b |
      ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x), X = smoothGeometricPRoughPath hp a b x hx } :=
  fun X ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp X.2 ε hε
    exact ⟨smoothGeometricPRoughPath hp a b x hx, ⟨x, hx, rfl⟩, hdist⟩

section LevelOnePath
variable {p : ℝ} {hp : 1 ≤ p} {a b : ℝ} (hab : a ≤ b)

/-- Continuous level-1 path extraction $t \mapsto y_0 + X_{a, t}^{(1)} \in C([a, b], \mathbb{R}^d)$
for a geometric $p$-rough path on $[a, b]$. -/
noncomputable def geometricRoughPathLevelOnePath
    (y₀ : Fin d → ℝ) (X : GeometricPRoughPath d hp a b) : C(Set.Icc a b, Fin d → ℝ) :=
  ⟨fun t j ↦ y₀ j + X.1.toFun ⟨a, le_rfl, hab⟩ t
      ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j), by
    let k1 : Fin (⌊p⌋₊ + 1) := ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩
    obtain ⟨xn, hxn, htend⟩ := exists_smoothPRoughPath_tendsto X
    have hunif : TendstoUniformly (fun n (t : Set.Icc a b) j ↦ y₀ j + (xn n t.1 j - xn n a j))
        (fun t j ↦ y₀ j + X.1.toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j)) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with n hn t
      rw [dist_comm, dist_eq_norm]
      refine ((pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun j ↦ ?_).trans_lt hn
      have hlv : (smoothPRoughPath hp a b (xn n) (hxn n)).toFun ⟨a, le_rfl, hab⟩ t k1 (fun _ ↦ j) =
          xn n t.1 j - xn n a j := smoothSignatureLevel_one (hxn n) a t.1 (fun _ ↦ j)
      simpa only [Pi.sub_apply, Real.norm_eq_abs, add_sub_add_left_eq_sub, hlv] using
        abs_sub_le_dist_pRoughPath (smoothPRoughPath hp a b (xn n) (hxn n)) X.1
          (show (⟨a, le_rfl, hab⟩ : Set.Icc a b) ≤ t from t.2.1) (k := k1) le_rfl (fun _ ↦ j)
    exact hunif.continuous (Eventually.of_forall fun n ↦ continuous_pi fun j ↦
      continuous_const.add (((continuous_apply j).comp
        ((hxn n).continuous.comp continuous_subtype_val)).sub continuous_const)).frequently⟩

/-- Definitional unfolding of `geometricRoughPathLevelOnePath`. -/
lemma geometricRoughPathLevelOnePath_def
    (y₀ : Fin d → ℝ) (X : GeometricPRoughPath d hp a b) (t : Set.Icc a b) (j : Fin d) :
    geometricRoughPathLevelOnePath hab y₀ X t j =
      y₀ j + X.1.toFun ⟨a, le_rfl, hab⟩ t
        ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j) := rfl

/-- Evaluation of `geometricRoughPathLevelOnePath` at time $t$ and coordinate $j$. -/
@[simp, grind =]
theorem geometricRoughPathLevelOnePath_apply
    (y₀ : Fin d → ℝ) (X : GeometricPRoughPath d hp a b) (t : Set.Icc a b) (j : Fin d) :
    geometricRoughPathLevelOnePath hab y₀ X t j =
      y₀ j + X.1.toFun ⟨a, le_rfl, hab⟩ t
        ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j) := rfl

/-- Initial value of `geometricRoughPathLevelOnePath` at $t = a$ equals $y_0$. -/
@[simp, grind =]
theorem geometricRoughPathLevelOnePath_init (y₀ : Fin d → ℝ) (X : GeometricPRoughPath d hp a b) :
    geometricRoughPathLevelOnePath hab y₀ X ⟨a, le_rfl, hab⟩ = y₀ := by
  funext j
  rw [geometricRoughPathLevelOnePath_apply, X.1.hasFinitePVar.1.diag_eq_tensorOne, tensorOne_apply]
  simp

/-- On a smooth rough lift, `geometricRoughPathLevelOnePath` recovers $y_0 + (x(t) - x(a))$. -/
theorem geometricRoughPathLevelOnePath_smooth
    (y₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x) (t : Set.Icc a b) :
    geometricRoughPathLevelOnePath hab y₀ (smoothGeometricPRoughPath hp a b x hx) t =
      y₀ + (x t.1 - x a) := by
  funext j; rw [geometricRoughPathLevelOnePath_apply]
  change y₀ j + smoothSignatureLevel x 1 a t.1 (fun _ ↦ j) = y₀ j + (x t.1 j - x a j)
  rw [smoothSignatureLevel_one hx]

/-- On the trivial geometric rough path, `geometricRoughPathLevelOnePath` is constant at $y_0$. -/
theorem geometricRoughPathLevelOnePath_trivial (y₀ : Fin d → ℝ) :
    geometricRoughPathLevelOnePath hab y₀ (trivialGeometricPRoughPath d hp a b) =
      ContinuousMap.const (Set.Icc a b) y₀ := by
  ext t j; rw [trivialGeometricPRoughPath_def, geometricRoughPathLevelOnePath_smooth]; simp

/-- 1-Lipschitz bound for `geometricRoughPathLevelOnePath` into $C([a, b], \mathbb{R}^d)$. -/
theorem dist_geometricRoughPathLevelOnePath_le
    (y₀ y₁ : Fin d → ℝ) (X Y : GeometricPRoughPath d hp a b) :
    dist (geometricRoughPathLevelOnePath hab y₀ X) (geometricRoughPathLevelOnePath hab y₁ Y) ≤
      ‖y₀ - y₁‖ + dist X Y := by
  rw [ContinuousMap.dist_le (add_nonneg (norm_nonneg _) dist_nonneg)]; intro t; rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) dist_nonneg)).mpr fun j ↦ ?_
  rw [Pi.sub_apply, geometricRoughPathLevelOnePath_apply, geometricRoughPathLevelOnePath_apply,
    Real.norm_eq_abs, show y₀ j + _ - (y₁ j + _) = (y₀ j - y₁ j) +
      (X.1.toFun ⟨a, le_rfl, hab⟩ t ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j) -
       Y.1.toFun ⟨a, le_rfl, hab⟩ t ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩ (fun _ ↦ j))
      by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y₀ - y₁) j)
    (abs_sub_le_dist_pRoughPath X.1 Y.1 t.2.1 le_rfl (fun _ ↦ j)))

/-- Joint continuity of `(y₀, X) ↦ geometricRoughPathLevelOnePath hab y₀ X`. -/
theorem continuous_geometricRoughPathLevelOnePath :
    Continuous (fun q : (Fin d → ℝ) × GeometricPRoughPath d hp a b ↦
      geometricRoughPathLevelOnePath hab q.1 q.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p₁ p₂ ↦ ?_).continuous
  calc dist (geometricRoughPathLevelOnePath hab p₁.1 p₁.2)
        (geometricRoughPathLevelOnePath hab p₂.1 p₂.2)
      ≤ ‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2 := dist_geometricRoughPathLevelOnePath_le hab ..
    _ = dist p₁.1 p₂.1 + dist p₁.2 p₂.2 := by rw [dist_eq_norm]
    _ ≤ dist p₁ p₂ + dist p₁ p₂ := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = (2 : NNReal) * dist p₁ p₂ := by push_cast; ring

end LevelOnePath
end SmoothAndLevelOne

/-! ### Under standard Lean axioms, probabilistic and topological transfer theorems -/

section TransferTheorems

/-- **Convergence-in-measure transfer under maps Lipschitz on bounded metric balls**: on any finite
measure space, if $f_i \to g$ in measure along a filter $l$, $g$ is a.e. measurable, and
$\Phi : X \to Z$ is Lipschitz on every closed ball $\overline{B}(x_0, R)$, then
$\Phi \circ f_i \to \Phi \circ g$ in measure along $l$. -/
theorem tendstoInMeasure_comp_of_lipschitzOn_ball {Ω ι X Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoMetricSpace Z] (x₀ : X) {Φ : X → Z}
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x₁ x₂ : X, dist x₁ x₀ ≤ R → dist x₂ x₀ ≤ R → dist (Φ x₁) (Φ x₂) ≤ L * dist x₁ x₂)
    {f : ι → Ω → X} {l : Filter ι} {g : Ω → X} (hg : AEMeasurable g P)
    (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ Φ (f i ω)) l (fun ω ↦ Φ (g ω)) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  let E : ℕ → Set Ω := fun k ↦ g ⁻¹' (Metric.closedBall x₀ (k : ℝ))ᶜ
  have hnull : ∀ k : ℕ, NullMeasurableSet (E k) P := fun k ↦
    hg.nullMeasurable Metric.isClosed_closedBall.isOpen_compl.measurableSet
  have hanti : Antitone E := fun i j hij ω hω ↦ by
    simp only [E, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hω ⊢
    exact (Nat.cast_le.mpr hij).trans_lt hω
  have hinter : (⋂ k : ℕ, E k) = ∅ := by
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall,
      not_le, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt (dist (g ω) x₀); exact ⟨k, hk.le⟩
  have htail : Tendsto (fun k : ℕ ↦ P (E k)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hnull hanti ⟨0, measure_ne_top P (E 0)⟩
    rwa [hinter, measure_empty] at h
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp htail) (δ / 2) hδ2
  have hK_le : P (E K) ≤ δ / 2 := hK K le_rfl
  obtain ⟨L, _, hL⟩ := hlip ((K : ℝ) + 1) (by positivity)
  set L' : ℝ := max L 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  set η : ℝ := min 1 (ε / L')
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hf η (lt_min zero_lt_one (div_pos hε hL'_pos))))
    (δ / 2) hδ2] with i hi
  have hsub : {ω : Ω | ε ≤ dist (Φ (f i ω)) (Φ (g ω))} ⊆
      E K ∪ {ω : Ω | η ≤ dist (f i ω) (g ω)} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, E, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall,
      Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    have hgR : dist (g ω) x₀ ≤ (K : ℝ) + 1 := hnot.1.trans (le_add_of_nonneg_right zero_le_one)
    have hfR : dist (f i ω) x₀ ≤ (K : ℝ) + 1 := (dist_triangle (f i ω) (g ω) x₀).trans
      (by linarith [hnot.2.le.trans (min_le_left 1 (ε / L')), hnot.1])
    have hd : dist (Φ (f i ω)) (Φ (g ω)) ≤ L' * dist (f i ω) (g ω) :=
      (hL (f i ω) (g ω) hfR hgR).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) dist_nonneg)
    exact not_lt_of_ge hω (hd.trans_lt
      ((mul_lt_mul_of_pos_left (hnot.2.trans_le (min_le_right _ _)) hL'_pos).trans_eq
        (mul_div_cancel₀ ε hL'_pos.ne')))
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hK_le hi).trans_eq (ENNReal.add_halves δ))

/-- **Topological support pushforward for a dense generating family**: if $\Phi : X \to Y$ is
continuous between Borel spaces, $\mu.\mathrm{support}$ is conull, and
$\mu.\mathrm{support} = \overline{D}$, then
$\mathrm{supp}(\mu \circ \Phi^{-1}) = \overline{\Phi(D)}$. -/
theorem support_map_eq_closure_image_of_closure {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} (hμ : μ.support ∈ ae μ) {Φ : X → Y} (hΦ : Continuous Φ)
    {D : Set X} (hD : μ.support = closure D) : (μ.map Φ).support = closure (Φ '' D) := by
  rw [Measure.support_map_eq_closure_image μ hμ hΦ, hD]
  exact Set.Subset.antisymm
    (closure_minimal (image_closure_subset_closure_image hΦ) isClosed_closure)
    (closure_mono (Set.image_mono subset_closure))

/-- **Full-support pushforward identity**: if $\Phi : X \to Y$ is continuous between Borel spaces,
$\mathrm{supp}(\mu) = X$, and $D \subseteq X$ is dense, then
$\mathrm{supp}(\mu \circ \Phi^{-1}) = \overline{\Phi(D)}$. -/
theorem support_map_eq_closure_image_of_dense {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {Φ : X → Y} (hΦ : Continuous Φ)
    (hsupp : μ.support = Set.univ) {D : Set X} (hD : Dense D) :
    (μ.map Φ).support = closure (Φ '' D) :=
  support_map_eq_closure_image_of_closure (by simp [hsupp]) hΦ (hsupp.trans hD.closure_eq.symm)

end TransferTheorems

/-! ### Level-1 Itô–Lyons map, ODE uniqueness, and probabilistic Wong–Zakai theorems -/

section ItoLyonsLevelOneAndWongZakai
variable {d e : ℕ} {p γ M : ℝ}

section LevelOneAPI
variable (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ} (hab : a ≤ b)
  (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)

/-- Canonical continuous **level-1 Itô–Lyons solution path**
$(y_0, \mathbf{X}) \mapsto \bigl(t \mapsto y_0 + \Phi_V(y_0, \mathbf{X})_{a, t}^{(1)}\bigr) \in
C([a, b], \mathbb{R}^e)$. -/
noncomputable def itoLyonsLevelOnePath
    (q : (Fin e → ℝ) × GeometricPRoughPath d hp a b) : C(Set.Icc a b, Fin e → ℝ) :=
  geometricRoughPathLevelOnePath hab q.1 (itoLyonsMap hp hγ a b V hV q)

/-- Definitional unfolding of `itoLyonsLevelOnePath`. -/
lemma itoLyonsLevelOnePath_def (q : (Fin e → ℝ) × GeometricPRoughPath d hp a b) :
    itoLyonsLevelOnePath hp hγ hab V hV q =
      geometricRoughPathLevelOnePath hab q.1 (itoLyonsMap hp hγ a b V hV q) := rfl

/-- Initial value of `itoLyonsLevelOnePath` at $t = a$ equals $y_0$. -/
theorem itoLyonsLevelOnePath_init (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b) :
    itoLyonsLevelOnePath hp hγ hab V hV (y₀, X) ⟨a, le_rfl, hab⟩ = y₀ :=
  geometricRoughPathLevelOnePath_init hab y₀ _

/-- On every $C^1$ driver $x$, `itoLyonsLevelOnePath` agrees on $[a, b]$ with every classical RDE
solution $y$ of $y' = V(y)(x')$, $y(a) = y_0$. -/
theorem itoLyonsLevelOnePath_smooth_eq (y₀ : Fin e → ℝ) (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x)
    (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V x a b y₀ y) (t : Set.Icc a b) :
    itoLyonsLevelOnePath hp hγ hab V hV (y₀, smoothGeometricPRoughPath hp a b x hx) t = y t.1 := by
  rw [itoLyonsLevelOnePath_def, itoLyonsMap_smooth_eq hp hγ a b V hV y₀ x hx y hy,
    geometricRoughPathLevelOnePath_smooth hab y₀ y hy.1 t, hy.2.1, add_sub_cancel]

/-- Joint continuity of `itoLyonsLevelOnePath` into $C([a, b], \mathbb{R}^e)$. -/
theorem itoLyonsLevelOnePath_continuous : Continuous (itoLyonsLevelOnePath hp hγ hab V hV) :=
  (continuous_geometricRoughPathLevelOnePath hab).comp
    (continuous_fst.prodMk (itoLyonsMap_continuous hp hγ a b V hV))

/-- Local Lipschitz continuity of `itoLyonsLevelOnePath` on every bounded $p$-variation ball. -/
theorem itoLyonsLevelOnePath_lipschitzOn_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p₁ p₂ : (Fin e → ℝ) × GeometricPRoughPath d hp a b,
      dist p₁.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
      dist p₂.2 (trivialGeometricPRoughPath d hp a b) ≤ R →
      dist (itoLyonsLevelOnePath hp hγ hab V hV p₁) (itoLyonsLevelOnePath hp hγ hab V hV p₂) ≤
        L * (‖p₁.1 - p₂.1‖ + dist p₁.2 p₂.2) := by
  obtain ⟨L, hL, hlip⟩ := itoLyonsMap_lipschitzOn_ball hp hγ a b V hV hR
  refine ⟨1 + L, by linarith, fun p₁ p₂ h₁ h₂ ↦ ?_⟩
  rw [itoLyonsLevelOnePath_def, itoLyonsLevelOnePath_def]
  have h1 := dist_geometricRoughPathLevelOnePath_le hab p₁.1 p₂.1
    (itoLyonsMap hp hγ a b V hV p₁) (itoLyonsMap hp hγ a b V hV p₂)
  have h2 := hlip p₁ p₂ h₁ h₂; have hnn : 0 ≤ dist p₁.2 p₂.2 := dist_nonneg; linarith

/-- **Deterministic Wong–Zakai convergence in $C([a, b], \mathbb{R}^e)$**: convergence of initial
values and smooth rough-path lifts implies uniform convergence of classical ODE trajectories. -/
theorem tendsto_itoLyonsLevelOnePath_of_smoothApproximation {y₀ : Fin e → ℝ}
    {X : GeometricPRoughPath d hp a b} {y₀n : ℕ → Fin e → ℝ} {xn : ℕ → ℝ → Fin d → ℝ}
    (hxn : ∀ n, ContDiff ℝ 1 (xn n)) {yn : ℕ → ℝ → Fin e → ℝ}
    (hyn : ∀ n, IsClassicalRDESolution V (xn n) a b (y₀n n) (yn n))
    (hy₀ : Tendsto y₀n atTop (𝓝 y₀))
    (hX : Tendsto (fun n ↦ smoothGeometricPRoughPath hp a b (xn n) (hxn n)) atTop (𝓝 X)) :
    Tendsto (fun n ↦ (⟨fun t : Set.Icc a b ↦ yn n t.1,
        (hyn n).1.continuous.comp continuous_subtype_val⟩ : C(Set.Icc a b, Fin e → ℝ)))
      atTop (𝓝 (itoLyonsLevelOnePath hp hγ hab V hV (y₀, X))) :=
  ((itoLyonsLevelOnePath_continuous hp hγ hab V hV).continuousAt.tendsto.comp
    (hy₀.prodMk_nhds hX)).congr fun n ↦ ContinuousMap.ext fun t ↦
      itoLyonsLevelOnePath_smooth_eq hp hγ hab V hV (y₀n n) (xn n) (hxn n) (yn n) (hyn n) t

end LevelOneAPI

/-- Classical uniqueness on $[a, b]$ for controlled ODEs driven by $C^1$ paths under
$V \in \mathrm{Lip}(\gamma)$ ($\gamma > p \ge 1$). -/
theorem classicalRDESolution_unique_on_Icc (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} (hV : IsLipGamma γ M V)
    {y₀ : Fin e → ℝ} {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    {y₁ y₂ : ℝ → Fin e → ℝ} (hy₁ : IsClassicalRDESolution V x a b y₀ y₁)
    (hy₂ : IsClassicalRDESolution V x a b y₀ y₂) {t : ℝ} (ht : t ∈ Set.Icc a b) : y₁ t = y₂ t :=
  (itoLyonsLevelOnePath_smooth_eq hp hγ (ht.1.trans ht.2) V hV y₀ x hx y₁ hy₁ ⟨t, ht⟩).symm.trans
    (itoLyonsLevelOnePath_smooth_eq hp hγ (ht.1.trans ht.2) V hV y₀ x hx y₂ hy₂ ⟨t, ht⟩)

section ProbabilisticWongZakai
variable (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
  (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
  (y₀ : Fin e → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [MeasurableSpace (GeometricPRoughPath d hp a b)]
  [OpensMeasurableSpace (GeometricPRoughPath d hp a b)]

/-- **General convergence in measure for `itoLyonsMap`**: if $X_i \to X$ in finite measure $P$
along any filter $l$, then $\Phi_V(y_0, X_i) \to \Phi_V(y_0, X)$ in $P$-measure in $p$-variation.
-/
theorem tendstoInMeasure_itoLyonsMap {ι : Type*}
    {Xn : ι → Ω → GeometricPRoughPath d hp a b} {l : Filter ι}
    {X : Ω → GeometricPRoughPath d hp a b} (hX : AEMeasurable X P)
    (hconv : TendstoInMeasure P Xn l X) :
    TendstoInMeasure P (fun i ω ↦ itoLyonsMap hp hγ a b V hV (y₀, Xn i ω)) l
      (fun ω ↦ itoLyonsMap hp hγ a b V hV (y₀, X ω)) :=
  tendstoInMeasure_comp_of_lipschitzOn_ball
    (X := GeometricPRoughPath d hp a b) (Z := GeometricPRoughPath e hp a b)
    (Φ := fun Z ↦ itoLyonsMap hp hγ a b V hV (y₀, Z)) (trivialGeometricPRoughPath d hp a b)
    (fun R hR ↦ by
      obtain ⟨L, hL, hlip⟩ := itoLyonsMap_lipschitzOn_ball hp hγ a b V hV hR
      refine ⟨L, hL, fun X₁ X₂ h₁ h₂ ↦ ?_⟩
      have h := hlip (y₀, X₁) (y₀, X₂) h₁ h₂
      dsimp only at h
      rw [sub_self, norm_zero, zero_add] at h
      exact h)
    hX hconv

/-- **Probabilistic Wong–Zakai theorem in $p$-variation**: if smooth random rough-path lifts
converge in finite measure $P$ to $X$, then the classical ODE solution signatures converge in
$P$-measure to $\Phi_V(y_0, X)$ in $p$-variation. -/
theorem wongZakai_tendstoInMeasure_pVar {X : Ω → GeometricPRoughPath d hp a b}
    (hX : AEMeasurable X P) {xn : ℕ → Ω → ℝ → Fin d → ℝ} (hxn : ∀ n ω, ContDiff ℝ 1 (xn n ω))
    {yn : ℕ → Ω → ℝ → Fin e → ℝ} (hyn : ∀ n ω, IsClassicalRDESolution V (xn n ω) a b y₀ (yn n ω))
    (hconv : TendstoInMeasure P
      (fun n ω ↦ smoothGeometricPRoughPath hp a b (xn n ω) (hxn n ω)) atTop X) :
    TendstoInMeasure P (fun n ω ↦ smoothGeometricPRoughPath hp a b (yn n ω) (hyn n ω).1) atTop
      (fun ω ↦ itoLyonsMap hp hγ a b V hV (y₀, X ω)) :=
  (tendstoInMeasure_itoLyonsMap hp hγ V hV y₀ hX hconv).congr_left fun n ↦
    Eventually.of_forall fun ω ↦
      itoLyonsMap_smooth_eq hp hγ a b V hV y₀ (xn n ω) (hxn n ω) (yn n ω) (hyn n ω)

/-- **Probabilistic Wong–Zakai theorem in uniform norm**: under convergence in finite measure $P$
of smooth rough-path lifts to $X$ in $p$-variation, classical ODE trajectories converge in
$P$-measure to `itoLyonsLevelOnePath` in $C([a, b], \mathbb{R}^e)$. -/
theorem wongZakai_tendstoInMeasure_supNorm (hab : a ≤ b) {X : Ω → GeometricPRoughPath d hp a b}
    (hX : AEMeasurable X P) {xn : ℕ → Ω → ℝ → Fin d → ℝ} (hxn : ∀ n ω, ContDiff ℝ 1 (xn n ω))
    {yn : ℕ → Ω → ℝ → Fin e → ℝ} (hyn : ∀ n ω, IsClassicalRDESolution V (xn n ω) a b y₀ (yn n ω))
    (hconv : TendstoInMeasure P
      (fun n ω ↦ smoothGeometricPRoughPath hp a b (xn n ω) (hxn n ω)) atTop X) :
    TendstoInMeasure P
      (fun n ω ↦ (⟨fun t : Set.Icc a b ↦ yn n ω t.1,
        (hyn n ω).1.continuous.comp continuous_subtype_val⟩ : C(Set.Icc a b, Fin e → ℝ)))
      atTop (fun ω ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, X ω)) :=
  (tendstoInMeasure_comp_of_lipschitzOn_ball
    (X := GeometricPRoughPath d hp a b) (Z := C(Set.Icc a b, Fin e → ℝ))
    (Φ := fun Z ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, Z))
    (trivialGeometricPRoughPath d hp a b)
    (fun R hR ↦ by
      obtain ⟨L, hL, hlip⟩ := itoLyonsLevelOnePath_lipschitzOn_ball hp hγ hab V hV hR
      refine ⟨L, hL, fun X₁ X₂ h₁ h₂ ↦ ?_⟩
      have h := hlip (y₀, X₁) (y₀, X₂) h₁ h₂
      dsimp only at h
      rw [sub_self, norm_zero, zero_add] at h
      exact h)
    hX hconv).congr_left fun n ↦ Eventually.of_forall fun ω ↦ ContinuousMap.ext fun t ↦
      itoLyonsLevelOnePath_smooth_eq hp hγ hab V hV y₀ (xn n ω) (hxn n ω) (yn n ω) (hyn n ω) t

end ProbabilisticWongZakai
end ItoLyonsLevelOneAndWongZakai

/-! ### Stroock–Varadhan topological support theorems -/

section StroockVaradhan
variable {d e : ℕ} {p γ M : ℝ} (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
  (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
  (y₀ : Fin e → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace (GeometricPRoughPath d hp a b)]

private lemma full_support_eq_closure_univ {X : Ω → GeometricPRoughPath d hp a b}
    (hsupp : (P.map X).support = Set.univ) :
    (P.map X).support = closure { Z : GeometricPRoughPath d hp a b |
      ∃ h ∈ (Set.univ : Set (ℝ → Fin d → ℝ)), ∃ hh : ContDiff ℝ 1 h,
        Z = smoothGeometricPRoughPath hp a b h hh } := by
  rw [hsupp, ← (dense_smoothGeometricPRoughPath d hp a b).closure_eq]; congr 1; ext Z; simp

variable [BorelSpace (GeometricPRoughPath d hp a b)]

/-- **Stroock–Varadhan support theorem in $p$-variation for a smooth control family
$\mathcal{H}$**: if $\mathrm{supp}(P \circ X^{-1})$ is conull and equals the closure of smooth
lifts of $\mathcal{H}$, then $\mathrm{supp}(P \circ (\Phi_V(y_0, X))^{-1})$ equals the closure of
classical ODE solution signatures driven by $\mathcal{H}$. -/
theorem stroockVaradhan_support_roughPath_of_family
    [MeasurableSpace (GeometricPRoughPath e hp a b)] [BorelSpace (GeometricPRoughPath e hp a b)]
    {X : Ω → GeometricPRoughPath d hp a b} (hX : AEMeasurable X P)
    (hsupp_ae : (P.map X).support ∈ ae (P.map X)) {ℋ : Set (ℝ → Fin d → ℝ)}
    (hsupp_eq : (P.map X).support = closure { Z : GeometricPRoughPath d hp a b |
      ∃ h ∈ ℋ, ∃ hh : ContDiff ℝ 1 h, Z = smoothGeometricPRoughPath hp a b h hh }) :
    (P.map (fun ω ↦ itoLyonsMap hp hγ a b V hV (y₀, X ω))).support =
      closure { Z : GeometricPRoughPath e hp a b |
        ∃ h ∈ ℋ, ContDiff ℝ 1 h ∧ ∃ (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V h a b y₀ y),
          Z = smoothGeometricPRoughPath hp a b y hy.1 } := by
  let Φ : GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b :=
    fun Z ↦ itoLyonsMap hp hγ a b V hV (y₀, Z)
  have hΦ : Continuous Φ :=
    (itoLyonsMap_continuous hp hγ a b V hV).comp (continuous_const.prodMk continuous_id)
  have hmap : P.map (fun ω ↦ Φ (X ω)) = (P.map X).map Φ :=
    (AEMeasurable.map_map_of_aemeasurable hΦ.measurable.aemeasurable hX).symm
  rw [show (fun ω ↦ itoLyonsMap hp hγ a b V hV (y₀, X ω)) = fun ω ↦ Φ (X ω) from rfl, hmap,
    support_map_eq_closure_image_of_closure hsupp_ae hΦ hsupp_eq]
  refine congrArg closure (Set.ext fun Z ↦ ?_)
  constructor
  · rintro ⟨_, ⟨h, hℋ, hh, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).1 y₀ h hh
    exact ⟨h, hℋ, hh, y, hy, itoLyonsMap_smooth_eq hp hγ a b V hV y₀ h hh y hy⟩
  · rintro ⟨h, hℋ, hh, y, hy, rfl⟩
    exact ⟨smoothGeometricPRoughPath hp a b h hh, ⟨h, hℋ, hh, rfl⟩,
      itoLyonsMap_smooth_eq hp hγ a b V hV y₀ h hh y hy⟩

/-- **Stroock–Varadhan support theorem in uniform norm for a smooth control family $\mathcal{H}$**:
the support of the law of `itoLyonsLevelOnePath` in $C([a, b], \mathbb{R}^e)$ equals the uniform
closure of classical ODE trajectories driven by $\mathcal{H}$. -/
theorem stroockVaradhan_support_levelOne_of_family (hab : a ≤ b)
    [MeasurableSpace C(Set.Icc a b, Fin e → ℝ)] [BorelSpace C(Set.Icc a b, Fin e → ℝ)]
    {X : Ω → GeometricPRoughPath d hp a b} (hX : AEMeasurable X P)
    (hsupp_ae : (P.map X).support ∈ ae (P.map X)) {ℋ : Set (ℝ → Fin d → ℝ)}
    (hsupp_eq : (P.map X).support = closure { Z : GeometricPRoughPath d hp a b |
      ∃ h ∈ ℋ, ∃ hh : ContDiff ℝ 1 h, Z = smoothGeometricPRoughPath hp a b h hh }) :
    (P.map (fun ω ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, X ω))).support =
      closure { g : C(Set.Icc a b, Fin e → ℝ) |
        ∃ h ∈ ℋ, ContDiff ℝ 1 h ∧ ∃ y : ℝ → Fin e → ℝ,
          IsClassicalRDESolution V h a b y₀ y ∧ ∀ t : Set.Icc a b, g t = y t.1 } := by
  let Ψ : GeometricPRoughPath d hp a b → C(Set.Icc a b, Fin e → ℝ) :=
    fun Z ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, Z)
  have hΨ : Continuous Ψ :=
    (itoLyonsLevelOnePath_continuous hp hγ hab V hV).comp (continuous_const.prodMk continuous_id)
  have hmap : P.map (fun ω ↦ Ψ (X ω)) = (P.map X).map Ψ :=
    (AEMeasurable.map_map_of_aemeasurable hΨ.measurable.aemeasurable hX).symm
  rw [show (fun ω ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, X ω)) = fun ω ↦ Ψ (X ω) from rfl,
    hmap, support_map_eq_closure_image_of_closure hsupp_ae hΨ hsupp_eq]
  refine congrArg closure (Set.ext fun g ↦ ?_)
  constructor
  · rintro ⟨_, ⟨h, hℋ, hh, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := (lyons_universal_limit_theorem (a := a) (b := b) hp hγ V hV).1 y₀ h hh
    exact ⟨h, hℋ, hh, y, hy, fun t ↦ itoLyonsLevelOnePath_smooth_eq hp hγ hab V hV y₀ h hh y hy t⟩
  · rintro ⟨h, hℋ, hh, y, hy, hg⟩
    refine ⟨smoothGeometricPRoughPath hp a b h hh, ⟨h, hℋ, hh, rfl⟩, ContinuousMap.ext fun t ↦ ?_⟩
    rw [itoLyonsLevelOnePath_smooth_eq hp hγ hab V hV y₀ h hh y hy t, hg t]

/-- **Full-support Stroock–Varadhan theorem in $p$-variation**: if
$\mathrm{supp}(P \circ X^{-1}) = \mathscr{C}^p_g([a, b], \mathbb{R}^d)$, then the support of the
law of $\Phi_V(y_0, X)$ equals the $p$-variation closure of all smooth-driver ODE signatures. -/
theorem stroockVaradhan_support_roughPath
    [MeasurableSpace (GeometricPRoughPath e hp a b)] [BorelSpace (GeometricPRoughPath e hp a b)]
    {X : Ω → GeometricPRoughPath d hp a b} (hX : AEMeasurable X P)
    (hsupp : (P.map X).support = Set.univ) :
    (P.map (fun ω ↦ itoLyonsMap hp hγ a b V hV (y₀, X ω))).support =
      closure { Z : GeometricPRoughPath e hp a b |
        ∃ (h : ℝ → Fin d → ℝ), ContDiff ℝ 1 h ∧
          ∃ (y : ℝ → Fin e → ℝ) (hy : IsClassicalRDESolution V h a b y₀ y),
            Z = smoothGeometricPRoughPath hp a b y hy.1 } :=
  (stroockVaradhan_support_roughPath_of_family hp hγ V hV
    y₀ hX (by simp [hsupp]) (full_support_eq_closure_univ hp hsupp)).trans
    (congrArg closure (Set.ext fun Z ↦ by simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]))

/-- **Full-support Stroock–Varadhan theorem in uniform norm**: if
$\mathrm{supp}(P \circ X^{-1}) = \mathscr{C}^p_g([a, b], \mathbb{R}^d)$, then the support of the
law of `itoLyonsLevelOnePath` equals the uniform closure of all smooth-driver ODE trajectories. -/
theorem stroockVaradhan_support_levelOne (hab : a ≤ b)
    [MeasurableSpace C(Set.Icc a b, Fin e → ℝ)] [BorelSpace C(Set.Icc a b, Fin e → ℝ)]
    {X : Ω → GeometricPRoughPath d hp a b} (hX : AEMeasurable X P)
    (hsupp : (P.map X).support = Set.univ) :
    (P.map (fun ω ↦ itoLyonsLevelOnePath hp hγ hab V hV (y₀, X ω))).support =
      closure { g : C(Set.Icc a b, Fin e → ℝ) |
        ∃ (h : ℝ → Fin d → ℝ), ContDiff ℝ 1 h ∧ ∃ y : ℝ → Fin e → ℝ,
          IsClassicalRDESolution V h a b y₀ y ∧ ∀ t : Set.Icc a b, g t = y t.1 } :=
  (stroockVaradhan_support_levelOne_of_family hp hγ V hV
    y₀ hab hX (by simp [hsupp]) (full_support_eq_closure_univ hp hsupp)).trans
    (congrArg closure (Set.ext fun g ↦ by simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]))

end StroockVaradhan

/-! ### Rigidity and specialization corollaries (additive, zero vector field, trivial driver) -/

section Specializations
variable {d e : ℕ} {p γ M : ℝ}

/-- Under standard Lean axioms, witness: for the zero driver $x \equiv 0$, $t \mapsto y_0$ solves
every classical RDE.
-/
theorem isClassicalRDESolution_trivial_driver
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (a b : ℝ) (y₀ : Fin e → ℝ) :
    IsClassicalRDESolution V (fun _ _ ↦ 0) a b y₀ (fun _ ↦ y₀) :=
  ⟨contDiff_const, rfl, fun t _ ↦ by
    have hx0 : deriv (fun (_ : ℝ) (_ : Fin d) ↦ (0 : ℝ)) t = 0 := deriv_const t (0 : Fin d → ℝ)
    rw [deriv_const t y₀, hx0, map_zero]⟩

/-- Under standard Lean axioms, witness: for $V \equiv 0$, $t \mapsto y_0$ solves the classical
RDE along every $x$. -/
theorem isClassicalRDESolution_zero_vf (x : ℝ → Fin d → ℝ) (a b : ℝ) (y₀ : Fin e → ℝ) :
    IsClassicalRDESolution (0 : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) x a b y₀
      (fun _ ↦ y₀) :=
  ⟨contDiff_const, rfl, fun t _ ↦ by simp [deriv_const]⟩

/-- **Additive RDE rigidity**: for any constant linear vector field $V(y) \equiv A$, `itoLyonsMap`
coincides with the (under standard Lean axioms) pushforward `geometricPRoughPathLinearMap A`. -/
theorem itoLyonsMap_const_eq_geometricPRoughPathLinearMap (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
    (A : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hA : IsLipGamma γ M (fun _ : Fin e → ℝ ↦ A))
    (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b) :
    itoLyonsMap hp hγ a b (fun _ ↦ A) hA (y₀, X) = geometricPRoughPathLinearMap A X := by
  let Ψ : (Fin e → ℝ) × GeometricPRoughPath d hp a b → GeometricPRoughPath e hp a b :=
    fun q ↦ geometricPRoughPathLinearMap A q.2
  have hΨ_cont : Continuous Ψ := by
    let K : NNReal := ⟨max 1 (((d : ℝ) * ‖A‖) ^ ⌊p⌋₊), le_trans zero_le_one (le_max_left _ _)⟩
    exact (LipschitzWith.of_dist_le_mul (K := K)
      (dist_geometricPRoughPathLinearMap_le A)).continuous.comp continuous_snd
  have heq : Ψ = itoLyonsMap hp hγ a b (fun _ ↦ A) hA :=
    eq_itoLyonsMap_of_continuous_of_smooth_eq hp hγ a b (fun _ ↦ A) hA hΨ_cont
      fun y₁ x hx y hy ↦ by
        obtain ⟨hy0, hpush⟩ := geometricPRoughPathLinearMap_smooth_eq (hp := hp) a b A y₁ x hx
        dsimp only [Ψ]; rw [hpush]
        exact Subtype.ext (smoothPRoughPath_congr_deriv hp hy0.1 hy.1 fun u hu ↦ by
          rw [hy0.2.2 u hu, hy.2.2 u hu])
  exact (congrFun heq (y₀, X)).symm

/-- **Zero vector field specialization (rough-path level)**: for $V \equiv 0$, `itoLyonsMap` sends
every $(y_0, X)$ to `trivialGeometricPRoughPath`. -/
theorem itoLyonsMap_zero_vf (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
    (hV0 : IsLipGamma γ M (0 : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)))
    (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b) :
    itoLyonsMap hp hγ a b 0 hV0 (y₀, X) = trivialGeometricPRoughPath e hp a b := by
  change itoLyonsMap hp hγ a b (fun _ ↦ 0) hV0 (y₀, X) = trivialGeometricPRoughPath e hp a b
  rw [itoLyonsMap_const_eq_geometricPRoughPathLinearMap hp hγ 0 hV0 y₀ X]
  refine Subtype.ext (PRoughPath.ext
    (funext fun s ↦ funext fun t ↦ funext fun k ↦ funext fun w ↦ ?_))
  rw [geometricPRoughPathLinearMap_coe, pRoughPathLinearMap_toFun, trivialGeometricPRoughPath_def,
    smoothGeometricPRoughPath_coe, smoothPRoughPath_toFun]
  dsimp only; rw [tensorLinearMap_apply, smoothSignature_apply]
  rcases eq_or_ne k.1 0 with hk0 | hkne
  · obtain rfl : k = 0 := Fin.ext hk0
    change ∑ σ : Fin 0 → Fin d,
        (∏ r : Fin 0, (0 : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (Pi.single (σ r) 1) (w r)) *
          X.1.toFun s t 0 σ = 1
    simp [X.1.hasFinitePVar.1.1 s t]
  · obtain ⟨m, hm⟩ : ∃ m, k.1 = m + 1 := Nat.exists_eq_succ_of_ne_zero hkne
    have hsig0 : smoothSignatureLevel (fun (_ : ℝ) (_ : Fin e) ↦ (0 : ℝ)) k.1 s.1 t.1 w = 0 := by
      revert w; rw [hm]; intro w; rw [smoothSignatureLevel_succ]; simp [deriv_const]
    simp [hsig0, zero_pow hkne]

/-- **Zero vector field specialization (level-1 path)**: for $V \equiv 0$, `itoLyonsLevelOnePath`
is the constant path $t \mapsto y_0$. -/
theorem itoLyonsLevelOnePath_zero_vf (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ} (hab : a ≤ b)
    (hV0 : IsLipGamma γ M (0 : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)))
    (y₀ : Fin e → ℝ) (X : GeometricPRoughPath d hp a b) :
    itoLyonsLevelOnePath hp hγ hab 0 hV0 (y₀, X) = ContinuousMap.const (Set.Icc a b) y₀ := by
  rw [itoLyonsLevelOnePath_def, itoLyonsMap_zero_vf hp hγ hV0 y₀ X,
    geometricRoughPathLevelOnePath_trivial hab y₀]

/-- **Trivial rough driver specialization (rough-path level)**: driving any $\mathrm{Lip}(\gamma)$
vector field by the trivial rough path produces `trivialGeometricPRoughPath`. -/
theorem itoLyonsMap_trivial_driver (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ}
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
    (y₀ : Fin e → ℝ) :
    itoLyonsMap hp hγ a b V hV (y₀, trivialGeometricPRoughPath d hp a b) =
      trivialGeometricPRoughPath e hp a b := by
  rw [trivialGeometricPRoughPath_def,
    itoLyonsMap_smooth_eq hp hγ a b V hV y₀ (fun _ _ ↦ 0) contDiff_const (fun _ ↦ y₀)
      (isClassicalRDESolution_trivial_driver V a b y₀)]
  exact Subtype.ext (smoothPRoughPath_congr_deriv hp contDiff_const contDiff_const fun u _ ↦ by
    rw [deriv_const, deriv_const])

/-- **Trivial rough driver specialization (level-1 path)**: driving any $\mathrm{Lip}(\gamma)$
vector field by the trivial rough path yields the constant trajectory $t \mapsto y_0$. -/
theorem itoLyonsLevelOnePath_trivial_driver (hp : 1 ≤ p) (hγ : p < γ) {a b : ℝ} (hab : a ≤ b)
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V)
    (y₀ : Fin e → ℝ) :
    itoLyonsLevelOnePath hp hγ hab V hV (y₀, trivialGeometricPRoughPath d hp a b) =
      ContinuousMap.const (Set.Icc a b) y₀ := by
  rw [itoLyonsLevelOnePath_def, itoLyonsMap_trivial_driver hp hγ V hV y₀,
    geometricRoughPathLevelOnePath_trivial hab y₀]

end Specializations

end ProbabilityTheory
