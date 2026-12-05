module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.Simpson

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Biquadratic $Q_2$ Finite Element on $[-1, 1]^2$, Edge Continuity, and Simpson Center Inversion

Reference-element algebra and quadrature structure of the nine-node two-dimensional biquadratic
($Q_2$) Lagrange finite element on $[-1, 1]^2$ for functions valued in a real module or normed
space `E` (Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM, 2002, Ch. 2; Brenner
and Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008, Ch. 3):

1. **1D quadratic Lagrange basis on $[-1, 1]$ at $\{-1, 0, 1\}$** (`FiniteElement.nodeRef`,
   `FiniteElement.lagrangeQuadBasis`): Kronecker delta, partition of unity, quadratic reproduction,
   bridge to `Lagrange.basis` / `Lagrange.nodalReconstruct`, Simpson weights $(1/6, 4/6, 1/6)$, and
   sharp Lebesgue constant $5/4$ at $s = \pm 1/2$.
2. **2D tensor-product $Q_2$ reconstruction** (`FiniteElement.q2Reconstruct`): nodal interpolation,
   constants, linearity, biquadratic reproduction, boundary-edge traces, inter-element $C^0$
   continuity, smoothness, and Lebesgue stability $25/16$.
3. **Interior $Q_2$ bubble and center updates** (`FiniteElement.q2InteriorBubble`,
   `FiniteElement.updateCenter`): perturbation identity, boundary vanishing, and $[0, 1]$ bounds.
4. **2D Simpson average and conservative center-node inversion** (`FiniteElement.simpsonAvg2D`,
   `FiniteElement.centerNodeFromAvg`): exact normalized integral over $[-1, 1]^2$, nested
   `Quadrature.simpsonAvg` factorization, and exact center-node inversion.

## Main declarations

* `FiniteElement.nodeRef`, `FiniteElement.lagrangeQuadBasis`,
  `FiniteElement.lagrangeQuadBasis_nodeRef`, `FiniteElement.sum_lagrangeQuadBasis`,
  `FiniteElement.sum_lagrangeQuadBasis_quad`, `FiniteElement.lagrangeQuadBasis_eq_lagrangeBasis`,
  `FiniteElement.half_integral_lagrangeQuadBasis`, `FiniteElement.sum_abs_lagrangeQuadBasis_le`.
* `FiniteElement.q2Reconstruct`, `FiniteElement.q2Reconstruct_nodeRef`,
  `FiniteElement.q2Reconstruct_biquadratic`, `FiniteElement.q2Reconstruct_match_vertical_edge`,
  `FiniteElement.q2Reconstruct_match_horizontal_edge`, `FiniteElement.norm_q2Reconstruct_le`.
* `FiniteElement.q2InteriorBubble`, `FiniteElement.updateCenter`,
  `FiniteElement.q2Reconstruct_updateCenter`, `FiniteElement.q2Reconstruct_updateCenter_boundary`.
* `FiniteElement.simpsonAvg2D`, `FiniteElement.centerNodeFromAvg`,
  `FiniteElement.simpsonAvg2D_updateCenter_centerNodeFromAvg`,
  `FiniteElement.centerNodeFromAvg_simpsonAvg2D`, `FiniteElement.simpsonAvg2D_eq_iff_center_eq`,
  `FiniteElement.quarter_integral_q2Reconstruct_eq_simpsonAvg2D`,
  `FiniteElement.simpsonAvg2D_cell_eq_nested_simpsonAvg`.
-/

public section
noncomputable section

namespace FiniteElement

open Set
open scoped ContDiff

/-! ### 1. One-Dimensional Quadratic Lagrange Basis on `[-1, 1]` -/

section QuadBasis1D

/-- Reference nodes `(-1, 0, 1)` on `[-1, 1]`. -/
def nodeRef : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]

/-- Definitional equation for `nodeRef`. -/
theorem nodeRef_def : nodeRef = ![(-1 : ℝ), 0, 1] := by rfl

/-- First reference node `nodeRef 0 = -1`. -/
@[simp, grind =] theorem nodeRef_zero : nodeRef 0 = -1 := by rfl

/-- Middle reference node `nodeRef 1 = 0`. -/
@[simp, grind =] theorem nodeRef_one : nodeRef 1 = 0 := by rfl

/-- Last reference node `nodeRef 2 = 1`. -/
@[simp, grind =] theorem nodeRef_two : nodeRef 2 = 1 := by rfl

/-- Every reference node belongs to `[-1, 1]`. -/
theorem nodeRef_mem_Icc (a : Fin 3) : nodeRef a ∈ Icc (-1 : ℝ) 1 := by fin_cases a <;> simp

/-- The reference nodes `nodeRef` are strictly increasing. -/
theorem strictMono_nodeRef : StrictMono nodeRef := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The reference nodes `nodeRef` are pairwise distinct. -/
theorem injective_nodeRef : Function.Injective nodeRef := strictMono_nodeRef.injective

/-- One-dimensional quadratic Lagrange basis polynomials on `[-1, 1]` at nodes `{-1, 0, 1}`:
$\ell_0(s) = \frac{1}{2} s (s - 1)$, $\ell_1(s) = 1 - s^2$, $\ell_2(s) = \frac{1}{2} s (s + 1)$. -/
def lagrangeQuadBasis (a : Fin 3) (s : ℝ) : ℝ :=
  match a with
  | 0 => (1 / 2 : ℝ) * s * (s - 1) | 1 => 1 - s ^ 2 | 2 => (1 / 2 : ℝ) * s * (s + 1)

/-- Definitional equation for `lagrangeQuadBasis`. -/
theorem lagrangeQuadBasis_def (a : Fin 3) (s : ℝ) :
    lagrangeQuadBasis a s = match a with
      | 0 => (1 / 2 : ℝ) * s * (s - 1) | 1 => 1 - s ^ 2 | 2 => (1 / 2 : ℝ) * s * (s + 1) := by rfl

/-- Formula for the left quadratic Lagrange basis polynomial $\frac{1}{2} s (s - 1)$. -/
@[simp, grind =] theorem lagrangeQuadBasis_zero (s : ℝ) :
    lagrangeQuadBasis 0 s = (1 / 2 : ℝ) * s * (s - 1) := by rfl

/-- Formula for the center quadratic Lagrange basis polynomial $1 - s^2$. -/
@[simp, grind =] theorem lagrangeQuadBasis_one (s : ℝ) : lagrangeQuadBasis 1 s = 1 - s ^ 2 := by rfl

/-- Formula for the right quadratic Lagrange basis polynomial $\frac{1}{2} s (s + 1)$. -/
@[simp, grind =] theorem lagrangeQuadBasis_two (s : ℝ) :
    lagrangeQuadBasis 2 s = (1 / 2 : ℝ) * s * (s + 1) := by rfl

/-- Kronecker delta property of `lagrangeQuadBasis` at the reference nodes `nodeRef`. -/
@[simp, grind =] theorem lagrangeQuadBasis_nodeRef (a b : Fin 3) :
    lagrangeQuadBasis a (nodeRef b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num

/-- Each `lagrangeQuadBasis` polynomial equals `1` at its own reference node. -/
theorem lagrangeQuadBasis_nodeRef_self (a : Fin 3) : lagrangeQuadBasis a (nodeRef a) = 1 := by simp

/-- Each `lagrangeQuadBasis` polynomial vanishes at the other reference nodes. -/
theorem lagrangeQuadBasis_nodeRef_of_ne {a b : Fin 3} (h : a ≠ b) :
    lagrangeQuadBasis a (nodeRef b) = 0 := by simp [h]

/-- The interior bubble $\ell_1(s) = 1 - s^2$ vanishes at $s = -1$. -/
theorem lagrangeQuadBasis_one_neg_one : lagrangeQuadBasis 1 (-1) = 0 := by norm_num

/-- The interior bubble $\ell_1(s) = 1 - s^2$ vanishes at $s = 1$. -/
theorem lagrangeQuadBasis_one_one : lagrangeQuadBasis 1 1 = 0 := by norm_num

/-- The interior bubble $\ell_1(s) = 1 - s^2$ equals $1$ at $s = 0$. -/
theorem lagrangeQuadBasis_one_zero : lagrangeQuadBasis 1 0 = 1 := by norm_num

/-- On `[-1, 1]`, the interior bubble $\ell_1(s) = 1 - s^2$ is nonnegative. -/
theorem lagrangeQuadBasis_one_nonneg {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ lagrangeQuadBasis 1 s := by rw [lagrangeQuadBasis_one]; nlinarith [hs.1, hs.2]

/-- Globally on `ℝ`, $\ell_1(s) = 1 - s^2 \le 1$. -/
theorem lagrangeQuadBasis_one_le_one (s : ℝ) : lagrangeQuadBasis 1 s ≤ 1 := by
  rw [lagrangeQuadBasis_one]; nlinarith [sq_nonneg s]

/-- On `[-1, 1]`, $|\ell_1(s)| \le 1$. -/
theorem abs_lagrangeQuadBasis_one_le_one {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |lagrangeQuadBasis 1 s| ≤ 1 :=
  (abs_of_nonneg (lagrangeQuadBasis_one_nonneg hs)).trans_le (lagrangeQuadBasis_one_le_one s)

/-- Partition of unity for `lagrangeQuadBasis`. -/
@[simp] theorem sum_lagrangeQuadBasis (s : ℝ) : ∑ a : Fin 3, lagrangeQuadBasis a s = 1 := by
  rw [Fin.sum_univ_three, lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two]
  ring

/-- Linear monomial reproduction by `lagrangeQuadBasis`. -/
theorem sum_lagrangeQuadBasis_mul_nodeRef (s : ℝ) :
    ∑ a : Fin 3, lagrangeQuadBasis a s * nodeRef a = s := by
  rw [Fin.sum_univ_three]; simp only [lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two]; ring

/-- Quadratic monomial reproduction by `lagrangeQuadBasis`. -/
theorem sum_lagrangeQuadBasis_mul_nodeRef_sq (s : ℝ) :
    ∑ a : Fin 3, lagrangeQuadBasis a s * (nodeRef a) ^ 2 = s ^ 2 := by
  rw [Fin.sum_univ_three]; simp only [lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two]; ring

/-- Exact reproduction of an arbitrary quadratic polynomial $c_0 + c_1 s + c_2 s^2$. -/
theorem sum_lagrangeQuadBasis_quad (c₀ c₁ c₂ s : ℝ) :
    ∑ a : Fin 3, lagrangeQuadBasis a s * (c₀ + c₁ * nodeRef a + c₂ * (nodeRef a) ^ 2) =
      c₀ + c₁ * s + c₂ * s ^ 2 := by
  rw [Fin.sum_univ_three]; simp only [lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two]; ring

/-- Exact reproduction of $(c + s h)^k$ for $k \in \{0, 1, 2\}$ on affine node images. -/
theorem sum_lagrangeQuadBasis_affine_pow (k : Fin 3) (c h s : ℝ) :
    ∑ a : Fin 3, lagrangeQuadBasis a s * (c + nodeRef a * h) ^ (k : ℕ) = (c + s * h) ^ (k : ℕ) := by
  fin_cases k <;> simp only [Fin.sum_univ_three, lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two, pow_zero, pow_one] <;> ring

/-- Action of quadratic Lagrange interpolation on the cubic monomial $s \mapsto s^3$. -/
theorem sum_lagrangeQuadBasis_mul_nodeRef_cube (s : ℝ) :
    ∑ a : Fin 3, lagrangeQuadBasis a s * (nodeRef a) ^ 3 = s := by
  rw [Fin.sum_univ_three]; simp only [lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two]; ring

/-- Every `lagrangeQuadBasis a` is `ContDiff ℝ n` for all smoothness orders `n`. -/
theorem contDiff_lagrangeQuadBasis (a : Fin 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n (lagrangeQuadBasis a) := by
  fin_cases a
  · change ContDiff ℝ n (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (s - 1)); fun_prop
  · change ContDiff ℝ n (fun s : ℝ ↦ 1 - s ^ 2); fun_prop
  · change ContDiff ℝ n (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (s + 1)); fun_prop

/-- Every `lagrangeQuadBasis a` is continuous on `ℝ`. -/
theorem continuous_lagrangeQuadBasis (a : Fin 3) : Continuous (lagrangeQuadBasis a) :=
  (contDiff_lagrangeQuadBasis a 0).continuous

/-- `lagrangeQuadBasis a s` coincides with Mathlib's `Lagrange.basis` evaluated at `nodeRef`. -/
theorem lagrangeQuadBasis_eq_lagrangeBasis (a : Fin 3) (s : ℝ) :
    lagrangeQuadBasis a s = (Lagrange.basis Finset.univ nodeRef a).eval s := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by ext x; fin_cases x <;> simp
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by ext x; fin_cases x <;> simp
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by ext x; fin_cases x <;> simp
  fin_cases a
  · change lagrangeQuadBasis 0 s = _; simp [Lagrange.basis, Lagrange.basisDivisor, he0]; ring
  · change lagrangeQuadBasis 1 s = _; simp [Lagrange.basis, Lagrange.basisDivisor, he1]; ring
  · change lagrangeQuadBasis 2 s = _; simp [Lagrange.basis, Lagrange.basisDivisor, he2]; ring

/-- On `nodeRef`, `Lagrange.nodalReconstruct` agrees with `∑ a, lagrangeQuadBasis a s • v a`. -/
theorem nodalReconstruct_nodeRef_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin 3 → E) (s : ℝ) :
    Lagrange.nodalReconstruct nodeRef v s = ∑ a : Fin 3, lagrangeQuadBasis a s • v a := by
  rw [Lagrange.nodalReconstruct_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [lagrangeQuadBasis_eq_lagrangeBasis]

/-- Exact integrals of `lagrangeQuadBasis` over `[-1, 1]`: `(1/3, 4/3, 1/3)`. -/
theorem integral_lagrangeQuadBasis (a : Fin 3) :
    ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis a s = ![(1 / 3 : ℝ), 4 / 3, 1 / 3] a := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s) MeasureTheory.volume (-1) 1 :=
    continuous_id.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2) MeasureTheory.volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  fin_cases a
  · change ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 0 s = 1 / 3
    rw [show lagrangeQuadBasis 0 = fun s : ℝ ↦ (1 / 2 : ℝ) * (s ^ 2 - s) by
        ext s; rw [lagrangeQuadBasis_zero]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi2 hi1,
      integral_pow, integral_id]; norm_num
  · change ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 1 s = 4 / 3
    rw [show lagrangeQuadBasis 1 = fun s : ℝ ↦ (1 : ℝ) - s ^ 2 by ext s; rfl,
      intervalIntegral.integral_sub hi0 hi2, intervalIntegral.integral_const, integral_pow]
    norm_num
  · change ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 2 s = 1 / 3
    rw [show lagrangeQuadBasis 2 = fun s : ℝ ↦ (1 / 2 : ℝ) * (s ^ 2 + s) by
        ext s; rw [lagrangeQuadBasis_two]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi1,
      integral_pow, integral_id]; norm_num

/-- Normalized 1D Simpson weights `(1/6, 4/6, 1/6)` as $\frac{1}{2} \int_{-1}^{1} \ell_a(s)\,ds$. -/
theorem half_integral_lagrangeQuadBasis (a : Fin 3) :
    (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis a s = ![(1 / 6 : ℝ), 4 / 6, 1 / 6] a := by
  rw [integral_lagrangeQuadBasis]; fin_cases a <;> norm_num

/-- Normalized integral of $\ell_0$ over $[-1, 1]$ equals $1/6$. -/
theorem half_integral_lagrangeQuadBasis_zero :
    (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 0 s = 1 / 6 := by
  simpa using half_integral_lagrangeQuadBasis 0

/-- Normalized integral of $\ell_1$ over $[-1, 1]$ equals $4/6$. -/
theorem half_integral_lagrangeQuadBasis_one :
    (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 1 s = 4 / 6 := by
  simpa using half_integral_lagrangeQuadBasis 1

/-- Normalized integral of $\ell_2$ over $[-1, 1]$ equals $1/6$. -/
theorem half_integral_lagrangeQuadBasis_two :
    (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, lagrangeQuadBasis 2 s = 1 / 6 := by
  simpa using half_integral_lagrangeQuadBasis 2

/-- Lower bound `1 ≤ ∑ a, |lagrangeQuadBasis a s|` everywhere on `ℝ`. -/
theorem one_le_sum_abs_lagrangeQuadBasis (s : ℝ) : 1 ≤ ∑ a : Fin 3, |lagrangeQuadBasis a s| :=
  calc (1 : ℝ) = |∑ a : Fin 3, lagrangeQuadBasis a s| := by rw [sum_lagrangeQuadBasis, abs_one]
    _ ≤ ∑ a : Fin 3, |lagrangeQuadBasis a s| := Finset.abs_sum_le_sum_abs _ _

/-- Sharp Lebesgue constant bound `∑ a, |lagrangeQuadBasis a s| ≤ 5 / 4` for `s ∈ [-1, 1]`. -/
theorem sum_abs_lagrangeQuadBasis_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∑ a : Fin 3, |lagrangeQuadBasis a s| ≤ 5 / 4 := by
  rw [Fin.sum_univ_three, lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two,
    abs_of_nonneg (by nlinarith [hs.1, hs.2] : 0 ≤ 1 - s ^ 2)]
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonpos (by nlinarith [hs.2]), abs_of_nonneg (by nlinarith [hs.2])]
    nlinarith [sq_nonneg (s - 1 / 2)]
  · rw [abs_of_nonneg (by nlinarith [hs.1]), abs_of_nonpos (by nlinarith [hs.1])]
    nlinarith [sq_nonneg (s + 1 / 2)]

/-- Sharpness witness: the Lebesgue sum equals `5 / 4` at `s = 1 / 2`. -/
theorem sum_abs_lagrangeQuadBasis_half :
    ∑ a : Fin 3, |lagrangeQuadBasis a (1 / 2)| = 5 / 4 := by rw [Fin.sum_univ_three]; norm_num

/-- Sharpness witness: the Lebesgue sum equals `5 / 4` at `s = -1 / 2`. -/
theorem sum_abs_lagrangeQuadBasis_neg_half :
    ∑ a : Fin 3, |lagrangeQuadBasis a (-1 / 2)| = 5 / 4 := by rw [Fin.sum_univ_three]; norm_num

end QuadBasis1D

/-! ### 2. Two-Dimensional Tensor-Product `Q₂` Reconstruction and Inter-Element Continuity -/

section Q2Reconstruct

section Monoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Tensor-product biquadratic $Q_2$ reconstruction on $[-1, 1]^2$ from nine nodal values
`W : Fin 3 → Fin 3 → E`: $\sum_{a=0}^2 \sum_{b=0}^2 \ell_a(\xi)\,\ell_b(\eta)\,W_{a,b}$. -/
def q2Reconstruct (W : Fin 3 → Fin 3 → E) (ξ η : ℝ) : E :=
  ∑ a : Fin 3, ∑ b : Fin 3, (lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) • W a b

/-- Definitional equation for `q2Reconstruct`. -/
theorem q2Reconstruct_def (W : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct W ξ η =
      ∑ a : Fin 3, ∑ b : Fin 3, (lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) • W a b := by rfl

/-- Nested one-dimensional factorization of `q2Reconstruct` (outer sum in `ξ`, inner sum in `η`). -/
theorem q2Reconstruct_eq_nested (W : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct W ξ η =
      ∑ a : Fin 3, lagrangeQuadBasis a ξ • ∑ b : Fin 3, lagrangeQuadBasis b η • W a b := by
  rw [q2Reconstruct_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.smul_sum, smul_smul]

/-- Commuted nested one-dimensional factorization of `q2Reconstruct` (outer sum in `η`). -/
theorem q2Reconstruct_eq_nested_comm (W : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct W ξ η =
      ∑ b : Fin 3, lagrangeQuadBasis b η • ∑ a : Fin 3, lagrangeQuadBasis a ξ • W a b := by
  rw [q2Reconstruct_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.smul_sum, smul_smul, mul_comm]

/-- Nodal interpolation property of `q2Reconstruct` at `(nodeRef a, nodeRef b)`. -/
@[simp, grind =] theorem q2Reconstruct_nodeRef (W : Fin 3 → Fin 3 → E) (a b : Fin 3) :
    q2Reconstruct W (nodeRef a) (nodeRef b) = W a b := by
  rw [q2Reconstruct_eq_nested]; simp only [lagrangeQuadBasis_nodeRef, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Constant reproduction for `q2Reconstruct`. -/
@[simp] theorem q2Reconstruct_const (c : E) (ξ η : ℝ) : q2Reconstruct (fun _ _ ↦ c) ξ η = c := by
  rw [q2Reconstruct_eq_nested]; simp only [← Finset.sum_smul, sum_lagrangeQuadBasis, one_smul]

/-- Zero preservation for `q2Reconstruct`. -/
@[simp] theorem q2Reconstruct_zero (ξ η : ℝ) : q2Reconstruct (0 : Fin 3 → Fin 3 → E) ξ η = 0 :=
  q2Reconstruct_const (0 : E) ξ η

/-- Additivity of `q2Reconstruct` in the nodal array `W`. -/
theorem q2Reconstruct_add (W₁ W₂ : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct (fun a b ↦ W₁ a b + W₂ a b) ξ η =
      q2Reconstruct W₁ ξ η + q2Reconstruct W₂ ξ η := by
  simp only [q2Reconstruct_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `q2Reconstruct` in the nodal array `W`. -/
theorem q2Reconstruct_smul (c : ℝ) (W : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct (fun a b ↦ c • W a b) ξ η = c • q2Reconstruct W ξ η := by
  simp only [q2Reconstruct_def, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm c]

private lemma sum_lagrangeQuadBasis_tensor_row (w f g α : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → E)
    (hax : ∀ j : Fin 3, ∑ b : Fin 3, w b * g b ^ (j : ℕ) = α j) :
    ∑ b : Fin 3, w b • ∑ i : Fin 3, ∑ j : Fin 3, (f i * g b ^ (j : ℕ)) • c i j =
      ∑ i : Fin 3, ∑ j : Fin 3, (f i * α j) • c i j := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  calc ∑ b : Fin 3, w b * (f i * g b ^ (j : ℕ))
      = f i * ∑ b : Fin 3, w b * g b ^ (j : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = f i * α j := by rw [hax j]

/-- Exact reproduction of every biquadratic polynomial
$\sum_{i=0}^2 \sum_{j=0}^2 (\xi^i \eta^j) \cdot c_{i,j}$ in `E`. -/
theorem q2Reconstruct_biquadratic (c : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    let p : ℝ → ℝ → E :=
      fun u v ↦ ∑ i : Fin 3, ∑ j : Fin 3, (u ^ (i : ℕ) * v ^ (j : ℕ)) • c i j
    q2Reconstruct (fun a b ↦ p (nodeRef a) (nodeRef b)) ξ η = p ξ η := by
  intro p; rw [q2Reconstruct_eq_nested]; dsimp [p]
  have hpow : ∀ (s : ℝ) (j : Fin 3),
      ∑ b : Fin 3, lagrangeQuadBasis b s * (nodeRef b) ^ (j : ℕ) = s ^ (j : ℕ) := fun s j ↦ by
    simpa only [zero_add, mul_one] using sum_lagrangeQuadBasis_affine_pow j 0 1 s
  have hinner : ∀ a : Fin 3,
      (∑ b : Fin 3, lagrangeQuadBasis b η • ∑ i : Fin 3, ∑ j : Fin 3,
          ((nodeRef a) ^ (i : ℕ) * (nodeRef b) ^ (j : ℕ)) • c i j) =
        ∑ i : Fin 3, ∑ j : Fin 3, ((nodeRef a) ^ (i : ℕ) * η ^ (j : ℕ)) • c i j := fun a ↦
    sum_lagrangeQuadBasis_tensor_row (fun b ↦ lagrangeQuadBasis b η)
      (fun i ↦ (nodeRef a) ^ (i : ℕ)) nodeRef (fun j ↦ η ^ (j : ℕ)) c (hpow η)
  simp_rw [hinner, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  calc ∑ a : Fin 3, lagrangeQuadBasis a ξ * ((nodeRef a) ^ (i : ℕ) * η ^ (j : ℕ))
      = η ^ (j : ℕ) * ∑ a : Fin 3, lagrangeQuadBasis a ξ * (nodeRef a) ^ (i : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ξ ^ (i : ℕ) * η ^ (j : ℕ) := by rw [hpow ξ i, mul_comm]

/-- Left-edge restriction: along `ξ = -1`, `q2Reconstruct W` depends only on `W 0 ·`. -/
theorem q2Reconstruct_left_edge (W : Fin 3 → Fin 3 → E) (η : ℝ) :
    q2Reconstruct W (-1) η = ∑ b : Fin 3, lagrangeQuadBasis b η • W 0 b := by
  rw [← nodeRef_zero, q2Reconstruct_eq_nested]; simp only [lagrangeQuadBasis_nodeRef, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Right-edge restriction: along `ξ = 1`, `q2Reconstruct W` depends only on `W 2 ·`. -/
theorem q2Reconstruct_right_edge (W : Fin 3 → Fin 3 → E) (η : ℝ) :
    q2Reconstruct W 1 η = ∑ b : Fin 3, lagrangeQuadBasis b η • W 2 b := by
  rw [← nodeRef_two, q2Reconstruct_eq_nested]; simp only [lagrangeQuadBasis_nodeRef, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bottom-edge restriction: along `η = -1`, `q2Reconstruct W` depends only on `W · 0`. -/
theorem q2Reconstruct_bottom_edge (W : Fin 3 → Fin 3 → E) (ξ : ℝ) :
    q2Reconstruct W ξ (-1) = ∑ a : Fin 3, lagrangeQuadBasis a ξ • W a 0 := by
  rw [← nodeRef_zero, q2Reconstruct_eq_nested_comm]; simp only [lagrangeQuadBasis_nodeRef,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Top-edge restriction: along `η = 1`, `q2Reconstruct W` depends only on `W · 2`. -/
theorem q2Reconstruct_top_edge (W : Fin 3 → Fin 3 → E) (ξ : ℝ) :
    q2Reconstruct W ξ 1 = ∑ a : Fin 3, lagrangeQuadBasis a ξ • W a 2 := by
  rw [← nodeRef_two, q2Reconstruct_eq_nested_comm]; simp only [lagrangeQuadBasis_nodeRef,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Inter-element $C^0$ continuity across vertical edges (`W_L 2 b = W_R 0 b`). -/
theorem q2Reconstruct_match_vertical_edge {W_L W_R : Fin 3 → Fin 3 → E}
    (h : ∀ b : Fin 3, W_L 2 b = W_R 0 b) (η : ℝ) :
    q2Reconstruct W_L 1 η = q2Reconstruct W_R (-1) η := by
  rw [q2Reconstruct_right_edge, q2Reconstruct_left_edge]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [h b]

/-- Inter-element $C^0$ continuity across horizontal edges (`W_B a 2 = W_T a 0`). -/
theorem q2Reconstruct_match_horizontal_edge {W_B W_T : Fin 3 → Fin 3 → E}
    (h : ∀ a : Fin 3, W_B a 2 = W_T a 0) (ξ : ℝ) :
    q2Reconstruct W_B ξ 1 = q2Reconstruct W_T ξ (-1) := by
  rw [q2Reconstruct_top_edge, q2Reconstruct_bottom_edge]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [h a]

end Monoid

/-- Subtractivity of `q2Reconstruct` in the nodal array `W`. -/
theorem q2Reconstruct_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W₁ W₂ : Fin 3 → Fin 3 → E) (ξ η : ℝ) :
    q2Reconstruct (fun a b ↦ W₁ a b - W₂ a b) ξ η =
      q2Reconstruct W₁ ξ η - q2Reconstruct W₂ ξ η := by
  simp only [q2Reconstruct_def, smul_sub, Finset.sum_sub_distrib]

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `q2Reconstruct W` is jointly `ContDiff ℝ n` on `ℝ × ℝ` for every smoothness order `n`. -/
theorem contDiff_q2Reconstruct (W : Fin 3 → Fin 3 → E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ q2Reconstruct W p.1 p.2) := by
  simp_rw [q2Reconstruct_def]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    (((contDiff_lagrangeQuadBasis a n).comp contDiff_fst).mul
      ((contDiff_lagrangeQuadBasis b n).comp contDiff_snd)).smul contDiff_const

/-- Two-dimensional Lebesgue stability bound: on `[-1, 1]^2`, `‖W a b‖ ≤ C` implies
`‖q2Reconstruct W ξ η‖ ≤ (25 / 16) * C`. -/
theorem norm_q2Reconstruct_le (W : Fin 3 → Fin 3 → E) {C : ℝ}
    (hW : ∀ a b : Fin 3, ‖W a b‖ ≤ C) {ξ η : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1)
    (hη : η ∈ Icc (-1 : ℝ) 1) : ‖q2Reconstruct W ξ η‖ ≤ (25 / 16 : ℝ) * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hW 0 0)
  rw [q2Reconstruct_def]
  have hprod : (∑ a : Fin 3, ∑ b : Fin 3, |lagrangeQuadBasis a ξ| * |lagrangeQuadBasis b η|) =
      (∑ a : Fin 3, |lagrangeQuadBasis a ξ|) * (∑ b : Fin 3, |lagrangeQuadBasis b η|) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hle : (∑ a : Fin 3, |lagrangeQuadBasis a ξ|) * (∑ b : Fin 3, |lagrangeQuadBasis b η|) ≤
      (5 / 4 : ℝ) * (5 / 4) :=
    mul_le_mul (sum_abs_lagrangeQuadBasis_le hξ) (sum_abs_lagrangeQuadBasis_le hη)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  calc ‖∑ a : Fin 3, ∑ b : Fin 3, (lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) • W a b‖
      ≤ ∑ a : Fin 3, ‖∑ b : Fin 3, (lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) • W a b‖ :=
          norm_sum_le _ _
    _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖(lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) • W a b‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ = ∑ a : Fin 3, ∑ b : Fin 3, |lagrangeQuadBasis a ξ| * |lagrangeQuadBasis b η| * ‖W a b‖ :=
          by simp_rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |lagrangeQuadBasis a ξ| * |lagrangeQuadBasis b η| * C := by
          gcongr with a _ b _; exact hW a b
    _ = (∑ a : Fin 3, ∑ b : Fin 3, |lagrangeQuadBasis a ξ| * |lagrangeQuadBasis b η|) * C := by
          simp_rw [← Finset.sum_mul]
    _ ≤ ((5 / 4 : ℝ) * (5 / 4)) * C := by rw [hprod]; gcongr
    _ = (25 / 16 : ℝ) * C := by ring

end Normed
end Q2Reconstruct

/-! ### 3. Interior $Q_2$ Bubble Localization and Center-Node Updates -/

section InteriorBubble

/-- Interior $Q_2$ bubble polynomial $\ell_1(\xi)\,\ell_1(\eta) = (1 - \xi^2)(1 - \eta^2)$. -/
def q2InteriorBubble (ξ η : ℝ) : ℝ := lagrangeQuadBasis 1 ξ * lagrangeQuadBasis 1 η

/-- Definitional equation for `q2InteriorBubble`. -/
theorem q2InteriorBubble_def (ξ η : ℝ) :
    q2InteriorBubble ξ η = lagrangeQuadBasis 1 ξ * lagrangeQuadBasis 1 η := by rfl

/-- Explicit polynomial expression $(1 - \xi^2)(1 - \eta^2)$ for `q2InteriorBubble`. -/
theorem q2InteriorBubble_eq (ξ η : ℝ) : q2InteriorBubble ξ η = (1 - ξ ^ 2) * (1 - η ^ 2) := by rfl

/-- `q2InteriorBubble` attains `1` at the reference center `(0, 0)`. -/
@[simp, grind =] theorem q2InteriorBubble_zero_zero : q2InteriorBubble 0 0 = 1 := by
  rw [q2InteriorBubble_eq]; norm_num

/-- `q2InteriorBubble` vanishes along the left edge `ξ = -1`. -/
@[simp, grind =] theorem q2InteriorBubble_neg_one_left (η : ℝ) : q2InteriorBubble (-1) η = 0 := by
  rw [q2InteriorBubble_eq]; norm_num

/-- `q2InteriorBubble` vanishes along the right edge `ξ = 1`. -/
@[simp, grind =] theorem q2InteriorBubble_one_left (η : ℝ) : q2InteriorBubble 1 η = 0 := by
  rw [q2InteriorBubble_eq]; norm_num

/-- `q2InteriorBubble` vanishes along the bottom edge `η = -1`. -/
@[simp, grind =] theorem q2InteriorBubble_neg_one_right (ξ : ℝ) : q2InteriorBubble ξ (-1) = 0 := by
  rw [q2InteriorBubble_eq]; norm_num

/-- `q2InteriorBubble` vanishes along the top edge `η = 1`. -/
@[simp, grind =] theorem q2InteriorBubble_one_right (ξ : ℝ) : q2InteriorBubble ξ 1 = 0 := by
  rw [q2InteriorBubble_eq]; norm_num

/-- `q2InteriorBubble` vanishes on all four boundary edges of `[-1, 1]^2`. -/
theorem q2InteriorBubble_eq_zero_of_boundary {ξ η : ℝ}
    (h : ξ = -1 ∨ ξ = 1 ∨ η = -1 ∨ η = 1) : q2InteriorBubble ξ η = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- `q2InteriorBubble` is nonnegative on `[-1, 1]^2`. -/
theorem q2InteriorBubble_nonneg {ξ η : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 ≤ q2InteriorBubble ξ η :=
  mul_nonneg (lagrangeQuadBasis_one_nonneg hξ) (lagrangeQuadBasis_one_nonneg hη)

/-- `q2InteriorBubble` is bounded above by `1` on `ℝ × [-1, 1]`. -/
theorem q2InteriorBubble_le_one (ξ : ℝ) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    q2InteriorBubble ξ η ≤ 1 :=
  (mul_le_mul (lagrangeQuadBasis_one_le_one ξ) (lagrangeQuadBasis_one_le_one η)
    (lagrangeQuadBasis_one_nonneg hη) zero_le_one).trans_eq (one_mul 1)

/-- Center maximality: `|q2InteriorBubble ξ η| ≤ 1` on `[-1, 1]^2` (attaining `1` at `(0, 0)`). -/
theorem abs_q2InteriorBubble_le_one {ξ η : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1)
    (hη : η ∈ Icc (-1 : ℝ) 1) : |q2InteriorBubble ξ η| ≤ 1 :=
  (abs_of_nonneg (q2InteriorBubble_nonneg hξ hη)).trans_le (q2InteriorBubble_le_one ξ hη)

/-- Replace only the center nodal value `(1, 1)` of `W : Fin 3 → Fin 3 → E` by `c`. -/
def updateCenter {E : Type*} (W : Fin 3 → Fin 3 → E) (c : E) (a b : Fin 3) : E :=
  if a = 1 ∧ b = 1 then c else W a b

/-- Definitional equation for `updateCenter`. -/
theorem updateCenter_def {E : Type*} (W : Fin 3 → Fin 3 → E) (c : E) (a b : Fin 3) :
    updateCenter W c a b = if a = 1 ∧ b = 1 then c else W a b := by rfl

/-- Evaluating `updateCenter W c` at `(1, 1)` returns `c`. -/
@[simp, grind =] theorem updateCenter_one_one {E : Type*} (W : Fin 3 → Fin 3 → E) (c : E) :
    updateCenter W c 1 1 = c := by rfl

/-- `updateCenter` leaves every non-center node `(a, b) ≠ (1, 1)` unchanged. -/
theorem updateCenter_of_ne {E : Type*} (W : Fin 3 → Fin 3 → E) (c : E) {a b : Fin 3}
    (h : a ≠ 1 ∨ b ≠ 1) : updateCenter W c a b = W a b := by
  rw [updateCenter_def]; exact ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ False.elim (h.elim (· ha) (· hb))

/-- Updating the center node with its existing value `W 1 1` leaves `W` unchanged. -/
@[simp] theorem updateCenter_self {E : Type*} (W : Fin 3 → Fin 3 → E) :
    updateCenter W (W 1 1) = W := by
  ext a b; by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · rw [updateCenter_def, ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h h1))]

/-- Perturbing only the center value `W 1 1` by `+ e` shifts `q2Reconstruct` by
`q2InteriorBubble ξ η • e`. -/
theorem q2Reconstruct_updateCenter_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Fin 3 → Fin 3 → E) (e : E) (ξ η : ℝ) :
    q2Reconstruct (updateCenter W (W 1 1 + e)) ξ η =
      q2Reconstruct W ξ η + q2InteriorBubble ξ η • e := by
  have hsplit : updateCenter W (W 1 1 + e) =
      fun a b ↦ W a b + if a = 1 ∧ b = 1 then e else 0 := by
    ext a b; by_cases h : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [updateCenter_def, ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h h1)),
        ite_eq_right_iff.mpr (fun h1 ↦ False.elim (h h1)), add_zero]
  rw [hsplit, q2Reconstruct_add]; congr 1
  rw [q2Reconstruct_def, Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · simp [q2InteriorBubble_def]
    · intro b _ hb; simp [hb]
    · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro h1; exact False.elim (h1 (Finset.mem_univ 1))

/-- Replacing the center value `W 1 1` by `c` shifts `q2Reconstruct` by
`q2InteriorBubble ξ η • (c - W 1 1)`. -/
theorem q2Reconstruct_updateCenter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Fin 3 → Fin 3 → E) (c : E) (ξ η : ℝ) :
    q2Reconstruct (updateCenter W c) ξ η =
      q2Reconstruct W ξ η + q2InteriorBubble ξ η • (c - W 1 1) := by
  have h := q2Reconstruct_updateCenter_add W (c - W 1 1) ξ η; rwa [add_sub_cancel] at h

/-- Difference form of center-node sensitivity for `q2Reconstruct`. -/
theorem q2Reconstruct_updateCenter_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Fin 3 → Fin 3 → E) (e : E) (ξ η : ℝ) :
    q2Reconstruct (updateCenter W (W 1 1 + e)) ξ η - q2Reconstruct W ξ η =
      q2InteriorBubble ξ η • e := by rw [q2Reconstruct_updateCenter_add, add_sub_cancel_left]

/-- Boundary invisibility: changing the center value leaves `q2Reconstruct` unchanged on all
four boundary edges (`ξ = ±1` or `η = ±1`). -/
theorem q2Reconstruct_updateCenter_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Fin 3 → Fin 3 → E) (c : E) {ξ η : ℝ} (h : ξ = -1 ∨ ξ = 1 ∨ η = -1 ∨ η = 1) :
    q2Reconstruct (updateCenter W c) ξ η = q2Reconstruct W ξ η := by
  rw [q2Reconstruct_updateCenter, q2InteriorBubble_eq_zero_of_boundary h, zero_smul, add_zero]

end InteriorBubble

/-! ### 4. Two-Dimensional Tensor-Product Simpson Average and Center-Node Inversion -/

section Simpson2D

section Monoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Tensor-product two-dimensional Simpson cell average on `U : Fin 3 → Fin 3 → E`:
$\frac{1}{36}\sum_{\mathrm{corners}} U + \frac{1}{9}\sum_{\mathrm{mids}} U +
\frac{4}{9} U_{1,1}$. -/
def simpsonAvg2D (U : Fin 3 → Fin 3 → E) : E :=
  (1 / 36 : ℝ) • (U 0 0 + U 2 0 + U 0 2 + U 2 2) +
    (1 / 9 : ℝ) • (U 1 0 + U 1 2 + U 0 1 + U 2 1) + (4 / 9 : ℝ) • U 1 1

/-- Definitional equation for `simpsonAvg2D`. -/
theorem simpsonAvg2D_def (U : Fin 3 → Fin 3 → E) :
    simpsonAvg2D U = (1 / 36 : ℝ) • (U 0 0 + U 2 0 + U 0 2 + U 2 2) +
      (1 / 9 : ℝ) • (U 1 0 + U 1 2 + U 0 1 + U 2 1) + (4 / 9 : ℝ) • U 1 1 := by rfl

/-- Tensor-product factorization of `simpsonAvg2D` into nested `(1/6, 4/6, 1/6)` averages. -/
theorem simpsonAvg2D_eq_nested (U : Fin 3 → Fin 3 → E) :
    simpsonAvg2D U =
      (1 / 6 : ℝ) • ((1 / 6 : ℝ) • U 0 0 + (4 / 6 : ℝ) • U 0 1 + (1 / 6 : ℝ) • U 0 2) +
        (4 / 6 : ℝ) • ((1 / 6 : ℝ) • U 1 0 + (4 / 6 : ℝ) • U 1 1 + (1 / 6 : ℝ) • U 1 2) +
        (1 / 6 : ℝ) • ((1 / 6 : ℝ) • U 2 0 + (4 / 6 : ℝ) • U 2 1 + (1 / 6 : ℝ) • U 2 2) := by
  simp only [simpsonAvg2D_def, smul_add, smul_smul]; norm_num only; abel

/-- Constant preservation for `simpsonAvg2D`. -/
@[simp] theorem simpsonAvg2D_const (c : E) : simpsonAvg2D (fun _ _ ↦ c) = c := by
  rw [simpsonAvg2D_def]
  have h4 : c + c + c + c = (4 : ℝ) • c := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  rw [h4, smul_smul, smul_smul, ← add_smul, ← add_smul]; norm_num

/-- Zero preservation for `simpsonAvg2D`. -/
@[simp] theorem simpsonAvg2D_zero : simpsonAvg2D (0 : Fin 3 → Fin 3 → E) = 0 :=
  simpsonAvg2D_const (0 : E)

/-- Additivity of `simpsonAvg2D`. -/
theorem simpsonAvg2D_add (U V : Fin 3 → Fin 3 → E) :
    simpsonAvg2D (fun a b ↦ U a b + V a b) = simpsonAvg2D U + simpsonAvg2D V := by
  simp only [simpsonAvg2D_def, smul_add]; abel

/-- Scalar homogeneity of `simpsonAvg2D`. -/
theorem simpsonAvg2D_smul (c : ℝ) (U : Fin 3 → Fin 3 → E) :
    simpsonAvg2D (fun a b ↦ c • U a b) = c • simpsonAvg2D U := by
  simp only [simpsonAvg2D_def, smul_add, smul_smul, mul_comm c]

end Monoid

section Group
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subtractivity of `simpsonAvg2D`. -/
theorem simpsonAvg2D_sub (U V : Fin 3 → Fin 3 → E) :
    simpsonAvg2D (fun a b ↦ U a b - V a b) = simpsonAvg2D U - simpsonAvg2D V := by
  simp only [simpsonAvg2D_def]; module

/-- Conservative cell-center nodal value recovered by inverting the 2D Simpson average:
$U_{1,1} = \frac{9}{4}\left(\overline{U} - \frac{1}{36}\sum_{\mathrm{corners}} U -
\frac{1}{9}\sum_{\mathrm{mids}} U\right)$. -/
def centerNodeFromAvg (Ubar : E) (U : Fin 3 → Fin 3 → E) : E :=
  (9 / 4 : ℝ) • (Ubar - (1 / 36 : ℝ) • (U 0 0 + U 2 0 + U 0 2 + U 2 2) -
    (1 / 9 : ℝ) • (U 1 0 + U 1 2 + U 0 1 + U 2 1))

/-- Definitional equation for `centerNodeFromAvg`. -/
theorem centerNodeFromAvg_def (Ubar : E) (U : Fin 3 → Fin 3 → E) :
    centerNodeFromAvg Ubar U =
      (9 / 4 : ℝ) • (Ubar - (1 / 36 : ℝ) • (U 0 0 + U 2 0 + U 0 2 + U 2 2) -
        (1 / 9 : ℝ) • (U 1 0 + U 1 2 + U 0 1 + U 2 1)) := by rfl

/-- `centerNodeFromAvg` is independent of the existing center entry `U 1 1`. -/
@[simp, grind =] theorem centerNodeFromAvg_updateCenter (Ubar : E) (U : Fin 3 → Fin 3 → E) (c : E) :
    centerNodeFromAvg Ubar (updateCenter U c) = centerNodeFromAvg Ubar U := by
  simp only [centerNodeFromAvg_def, updateCenter_def, show (0 : Fin 3) = 1 ↔ False by decide,
    show (2 : Fin 3) = 1 ↔ False by decide, and_false, false_and, ↓reduceIte]

/-- Constant preservation for `centerNodeFromAvg`. -/
@[simp] theorem centerNodeFromAvg_const (c : E) : centerNodeFromAvg c (fun _ _ ↦ c) = c := by
  simp only [centerNodeFromAvg_def]; module

/-- Zero preservation for `centerNodeFromAvg`. -/
theorem centerNodeFromAvg_zero : centerNodeFromAvg (0 : E) 0 = 0 := centerNodeFromAvg_const (0 : E)

/-- Additivity of `centerNodeFromAvg` in `(Ubar, U)`. -/
theorem centerNodeFromAvg_add (Ubar Vbar : E) (U V : Fin 3 → Fin 3 → E) :
    centerNodeFromAvg (Ubar + Vbar) (fun a b ↦ U a b + V a b) =
      centerNodeFromAvg Ubar U + centerNodeFromAvg Vbar V := by
  simp only [centerNodeFromAvg_def]; module

/-- Subtractivity of `centerNodeFromAvg` in `(Ubar, U)`. -/
theorem centerNodeFromAvg_sub (Ubar Vbar : E) (U V : Fin 3 → Fin 3 → E) :
    centerNodeFromAvg (Ubar - Vbar) (fun a b ↦ U a b - V a b) =
      centerNodeFromAvg Ubar U - centerNodeFromAvg Vbar V := by
  simp only [centerNodeFromAvg_def]; module

/-- Scalar homogeneity of `centerNodeFromAvg` in `(Ubar, U)`. -/
theorem centerNodeFromAvg_smul (c : ℝ) (Ubar : E) (U : Fin 3 → Fin 3 → E) :
    centerNodeFromAvg (c • Ubar) (fun a b ↦ c • U a b) = c • centerNodeFromAvg Ubar U := by
  simp only [centerNodeFromAvg_def]; module

/-- Conservative center-node inversion: inserting `centerNodeFromAvg Ubar U` at `(1, 1)` makes
the two-dimensional Simpson cell average equal `Ubar`. -/
@[simp, grind =]
theorem simpsonAvg2D_updateCenter_centerNodeFromAvg (Ubar : E) (U : Fin 3 → Fin 3 → E) :
    simpsonAvg2D (updateCenter U (centerNodeFromAvg Ubar U)) = Ubar := by
  simp only [simpsonAvg2D_def, centerNodeFromAvg_def, updateCenter_def,
    show (0 : Fin 3) = 1 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    and_self, and_false, false_and, ↓reduceIte]; module

/-- Left inverse of center-node extraction: recovering the center node from `simpsonAvg2D U`
returns `U 1 1`. -/
@[simp, grind =] theorem centerNodeFromAvg_simpsonAvg2D (U : Fin 3 → Fin 3 → E) :
    centerNodeFromAvg (simpsonAvg2D U) U = U 1 1 := by
  simp only [centerNodeFromAvg_def, simpsonAvg2D_def]; module

/-- Exact equivalence between cell-average matching and center-node inversion:
`simpsonAvg2D U = Ubar ↔ U 1 1 = centerNodeFromAvg Ubar U`. -/
theorem simpsonAvg2D_eq_iff_center_eq (Ubar : E) (U : Fin 3 → Fin 3 → E) :
    simpsonAvg2D U = Ubar ↔ U 1 1 = centerNodeFromAvg Ubar U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, centerNodeFromAvg_simpsonAvg2D]
  · rw [← updateCenter_self U, h, simpsonAvg2D_updateCenter_centerNodeFromAvg]

end Group

private lemma integral_fin3_sum (g : Fin 3 → ℝ → ℝ)
    (hg : ∀ a, IntervalIntegrable (g a) MeasureTheory.volume (-1) 1) :
    (∫ s in (-1 : ℝ)..1, ∑ a : Fin 3, g a s) = ∑ a : Fin 3, ∫ s in (-1 : ℝ)..1, g a s :=
  intervalIntegral.integral_finsetSum (f := g) (fun a _ ↦ hg a)

/-- Exact reference-square integral identity: for `U : Fin 3 → Fin 3 → ℝ`, the normalized average
of `q2Reconstruct U` over $[-1, 1]^2$ equals `simpsonAvg2D U`. -/
theorem quarter_integral_q2Reconstruct_eq_simpsonAvg2D (U : Fin 3 → Fin 3 → ℝ) :
    (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, q2Reconstruct U ξ η =
      simpsonAvg2D U := by
  have hint_eta : ∀ ξ : ℝ, ∀ a b : Fin 3,
      IntervalIntegrable (fun η : ℝ ↦ (lagrangeQuadBasis a ξ * lagrangeQuadBasis b η) * U a b)
        MeasureTheory.volume (-1) 1 := fun ξ a b ↦
    ((continuous_const.mul (continuous_lagrangeQuadBasis b)).mul
      continuous_const).intervalIntegrable _ _
  have hη_eval : ∀ ξ : ℝ, (∫ η in (-1 : ℝ)..1, q2Reconstruct U ξ η) = ∑ a : Fin 3, ∑ b : Fin 3,
      lagrangeQuadBasis a ξ * (∫ η in (-1 : ℝ)..1, lagrangeQuadBasis b η) * U a b := fun ξ ↦ by
    simp_rw [q2Reconstruct_def, smul_eq_mul]
    rw [integral_fin3_sum (fun a η ↦ ∑ b, lagrangeQuadBasis a ξ * lagrangeQuadBasis b η * U a b)
      (fun a ↦ IntervalIntegrable.sum Finset.univ fun b _ ↦ hint_eta ξ a b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_fin3_sum _ (fun b ↦ hint_eta ξ a b)]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mul_assoc]
  simp_rw [hη_eval]
  have hint_xi : ∀ a b : Fin 3, IntervalIntegrable
      (fun ξ : ℝ ↦ lagrangeQuadBasis a ξ * (∫ η in (-1 : ℝ)..1, lagrangeQuadBasis b η) * U a b)
      MeasureTheory.volume (-1) 1 := fun a b ↦
    (((continuous_lagrangeQuadBasis a).mul continuous_const).mul
      continuous_const).intervalIntegrable _ _
  rw [integral_fin3_sum
    (fun a ξ ↦ ∑ b, lagrangeQuadBasis a ξ * (∫ η in (-1 : ℝ)..1, lagrangeQuadBasis b η) * U a b)
    (fun a ↦ IntervalIntegrable.sum Finset.univ fun b _ ↦ hint_xi a b)]
  have hsplit : (∑ a : Fin 3, ∫ ξ in (-1 : ℝ)..1, ∑ b : Fin 3,
        lagrangeQuadBasis a ξ * (∫ η in (-1 : ℝ)..1, lagrangeQuadBasis b η) * U a b) =
      ∑ a : Fin 3, ∑ b : Fin 3, (∫ ξ in (-1 : ℝ)..1, lagrangeQuadBasis a ξ) *
        (∫ η in (-1 : ℝ)..1, lagrangeQuadBasis b η) * U a b :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [integral_fin3_sum _ (fun b ↦ hint_xi a b)]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [hsplit, Finset.mul_sum]
  simp_rw [Finset.mul_sum, show ∀ x y z : ℝ,
      (1 / 4 : ℝ) * (x * y * z) = ((1 / 2 : ℝ) * x) * ((1 / 2 : ℝ) * y) * z by intros; ring,
    half_integral_lagrangeQuadBasis]
  simp only [Fin.sum_univ_three, simpsonAvg2D_def, smul_eq_mul]; norm_num; ring

/-- Conservative integral preservation under `centerNodeFromAvg`: the reconstructed $Q_2$ field on
$[-1, 1]^2$ with center node `centerNodeFromAvg Ubar U` has exact normalized average `Ubar`. -/
theorem quarter_integral_q2Reconstruct_updateCenter_centerNodeFromAvg
    (Ubar : ℝ) (U : Fin 3 → Fin 3 → ℝ) :
    (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        q2Reconstruct (updateCenter U (centerNodeFromAvg Ubar U)) ξ η = Ubar := by
  rw [quarter_integral_q2Reconstruct_eq_simpsonAvg2D, simpsonAvg2D_updateCenter_centerNodeFromAvg]

/-- Bridge between `simpsonAvg2D` on physical cell nodes and nested `Quadrature.simpsonAvg`. -/
theorem simpsonAvg2D_cell_eq_nested_simpsonAvg (f : ℝ → ℝ → ℝ) (xc yc hx hy : ℝ) :
    simpsonAvg2D (fun a b ↦ f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2))) =
      Quadrature.simpsonAvg
        (fun x ↦ Quadrature.simpsonAvg (f x) (yc - hy / 2) (yc + hy / 2))
        (xc - hx / 2) (xc + hx / 2) := by
  rw [simpsonAvg2D_eq_nested]
  simp only [Quadrature.simpsonAvg_def, nodeRef_zero, nodeRef_one, nodeRef_two, smul_eq_mul]
  rw [show (xc - hx / 2 + (xc + hx / 2)) / 2 = xc by ring,
    show (yc - hy / 2 + (yc + hy / 2)) / 2 = yc by ring,
    show xc + (-1 : ℝ) * (hx / 2) = xc - hx / 2 by ring,
    show xc + (0 : ℝ) * (hx / 2) = xc by ring, show xc + (1 : ℝ) * (hx / 2) = xc + hx / 2 by ring,
    show yc + (-1 : ℝ) * (hy / 2) = yc - hy / 2 by ring,
    show yc + (0 : ℝ) * (hy / 2) = yc by ring, show yc + (1 : ℝ) * (hy / 2) = yc + hy / 2 by ring]
  ring

end Simpson2D

end FiniteElement
