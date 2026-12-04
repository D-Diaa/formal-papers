module

public import PaperLib.NumericalAnalysis.Interpolation.FakeNodes.Modulus
public import PaperLib.NumericalAnalysis.Interpolation.TensorHat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Separable Cardinal Interpolation, Stencil Truncation, and Modulus Error Bounds

Finite-basis linear interpolation and determinant unisolvency, Lebesgue function bounds,
multidimensional separable tensor-product grid bases on Cartesian boxes, compact-support stencil
truncation, pointwise and uniform error bounds under arbitrary norms via generalized moduli of
continuity, verification of the multilinear hat basis via `Interpolation.TensorHat`, and a
sign-changing cardinal normalized compactly supported counterexample witness.

## Main declarations

- **Finite-basis linear interpolation & Lebesgue sum**:
  `PaperLib.NumericalAnalysis.linearInterpolant`, `PaperLib.NumericalAnalysis.evalMatrix`,
  `PaperLib.NumericalAnalysis.evalMatrix_mulVec`,
  `PaperLib.NumericalAnalysis.existsUnique_linearInterpolant_of_det_ne_zero`,
  `PaperLib.NumericalAnalysis.lebesgueSumAt`,
  `PaperLib.NumericalAnalysis.lebesgueSumAt_nonneg`,
  `PaperLib.NumericalAnalysis.one_le_lebesgueSumAt_of_normalized`,
  `PaperLib.NumericalAnalysis.lebesgueSumAt_eq_one_of_nonneg`.
- **Tensor-product grid bases & Characteristics I–IV**:
  `PaperLib.NumericalAnalysis.boxDomain`, `PaperLib.NumericalAnalysis.convex_boxDomain`,
  `PaperLib.NumericalAnalysis.isBounded_boxDomain`,
  `PaperLib.NumericalAnalysis.separableGridBasis`,
  `PaperLib.NumericalAnalysis.IsCardinalGridBasis`,
  `PaperLib.NumericalAnalysis.IsNormalizedBasisOn`,
  `PaperLib.NumericalAnalysis.HasCompactSupportInfOn`,
  `PaperLib.NumericalAnalysis.gridInterpolant`,
  `PaperLib.NumericalAnalysis.gridInterpolant_node_of_cardinal`,
  `PaperLib.NumericalAnalysis.gridInterpolant_eq_linearInterpolant_of_cardinal`,
  `PaperLib.NumericalAnalysis.existsUnique_linearInterpolant_of_cardinal`.
- **Equispaced box grids & stencil truncation**:
  `PaperLib.NumericalAnalysis.equispacedBoxNode`, `PaperLib.NumericalAnalysis.boxGridPoint`,
  `PaperLib.NumericalAnalysis.equispacedBoxNode_mem_Icc`,
  `PaperLib.NumericalAnalysis.boxGridPoint_mem_boxDomain`,
  `PaperLib.NumericalAnalysis.stencilFinset`, `PaperLib.NumericalAnalysis.stencilRadius`,
  `PaperLib.NumericalAnalysis.one_le_stencilRadius`,
  `PaperLib.NumericalAnalysis.stencilTruncation_uniform`,
  `PaperLib.NumericalAnalysis.stencilTruncation`.
- **Modulus error bounds under arbitrary norms**:
  `PaperLib.NumericalAnalysis.exists_norm_equiv_bound`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_localModulus_inf`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_localModulus_nonneg_inf`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_globalModulus_inf`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_globalModulus_nonneg_inf`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_localModulus`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_localModulus_nonneg`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_globalModulus`,
  `PaperLib.NumericalAnalysis.gridInterpolant_error_globalModulus_nonneg`.
- **Multilinear hat basis verification**:
  `PaperLib.NumericalAnalysis.tensorCubeHatBasis`,
  `PaperLib.NumericalAnalysis.tensorCubeHatBasis_eq_gridTensorHat`,
  `PaperLib.NumericalAnalysis.tensorCubeHatBasis_nonneg`,
  `PaperLib.NumericalAnalysis.isCardinalGridBasis_tensorCubeHatBasis`,
  `PaperLib.NumericalAnalysis.isNormalizedBasisOn_tensorCubeHatBasis`,
  `PaperLib.NumericalAnalysis.hasCompactSupportInfOn_tensorCubeHatBasis`,
  `PaperLib.NumericalAnalysis.tensorCubeHatBasis_error_lipschitz`,
  `PaperLib.NumericalAnalysis.tensorCubeHatBasis_error_piecewise_lipschitz`.
- **Sign-changing counterexample witness**:
  `PaperLib.NumericalAnalysis.signFlipHat1D`,
  `PaperLib.NumericalAnalysis.continuous_signFlipHat1D`,
  `PaperLib.NumericalAnalysis.signFlipHat1D_eq_zero_of_one_le_abs`,
  `PaperLib.NumericalAnalysis.signFlipHat1D_add_sub_one`,
  `PaperLib.NumericalAnalysis.signFlipBasis3D`,
  `PaperLib.NumericalAnalysis.isCardinalGridBasis_signFlipBasis3D`,
  `PaperLib.NumericalAnalysis.isNormalizedBasisOn_signFlipBasis3D`,
  `PaperLib.NumericalAnalysis.hasCompactSupportInfOn_signFlipBasis3D`,
  `PaperLib.NumericalAnalysis.lebesgueSumAt_signFlipBasis3D_half`,
  `PaperLib.NumericalAnalysis.signFlipTestFn`,
  `PaperLib.NumericalAnalysis.signFlipTestFn_lipschitz`,
  `PaperLib.NumericalAnalysis.signFlipTestFn_mem_Icc`,
  `PaperLib.NumericalAnalysis.signFlipBasis3D_error_exceeds_modulus`.
-/

public section

namespace PaperLib.NumericalAnalysis

/-! ### Section 1: Finite-Basis Linear Interpolation and Determinant Unisolvency -/

section LinearInterpolation

variable {ι E : Type*}

/-- Finite linear combination $\sum_i c_i b_i(x)$ of a finite basis family `b : ι → E → ℝ` with
coefficient vector `c : ι → ℝ`. -/
def linearInterpolant [Fintype ι] (c : ι → ℝ) (b : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, c i * b i x

lemma linearInterpolant_def [Fintype ι] (c : ι → ℝ) (b : ι → E → ℝ) (x : E) :
    linearInterpolant c b x = ∑ i, c i * b i x := by rfl

@[simp, grind =]
lemma linearInterpolant_apply [Fintype ι] (c : ι → ℝ) (b : ι → E → ℝ) (x : E) :
    linearInterpolant c b x = ∑ i, c i * b i x := by rfl

/-- Evaluation (collocation) matrix $A_{i, j} = b_j(\mathrm{nodes}_i)$ associated with a basis
family `b` and node family `nodes`. -/
def evalMatrix (b : ι → E → ℝ) (nodes : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ b j (nodes i)

lemma evalMatrix_def (b : ι → E → ℝ) (nodes : ι → E) :
    evalMatrix b nodes = Matrix.of fun i j ↦ b j (nodes i) := by rfl

@[simp, grind =]
lemma evalMatrix_apply (b : ι → E → ℝ) (nodes : ι → E) (i j : ι) :
    evalMatrix b nodes i j = b j (nodes i) := by rfl

/-- Multiplying the evaluation matrix `evalMatrix b nodes` by a coefficient vector `c` evaluates
`linearInterpolant c b` at the interpolation nodes. -/
theorem evalMatrix_mulVec [Fintype ι] (b : ι → E → ℝ) (nodes : ι → E) (c : ι → ℝ) (j : ι) :
    Matrix.mulVec (evalMatrix b nodes) c j = linearInterpolant c b (nodes j) := by
  rw [Matrix.mulVec, dotProduct, linearInterpolant_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [evalMatrix_apply, mul_comm]

/-- Determinant unisolvency: if the evaluation matrix `evalMatrix b nodes` has nonzero determinant,
then for every target function $f : E \to \mathbb{R}$ there exists a unique coefficient vector
$c : \iota \to \mathbb{R}$ such that `linearInterpolant c b` matches $f$ at all nodes. -/
theorem existsUnique_linearInterpolant_of_det_ne_zero [Fintype ι] [DecidableEq ι]
    {b : ι → E → ℝ} {nodes : ι → E} (hdet : (evalMatrix b nodes).det ≠ 0) (f : E → ℝ) :
    ∃! c : ι → ℝ, ∀ j, linearInterpolant c b (nodes j) = f (nodes j) := by
  let A : Matrix ι ι ℝ := evalMatrix b nodes
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨Matrix.mulVec A⁻¹ (fun j ↦ f (nodes j)), ?_, ?_⟩
  · intro j
    rw [← evalMatrix_mulVec]
    have hmul : Matrix.mulVec A (Matrix.mulVec A⁻¹ (fun i ↦ f (nodes i))) =
        fun i ↦ f (nodes i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    exact congr_fun hmul j
  · intro c hc
    have hAc : Matrix.mulVec A c = fun j ↦ f (nodes j) := by
      ext j
      rw [evalMatrix_mulVec]
      exact hc j
    calc
      c = Matrix.mulVec (1 : Matrix ι ι ℝ) c := (Matrix.one_mulVec c).symm
      _ = Matrix.mulVec (A⁻¹ * A) c := by rw [Matrix.nonsing_inv_mul A hunit]
      _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A c) := (Matrix.mulVec_mulVec c A⁻¹ A).symm
      _ = Matrix.mulVec A⁻¹ (fun j ↦ f (nodes j)) := by rw [hAc]

/-- Pointwise Lebesgue function $\Lambda(x) = \sum_i |B_i(x)|$ of a finite basis family `B`. -/
def lebesgueSumAt [Fintype ι] (B : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, |B i x|

lemma lebesgueSumAt_def [Fintype ι] (B : ι → E → ℝ) (x : E) :
    lebesgueSumAt B x = ∑ i, |B i x| := by rfl

@[simp, grind =]
lemma lebesgueSumAt_apply [Fintype ι] (B : ι → E → ℝ) (x : E) :
    lebesgueSumAt B x = ∑ i, |B i x| := by rfl

/-- The pointwise Lebesgue sum $\Lambda(x) = \sum_i |B_i(x)|$ is always nonnegative. -/
theorem lebesgueSumAt_nonneg [Fintype ι] (B : ι → E → ℝ) (x : E) :
    0 ≤ lebesgueSumAt B x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (B i x)

end LinearInterpolation

/-! ### Section 2: Tensor-Product Grid Bases and Characteristics I–IV -/

section GridBasisProperties

variable {ι E : Type*}

/-- Closed Cartesian box $\prod_{k=0}^{d-1} [a_k, b_k] \subseteq \mathbb{R}^d$. -/
def boxDomain {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Icc (a k) (b k)

lemma boxDomain_def {d : ℕ} (a b : Fin d → ℝ) :
    boxDomain a b = Set.univ.pi fun k ↦ Set.Icc (a k) (b k) := by rfl

@[grind =]
lemma mem_boxDomain_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ boxDomain a b ↔ ∀ k, a k ≤ x k ∧ x k ≤ b k := by
  rw [boxDomain_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

/-- Every Cartesian box $\prod_k [a_k, b_k]$ is convex in $\mathbb{R}^d$. -/
theorem convex_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    Convex ℝ (boxDomain a b) :=
  convex_pi fun k _ ↦ convex_Icc (a k) (b k)

/-- Every Cartesian box $\prod_k [a_k, b_k]$ is bounded in $\mathbb{R}^d$. -/
theorem isBounded_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    Bornology.IsBounded (boxDomain a b) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
  let R : ℝ := ∑ k : Fin d, (|a k| + |b k|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro k
  have hxk := (mem_boxDomain_iff.mp hx) k
  have habs : |x k| ≤ |a k| + |b k| := abs_le.mpr
    ⟨by linarith [neg_abs_le (a k), abs_nonneg (b k)],
      by linarith [le_abs_self (b k), abs_nonneg (a k)]⟩
  exact (Real.norm_eq_abs (x k)).le.trans (habs.trans
    (Finset.single_le_sum (f := fun j : Fin d ↦ |a j| + |b j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ k)))

/-- Separable (tensor-product) shift-invariant basis function on a rectilinear grid in
$\mathbb{R}^d$:
$B_{\mathrm{idx}}(x) = \prod_{k=0}^{d-1} b_k(x_k - \mathrm{nodes}_k(\mathrm{idx}_k))$. -/
def separableGridBasis {d : ℕ} {n : Fin d → ℕ} (b : Fin d → ℝ → ℝ)
    (nodes : ∀ k, Fin (n k) → ℝ) (idx : ∀ k, Fin (n k)) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, b k (x k - nodes k (idx k))

lemma separableGridBasis_def {d : ℕ} {n : Fin d → ℕ} (b : Fin d → ℝ → ℝ)
    (nodes : ∀ k, Fin (n k) → ℝ) (idx : ∀ k, Fin (n k)) (x : Fin d → ℝ) :
    separableGridBasis b nodes idx x = ∏ k : Fin d, b k (x k - nodes k (idx k)) := by rfl

@[simp, grind =]
lemma separableGridBasis_apply {d : ℕ} {n : Fin d → ℕ} (b : Fin d → ℝ → ℝ)
    (nodes : ∀ k, Fin (n k) → ℝ) (idx : ∀ k, Fin (n k)) (x : Fin d → ℝ) :
    separableGridBasis b nodes idx x = ∏ k : Fin d, b k (x k - nodes k (idx k)) := by rfl

/-- Characteristic II (cardinality / Kronecker-delta property):
$B_i(\mathrm{nodes}_j) = \delta_{ij}$ for all index pairs $i, j$. -/
def IsCardinalGridBasis [DecidableEq ι] (B : ι → E → ℝ) (nodes : ι → E) : Prop :=
  ∀ i j, B i (nodes j) = if i = j then 1 else 0

lemma isCardinalGridBasis_def [DecidableEq ι] (B : ι → E → ℝ) (nodes : ι → E) :
    IsCardinalGridBasis B nodes = (∀ i j, B i (nodes j) = if i = j then 1 else 0) := by rfl

@[grind =]
lemma isCardinalGridBasis_iff [DecidableEq ι] {B : ι → E → ℝ} {nodes : ι → E} :
    IsCardinalGridBasis B nodes ↔ ∀ i j, B i (nodes j) = if i = j then 1 else 0 := Iff.rfl

/-- Characteristic III (partition of unity / normalization): $\sum_i B_i(x) = 1$ for every
$x \in \Omega$. -/
def IsNormalizedBasisOn [Fintype ι] (B : ι → E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∑ i, B i x = 1

lemma isNormalizedBasisOn_def [Fintype ι] (B : ι → E → ℝ) (Ω : Set E) :
    IsNormalizedBasisOn B Ω = (∀ x ∈ Ω, ∑ i, B i x = 1) := by rfl

@[grind =]
lemma isNormalizedBasisOn_iff [Fintype ι] {B : ι → E → ℝ} {Ω : Set E} :
    IsNormalizedBasisOn B Ω ↔ ∀ x ∈ Ω, ∑ i, B i x = 1 := Iff.rfl

/-- Characteristic IV (compact $\ell^\infty$-support of radius $\alpha > 0$ around each node):
$B_i(x) = 0$ whenever $\|x - \mathrm{nodes}_i\|_\infty \ge \alpha$. -/
def HasCompactSupportInfOn {d : ℕ} (B : ι → (Fin d → ℝ) → ℝ) (nodes : ι → Fin d → ℝ)
    (α : ℝ) : Prop :=
  0 < α ∧ ∀ i x, α ≤ ‖x - nodes i‖ → B i x = 0

lemma hasCompactSupportInfOn_def {d : ℕ} (B : ι → (Fin d → ℝ) → ℝ) (nodes : ι → Fin d → ℝ)
    (α : ℝ) :
    HasCompactSupportInfOn B nodes α = (0 < α ∧ ∀ i x, α ≤ ‖x - nodes i‖ → B i x = 0) := by rfl

@[grind =]
lemma hasCompactSupportInfOn_iff {d : ℕ} {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ}
    {α : ℝ} :
    HasCompactSupportInfOn B nodes α ↔ 0 < α ∧ ∀ i x, α ≤ ‖x - nodes i‖ → B i x = 0 := Iff.rfl

/-- For a normalized basis on $\Omega$, the Lebesgue sum satisfies $\Lambda(x) \ge 1$ for every
$x \in \Omega$. -/
theorem one_le_lebesgueSumAt_of_normalized [Fintype ι] {B : ι → E → ℝ} {Ω : Set E}
    (hnorm : IsNormalizedBasisOn B Ω) {x : E} (hx : x ∈ Ω) :
    1 ≤ lebesgueSumAt B x := by
  calc
    (1 : ℝ) = |∑ i, B i x| := by rw [hnorm x hx, abs_one]
    _ ≤ ∑ i, |B i x| := Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueSumAt B x := (lebesgueSumAt_def B x).symm

/-- For a normalized basis that is pointwise nonnegative at $x \in \Omega$, the Lebesgue sum
equals $1$. -/
theorem lebesgueSumAt_eq_one_of_nonneg [Fintype ι] {B : ι → E → ℝ} {Ω : Set E}
    (hnorm : IsNormalizedBasisOn B Ω) {x : E} (hx : x ∈ Ω) (hnonneg : ∀ i, 0 ≤ B i x) :
    lebesgueSumAt B x = 1 := by
  rw [lebesgueSumAt_def]
  calc
    ∑ i, |B i x| = ∑ i, B i x := Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnonneg i)
    _ = 1 := hnorm x hx

/-- Direct nodal (cardinal) interpolant $\sum_i f(\mathrm{nodes}_i) B_i(x)$. -/
def gridInterpolant [Fintype ι] (f : E → ℝ) (nodes : ι → E) (B : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i, f (nodes i) * B i x

lemma gridInterpolant_def [Fintype ι] (f : E → ℝ) (nodes : ι → E) (B : ι → E → ℝ) (x : E) :
    gridInterpolant f nodes B x = ∑ i, f (nodes i) * B i x := by rfl

@[simp, grind =]
lemma gridInterpolant_apply [Fintype ι] (f : E → ℝ) (nodes : ι → E) (B : ι → E → ℝ) (x : E) :
    gridInterpolant f nodes B x = ∑ i, f (nodes i) * B i x := by rfl

/-- Under the cardinality property, `gridInterpolant f nodes B` reproduces $f$ at every node. -/
theorem gridInterpolant_node_of_cardinal [Fintype ι] [DecidableEq ι] {B : ι → E → ℝ}
    {nodes : ι → E} (hcard : IsCardinalGridBasis B nodes) (f : E → ℝ) (j : ι) :
    gridInterpolant f nodes B (nodes j) = f (nodes j) := by
  rw [gridInterpolant_def]
  have hsum : ∑ i, f (nodes i) * B i (nodes j) = ∑ i, if i = j then f (nodes j) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcard i j]; split_ifs with h <;> simp [h]
  simp [hsum]

/-- Under the cardinality property, any linear interpolant matching $f$ at all nodes must have
coefficients $c_j = f(\mathrm{nodes}_j)$ and hence coincides identically with `gridInterpolant`. -/
theorem gridInterpolant_eq_linearInterpolant_of_cardinal [Fintype ι] [DecidableEq ι]
    {B : ι → E → ℝ} {nodes : ι → E} (hcard : IsCardinalGridBasis B nodes) (f : E → ℝ)
    {c : ι → ℝ} (hc : ∀ j, linearInterpolant c B (nodes j) = f (nodes j)) :
    c = (fun j ↦ f (nodes j)) ∧ ∀ x, linearInterpolant c B x = gridInterpolant f nodes B x := by
  have hc_eq : c = fun j ↦ f (nodes j) := by
    ext j
    have hval := hc j
    rw [linearInterpolant_def] at hval
    have hsum : ∑ i, c i * B i (nodes j) = ∑ i, if i = j then c j else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcard i j]; split_ifs with h <;> simp [h]
    simpa [hsum] using hval
  exact ⟨hc_eq, fun x ↦ by rw [hc_eq, linearInterpolant_def, gridInterpolant_def]⟩

/-- Under the cardinality property, $c = f \circ \mathrm{nodes}$ is the unique coefficient vector
such that `linearInterpolant c B` interpolates $f$ at `nodes`. -/
theorem existsUnique_linearInterpolant_of_cardinal [Fintype ι] [DecidableEq ι]
    {B : ι → E → ℝ} {nodes : ι → E} (hcard : IsCardinalGridBasis B nodes) (f : E → ℝ) :
    ∃! c : ι → ℝ, ∀ j, linearInterpolant c B (nodes j) = f (nodes j) :=
  ⟨fun j ↦ f (nodes j), gridInterpolant_node_of_cardinal hcard f,
    fun _ hc ↦ (gridInterpolant_eq_linearInterpolant_of_cardinal hcard f hc).1⟩

end GridBasisProperties

/-! ### Section 3: Equispaced Box Grids and Stencil Truncation -/

section StencilTruncation

/-- One-dimensional equispaced node $a_k + i \frac{b_k - a_k}{n_k - 1}$ on coordinate axis $k$
with $0$-based index $i : \mathrm{Fin}\,(n_k)$. -/
noncomputable def equispacedBoxNode {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (k : Fin d)
    (i : Fin (n k)) : ℝ :=
  (b k - a k) / ((n k - 1 : ℕ) : ℝ) * (i : ℝ) + a k

lemma equispacedBoxNode_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (k : Fin d)
    (i : Fin (n k)) :
    equispacedBoxNode a b n k i = (b k - a k) / ((n k - 1 : ℕ) : ℝ) * (i : ℝ) + a k := by rfl

@[simp, grind =]
lemma equispacedBoxNode_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (k : Fin d)
    (i : Fin (n k)) :
    equispacedBoxNode a b n k i = (b k - a k) / ((n k - 1 : ℕ) : ℝ) * (i : ℝ) + a k := by rfl

/-- Equispaced tensor-product grid point in $\mathbb{R}^d$ indexed by
`idx : ∀ k, Fin (n k)`. -/
noncomputable def boxGridPoint {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (idx : ∀ k, Fin (n k)) :
    Fin d → ℝ :=
  fun k ↦ equispacedBoxNode a b n k (idx k)

lemma boxGridPoint_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (idx : ∀ k, Fin (n k)) :
    boxGridPoint a b n idx = fun k ↦ equispacedBoxNode a b n k (idx k) := by rfl

@[simp, grind =]
lemma boxGridPoint_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (idx : ∀ k, Fin (n k))
    (k : Fin d) :
    boxGridPoint a b n idx k = equispacedBoxNode a b n k (idx k) := by rfl

/-- Every equispaced node on axis $k$ lies in $[a_k, b_k]$ when $a_k \le b_k$ and $n_k \ge 2$. -/
theorem equispacedBoxNode_mem_Icc {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ} {k : Fin d}
    (hab : a k ≤ b k) (hn : 2 ≤ n k) (i : Fin (n k)) :
    equispacedBoxNode a b n k i ∈ Set.Icc (a k) (b k) := by
  have hden_pos : (0 : ℝ) < ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n k - 1 by omega)
  have hi_le : (i : ℝ) ≤ ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ n k - 1 by omega)
  have hba : 0 ≤ b k - a k := sub_nonneg.mpr hab
  have hstep : 0 ≤ (b k - a k) / ((n k - 1 : ℕ) : ℝ) := div_nonneg hba hden_pos.le
  rw [equispacedBoxNode_def, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hstep (Nat.cast_nonneg i.1)]
  · have hmul : (b k - a k) / ((n k - 1 : ℕ) : ℝ) * (i : ℝ) ≤
        (b k - a k) / ((n k - 1 : ℕ) : ℝ) * ((n k - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hi_le hstep
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith

/-- Every equispaced box grid point lies in `boxDomain a b` when $a_k \le b_k$ and $n_k \ge 2$
for all coordinates $k$. -/
theorem boxGridPoint_mem_boxDomain {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ}
    (hab : ∀ k, a k ≤ b k) (hn : ∀ k, 2 ≤ n k) (idx : ∀ k, Fin (n k)) :
    boxGridPoint a b n idx ∈ boxDomain a b := by
  rw [mem_boxDomain_iff]
  intro k
  exact equispacedBoxNode_mem_Icc (hab k) (hn k) (idx k)

/-- Local stencil index finset around cell lower-corner `p : ∀ k, Fin (n k)` of half-width
`s : ℕ`: all grid indices `idx` satisfying $(p_k : \mathbb{Z}) - s \le \mathrm{idx}_k \le
\min(n_k - 1, p_k + s - 1)$ (equivalently `p k - s ≤ idx k` and
`idx k ≤ min (n k - 1) (p k + s - 1)` in `ℕ` when $s \ge 1$) on every axis $k$. -/
def stencilFinset {d : ℕ} (n : Fin d → ℕ) (p : ∀ k, Fin (n k)) (s : ℕ) :
    Finset (∀ k, Fin (n k)) :=
  Fintype.piFinset fun k ↦
    Finset.univ.filter fun i : Fin (n k) ↦
      (p k).1 - s ≤ i.1 ∧ i.1 ≤ min (n k - 1) ((p k).1 + s - 1)

lemma stencilFinset_def {d : ℕ} (n : Fin d → ℕ) (p : ∀ k, Fin (n k)) (s : ℕ) :
    stencilFinset n p s =
      Fintype.piFinset fun k ↦
        Finset.univ.filter fun i : Fin (n k) ↦
          (p k).1 - s ≤ i.1 ∧ i.1 ≤ min (n k - 1) ((p k).1 + s - 1) := by rfl

@[grind =]
lemma mem_stencilFinset_iff {d : ℕ} {n : Fin d → ℕ} {p : ∀ k, Fin (n k)} {s : ℕ}
    {idx : ∀ k, Fin (n k)} :
    idx ∈ stencilFinset n p s ↔
      ∀ k, (p k).1 - s ≤ (idx k).1 ∧ (idx k).1 ≤ min (n k - 1) ((p k).1 + s - 1) := by
  simp [stencilFinset_def, Fintype.mem_piFinset]

/-- Uniform stencil half-width $s \ge 1$ determined by the box dimensions $a, b$, grid sizes $n$,
and support radius $\alpha > 0$:
$s = 1 + \max_{k} \lceil \alpha (n_k - 1) / (b_k - a_k) \rceil_+$. -/
noncomputable def stencilRadius {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (α : ℝ) : ℕ :=
  1 + Finset.univ.sup fun k : Fin d ↦ Nat.ceil (α * ((n k - 1 : ℕ) : ℝ) / (b k - a k))

lemma stencilRadius_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (α : ℝ) :
    stencilRadius a b n α =
      1 + Finset.univ.sup fun k : Fin d ↦
        Nat.ceil (α * ((n k - 1 : ℕ) : ℝ) / (b k - a k)) := by rfl

/-- `stencilRadius` is always at least `1`. -/
theorem one_le_stencilRadius {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (α : ℝ) :
    1 ≤ stencilRadius a b n α := by
  rw [stencilRadius_def]
  omega

private lemma equispacedBoxNode_sub_eq {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (k : Fin d)
    (i j : Fin (n k)) :
    equispacedBoxNode a b n k i - equispacedBoxNode a b n k j =
      (b k - a k) / ((n k - 1 : ℕ) : ℝ) * ((i : ℝ) - (j : ℝ)) := by
  rw [equispacedBoxNode_def, equispacedBoxNode_def]
  ring

private lemma stencil_radius_step_le {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ} {α : ℝ}
    (hab : ∀ k, a k < b k) (hn : ∀ k, 2 ≤ n k) (k : Fin d) :
    α ≤ ((stencilRadius a b n α - 1 : ℕ) : ℝ) * ((b k - a k) / ((n k - 1 : ℕ) : ℝ)) := by
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hnk : 2 ≤ n k := hn k
  have hden : (0 : ℝ) < ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n k - 1 by omega)
  have hceil_le : Nat.ceil (α * ((n k - 1 : ℕ) : ℝ) / (b k - a k)) ≤
      stencilRadius a b n α - 1 := by
    rw [stencilRadius_def]
    simpa using Finset.le_sup (f := fun j : Fin d ↦
      Nat.ceil (α * ((n j - 1 : ℕ) : ℝ) / (b j - a j))) (Finset.mem_univ k)
  have hreal : α * ((n k - 1 : ℕ) : ℝ) / (b k - a k) ≤ ((stencilRadius a b n α - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hmul := mul_le_mul_of_nonneg_right hreal (div_pos hba hden).le
  rwa [show α * ((n k - 1 : ℕ) : ℝ) / (b k - a k) * ((b k - a k) / ((n k - 1 : ℕ) : ℝ)) = α by
    field_simp [hba.ne', hden.ne']] at hmul

/-- Uniform stencil truncation: for any compactly supported basis `B` of $\ell^\infty$-radius
$\alpha > 0$ on an equispaced box grid with $a_k < b_k$ and $n_k \ge 2$, using the uniform
half-width `s = stencilRadius a b n α` ($\ge 1$), the full grid interpolant at any point $x$ in the
cell $[x_{p_k}, x_{p_k + 1}]_k$ equals the truncated sum over `stencilFinset n p s`. -/
theorem stencilTruncation_uniform {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ}
    {B : (∀ k, Fin (n k)) → (Fin d → ℝ) → ℝ} {α : ℝ}
    (hab : ∀ k, a k < b k) (hn : ∀ k, 2 ≤ n k)
    (hsupp : HasCompactSupportInfOn B (boxGridPoint a b n) α)
    (f : (Fin d → ℝ) → ℝ) (p : ∀ k, Fin (n k)) (hp : ∀ k, (p k).1 + 1 < n k)
    (x : Fin d → ℝ)
    (hx : ∀ k, equispacedBoxNode a b n k (p k) ≤ x k ∧
      x k ≤ equispacedBoxNode a b n k ⟨(p k).1 + 1, hp k⟩) :
    gridInterpolant f (boxGridPoint a b n) B x =
      ∑ idx ∈ stencilFinset n p (stencilRadius a b n α),
        f (boxGridPoint a b n idx) * B idx x := by
  let s : ℕ := stencilRadius a b n α
  have hs1 : 1 ≤ s := one_le_stencilRadius a b n α
  rw [gridInterpolant_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
  rw [mem_stencilFinset_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hnk : 2 ≤ n k := hn k
  have _hpk : (p k).1 + 1 < n k := hp k
  have hden : (0 : ℝ) < ((n k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n k - 1 by omega)
  have hstep : 0 < (b k - a k) / ((n k - 1 : ℕ) : ℝ) := div_pos hba hden
  have hα_le : α ≤ ((s - 1 : ℕ) : ℝ) * ((b k - a k) / ((n k - 1 : ℕ) : ℝ)) :=
    stencil_radius_step_le hab hn k
  have hcoord_ge : α ≤ |x k - boxGridPoint a b n idx k| := by
    rw [boxGridPoint_apply]
    by_cases hleft : (idx k).1 < (p k).1 - s
    · have hgap : ((s - 1 : ℕ) : ℝ) ≤ ((p k : ℕ) : ℝ) - ((idx k : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : (idx k).1 ≤ (p k).1)]
        exact_mod_cast (show s - 1 ≤ (p k).1 - (idx k).1 by omega)
      have hdiff_ge : α ≤ equispacedBoxNode a b n k (p k) - equispacedBoxNode a b n k (idx k) := by
        rw [equispacedBoxNode_sub_eq, mul_comm]
        exact hα_le.trans (mul_le_mul_of_nonneg_right hgap hstep.le)
      exact (by linarith [(hx k).1] : α ≤ x k - equispacedBoxNode a b n k (idx k)).trans
        (le_abs_self _)
    · push Not at hleft
      have hright : min (n k - 1) ((p k).1 + s - 1) < (idx k).1 := hk hleft
      have hidx_lt : (idx k).1 ≤ n k - 1 := by omega
      have hgap : ((s - 1 : ℕ) : ℝ) ≤ ((idx k : ℕ) : ℝ) - (((p k).1 + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : (p k).1 + 1 ≤ (idx k).1)]
        exact_mod_cast (show s - 1 ≤ (idx k).1 - ((p k).1 + 1) by omega)
      have hdiff_ge : α ≤ equispacedBoxNode a b n k (idx k) -
          equispacedBoxNode a b n k ⟨(p k).1 + 1, hp k⟩ := by
        rw [equispacedBoxNode_sub_eq, mul_comm]
        exact hα_le.trans (mul_le_mul_of_nonneg_right hgap hstep.le)
      rw [abs_sub_comm]
      exact (by linarith [(hx k).2] : α ≤ equispacedBoxNode a b n k (idx k) - x k).trans
        (le_abs_self _)
  have hnorm_ge : α ≤ ‖x - boxGridPoint a b n idx‖ := by
    refine hcoord_ge.trans ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - boxGridPoint a b n idx) k
  rw [hsupp.2 idx x hnorm_ge, mul_zero]

/-- Existential stencil truncation lemma: for any compactly supported separable (or general)
grid basis of $\ell^\infty$-radius $\alpha > 0$ on an equispaced box grid with $a_k < b_k$ and
$n_k \ge 2$, there exists a uniform stencil half-width $s \ge 1$ such that for every target
function $f$, every grid cell $[x_{p_k}, x_{p_k + 1}]_k$, and every $x$ in that cell, the grid
interpolant truncates to `stencilFinset n p s`. -/
theorem stencilTruncation {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ}
    {B : (∀ k, Fin (n k)) → (Fin d → ℝ) → ℝ} {α : ℝ}
    (hab : ∀ k, a k < b k) (hn : ∀ k, 2 ≤ n k)
    (hsupp : HasCompactSupportInfOn B (boxGridPoint a b n) α) :
    ∃ s : ℕ, 1 ≤ s ∧
      ∀ (f : (Fin d → ℝ) → ℝ) (p : ∀ k, Fin (n k)) (hp : ∀ k, (p k).1 + 1 < n k)
        (x : Fin d → ℝ),
        (∀ k, equispacedBoxNode a b n k (p k) ≤ x k ∧
          x k ≤ equispacedBoxNode a b n k ⟨(p k).1 + 1, hp k⟩) →
        gridInterpolant f (boxGridPoint a b n) B x =
          ∑ idx ∈ stencilFinset n p s, f (boxGridPoint a b n idx) * B idx x :=
  ⟨stencilRadius a b n α, one_le_stencilRadius a b n α, fun f p hp x hx ↦
    stencilTruncation_uniform hab hn hsupp f p hp x hx⟩

end StencilTruncation

/-! ### Section 4: Modulus Error Bounds Under Arbitrary Norms -/

section ErrorBounds

/-- Finite-dimensional norm equivalence upper bound: for any real normed space $E$ and any
$\mathbb{R}$-linear equivalence $e : (\mathrm{Fin}\, d \to \mathbb{R}) \simeq_{\mathbb{R}} E$,
there exists $C > 0$ such that $\|e(v)\|_E \le C \|v\|_\infty$ for every $v \in \mathbb{R}^d$. -/
theorem exists_norm_equiv_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Fin d → ℝ, ‖e v‖ ≤ C * ‖v‖ := by
  let C : ℝ := (∑ k : Fin d, ‖e (Pi.single k 1)‖) + 1
  have hsum : 0 ≤ ∑ k : Fin d, ‖e (Pi.single k 1)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C, by linarith, fun v ↦ ?_⟩
  have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hev : e v = ∑ k : Fin d, v k • e (Pi.single k 1) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  calc
    ‖e v‖ ≤ ∑ k : Fin d, ‖v k • e (Pi.single k 1)‖ := hev ▸ norm_sum_le _ _
    _ = ∑ k : Fin d, |v k| * ‖e (Pi.single k 1)‖ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin d, ‖v‖ * ‖e (Pi.single k 1)‖ := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k)
        (norm_nonneg _)
    _ = (∑ k : Fin d, ‖e (Pi.single k 1)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * ‖v‖ := by dsimp [C]; nlinarith [norm_nonneg v]

/-- Direct $\ell^\infty$ Lebesgue-weighted local modulus error bound on $\mathbb{R}^d$:
for a normalized, compactly supported basis of $\ell^\infty$-radius $\alpha > 0$,
$|I_B(f)(x) - f(x)| \le \Lambda(x)\,\omega_x(\alpha)$. -/
theorem gridInterpolant_error_localModulus_inf {ι : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ωx : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω)
    (hmod : HasLocalModulusOn f Ω x ωx) :
    |gridInterpolant f nodes B x - f x| ≤ lebesgueSumAt B x * ωx α := by
  have hdiff : gridInterpolant f nodes B x - f x = ∑ i, (f (nodes i) - f x) * B i x := by
    have hf : f x = ∑ i, f x * B i x := by rw [← Finset.mul_sum, hnorm x hx, mul_one]
    conv_lhs => rw [gridInterpolant_def, hf, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, lebesgueSumAt_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm]
  by_cases hfar : α ≤ ‖x - nodes i‖
  · rw [hsupp.2 i x hfar, abs_zero, zero_mul, zero_mul]
  · push Not at hfar
    exact mul_le_mul_of_nonneg_left
      (hmod.bound hsupp.1 (hnodes i) (by rw [norm_sub_rev]; exact hfar.le)) (abs_nonneg _)

/-- Direct $\ell^\infty$ local modulus error bound for pointwise nonnegative bases:
$|I_B(f)(x) - f(x)| \le \omega_x(\alpha)$. -/
theorem gridInterpolant_error_localModulus_nonneg_inf {ι : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ωx : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω) (hnonneg : ∀ i, 0 ≤ B i x)
    (hmod : HasLocalModulusOn f Ω x ωx) :
    |gridInterpolant f nodes B x - f x| ≤ ωx α := by
  have h := gridInterpolant_error_localModulus_inf hnorm hsupp hnodes hx hmod
  rwa [lebesgueSumAt_eq_one_of_nonneg hnorm hx hnonneg, one_mul] at h

/-- Direct $\ell^\infty$ Lebesgue-weighted global modulus error bound on $\mathbb{R}^d$. -/
theorem gridInterpolant_error_globalModulus_inf {ι : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ω : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω)
    (hmod : HasGlobalModulusOn f Ω ω) :
    |gridInterpolant f nodes B x - f x| ≤ lebesgueSumAt B x * ω α :=
  gridInterpolant_error_localModulus_inf hnorm hsupp hnodes hx (hmod.hasLocalModulusOn hx)

/-- Direct $\ell^\infty$ global modulus error bound for pointwise nonnegative bases. -/
theorem gridInterpolant_error_globalModulus_nonneg_inf {ι : Type*} [Fintype ι] {d : ℕ}
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ω : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω) (hnonneg : ∀ i, 0 ≤ B i x)
    (hmod : HasGlobalModulusOn f Ω ω) :
    |gridInterpolant f nodes B x - f x| ≤ ω α :=
  gridInterpolant_error_localModulus_nonneg_inf hnorm hsupp hnodes hx hnonneg
    (hmod.hasLocalModulusOn hx)

/-- Lebesgue-weighted local modulus error bound with respect to an arbitrary norm on $\mathbb{R}^d$
(encoded via a linear equivalence $e : (\mathrm{Fin}\, d \to \mathbb{R}) \simeq_{\mathbb{R}} E$
into any real normed space $E$): there exists $\delta^* > 0$ such that
$|I_B(f)(x) - f(x)| \le \Lambda(x)\,\omega_x(\delta^*)$. -/
theorem gridInterpolant_error_localModulus {ι : Type*} [Fintype ι] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ωx : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω)
    (hmod : HasLocalModulusOn (f ∘ e.symm) (e '' Ω) (e x) ωx) :
    ∃ δstar : ℝ, 0 < δstar ∧
      |gridInterpolant f nodes B x - f x| ≤ lebesgueSumAt B x * ωx δstar := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_equiv_bound e
  refine ⟨C * α, mul_pos hC_pos hsupp.1, ?_⟩
  have hmod_inf : HasLocalModulusOn f Ω x (fun δ ↦ ωx (C * δ)) := by
    rw [hasLocalModulusOn_iff]
    refine ⟨fun δ hδ ↦ hmod.nonneg (mul_pos hC_pos hδ), fun δ hδ y hy hdist ↦ ?_⟩
    have hnorm_e : ‖e y - e x‖ ≤ C * δ := by
      rw [← map_sub]
      exact (hC (y - x)).trans (mul_le_mul_of_nonneg_left hdist hC_pos.le)
    have hb := hmod.bound (mul_pos hC_pos hδ) ⟨y, hy, rfl⟩ hnorm_e
    simpa [Function.comp] using hb
  exact gridInterpolant_error_localModulus_inf (ωx := fun δ ↦ ωx (C * δ)) hnorm hsupp hnodes hx
    hmod_inf

/-- Nonnegative-basis local modulus error bound with respect to an arbitrary norm on
$\mathbb{R}^d$: there exists $\delta^* > 0$ such that
$|I_B(f)(x) - f(x)| \le \omega_x(\delta^*)$. -/
theorem gridInterpolant_error_localModulus_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ωx : ℝ → ℝ} {x : Fin d → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hx : x ∈ Ω) (hnonneg : ∀ i, 0 ≤ B i x)
    (hmod : HasLocalModulusOn (f ∘ e.symm) (e '' Ω) (e x) ωx) :
    ∃ δstar : ℝ, 0 < δstar ∧ |gridInterpolant f nodes B x - f x| ≤ ωx δstar := by
  obtain ⟨δstar, hδ, herr⟩ :=
    gridInterpolant_error_localModulus e hnorm hsupp hnodes hx hmod
  rw [lebesgueSumAt_eq_one_of_nonneg hnorm hx hnonneg, one_mul] at herr
  exact ⟨δstar, hδ, herr⟩

/-- Lebesgue-weighted global modulus error bound with respect to an arbitrary norm on
$\mathbb{R}^d$: there exists $\delta^* > 0$ (uniform across $x \in \Omega$) such that
$|I_B(f)(x) - f(x)| \le \Lambda(x)\,\omega(\delta^*)$ for all $x \in \Omega$. -/
theorem gridInterpolant_error_globalModulus {ι : Type*} [Fintype ι] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ω : ℝ → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω)
    (hmod : HasGlobalModulusOn (f ∘ e.symm) (e '' Ω) ω) :
    ∃ δstar : ℝ, 0 < δstar ∧
      ∀ x ∈ Ω, |gridInterpolant f nodes B x - f x| ≤ lebesgueSumAt B x * ω δstar := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_equiv_bound e
  refine ⟨C * α, mul_pos hC_pos hsupp.1, fun x hx ↦ ?_⟩
  have hmod_inf : HasGlobalModulusOn f Ω (fun δ ↦ ω (C * δ)) := by
    rw [hasGlobalModulusOn_iff]
    refine ⟨fun δ hδ ↦ hmod.nonneg (mul_pos hC_pos hδ), fun δ hδ u hu v hv hdist ↦ ?_⟩
    have hnorm_e : ‖e u - e v‖ ≤ C * δ := by
      rw [← map_sub]
      exact (hC (u - v)).trans (mul_le_mul_of_nonneg_left hdist hC_pos.le)
    have hb := hmod.bound (mul_pos hC_pos hδ) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hnorm_e
    simpa [Function.comp] using hb
  exact gridInterpolant_error_globalModulus_inf (ω := fun δ ↦ ω (C * δ)) hnorm hsupp hnodes hx
    hmod_inf

/-- Nonnegative-basis global modulus error bound with respect to an arbitrary norm on
$\mathbb{R}^d$: there exists $\delta^* > 0$ such that
$|I_B(f)(x) - f(x)| \le \omega(\delta^*)$ for all $x \in \Omega$. -/
theorem gridInterpolant_error_globalModulus_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin d → ℝ) ≃ₗ[ℝ] E)
    {B : ι → (Fin d → ℝ) → ℝ} {nodes : ι → Fin d → ℝ} {Ω : Set (Fin d → ℝ)} {α : ℝ}
    {f : (Fin d → ℝ) → ℝ} {ω : ℝ → ℝ}
    (hnorm : IsNormalizedBasisOn B Ω) (hsupp : HasCompactSupportInfOn B nodes α)
    (hnodes : ∀ i, nodes i ∈ Ω) (hnonneg : ∀ x ∈ Ω, ∀ i, 0 ≤ B i x)
    (hmod : HasGlobalModulusOn (f ∘ e.symm) (e '' Ω) ω) :
    ∃ δstar : ℝ, 0 < δstar ∧
      ∀ x ∈ Ω, |gridInterpolant f nodes B x - f x| ≤ ω δstar := by
  obtain ⟨δstar, hδ, herr⟩ :=
    gridInterpolant_error_globalModulus e hnorm hsupp hnodes hmod
  refine ⟨δstar, hδ, fun x hx ↦ ?_⟩
  have h := herr x hx
  rwa [lebesgueSumAt_eq_one_of_nonneg hnorm hx (hnonneg x hx), one_mul] at h

end ErrorBounds

/-! ### Section 5: Multilinear Hat Basis Verification via `Interpolation.TensorHat` -/

section TensorCubeHat

/-- Multilinear $\mathbb{Q}_1$ tensor-product hat basis on the uniform hypercube $[a, b]^d$ with
$n$ equispaced nodes per axis and spacing $h = (b - a) / (n - 1)$, built from `hat1D`. -/
noncomputable def tensorCubeHatBasis {d : ℕ} (a b : ℝ) (n : ℕ)
    (idx : ∀ _ : Fin d, Fin n) (x : Fin d → ℝ) : ℝ :=
  separableGridBasis (fun _ t ↦ hat1D (t / ((b - a) / ((n - 1 : ℕ) : ℝ))))
    (equispacedBoxNode (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n)) idx x

lemma tensorCubeHatBasis_def {d : ℕ} (a b : ℝ) (n : ℕ)
    (idx : ∀ _ : Fin d, Fin n) (x : Fin d → ℝ) :
    tensorCubeHatBasis a b n idx x =
      separableGridBasis (fun _ t ↦ hat1D (t / ((b - a) / ((n - 1 : ℕ) : ℝ))))
        (equispacedBoxNode (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n)) idx x := by rfl

/-- Identification of `tensorCubeHatBasis` with a translated `gridTensorHat` from
`Interpolation.TensorHat`. -/
theorem tensorCubeHatBasis_eq_gridTensorHat {d : ℕ} (a b : ℝ) (n : ℕ)
    (idx : ∀ _ : Fin d, Fin n) (x : Fin d → ℝ) :
    tensorCubeHatBasis a b n idx x =
      gridTensorHat ((b - a) / ((n - 1 : ℕ) : ℝ)) (fun k ↦ ((idx k).1 : ℤ))
        (fun k ↦ x k - a) := by
  rw [tensorCubeHatBasis_def, separableGridBasis_def, gridTensorHat_def]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [equispacedBoxNode_def]; congr 1; simp only [Int.cast_natCast]; ring

/-- Every `tensorCubeHatBasis` function is nonnegative everywhere on $\mathbb{R}^d$. -/
theorem tensorCubeHatBasis_nonneg {d : ℕ} (a b : ℝ) (n : ℕ)
    (idx : ∀ _ : Fin d, Fin n) (x : Fin d → ℝ) :
    0 ≤ tensorCubeHatBasis a b n idx x := by
  rw [tensorCubeHatBasis_eq_gridTensorHat]
  exact gridTensorHat_nonneg _ _ _

/-- `tensorCubeHatBasis` satisfies Characteristic II (`IsCardinalGridBasis`) on the equispaced
hypercube grid when $a < b$ and $n \ge 2$. -/
theorem isCardinalGridBasis_tensorCubeHatBasis {d : ℕ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) :
    IsCardinalGridBasis (tensorCubeHatBasis (d := d) a b n)
      (boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n)) := by
  intro idx jdx
  have hΔ_pos : 0 < (b - a) / ((n - 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (show 0 < n - 1 by omega))
  have hshift : (fun k ↦ boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n) jdx k - a) =
      gridNode ((b - a) / ((n - 1 : ℕ) : ℝ)) (fun k ↦ ((jdx k).1 : ℤ)) := by
    ext k; simp only [boxGridPoint_apply, equispacedBoxNode_def, gridNode_apply, Int.cast_natCast]
    ring
  have hiff : ((fun k ↦ ((idx k).1 : ℤ)) = fun k ↦ ((jdx k).1 : ℤ)) ↔ idx = jdx :=
    ⟨fun h ↦ funext fun k ↦ Fin.ext (Int.ofNat.inj (congr_fun h k)), fun h ↦ h ▸ rfl⟩
  rw [tensorCubeHatBasis_eq_gridTensorHat, hshift, gridTensorHat_gridNode hΔ_pos.ne']
  simp only [hiff]

/-- `tensorCubeHatBasis` satisfies Characteristic III (`IsNormalizedBasisOn`) on the hypercube
$[a, b]^d$ when $a < b$ and $n \ge 2$. -/
theorem isNormalizedBasisOn_tensorCubeHatBasis {d : ℕ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) :
    IsNormalizedBasisOn (tensorCubeHatBasis (d := d) a b n)
      (boxDomain (fun _ ↦ a) (fun _ ↦ b)) := by
  intro x hx
  have hΔ_pos : 0 < (b - a) / ((n - 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (show 0 < n - 1 by omega))
  let Δ : ℝ := (b - a) / ((n - 1 : ℕ) : ℝ)
  let x' : Fin d → ℝ := fun k ↦ x k - a
  let emb : (∀ _ : Fin d, Fin n) ↪ (Fin d → ℤ) :=
    ⟨fun idx k ↦ ((idx k).1 : ℤ),
      fun _ _ h ↦ funext fun k ↦ Fin.ext (Int.ofNat.inj (congr_fun h k))⟩
  let S : Finset (Fin d → ℤ) := Finset.univ.map emb
  have hsum_eq : ∑ idx : ∀ _ : Fin d, Fin n, tensorCubeHatBasis a b n idx x =
      ∑ z ∈ S, gridTensorHat Δ z x' := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun idx _ ↦ tensorCubeHatBasis_eq_gridTensorHat a b n idx x
  rw [hsum_eq]
  have hactive_sub : ∀ z ∈ activeGridCell Δ x', z ∈ S ∨ gridTensorHat Δ z x' = 0 := by
    intro z _
    by_cases hin : ∀ k, (0 : ℤ) ≤ z k ∧ z k < (n : ℤ)
    · left
      refine Finset.mem_map.mpr ⟨fun k ↦ ⟨(z k).toNat, by
          have hk0 := (hin k).1; have hkn := (hin k).2; omega⟩, Finset.mem_univ _, ?_⟩
      ext k; exact Int.toNat_of_nonneg (hin k).1
    · right
      push Not at hin
      obtain ⟨k, hk⟩ := hin
      have hxk := (mem_boxDomain_iff.mp hx) k
      have _hx'_lo : 0 ≤ x' k := sub_nonneg.mpr hxk.1
      have hx'_hi : x' k ≤ ((n - 1 : ℕ) : ℝ) * Δ := by
        dsimp [x', Δ]
        rw [mul_div_cancel₀ _ (by exact_mod_cast (show n - 1 ≠ 0 by omega))]
        linarith [hxk.2]
      refine gridTensorHat_eq_zero_of_abs_ge hΔ_pos (i := k) ?_
      by_cases hneg : z k < 0
      · have hz_le : (z k : ℝ) ≤ -1 := by exact_mod_cast (show z k ≤ -1 by omega)
        exact (by nlinarith : Δ ≤ x' k - (z k : ℝ) * Δ).trans (le_abs_self _)
      · push Not at hneg
        have hge_n : (n : ℤ) ≤ z k := hk hneg
        have hz_ge : ((n - 1 : ℕ) : ℝ) + 1 ≤ (z k : ℝ) := by
          exact_mod_cast (show ((n - 1 : ℕ) + 1 : ℤ) ≤ z k by omega)
        rw [abs_sub_comm]
        exact (by nlinarith : Δ ≤ (z k : ℝ) * Δ - x' k).trans (le_abs_self _)
  rw [Finset.sum_subset Finset.subset_union_left fun z hzU hzS ↦
    (Finset.mem_union.mp hzU).elim (fun hS ↦ absurd hS hzS)
      (fun hA ↦ (hactive_sub z hA).resolve_left hzS)]
  exact sum_gridTensorHat_of_subset hΔ_pos Finset.subset_union_right

/-- `tensorCubeHatBasis` satisfies Characteristic IV (`HasCompactSupportInfOn`) with radius
$\alpha = (b - a) / (n - 1)$ when $a < b$ and $n \ge 2$. -/
theorem hasCompactSupportInfOn_tensorCubeHatBasis {d : ℕ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) :
    HasCompactSupportInfOn (tensorCubeHatBasis (d := d) a b n)
      (boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n))
      ((b - a) / ((n - 1 : ℕ) : ℝ)) := by
  have hΔ_pos : 0 < (b - a) / ((n - 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (show 0 < n - 1 by omega))
  refine ⟨hΔ_pos, fun idx x hdist ↦ ?_⟩
  rw [tensorCubeHatBasis_eq_gridTensorHat]
  refine gridTensorHat_eq_zero_of_dist_ge hΔ_pos ?_
  have hsame : dist (fun k ↦ x k - a)
      (gridNode ((b - a) / ((n - 1 : ℕ) : ℝ)) (fun k ↦ ((idx k).1 : ℤ))) =
      ‖x - boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n) idx‖ := by
    rw [dist_eq_norm]
    congr 1
    ext k
    simp only [Pi.sub_apply, gridNode_apply, boxGridPoint_apply, equispacedBoxNode_def,
      Int.cast_natCast]
    ring
  rwa [hsame]

/-- $O(1/n)$ convergence bound for `tensorCubeHatBasis` on $K$-Lipschitz functions ($K \ge 0$)
over $[a, b]^d$ when $a < b$ and $n \ge 2$. -/
theorem tensorCubeHatBasis_error_lipschitz {d : ℕ} {a b : ℝ} {n : ℕ} {K : ℝ}
    (hab : a < b) (hn : 2 ≤ n) (hK : 0 ≤ K) {f : (Fin d → ℝ) → ℝ}
    (hlip : ∀ x ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b),
      ∀ y ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b), |f x - f y| ≤ K * ‖x - y‖)
    {x : Fin d → ℝ} (hx : x ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b)) :
    |gridInterpolant f (boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n))
        (tensorCubeHatBasis a b n) x - f x| ≤
      K * ((b - a) / ((n - 1 : ℕ) : ℝ)) :=
  gridInterpolant_error_globalModulus_nonneg_inf (isNormalizedBasisOn_tensorCubeHatBasis hab hn)
    (hasCompactSupportInfOn_tensorCubeHatBasis hab hn)
    (fun idx ↦ boxGridPoint_mem_boxDomain (fun _ ↦ hab.le) (fun _ ↦ hn) idx) hx
    (fun idx ↦ tensorCubeHatBasis_nonneg a b n idx x) (hasGlobalModulusOn_of_lipschitz hK hlip)

/-- Piecewise-Lipschitz error bound for `tensorCubeHatBasis` on a hypercube $[a, b]^d$
partitioned into $m \ge 1$ pairwise disjoint subdomains $\Omega_i$: the interpolation error is
bounded by $K_0 \frac{b - a}{n - 1} + (m - 1) D_0$. -/
theorem tensorCubeHatBasis_error_piecewise_lipschitz {d m : ℕ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 2 ≤ n) (hm : 1 ≤ m) {f : (Fin d → ℝ) → ℝ}
    {Ωi : Fin m → Set (Fin d → ℝ)} {k : Fin m → ℝ}
    (hΩ : (⋃ i, Ωi i) = boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b))
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j))
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖)
    {x : Fin d → ℝ} (hx : x ∈ boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b)) :
    let K₀ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ k
    let D₀ := Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
    |gridInterpolant f (boxGridPoint (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ n))
        (tensorCubeHatBasis a b n) x - f x| ≤
      K₀ * ((b - a) / ((n - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * D₀ := by
  intro K₀ D₀
  have hmod : HasGlobalModulusOn f (boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b))
      (fun δ ↦ K₀ * δ + ((m - 1 : ℕ) : ℝ) * D₀) :=
    hasGlobalModulusOn_piecewise_lipschitz hm (convex_boxDomain _ _) hΩ hdisj
      (isBounded_boxDomain _ _) hk hlip
  exact gridInterpolant_error_globalModulus_nonneg_inf
    (ω := fun δ ↦ K₀ * δ + ((m - 1 : ℕ) : ℝ) * D₀)
    (isNormalizedBasisOn_tensorCubeHatBasis hab hn)
    (hasCompactSupportInfOn_tensorCubeHatBasis hab hn)
    (fun idx ↦ boxGridPoint_mem_boxDomain (fun _ ↦ hab.le) (fun _ ↦ hn) idx) hx
    (fun idx ↦ tensorCubeHatBasis_nonneg a b n idx x) hmod

end TensorCubeHat

/-! ### Section 6: Sign-Changing Counterexample Witness -/

section SignFlipWitness

/-- Continuous piecewise-linear sign-changing 1D basis profile supported in $(-1, 1)$ with
$\phi(0) = 1$, $\phi(1/2) = 2$, $\phi(-1/2) = -1$, $\phi(\pm 1) = 0$, and
$\phi(t) + \phi(t - 1) = 1$ for all $t \in [0, 1]$. -/
noncomputable def signFlipHat1D (t : ℝ) : ℝ :=
  hat1D t + (3 / 2) * (hat1D (2 * t - 1) - hat1D (2 * t + 1))

lemma signFlipHat1D_def (t : ℝ) :
    signFlipHat1D t = hat1D t + (3 / 2) * (hat1D (2 * t - 1) - hat1D (2 * t + 1)) := by rfl

/-- Continuity of `signFlipHat1D`. -/
theorem continuous_signFlipHat1D : Continuous signFlipHat1D := by
  unfold signFlipHat1D
  have h1 : Continuous fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have h2 : Continuous fun t : ℝ ↦ 2 * t + 1 := by fun_prop
  exact continuous_hat1D.add
    (continuous_const.mul ((continuous_hat1D.comp h1).sub (continuous_hat1D.comp h2)))

@[simp, grind =]
lemma signFlipHat1D_zero : signFlipHat1D 0 = 1 := by
  rw [signFlipHat1D_def, show (2 : ℝ) * 0 - 1 = -1 by norm_num,
    show (2 : ℝ) * 0 + 1 = 1 by norm_num, hat1D_zero,
    hat1D_eq_zero_of_one_le_abs (t := -1) (by norm_num),
    hat1D_eq_zero_of_one_le_abs (t := 1) (by norm_num)]
  norm_num

lemma signFlipHat1D_half : signFlipHat1D (1 / 2) = 2 := by
  rw [signFlipHat1D_def, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
    show (2 : ℝ) * (1 / 2) + 1 = 2 by norm_num,
    hat1D_eq_one_sub_abs_of_abs_le_one (t := 1 / 2) (by norm_num),
    hat1D_zero, hat1D_eq_zero_of_one_le_abs (t := 2) (by norm_num)]
  norm_num

lemma signFlipHat1D_neg_half : signFlipHat1D (-1 / 2) = -1 := by
  rw [signFlipHat1D_def, show (2 : ℝ) * (-1 / 2) - 1 = -2 by norm_num,
    show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num,
    hat1D_eq_one_sub_abs_of_abs_le_one (t := -1 / 2) (by norm_num),
    hat1D_zero, hat1D_eq_zero_of_one_le_abs (t := -2) (by norm_num)]
  norm_num

@[simp, grind =]
lemma signFlipHat1D_one : signFlipHat1D 1 = 0 := by
  rw [signFlipHat1D_def, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    show (2 : ℝ) * 1 + 1 = 3 by norm_num,
    hat1D_eq_zero_of_one_le_abs (t := 1) (by norm_num),
    hat1D_eq_zero_of_one_le_abs (t := 3) (by norm_num)]
  norm_num

@[simp, grind =]
lemma signFlipHat1D_neg_one : signFlipHat1D (-1) = 0 := by
  rw [signFlipHat1D_def, show (2 : ℝ) * (-1) - 1 = -3 by norm_num,
    show (2 : ℝ) * (-1) + 1 = -1 by norm_num,
    hat1D_eq_zero_of_one_le_abs (t := -1) (by norm_num),
    hat1D_eq_zero_of_one_le_abs (t := -3) (by norm_num)]
  norm_num

/-- `signFlipHat1D` vanishes outside $(-1, 1)$. -/
theorem signFlipHat1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    signFlipHat1D t = 0 := by
  have hsub : 1 ≤ |2 * t - 1| := by
    rcases le_abs.mp ht with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hadd : 1 ≤ |2 * t + 1| := by
    rcases le_abs.mp ht with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  rw [signFlipHat1D_def, hat1D_eq_zero_of_one_le_abs ht,
    hat1D_eq_zero_of_one_le_abs hsub, hat1D_eq_zero_of_one_le_abs hadd]
  ring

/-- `signFlipHat1D` forms a 2-node partition of unity on $[0, 1]$:
$\phi(t) + \phi(t - 1) = 1$ for all $t \in [0, 1]$. -/
theorem signFlipHat1D_add_sub_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    signFlipHat1D t + signFlipHat1D (t - 1) = 1 := by
  rw [signFlipHat1D_def, signFlipHat1D_def]
  have ha : hat1D t = 1 - t := by
    rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, ht1⟩), abs_of_nonneg ht0]
  have hb : hat1D (t - 1) = t := by
    rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonpos (by linarith)]
    ring
  have hpos : hat1D (2 * t + 1) = 0 :=
    hat1D_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hneg : hat1D (2 * (t - 1) - 1) = 0 :=
    hat1D_eq_zero_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith)
  have hmatch : 2 * (t - 1) + 1 = 2 * t - 1 := by ring
  rw [ha, hb, hpos, hneg, hmatch]
  ring

/-- Three-dimensional separable sign-changing cardinal basis on $[0, 1]^3$ with $2$ nodes per axis
(`equispacedBoxNode 0 1 2`). -/
noncomputable def signFlipBasis3D (idx : ∀ _ : Fin 3, Fin 2) (x : Fin 3 → ℝ) : ℝ :=
  separableGridBasis (fun _ ↦ signFlipHat1D)
    (equispacedBoxNode (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)) idx x

lemma signFlipBasis3D_def (idx : ∀ _ : Fin 3, Fin 2) (x : Fin 3 → ℝ) :
    signFlipBasis3D idx x =
      separableGridBasis (fun _ ↦ signFlipHat1D)
        (equispacedBoxNode (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)) idx x := by rfl

private lemma equispacedBoxNode_unit_two (k : Fin 3) (i : Fin 2) :
    equispacedBoxNode (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) k i = (i.1 : ℝ) := by
  rw [equispacedBoxNode_def]; norm_num

/-- `signFlipBasis3D` satisfies Characteristic II (`IsCardinalGridBasis`) on the
$2 \times 2 \times 2$ corners of $[0, 1]^3$. -/
theorem isCardinalGridBasis_signFlipBasis3D :
    IsCardinalGridBasis signFlipBasis3D
      (boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)) := by
  intro idx jdx
  rw [signFlipBasis3D_def, separableGridBasis_def]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun k _ ↦ by rw [boxGridPoint_apply, sub_self, signFlipHat1D_zero]
  · have hex : ∃ k, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [boxGridPoint_apply, equispacedBoxNode_unit_two, equispacedBoxNode_unit_two]
    refine signFlipHat1D_eq_zero_of_one_le_abs ?_
    have hi : (idx k).1 = 0 ∨ (idx k).1 = 1 := by omega
    have hj : (jdx k).1 = 0 ∨ (jdx k).1 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd (Fin.ext (by omega)) hk
    · rw [hi, hj]; norm_num
    · rw [hi, hj]; norm_num
    · exact absurd (Fin.ext (by omega)) hk

private lemma sum_prod_fin3_fin2 (F : Fin 3 → Fin 2 → ℝ) :
    (∑ idx : ∀ _ : Fin 3, Fin 2, ∏ k : Fin 3, F k (idx k)) =
      ∏ k : Fin 3, ∑ i : Fin 2, F k i := by
  have hprod := (Finset.prod_univ_sum (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) F).symm
  have hpi :
      Fintype.piFinset (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) = Finset.univ := by
    ext idx; simp
  rwa [hpi] at hprod

/-- `signFlipBasis3D` satisfies Characteristic III (`IsNormalizedBasisOn`) on $[0, 1]^3$. -/
theorem isNormalizedBasisOn_signFlipBasis3D :
    IsNormalizedBasisOn signFlipBasis3D (boxDomain (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1)) := by
  intro x hx
  have hsum : ∑ idx : ∀ _ : Fin 3, Fin 2, signFlipBasis3D idx x =
      ∑ idx : ∀ _ : Fin 3, Fin 2, ∏ k : Fin 3, signFlipHat1D (x k - ((idx k).1 : ℝ)) :=
    Finset.sum_congr rfl fun idx _ ↦ by
      rw [signFlipBasis3D_def, separableGridBasis_def]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [equispacedBoxNode_unit_two]
  rw [hsum, sum_prod_fin3_fin2 (fun k i ↦ signFlipHat1D (x k - (i.1 : ℝ)))]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hxk := (mem_boxDomain_iff.mp hx) k
  simpa using signFlipHat1D_add_sub_one hxk.1 hxk.2

/-- `signFlipBasis3D` satisfies Characteristic IV (`HasCompactSupportInfOn`) with radius
$\alpha = 1$. -/
theorem hasCompactSupportInfOn_signFlipBasis3D :
    HasCompactSupportInfOn signFlipBasis3D
      (boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)) 1 := by
  refine ⟨one_pos, fun idx x hdist ↦ ?_⟩
  rw [signFlipBasis3D_def, separableGridBasis_def]
  have hex : ∃ k : Fin 3, 1 ≤ |x k - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ 2) idx k| := by
    by_contra h
    push Not at h
    have hlt : ‖x - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) idx‖ < 1 := by
      rw [pi_norm_lt_iff one_pos]
      exact fun k ↦ by simpa [Real.norm_eq_abs] using h k
    linarith
  obtain ⟨k, hk⟩ := hex
  rw [boxGridPoint_apply] at hk
  exact Finset.prod_eq_zero (Finset.mem_univ k) (signFlipHat1D_eq_zero_of_one_le_abs hk)

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl <;> simp

private lemma signFlipBasis3D_at_half (idx : ∀ _ : Fin 3, Fin 2) :
    signFlipBasis3D idx (fun _ ↦ 1 / 2) =
      ∏ k : Fin 3, if idx k = 0 then (2 : ℝ) else (-1 : ℝ) := by
  rw [signFlipBasis3D_def, separableGridBasis_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [equispacedBoxNode_unit_two]
  rcases fin_two_cases (idx k) with h0 | h1
  · rw [h0]; simp only [Fin.val_zero, Nat.cast_zero, sub_zero, ↓reduceIte]; exact signFlipHat1D_half
  · rw [h1]; simp only [Fin.val_one, Nat.cast_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring]; exact signFlipHat1D_neg_half

/-- At the center $x = (1/2, 1/2, 1/2) \in [0, 1]^3$, the Lebesgue sum of `signFlipBasis3D`
equals $3^3 = 27 > 1$. -/
theorem lebesgueSumAt_signFlipBasis3D_half :
    lebesgueSumAt signFlipBasis3D (fun _ ↦ 1 / 2) = 27 := by
  rw [lebesgueSumAt_def]
  have hterm : ∀ idx : ∀ _ : Fin 3, Fin 2, |signFlipBasis3D idx (fun _ ↦ 1 / 2)| =
      ∏ k : Fin 3, if idx k = 0 then (2 : ℝ) else (1 : ℝ) := fun idx ↦ by
    rw [signFlipBasis3D_at_half, Finset.abs_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rcases fin_two_cases (idx k) with hk | hk <;> rw [hk] <;> norm_num
  rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx,
    sum_prod_fin3_fin2 (fun _ i ↦ if i = 0 then (2 : ℝ) else (1 : ℝ))]
  norm_num [Fin.sum_univ_two, Fin.prod_univ_three]

/-- Bounded $3$-Lipschitz test function on $[0, 1]^3$ taking values in $[0, 1]$, equaling $1$ at
$(1/2, 1/2, 1/2)$ and at every odd-parity corner of $\{0, 1\}^3$, and vanishing at every
even-parity corner of $\{0, 1\}^3$, defined via even-corner $\ell^\infty$ hat cones
$x \mapsto 1 - \max_{v \text{ even}} \mathrm{hat1D}(2 \|x - v\|_\infty)$. -/
noncomputable def signFlipTestFn (x : Fin 3 → ℝ) : ℝ :=
  1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ fun v : ∀ _ : Fin 3, Fin 2 ↦
    if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then
      hat1D (2 * ‖x - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v‖)
    else 0

lemma signFlipTestFn_def (x : Fin 3 → ℝ) :
    signFlipTestFn x =
      1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ fun v : ∀ _ : Fin 3, Fin 2 ↦
        if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then
          hat1D (2 * ‖x - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v‖)
        else 0 := by rfl

/-- `signFlipTestFn` takes values in $[0, 1]$ everywhere on $\mathbb{R}^3$. -/
theorem signFlipTestFn_mem_Icc (x : Fin 3 → ℝ) :
    signFlipTestFn x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [signFlipTestFn_def, Set.mem_Icc]
  let φ : (∀ _ : Fin 3, Fin 2) → ℝ := fun v ↦
    if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then
      hat1D (2 * ‖x - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v‖) else 0
  have hlo : 0 ≤ Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ :=
    (show 0 ≤ φ (fun _ ↦ 0) by simp [φ, hat1D_nonneg]).trans
      (Finset.le_sup' φ (Finset.mem_univ (fun _ ↦ 0)))
  have hhi : Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ ≤ 1 :=
    Finset.sup'_le _ _ fun v _ ↦ by dsimp [φ]; split_ifs; exacts [hat1D_le_one _, zero_le_one]
  exact ⟨by linarith, by linarith⟩

private lemma abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (g h : α → ℝ)
    {M : ℝ} (hM : ∀ a ∈ s, |g a - h a| ≤ M) :
    |s.sup' hs g - s.sup' hs h| ≤ M := by
  have h1 : s.sup' hs h ≤ s.sup' hs g + M :=
    Finset.sup'_le hs h fun a ha ↦ by linarith [Finset.le_sup' g ha, (abs_le.mp (hM a ha)).1]
  have h2 : s.sup' hs g ≤ s.sup' hs h + M :=
    Finset.sup'_le hs g fun a ha ↦ by linarith [Finset.le_sup' h ha, (abs_le.mp (hM a ha)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `signFlipTestFn` is $3$-Lipschitz on $[0, 1]^3$ (in fact $2$-Lipschitz) with respect to
the $\ell^\infty$ norm. -/
theorem signFlipTestFn_lipschitz :
    ∀ x ∈ boxDomain (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1),
      ∀ y ∈ boxDomain (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1),
        |signFlipTestFn x - signFlipTestFn y| ≤ 3 * ‖x - y‖ := by
  intro x _ y _
  rw [signFlipTestFn_def, signFlipTestFn_def]
  let φ := fun (z : Fin 3 → ℝ) (v : ∀ _ : Fin 3, Fin 2) ↦
    if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then
      hat1D (2 * ‖z - boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v‖) else 0
  rw [show (1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (φ x)) -
      (1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (φ y)) =
      -(Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (φ x) -
        Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (φ y)) by ring, abs_neg]
  refine abs_sup'_sub_sup'_le _ _ _ _ fun v _ ↦ ?_
  dsimp [φ]
  split_ifs
  · let p := boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v
    have h1 := abs_hat1D_sub_le (2 * ‖x - p‖) (2 * ‖y - p‖)
    have h2 := abs_norm_sub_norm_le (x - p) (y - p)
    rw [show (x - p) - (y - p) = x - y by abel] at h2
    rw [← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
    nlinarith [norm_nonneg (x - y)]
  · simp [norm_nonneg (x - y)]

private lemma signFlipTestFn_half : signFlipTestFn (fun _ ↦ 1 / 2) = 1 := by
  rw [signFlipTestFn_def]
  let φ : (∀ _ : Fin 3, Fin 2) → ℝ := fun v ↦
    if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then
      hat1D (2 * ‖(fun _ : Fin 3 ↦ (1 / 2 : ℝ)) -
        boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v‖) else 0
  have hsup : Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by
      dsimp [φ]; split_ifs
      · have h0 : |((1 / 2 : ℝ) - ((v 0).1 : ℝ))| = 1 / 2 := by
          rcases fin_two_cases (v 0) with h | h <;> rw [h] <;> norm_num
        have hle := norm_le_pi_norm ((fun _ : Fin 3 ↦ (1 / 2 : ℝ)) -
          boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) v) 0
        rw [Pi.sub_apply, boxGridPoint_apply, equispacedBoxNode_unit_two,
          Real.norm_eq_abs, h0] at hle
        rw [hat1D_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by positivity)]; linarith)]
      · exact le_rfl)
      ((show 0 ≤ φ (fun _ ↦ 0) by simp [φ, hat1D_nonneg]).trans
        (Finset.le_sup' φ (Finset.mem_univ (fun _ ↦ 0))))
  change 1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ = 1
  rw [hsup, sub_zero]

private lemma signFlipTestFn_node (idx : ∀ _ : Fin 3, Fin 2) :
    signFlipTestFn (boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) idx) =
      if ((idx 0).1 + (idx 1).1 + (idx 2).1) % 2 = 1 then 1 else 0 := by
  let nodes := boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
  let φ : (∀ _ : Fin 3, Fin 2) → ℝ := fun v ↦
    if ((v 0).1 + (v 1).1 + (v 2).1) % 2 = 0 then hat1D (2 * ‖nodes idx - nodes v‖) else 0
  have hterm : ∀ v : ∀ _ : Fin 3, Fin 2,
      φ v = if v = idx ∧ ((idx 0).1 + (idx 1).1 + (idx 2).1) % 2 = 0 then 1 else 0 := by
    intro v; dsimp [φ]
    by_cases hv : v = idx
    · subst hv; simp only [sub_self, norm_zero, mul_zero, hat1D_zero, true_and]
    · have hex : ∃ k : Fin 3, idx k ≠ v k := by
        by_contra hall; push Not at hall; exact hv (funext hall).symm
      obtain ⟨k, hk⟩ := hex
      have hk1 : |((idx k).1 : ℝ) - ((v k).1 : ℝ)| = 1 := by
        rcases fin_two_cases (idx k) with hi | hi <;> rcases fin_two_cases (v k) with hj | hj
        · exact absurd (hi.trans hj.symm) hk
        · rw [hi, hj]; norm_num
        · rw [hi, hj]; norm_num
        · exact absurd (hi.trans hj.symm) hk
      have hle := norm_le_pi_norm (nodes idx - nodes v) k
      rw [Pi.sub_apply, Real.norm_eq_abs] at hle
      change |equispacedBoxNode (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) k (idx k) -
        equispacedBoxNode (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) k (v k)| ≤ _ at hle
      rw [equispacedBoxNode_unit_two, equispacedBoxNode_unit_two, hk1] at hle
      have h0 : hat1D (2 * ‖nodes idx - nodes v‖) = 0 :=
        hat1D_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by positivity)]; linarith)
      simp [hv, h0]
  rw [signFlipTestFn_def]
  change 1 - Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ = _
  split_ifs with hodd
  · have heven : ¬ (((idx 0).1 + (idx 1).1 + (idx 2).1) % 2 = 0) := by omega
    have hsup : Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by rw [hterm v]; simp [heven])
        ((show 0 ≤ φ (fun _ ↦ 0) by simp [φ, hat1D_nonneg]).trans
          (Finset.le_sup' φ (Finset.mem_univ (fun _ ↦ 0))))
    rw [hsup, sub_zero]
  · have heven : ((idx 0).1 + (idx 1).1 + (idx 2).1) % 2 = 0 := by omega
    have hsup : Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ φ = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by rw [hterm v]; split_ifs <;> norm_num)
        (by simpa [hterm idx, heven] using Finset.le_sup' φ (Finset.mem_univ idx))
    rw [hsup, sub_self]

/-- Sharpness witness for the nonnegativity hypothesis in modulus error bounds:
`signFlipBasis3D` satisfies Characteristics I–IV (separable, cardinal, normalized on $[0, 1]^3$,
compactly supported with $\alpha = 1$), and `signFlipTestFn` is bounded in $[0, 1]$, vanishes at
even-parity corners, equals $1$ at odd-parity corners and at $x = (1/2, 1/2, 1/2)$, and is
$3$-Lipschitz on $[0, 1]^3$ (admitting the bounded local modulus $\omega_x(\delta) =
\min(1, 3\delta) \le 1$ at $x$), yet the interpolation error at $x$ equals
$|-13 - 1| = 14 > 1 \ge \omega_x(\delta^*)$ for every $\delta^* > 0$. -/
theorem signFlipBasis3D_error_exceeds_modulus :
    let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let nodes := boxGridPoint (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
    let Ω := boxDomain (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1)
    let ωx : ℝ → ℝ := fun δ ↦ min 1 (3 * δ)
    HasLocalModulusOn signFlipTestFn Ω x ωx ∧
    |gridInterpolant signFlipTestFn nodes signFlipBasis3D x - signFlipTestFn x| = 14 ∧
    ∀ δstar > 0, ωx δstar <
      |gridInterpolant signFlipTestFn nodes signFlipBasis3D x - signFlipTestFn x| := by
  intro x nodes Ω ωx
  have hx_mem : x ∈ Ω := by rw [mem_boxDomain_iff]; intro k; dsimp [x]; norm_num
  have hmod : HasLocalModulusOn signFlipTestFn Ω x ωx := by
    rw [hasLocalModulusOn_iff]
    refine ⟨fun δ hδ ↦ le_min zero_le_one (by linarith), fun δ _hδ y hy hdist ↦ ?_⟩
    have hy_icc := signFlipTestFn_mem_Icc y
    have hx_icc := signFlipTestFn_mem_Icc x
    exact le_min (abs_le.mpr ⟨by linarith [hy_icc.1, hx_icc.2], by linarith [hy_icc.2, hx_icc.1]⟩)
      ((signFlipTestFn_lipschitz y hy x hx_mem).trans (by nlinarith))
  have hfx : signFlipTestFn x = 1 := signFlipTestFn_half
  have hnode_val : ∀ idx : ∀ _ : Fin 3, Fin 2, signFlipTestFn (nodes idx) =
      1 / 2 - (1 / 2) * ∏ k : Fin 3, if idx k = 0 then (1 : ℝ) else (-1 : ℝ) := fun idx ↦ by
    rw [signFlipTestFn_node idx, Fin.prod_univ_three]
    rcases fin_two_cases (idx 0) with h0 | h0 <;> rcases fin_two_cases (idx 1) with h1 | h1 <;>
      rcases fin_two_cases (idx 2) with h2 | h2 <;> rw [h0, h1, h2] <;> norm_num
  have hinterp : gridInterpolant signFlipTestFn nodes signFlipBasis3D x = -13 := by
    rw [gridInterpolant_def]
    have hsplit : ∑ idx : ∀ _ : Fin 3, Fin 2, signFlipTestFn (nodes idx) * signFlipBasis3D idx x =
        (1 / 2) * (∑ idx : ∀ _ : Fin 3, Fin 2, signFlipBasis3D idx x) -
        (1 / 2) * (∑ idx : ∀ _ : Fin 3, Fin 2,
          (∏ k : Fin 3, if idx k = 0 then (1 : ℝ) else (-1 : ℝ)) * signFlipBasis3D idx x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [hnode_val idx]; ring
    rw [hsplit, isNormalizedBasisOn_signFlipBasis3D x hx_mem]
    have heven_sum : ∑ idx : ∀ _ : Fin 3, Fin 2,
        (∏ k : Fin 3, if idx k = 0 then (1 : ℝ) else (-1 : ℝ)) * signFlipBasis3D idx x = 27 := by
      have hterm : ∀ idx : ∀ _ : Fin 3, Fin 2,
          (∏ k : Fin 3, if idx k = 0 then (1 : ℝ) else (-1 : ℝ)) * signFlipBasis3D idx x =
            ∏ k : Fin 3, if idx k = 0 then (2 : ℝ) else (1 : ℝ) := fun idx ↦ by
        rw [signFlipBasis3D_at_half, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rcases fin_two_cases (idx k) with hk | hk <;> rw [hk] <;> norm_num
      rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx,
        sum_prod_fin3_fin2 (fun _ i ↦ if i = 0 then (2 : ℝ) else (1 : ℝ))]
      norm_num [Fin.sum_univ_two, Fin.prod_univ_three]
    rw [heven_sum]
    norm_num
  have herr : |gridInterpolant signFlipTestFn nodes signFlipBasis3D x - signFlipTestFn x| = 14 := by
    rw [hinterp, hfx]; norm_num
  exact ⟨hmod, herr, fun δstar _ ↦ herr ▸ (min_le_left _ _).trans_lt (by norm_num)⟩

end SignFlipWitness

end PaperLib.NumericalAnalysis
