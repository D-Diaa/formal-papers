module

public import PaperLib.Analysis.Matrix.InducedOperatorNorm
public import PaperLib.Analysis.Fourier.ProductFourier.Basis
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform Adjoints, Orthogonal-to-Constants Operator Norms, and Ordered Products

Finite-dimensional real matrix and operator tools adapted to the uniform probability measure on
finite vertex sets, building on `PaperLib.Analysis.Matrix.InducedOperatorNorm` and
`PaperLib.Analysis.Fourier.ProductFourier.Basis`:

1. `Matrix.stepProd`: ordered monoid product $f(k_2)\cdots f(k_1)$ ($1$ if $k_2 < k_1$).
2. `Matrix.unifAdjoint`: uniform-measure adjoint $A^*_{v, u} = \frac{|V|}{|U|} A_{u, v}$.
3. `Matrix.diagSignMatrix`: $\pm 1$ diagonal sign matrix and unit-modulus diagonal RMS isometries.
4. `Matrix.unifRankOneMatrix`: uniform rank-one averaging matrix with entries $|V|^{-1}$.
5. `Matrix.unifOrthoOpNorm`: RMS operator norm on the mean-zero subspace $\sum_v x_v = 0$.
6. `Matrix.bipartiteSymm`: bipartite block symmetrization on $U \oplus V$ and detailed balance.

## Main declarations

* `Matrix.stepProd`, `Matrix.stepProd_def`, `Matrix.stepProd_split`,
  `Matrix.stepProd_periodic_pow`.
* `Matrix.unifAdjoint`, `Matrix.unifAdjoint_def`, `Matrix.uniformInner_mulVec_eq_unifAdjoint`,
  `Matrix.unifAdjoint_mul`, `Matrix.unifAdjoint_kronecker`, `Matrix.rmsOpNorm_unifAdjoint`.
* `Matrix.diagSignMatrix`, `Matrix.diagSignMatrix_def`, `Matrix.rmsOpNorm_mul_diagSignMatrix`,
  `Matrix.rmsOpNorm_diagSignMatrix_mul`, `Matrix.rmsOpNorm_diagSignMatrix`.
* `Matrix.unifRankOneMatrix`, `Matrix.unifRankOneMatrix_def`, `Matrix.unifRankOneMatrix_mulVec`,
  `Matrix.rmsOpNorm_unifRankOneMatrix`.
* `Matrix.unifOrthoOpNorm`, `Matrix.unifOrthoOpNorm_def`, `Matrix.unifOrthoOpNorm_le_rmsOpNorm`,
  `Matrix.unifOrthoOpNorm_mul_le`, `Matrix.unifOrthoOpNorm_kronecker_unifRankOneMatrix`,
  `Matrix.unifOrthoOpNorm_reindex`, `Matrix.unifOrthoOpNorm_unifAdjoint`.
* `Matrix.bipartiteSymm`, `Matrix.bipartiteSymm_def`, `Matrix.bipartiteSymm_mulVec_one`,
  `Matrix.bipartiteEdgeBalance`.
-/

public section
noncomputable section

open PaperLib
open scoped BigOperators Kronecker

namespace Matrix

/-! ### 1. Ordered Noncommutative Step Products -/

section StepProd

private def stepProdAux {α : Type*} [Monoid α] (f : ℕ → α) (k₁ : ℕ) : ℕ → α
  | 0 => if k₁ = 0 then f 0 else 1
  | k₂ + 1 => if k₁ ≤ k₂ + 1 then f (k₂ + 1) * stepProdAux f k₁ k₂ else 1

/-- Ordered noncommutative product $f(k_2) \cdots f(k_1)$ in a monoid $\alpha$ for $k_1 \le k_2$,
and $1$ for $k_2 < k_1$. -/
def stepProd {α : Type*} [Monoid α] (f : ℕ → α) (k₁ k₂ : ℕ) : α := stepProdAux f k₁ k₂

/-- Definitional expansion of `Matrix.stepProd` as the reversed list product over
$\{k_1, \dots, k_2\}$. -/
theorem stepProd_def {α : Type*} [Monoid α] (f : ℕ → α) (k₁ k₂ : ℕ) :
    stepProd f k₁ k₂ = ((List.range (k₂ + 1 - k₁)).reverse.map (fun i ↦ f (k₁ + i))).prod := by
  induction k₂ with
  | zero =>
    by_cases hk : k₁ = 0
    · subst hk; simp [stepProd, stepProdAux]
    · simp [stepProd, stepProdAux, hk, show 0 + 1 - k₁ = 0 by omega]
  | succ k₂ ih =>
    by_cases hk : k₁ ≤ k₂ + 1
    · rw [stepProd, stepProdAux, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        show (k₂ + 1) + 1 - k₁ = (k₂ + 1 - k₁) + 1 by omega, List.range_succ,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.prod_cons, show k₁ + (k₂ + 1 - k₁) = k₂ + 1 by omega, ← stepProd, ih]
    · simp [stepProd, stepProdAux, hk, show (k₂ + 1) + 1 - k₁ = 0 by omega]

@[simp]
theorem stepProd_of_lt {α : Type*} [Monoid α] (f : ℕ → α) {k₁ k₂ : ℕ} (h : k₂ < k₁) :
    stepProd f k₁ k₂ = 1 := by
  cases k₂ with
  | zero => simp [stepProd, stepProdAux, show k₁ ≠ 0 by omega]
  | succ k₂ => simp [stepProd, stepProdAux, show ¬ k₁ ≤ k₂ + 1 by omega]

/-- Right-endpoint step identity for `Matrix.stepProd`. -/
theorem stepProd_succ_right {α : Type*} [Monoid α] (f : ℕ → α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂ + 1) :
    stepProd f k₁ (k₂ + 1) = f (k₂ + 1) * stepProd f k₁ k₂ := by simp [stepProd, stepProdAux, h]

@[simp]
theorem stepProd_self {α : Type*} [Monoid α] (f : ℕ → α) (k : ℕ) : stepProd f k k = f k := by
  cases k with | zero => simp [stepProd, stepProdAux] | succ k => simp [stepProd_succ_right]

/-- Left-endpoint step identity for `Matrix.stepProd`. -/
theorem stepProd_succ_left {α : Type*} [Monoid α] (f : ℕ → α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    stepProd f k₁ k₂ = stepProd f (k₁ + 1) k₂ * f k₁ := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := Nat.le_zero.mp h; simp
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · rw [stepProd_succ_right f h, stepProd_succ_right f (by omega), ih (by omega), mul_assoc]

/-- Multiplicative splitting of `Matrix.stepProd` across an interior breakpoint `k₂`. -/
theorem stepProd_split {α : Type*} [Monoid α] (f : ℕ → α) {k₁ k₂ k₃ : ℕ}
    (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ < k₃) :
    stepProd f k₁ k₃ = stepProd f (k₂ + 1) k₃ * stepProd f k₁ k₂ := by
  induction k₃ with
  | zero => omega
  | succ k₃ ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h₂₃) with rfl | hlt
    · rw [stepProd_succ_right f (by omega), stepProd_self]
    · rw [stepProd_succ_right f (by omega), stepProd_succ_right f (by omega), ih hlt, mul_assoc]

/-- Evaluation of `Matrix.stepProd` on a constant sequence. -/
theorem stepProd_const {α : Type*} [Monoid α] (a : α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    stepProd (fun _ ↦ a) k₁ k₂ = a ^ (k₂ - k₁ + 1) := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := Nat.le_zero.mp h; simp
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · rw [stepProd_succ_right _ h, ih (by omega),
        show k₂ + 1 - k₁ + 1 = (k₂ - k₁ + 1) + 1 by omega, ← pow_succ']

@[simp]
theorem stepProd_one {α : Type*} [Monoid α] (k₁ k₂ : ℕ) :
    stepProd (fun _ : ℕ ↦ (1 : α)) k₁ k₂ = 1 := by
  by_cases h : k₁ ≤ k₂
  · rw [stepProd_const 1 h, one_pow]
  · exact stepProd_of_lt _ (by omega)

/-- Range-wise congruence for `Matrix.stepProd`. -/
theorem stepProd_congr {α : Type*} [Monoid α] {f g : ℕ → α} {k₁ k₂ : ℕ}
    (h : ∀ i, k₁ ≤ i → i ≤ k₂ → f i = g i) : stepProd f k₁ k₂ = stepProd g k₁ k₂ := by
  induction k₂ with
  | zero =>
    by_cases hk : k₁ = 0
    · subst hk; simpa using h 0 le_rfl le_rfl
    · rw [stepProd_of_lt f (by omega), stepProd_of_lt g (by omega)]
  | succ k₂ ih =>
    by_cases hk : k₁ ≤ k₂ + 1
    · rw [stepProd_succ_right f hk, stepProd_succ_right g hk, h (k₂ + 1) hk le_rfl,
        ih fun i hi₁ hi₂ ↦ h i hi₁ (by omega)]
    · rw [stepProd_of_lt f (by omega), stepProd_of_lt g (by omega)]

/-- Index-shift invariance of `Matrix.stepProd`. -/
theorem stepProd_shift {α : Type*} [Monoid α] (f : ℕ → α) (m k₁ k₂ : ℕ) :
    stepProd (fun i ↦ f (i + m)) k₁ k₂ = stepProd f (k₁ + m) (k₂ + m) := by
  by_cases h : k₁ ≤ k₂
  · induction k₂ with
    | zero => obtain rfl : k₁ = 0 := Nat.le_zero.mp h; simp
    | succ k₂ ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp
      · rw [stepProd_succ_right _ h, show k₂ + 1 + m = (k₂ + m) + 1 by omega,
          stepProd_succ_right f (by omega), ih (by omega)]
  · rw [stepProd_of_lt _ (by omega), stepProd_of_lt f (by omega)]

/-- Periodic power formula for `Matrix.stepProd`: if `f` is `s`-periodic with `0 < s`, then
the product over `q > 0` full periods equals the `q`-th power of the first period. -/
theorem stepProd_periodic_pow {α : Type*} [Monoid α] {f : ℕ → α} {s : ℕ} (hs : 0 < s)
    (hper : ∀ i, f (i + s) = f i) {q : ℕ} (hq : 0 < q) :
    stepProd f 0 (q * s - 1) = (stepProd f 0 (s - 1)) ^ q := by
  have hmul : ∀ m i, f (i + m * s) = f i := fun m i ↦ by
    induction m with | zero => simp | succ m ihm => rw [Nat.succ_mul, ← add_assoc, hper, ihm]
  induction q with
  | zero => omega
  | succ q ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hq) with rfl | hq_pos; · simp
    have hqs : 0 < q * s := Nat.mul_pos hq_pos hs
    have htail : stepProd f (q * s - 1 + 1) ((q + 1) * s - 1) = stepProd f 0 (s - 1) := by
      rw [show q * s - 1 + 1 = 0 + q * s by omega,
        show (q + 1) * s - 1 = (s - 1) + q * s by rw [Nat.succ_mul]; omega, ← stepProd_shift]
      exact stepProd_congr fun i _ _ ↦ hmul q i
    rw [stepProd_split f (k₂ := q * s - 1) (Nat.zero_le _) (by rw [Nat.succ_mul]; omega), htail,
      ih hq_pos, ← pow_succ']

end StepProd

/-! ### 2. Uniform-Measure Matrix Adjoint -/

section UnifAdjoint

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

/-- Uniform-measure adjoint of `A : Matrix U V ℝ`, with
$A^*_{v, u} = \frac{|V|}{|U|} A_{u, v}$. -/
def unifAdjoint (A : Matrix U V ℝ) : Matrix V U ℝ :=
  Matrix.of fun v u ↦ ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) * A u v

/-- Definitional expansion of `Matrix.unifAdjoint`. -/
theorem unifAdjoint_def (A : Matrix U V ℝ) : unifAdjoint A =
    Matrix.of fun v u ↦ ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) * A u v := by rfl

@[simp, grind =]
theorem unifAdjoint_apply (A : Matrix U V ℝ) (v : V) (u : U) :
    unifAdjoint A v u = ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) * A u v := by rfl

/-- When the domain and codomain have equal cardinality, `Matrix.unifAdjoint` equals `Aᵀ`. -/
theorem unifAdjoint_eq_transpose_of_card_eq (hcard : Fintype.card V = Fintype.card U)
    (A : Matrix U V ℝ) : unifAdjoint A = Aᵀ := by
  ext v u
  have hu : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨u⟩)
  rw [unifAdjoint_apply, hcard, div_self hu, one_mul, transpose_apply]

/-- For a square matrix, `Matrix.unifAdjoint` equals `Aᵀ`. -/
theorem unifAdjoint_eq_transpose (A : Matrix V V ℝ) : unifAdjoint A = Aᵀ :=
  unifAdjoint_eq_transpose_of_card_eq rfl A

/-- `Matrix.unifAdjoint` is an involution. -/
@[simp, grind =]
theorem unifAdjoint_unifAdjoint (A : Matrix U V ℝ) : unifAdjoint (unifAdjoint A) = A := by
  ext u v
  have hu : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨u⟩)
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨v⟩)
  simp only [unifAdjoint_apply]; field_simp [hu, hv]

/-- Anti-multiplicativity of `Matrix.unifAdjoint`: `(A * B)^* = B^* * A^*`. -/
theorem unifAdjoint_mul (A : Matrix U V ℝ) (B : Matrix V W ℝ) :
    unifAdjoint (A * B) = unifAdjoint B * unifAdjoint A := by
  rcases isEmpty_or_nonempty V with hV | hV; · ext w u; simp [Matrix.mul_apply]
  ext w u
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [unifAdjoint_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; field_simp [hv]

@[simp, grind =]
theorem unifAdjoint_zero : unifAdjoint (0 : Matrix U V ℝ) = 0 := by ext v u; simp

@[simp, grind =]
theorem unifAdjoint_neg (A : Matrix U V ℝ) : unifAdjoint (-A) = -unifAdjoint A := by
  ext v u; simp [mul_neg]

/-- Additivity of `Matrix.unifAdjoint`. -/
theorem unifAdjoint_add (A B : Matrix U V ℝ) :
    unifAdjoint (A + B) = unifAdjoint A + unifAdjoint B := by ext v u; simp [mul_add]

/-- Subtraction commutes with `Matrix.unifAdjoint`. -/
theorem unifAdjoint_sub (A B : Matrix U V ℝ) :
    unifAdjoint (A - B) = unifAdjoint A - unifAdjoint B := by ext v u; simp [mul_sub]

/-- Scalar homogeneity of `Matrix.unifAdjoint`. -/
theorem unifAdjoint_smul (c : ℝ) (A : Matrix U V ℝ) :
    unifAdjoint (c • A) = c • unifAdjoint A := by
  ext v u; simp only [unifAdjoint_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem unifAdjoint_one [DecidableEq V] : unifAdjoint (1 : Matrix V V ℝ) = 1 := by
  rw [unifAdjoint_eq_transpose, transpose_one]

/-- Kronecker compatibility of `Matrix.unifAdjoint`. -/
theorem unifAdjoint_kronecker {U₁ V₁ U₂ V₂ : Type*} [Fintype U₁] [Fintype V₁]
    [Fintype U₂] [Fintype V₂] (A : Matrix U₁ V₁ ℝ) (B : Matrix U₂ V₂ ℝ) :
    unifAdjoint (A ⊗ₖ B) = unifAdjoint A ⊗ₖ unifAdjoint B := by
  ext ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
  simp only [unifAdjoint_apply, kronecker_apply, Fintype.card_prod, Nat.cast_mul]; ring

/-- Fundamental adjoint identity under `ProductFourier.uniformInner`:
$\langle A x, y \rangle_U = \langle x, A^* y \rangle_V$. -/
theorem uniformInner_mulVec_eq_unifAdjoint (A : Matrix U V ℝ) (x : V → ℝ) (y : U → ℝ) :
    ProductFourier.uniformInner (A *ᵥ x) y =
      ProductFourier.uniformInner x (unifAdjoint A *ᵥ y) := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def, mulVec, dotProduct]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def, mulVec, dotProduct]
  have hu : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProductFourier.uniformInner_def, ProductFourier.uniformInner_def,
    ProductFourier.uniformExpect_def, ProductFourier.uniformExpect_def, div_eq_div_iff hu hv,
    Finset.sum_mul, Finset.sum_mul]
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [unifAdjoint_apply]; field_simp [hu]

/-- Every real symmetric matrix is self-adjoint under `Matrix.unifAdjoint`. -/
theorem unifAdjoint_eq_self_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) :
    unifAdjoint A = A := by rw [unifAdjoint_eq_transpose, hA.eq]

/-- `Matrix.unifAdjoint` preserves doubly stochastic matrices. -/
theorem unifAdjoint_mem_doublyStochastic [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A ∈ doublyStochastic ℝ V) : unifAdjoint A ∈ doublyStochastic ℝ V := by
  rw [unifAdjoint_eq_transpose]; exact transpose_mem_doublyStochastic_iff.mpr hA

/-- `Matrix.unifAdjoint` preserves `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_unifAdjoint [DecidableEq U] [DecidableEq V] (A : Matrix U V ℝ) :
    rmsOpNorm (unifAdjoint A) = rmsOpNorm A := by
  rcases isEmpty_or_nonempty U with hU | hU; · simp
  rcases isEmpty_or_nonempty V with hV | hV; · simp
  have hu_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hv_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff : Real.sqrt ((Fintype.card U : ℝ) / (Fintype.card V : ℝ)) *
      ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) =
      Real.sqrt ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) := by
    rw [Real.sqrt_div hu_pos.le, Real.sqrt_div hv_pos.le]
    conv_lhs => arg 2; rw [← Real.sq_sqrt hv_pos.le, ← Real.sq_sqrt hu_pos.le]
    field_simp [(Real.sqrt_pos.mpr hu_pos).ne', (Real.sqrt_pos.mpr hv_pos).ne']
  rw [show unifAdjoint A = ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) • Aᵀ by ext v u; simp,
    rmsOpNorm_def, rmsOpNorm_def, spectralNorm_smul, spectralNorm_transpose,
    abs_of_nonneg (div_nonneg hv_pos.le hu_pos.le), ← mul_assoc, hcoeff]

end UnifAdjoint

/-! ### 3. Diagonal Sign Matrices and Diagonal RMS Isometries -/

section DiagSign

/-- Diagonal $\pm 1$ sign matrix associated to `z : V → ZMod 2`, placing `1` where `z v = 0`
and `-1` otherwise. -/
def diagSignMatrix {V : Type*} [DecidableEq V] (z : V → ZMod 2) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ if z v = 0 then (1 : ℝ) else -1

/-- Definitional expansion of `Matrix.diagSignMatrix`. -/
theorem diagSignMatrix_def {V : Type*} [DecidableEq V] (z : V → ZMod 2) :
    diagSignMatrix z = Matrix.diagonal fun v ↦ if z v = 0 then (1 : ℝ) else -1 := by rfl

@[simp, grind =]
theorem diagSignMatrix_apply {V : Type*} [DecidableEq V] (z : V → ZMod 2) (i j : V) :
    diagSignMatrix z i j = if i = j then (if z i = 0 then (1 : ℝ) else -1) else 0 := by
  simp [diagSignMatrix_def, diagonal_apply]

@[simp, grind =]
theorem diagSignMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V] (z : V → ZMod 2) :
    diagSignMatrix z * diagSignMatrix z = 1 := by
  rw [diagSignMatrix_def, diagonal_mul_diagonal, ← diagonal_one]
  ext i j; simp only [diagonal_apply]; split_ifs <;> norm_num

/-- Every `Matrix.diagSignMatrix` equals its transpose. -/
theorem diagSignMatrix_transpose {V : Type*} [DecidableEq V] (z : V → ZMod 2) :
    (diagSignMatrix z)ᵀ = diagSignMatrix z := by rw [diagSignMatrix_def, diagonal_transpose]

/-- Every `Matrix.diagSignMatrix` is self-adjoint under `Matrix.unifAdjoint`. -/
theorem unifAdjoint_diagSignMatrix {V : Type*} [Fintype V] [DecidableEq V] (z : V → ZMod 2) :
    unifAdjoint (diagSignMatrix z) = diagSignMatrix z := by
  rw [unifAdjoint_eq_transpose, diagSignMatrix_transpose]

/-- Multiplying a vector by a unit-modulus diagonal matrix preserves `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_diagonal_mulVec_of_abs_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : ∀ v, |d v| = 1) (x : V → ℝ) :
    rmsVecNorm (Matrix.diagonal d *ᵥ x) = rmsVecNorm x := by
  rw [rmsVecNorm_eq_sqrt_mean_sq, rmsVecNorm_eq_sqrt_mean_sq]; congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [mulVec_diagonal, mul_pow, show d v ^ 2 = 1 by rw [← sq_abs, hd v, one_pow], one_mul]

/-- Right multiplication by a unit-modulus diagonal matrix preserves `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_mul_diagonal_of_abs_eq_one {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (A : Matrix U V ℝ) {d : V → ℝ} (hd : ∀ v, |d v| = 1) :
    rmsOpNorm (A * Matrix.diagonal d) = rmsOpNorm A := by
  have hinvol : ∀ x : V → ℝ, Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ x) = x := fun x ↦ by
    ext v; simp [mulVec_diagonal, ← mul_assoc,
      show d v * d v = 1 by rw [← sq, ← sq_abs, hd v]; norm_num]
  rw [← inducedMatOpNorm_rms_rms, ← inducedMatOpNorm_rms_rms, inducedMatOpNorm_def,
    inducedMatOpNorm_def]; congr 1; ext t; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Matrix.diagonal d *ᵥ x, by rwa [rmsVecNorm_diagonal_mulVec_of_abs_eq_one hd],
      congrArg rmsVecNorm (mulVec_mulVec _ _ _).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Matrix.diagonal d *ᵥ y, by rwa [rmsVecNorm_diagonal_mulVec_of_abs_eq_one hd],
      by rw [← mulVec_mulVec, hinvol]⟩

/-- Left multiplication by a unit-modulus diagonal matrix preserves `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_diagonal_mul_of_abs_eq_one {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {d : U → ℝ} (hd : ∀ u, |d u| = 1) (A : Matrix U V ℝ) :
    rmsOpNorm (Matrix.diagonal d * A) = rmsOpNorm A := by
  rw [← inducedMatOpNorm_rms_rms, ← inducedMatOpNorm_rms_rms, inducedMatOpNorm_def,
    inducedMatOpNorm_def]; congr 1; ext t
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← mulVec_mulVec, rmsVecNorm_diagonal_mulVec_of_abs_eq_one hd]

/-- Multiplication by `Matrix.diagSignMatrix z` preserves `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_diagSignMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → ZMod 2) (x : V → ℝ) : rmsVecNorm (diagSignMatrix z *ᵥ x) = rmsVecNorm x :=
  diagSignMatrix_def z ▸
    rmsVecNorm_diagonal_mulVec_of_abs_eq_one (fun v ↦ by split_ifs <;> norm_num) x

/-- Right multiplication by `Matrix.diagSignMatrix z` preserves `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_mul_diagSignMatrix {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (A : Matrix U V ℝ) (z : V → ZMod 2) : rmsOpNorm (A * diagSignMatrix z) = rmsOpNorm A :=
  diagSignMatrix_def z ▸
    rmsOpNorm_mul_diagonal_of_abs_eq_one A fun v ↦ by split_ifs <;> norm_num

/-- Left multiplication by `Matrix.diagSignMatrix z` preserves `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_diagSignMatrix_mul {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (z : U → ZMod 2) (A : Matrix U V ℝ) :
    rmsOpNorm (diagSignMatrix z * A) = rmsOpNorm A :=
  diagSignMatrix_def z ▸
    rmsOpNorm_diagonal_mul_of_abs_eq_one (fun u ↦ by split_ifs <;> norm_num) A

@[simp]
theorem rmsOpNorm_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    rmsOpNorm (1 : Matrix V V ℝ) = 1 := by
  rw [← inducedMatOpNorm_rms_rms]
  exact inducedMatOpNorm_eq_of_isGreatest ⟨⟨1,
    by rw [show (1 : V → ℝ) = fun _ ↦ 1 from rfl, rmsVecNorm_const_one],
    by rw [one_mulVec, show (1 : V → ℝ) = fun _ ↦ 1 from rfl, rmsVecNorm_const_one]⟩,
    fun _ ⟨x, hx, h⟩ ↦ h ▸ by rwa [one_mulVec]⟩

/-- On a nonempty finite type, every `Matrix.diagSignMatrix z` has unit `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_diagSignMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (z : V → ZMod 2) : rmsOpNorm (diagSignMatrix z) = 1 := by
  rw [← one_mul (diagSignMatrix z), rmsOpNorm_mul_diagSignMatrix, rmsOpNorm_one]

end DiagSign

/-! ### 4. Uniform Rank-One Matrix -/

section UnifRankOne

/-- The uniform rank-one averaging matrix $J_{U, V}$ with every entry equal to $|V|^{-1}$. -/
def unifRankOneMatrix (U V : Type*) [Fintype V] : Matrix U V ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹

/-- Definitional expansion of `Matrix.unifRankOneMatrix`. -/
theorem unifRankOneMatrix_def (U V : Type*) [Fintype V] :
    unifRankOneMatrix U V = Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem unifRankOneMatrix_apply {U V : Type*} [Fintype V] (u : U) (v : V) :
    unifRankOneMatrix U V u v = (Fintype.card V : ℝ)⁻¹ := by rfl

/-- Every coordinate of `unifRankOneMatrix U V *ᵥ x` equals `ProductFourier.uniformExpect x`. -/
theorem unifRankOneMatrix_mulVec {U V : Type*} [Fintype V] (x : V → ℝ) (u : U) :
    (unifRankOneMatrix U V *ᵥ x) u = ProductFourier.uniformExpect x := by
  simp only [mulVec, dotProduct, unifRankOneMatrix_apply, ProductFourier.uniformExpect_def,
    inv_mul_eq_div, Finset.sum_div]

/-- On a nonempty domain `V`, `unifRankOneMatrix U V` maps the all-ones vector to `1`. -/
theorem unifRankOneMatrix_mulVec_one {U V : Type*} [Fintype V] [Nonempty V] :
    unifRankOneMatrix U V *ᵥ (1 : V → ℝ) = 1 := by
  ext u; rw [unifRankOneMatrix_mulVec]; exact ProductFourier.uniformExpect_const 1

/-- Adjoint identity `unifAdjoint (unifRankOneMatrix U V) = unifRankOneMatrix V U`. -/
theorem unifAdjoint_unifRankOneMatrix {U V : Type*} [Fintype U] [Fintype V] :
    unifAdjoint (unifRankOneMatrix U V) = unifRankOneMatrix V U := by
  ext v u
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨v⟩)
  simp only [unifAdjoint_apply, unifRankOneMatrix_apply]; field_simp [hv]

/-- Multiplication law for uniform rank-one matrices across nonempty intermediate dimensions. -/
theorem unifRankOneMatrix_mul {U V W : Type*} [Fintype V] [Fintype W] [Nonempty V] :
    unifRankOneMatrix U V * unifRankOneMatrix V W = unifRankOneMatrix U W := by
  ext u w
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply, unifRankOneMatrix_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; field_simp [hv]

/-- On a nonempty finite type, `unifRankOneMatrix V V` is doubly stochastic. -/
theorem unifRankOneMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] : unifRankOneMatrix V V ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [Finset.sum_const, nsmul_eq_mul, hv]

/-- Uniform expectation is bounded in absolute value by the vector RMS norm:
$|\mathbb{E}[x]| \le \|x\|_{\mathrm{RMS}}$. -/
theorem abs_uniformExpect_le_rmsVecNorm {V : Type*} [Fintype V] (x : V → ℝ) :
    |ProductFourier.uniformExpect x| ≤ rmsVecNorm x := by
  rcases isEmpty_or_nonempty V with hV | hV; · simp [ProductFourier.uniformExpect_def]
  have hv_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ‖WithLp.toLp 1 x‖ = ∑ v : V, |x v| := by
    rw [PiLp.norm_eq_of_L1]; exact Finset.sum_congr rfl fun v _ ↦ Real.norm_eq_abs (x v)
  calc |ProductFourier.uniformExpect x|
      = |∑ v : V, x v| / (Fintype.card V : ℝ) := by
          rw [ProductFourier.uniformExpect_def, abs_div, abs_of_nonneg hv_pos.le]
    _ ≤ (∑ v : V, |x v|) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hv_pos.le
    _ ≤ ((Fintype.card V : ℝ) * rmsVecNorm x) / (Fintype.card V : ℝ) :=
          div_le_div_of_nonneg_right (h1 ▸ l1_le_card_mul_rmsVecNorm x) hv_pos.le
    _ = rmsVecNorm x := mul_div_cancel_left₀ _ hv_pos.ne'

/-- On a nonempty target `U`, `rmsVecNorm (unifRankOneMatrix U V *ᵥ x) = |uniformExpect x|`. -/
theorem rmsVecNorm_unifRankOneMatrix_mulVec {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
    (x : V → ℝ) : rmsVecNorm (unifRankOneMatrix U V *ᵥ x) = |ProductFourier.uniformExpect x| := by
  rw [show unifRankOneMatrix U V *ᵥ x = fun _ : U ↦ ProductFourier.uniformExpect x from
    funext (unifRankOneMatrix_mulVec x), rmsVecNorm_const]

/-- On nonempty finite types `U` and `V`, `unifRankOneMatrix U V` has unit `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_unifRankOneMatrix {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
    [Nonempty V] [DecidableEq V] : rmsOpNorm (unifRankOneMatrix U V) = 1 := by
  rw [← inducedMatOpNorm_rms_rms]
  refine inducedMatOpNorm_eq_of_isGreatest ⟨⟨1,
    by rw [show (1 : V → ℝ) = fun _ ↦ 1 from rfl, rmsVecNorm_const_one],
    by rw [unifRankOneMatrix_mulVec_one, show (1 : U → ℝ) = fun _ ↦ 1 from rfl,
      rmsVecNorm_const_one]⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_⟩
  rw [rmsVecNorm_unifRankOneMatrix_mulVec]
  exact (abs_uniformExpect_le_rmsVecNorm x).trans hx

end UnifRankOne

/-! ### 5. Orthogonal-to-Constants RMS Operator Norm -/

section UnifOrthoOpNorm

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

/-- The RMS operator norm restricted to the mean-zero subspace orthogonal to constants:
$\|A\|_{1^\perp} = \sup \{ \|A x\|_{\mathrm{RMS}} \mid \sum_{v \in V} x_v = 0,\
\|x\|_{\mathrm{RMS}} \le 1 \}$. -/
def unifOrthoOpNorm (A : Matrix U V ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : V → ℝ, ∑ v : V, x v = 0 ∧ rmsVecNorm x ≤ 1 ∧ t = rmsVecNorm (A *ᵥ x)}

/-- Definitional expansion of `Matrix.unifOrthoOpNorm`. -/
theorem unifOrthoOpNorm_def (A : Matrix U V ℝ) : unifOrthoOpNorm A = sSup
    {t : ℝ | ∃ x : V → ℝ, ∑ v : V, x v = 0 ∧ rmsVecNorm x ≤ 1 ∧ t = rmsVecNorm (A *ᵥ x)} := by rfl

private lemma unifOrthoSet_nonempty (A : Matrix U V ℝ) : {t : ℝ |
    ∃ x : V → ℝ, ∑ v : V, x v = 0 ∧ rmsVecNorm x ≤ 1 ∧ t = rmsVecNorm (A *ᵥ x)}.Nonempty :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- Boundedness above of the defining supremum set of `Matrix.unifOrthoOpNorm`. -/
theorem unifOrthoOpNorm_bddAbove (A : Matrix U V ℝ) : BddAbove
    {t : ℝ | ∃ x : V → ℝ, ∑ v : V, x v = 0 ∧ rmsVecNorm x ≤ 1 ∧ t = rmsVecNorm (A *ᵥ x)} := by
  classical
  exact ⟨rmsOpNorm A, fun _ ⟨x, _, hx, h⟩ ↦ h ▸ (rmsVecNorm_mulVec_le_rmsOpNorm_mul A x).trans
    (mul_le_of_le_one_right (rmsOpNorm_nonneg A) hx)⟩

@[simp]
theorem unifOrthoOpNorm_nonneg (A : Matrix U V ℝ) : 0 ≤ unifOrthoOpNorm A := by
  rw [unifOrthoOpNorm_def]
  exact le_csSup (unifOrthoOpNorm_bddAbove A) ⟨0, by simp, by simp, by simp⟩

/-- Sufficient criterion for an upper bound on `Matrix.unifOrthoOpNorm`. -/
theorem unifOrthoOpNorm_le_of_forall (A : Matrix U V ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : V → ℝ, ∑ v : V, x v = 0 → rmsVecNorm (A *ᵥ x) ≤ C * rmsVecNorm x) :
    unifOrthoOpNorm A ≤ C := by
  rw [unifOrthoOpNorm_def]
  exact csSup_le (unifOrthoSet_nonempty A) fun _ ⟨x, hx_sum, hx_norm, h⟩ ↦
    h ▸ (hbound x hx_sum).trans (mul_le_of_le_one_right hC hx_norm)

/-- `Matrix.unifOrthoOpNorm A ≤ Matrix.rmsOpNorm A`. -/
theorem unifOrthoOpNorm_le_rmsOpNorm [DecidableEq V] (A : Matrix U V ℝ) :
    unifOrthoOpNorm A ≤ rmsOpNorm A :=
  unifOrthoOpNorm_le_of_forall A (rmsOpNorm_nonneg A) fun x _ ↦
    rmsVecNorm_mulVec_le_rmsOpNorm_mul A x

/-- Homogeneous bound on mean-zero vectors: if $\sum_v x_v = 0$, then
$\|A x\|_{\mathrm{RMS}} \le \|A\|_{1^\perp} \|x\|_{\mathrm{RMS}}$. -/
theorem rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul (A : Matrix U V ℝ) {x : V → ℝ}
    (hx : ∑ v : V, x v = 0) : rmsVecNorm (A *ᵥ x) ≤ unifOrthoOpNorm A * rmsVecNorm x := by
  rcases eq_or_lt_of_le (rmsVecNorm_nonneg x) with h0 | hpos
  · simp [rmsVecNorm_eq_zero_iff.mp h0.symm]
  · let y : V → ℝ := (rmsVecNorm x)⁻¹ • x
    have hy_norm : rmsVecNorm y ≤ 1 := by
      rw [rmsVecNorm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem := le_csSup (unifOrthoOpNorm_bddAbove A)
      ⟨y, by simp [y, ← Finset.mul_sum, hx], hy_norm, rfl⟩
    rw [mulVec_smul, rmsVecNorm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hmem
    exact ((inv_mul_le_iff₀ hpos).mp hmem).trans_eq (mul_comm _ _)

@[simp, grind =]
theorem unifOrthoOpNorm_of_isEmpty_left [IsEmpty U] (A : Matrix U V ℝ) : unifOrthoOpNorm A = 0 :=
  le_antisymm (unifOrthoOpNorm_le_of_forall A le_rfl fun _ _ ↦ by simp) (unifOrthoOpNorm_nonneg A)

@[simp, grind =]
theorem unifOrthoOpNorm_of_isEmpty_right [IsEmpty V] (A : Matrix U V ℝ) :
    unifOrthoOpNorm A = 0 :=
  le_antisymm (unifOrthoOpNorm_le_of_forall A le_rfl fun x _ ↦ by
    rw [show A *ᵥ x = 0 from funext fun u ↦ by simp [mulVec, dotProduct]]; simp)
    (unifOrthoOpNorm_nonneg A)

@[simp, grind =]
theorem unifOrthoOpNorm_zero : unifOrthoOpNorm (0 : Matrix U V ℝ) = 0 :=
  le_antisymm (unifOrthoOpNorm_le_of_forall 0 le_rfl fun _ _ ↦ by simp) (unifOrthoOpNorm_nonneg 0)

@[simp, grind =]
theorem unifOrthoOpNorm_neg (A : Matrix U V ℝ) : unifOrthoOpNorm (-A) = unifOrthoOpNorm A := by
  rw [unifOrthoOpNorm_def, unifOrthoOpNorm_def]; congr 1; ext t
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    by rw [neg_mulVec, rmsVecNorm_neg]

@[simp, grind =]
theorem unifOrthoOpNorm_smul (c : ℝ) (A : Matrix U V ℝ) :
    unifOrthoOpNorm (c • A) = |c| * unifOrthoOpNorm A := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm (unifOrthoOpNorm_le_of_forall (c • A)
    (mul_nonneg hc_pos.le (unifOrthoOpNorm_nonneg A)) fun x hx ↦ ?_) ?_
  · rw [smul_mulVec, rmsVecNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul A hx) hc_pos.le
  · rw [← le_inv_mul_iff₀ hc_pos, ← abs_inv]
    refine unifOrthoOpNorm_le_of_forall A
      (mul_nonneg (abs_nonneg c⁻¹) (unifOrthoOpNorm_nonneg (c • A))) fun x hx ↦ ?_
    conv_lhs => rw [show A = c⁻¹ • (c • A) by rw [inv_smul_smul₀ hc]]
    rw [smul_mulVec, rmsVecNorm_smul, abs_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul (c • A) hx)
      (inv_nonneg.mpr hc_pos.le)

/-- Triangle inequality for `Matrix.unifOrthoOpNorm`. -/
theorem unifOrthoOpNorm_add_le (A B : Matrix U V ℝ) :
    unifOrthoOpNorm (A + B) ≤ unifOrthoOpNorm A + unifOrthoOpNorm B := by
  refine unifOrthoOpNorm_le_of_forall (A + B)
    (add_nonneg (unifOrthoOpNorm_nonneg A) (unifOrthoOpNorm_nonneg B)) fun x hx ↦ ?_
  rw [add_mulVec, add_mul]
  exact (rmsVecNorm_add_le _ _).trans
    (add_le_add (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul A hx)
      (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul B hx))

@[simp, grind =]
theorem unifOrthoOpNorm_unifRankOneMatrix : unifOrthoOpNorm (unifRankOneMatrix U V) = 0 := by
  refine le_antisymm (unifOrthoOpNorm_le_of_forall _ le_rfl fun x hx ↦ ?_)
    (unifOrthoOpNorm_nonneg _)
  rw [show unifRankOneMatrix U V *ᵥ x = 0 from funext fun u ↦ by
    rw [unifRankOneMatrix_mulVec, ProductFourier.uniformExpect_def, hx, zero_div]; rfl]; simp

/-- Submultiplicativity of `Matrix.unifOrthoOpNorm` when the right factor has constant column sums
(and therefore preserves the mean-zero subspace). -/
theorem unifOrthoOpNorm_mul_le (A : Matrix U V ℝ) (B : Matrix V W ℝ)
    (hB : ∃ c : ℝ, ∀ w : W, ∑ v : V, B v w = c) :
    unifOrthoOpNorm (A * B) ≤ unifOrthoOpNorm A * unifOrthoOpNorm B := by
  obtain ⟨c, hc⟩ := hB
  refine unifOrthoOpNorm_le_of_forall (A * B)
    (mul_nonneg (unifOrthoOpNorm_nonneg A) (unifOrthoOpNorm_nonneg B)) fun x hx ↦ ?_
  have hBx_sum : ∑ v : V, (B *ᵥ x) v = 0 := by
    calc ∑ v : V, (B *ᵥ x) v = ∑ w : W, (∑ v : V, B v w) * x w := by
          simp only [mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
      _ = c * ∑ w : W, x w := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [hc w]
      _ = 0 := by rw [hx, mul_zero]
  rw [← mulVec_mulVec, mul_assoc]
  exact (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul A hBx_sum).trans
    (mul_le_mul_of_nonneg_left (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul B hx)
      (unifOrthoOpNorm_nonneg A))

private lemma rmsVecNorm_prod_fst {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty Q]
    (y : P → ℝ) : rmsVecNorm (fun pq : P × Q ↦ y pq.1) = rmsVecNorm y := by
  have hq_ne : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rmsVecNorm_eq_sqrt_mean_sq, rmsVecNorm_eq_sqrt_mean_sq]; congr 1
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]; field_simp [hq_ne]

/-- Tensor stability: Kronecker multiplication by `unifRankOneMatrix M N` on nonempty finite
types `M`, `N` leaves `Matrix.unifOrthoOpNorm` unchanged. -/
theorem unifOrthoOpNorm_kronecker_unifRankOneMatrix {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (A : Matrix U V ℝ) :
    unifOrthoOpNorm (A ⊗ₖ unifRankOneMatrix M N) = unifOrthoOpNorm A := by
  have hmulVec_eq : ∀ (z : V × N → ℝ) (u : U) (m : M),
      ((A ⊗ₖ unifRankOneMatrix M N) *ᵥ z) (u, m) =
        (A *ᵥ fun v ↦ ProductFourier.uniformExpect (fun n ↦ z (v, n))) u := fun z u m ↦ by
    simp only [mulVec, dotProduct, kronecker_apply, unifRankOneMatrix_apply,
      Fintype.sum_prod_type, ProductFourier.uniformExpect_def, ← Finset.mul_sum, div_eq_inv_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  refine le_antisymm (unifOrthoOpNorm_le_of_forall _ (unifOrthoOpNorm_nonneg A) fun z hz ↦ ?_) ?_
  · let zbar : V → ℝ := fun v ↦ ProductFourier.uniformExpect (fun n ↦ z (v, n))
    have hzbar_norm : rmsVecNorm zbar ≤ rmsVecNorm z := by
      rw [← sq_le_sq₀ (rmsVecNorm_nonneg zbar) (rmsVecNorm_nonneg z), rmsVecNorm_sq,
        rmsVecNorm_sq]
      calc (∑ v : V, zbar v ^ 2) / (Fintype.card V : ℝ)
          ≤ (∑ v : V, rmsVecNorm (fun n ↦ z (v, n)) ^ 2) / (Fintype.card V : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ by
                rw [← sq_abs (zbar v)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (abs_uniformExpect_le_rmsVecNorm (fun n ↦ z (v, n))) 2) (Nat.cast_nonneg _)
        _ = (∑ p : V × N, z p ^ 2) / (Fintype.card (V × N) : ℝ) := by
              simp only [rmsVecNorm_sq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
                ← Finset.sum_div, div_div, mul_comm (Fintype.card V : ℝ)]
    rw [show (A ⊗ₖ unifRankOneMatrix M N) *ᵥ z = fun um : U × M ↦ (A *ᵥ zbar) um.1 from
      funext fun ⟨u, m⟩ ↦ hmulVec_eq z u m, rmsVecNorm_prod_fst (P := U) (Q := M) (A *ᵥ zbar)]
    refine (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul A ?_).trans
      (mul_le_mul_of_nonneg_left hzbar_norm (unifOrthoOpNorm_nonneg A))
    simp only [zbar, ProductFourier.uniformExpect_def, ← Finset.sum_div, ← Fintype.sum_prod_type,
      hz, zero_div]
  · rw [unifOrthoOpNorm_def]; refine csSup_le (unifOrthoSet_nonempty A) ?_
    rintro _ ⟨x, hx_sum, hx_norm, rfl⟩
    let z : V × N → ℝ := fun vn ↦ x vn.1
    rw [show rmsVecNorm (A *ᵥ x) = rmsVecNorm ((A ⊗ₖ unifRankOneMatrix M N) *ᵥ z) by
      rw [show (A ⊗ₖ unifRankOneMatrix M N) *ᵥ z = fun um : U × M ↦ (A *ᵥ x) um.1 from
        funext fun ⟨u, m⟩ ↦ by
          rw [hmulVec_eq z u m]; simp [z, ProductFourier.uniformExpect_const],
        rmsVecNorm_prod_fst (P := U) (Q := M) (A *ᵥ x)]]
    exact le_csSup (unifOrthoOpNorm_bddAbove _) ⟨z, by
      simp only [z, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hx_sum, mul_zero],
      by simpa only [z, rmsVecNorm_prod_fst (P := V) (Q := N) x] using hx_norm, rfl⟩

private lemma rmsVecNorm_comp_equiv {P Q : Type*} [Fintype P] [Fintype Q] (e : P ≃ Q)
    (y : Q → ℝ) : rmsVecNorm (y ∘ e) = rmsVecNorm y := by
  rw [rmsVecNorm_eq_sqrt_mean_sq, rmsVecNorm_eq_sqrt_mean_sq, Fintype.card_congr e]
  congr 2; exact e.sum_comp fun q ↦ y q ^ 2

/-- Reindexing invariance of `Matrix.unifOrthoOpNorm` under equivalences of row and column
indices. -/
theorem unifOrthoOpNorm_reindex {U' V' : Type*} [Fintype U'] [Fintype V']
    (A : Matrix U V ℝ) (em : U' ≃ U) (en : V' ≃ V) :
    unifOrthoOpNorm (A.submatrix em en) = unifOrthoOpNorm A := by
  have hsub_mulVec : ∀ x' : V' → ℝ, (A.submatrix em en) *ᵥ x' = (A *ᵥ (x' ∘ en.symm)) ∘ em :=
    fun x' ↦ funext fun u' ↦ by
      simpa [mulVec, dotProduct, submatrix_apply, Function.comp_apply] using
        en.sum_comp fun v ↦ A (em u') v * x' (en.symm v)
  rw [unifOrthoOpNorm_def, unifOrthoOpNorm_def]; congr 1; ext t; constructor
  · rintro ⟨x', hx'_sum, hx'_norm, rfl⟩
    exact ⟨x' ∘ en.symm, by simpa [Function.comp_apply, hx'_sum] using en.symm.sum_comp x',
      by simpa [rmsVecNorm_comp_equiv] using hx'_norm, by rw [hsub_mulVec, rmsVecNorm_comp_equiv]⟩
  · rintro ⟨x, hx_sum, hx_norm, rfl⟩
    exact ⟨x ∘ en, by simpa [Function.comp_apply, hx_sum] using en.sum_comp x,
      by simpa [rmsVecNorm_comp_equiv] using hx_norm,
      by rw [hsub_mulVec, show (x ∘ en) ∘ en.symm = x from funext fun _ ↦ by simp,
        rmsVecNorm_comp_equiv]⟩

private lemma uniformInner_le_rmsVecNorm_mul {P : Type*} [Fintype P] (f g : P → ℝ) :
    ProductFourier.uniformInner f g ≤ rmsVecNorm f * rmsVecNorm g := by
  rcases isEmpty_or_nonempty P with hP | hP
  · simp [ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def]
  have hp_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hdot : |f ⬝ᵥ g| ≤ ‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖ := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
      abs_real_inner_le_norm (WithLp.toLp 2 f) (WithLp.toLp 2 g)
  calc ProductFourier.uniformInner f g ≤ |ProductFourier.uniformInner f g| := le_abs_self _
    _ ≤ (‖WithLp.toLp 2 f‖ * ‖WithLp.toLp 2 g‖) / (Fintype.card P : ℝ) := by
        rw [ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def, abs_div,
          abs_of_nonneg hp_pos.le]
        exact div_le_div_of_nonneg_right hdot hp_pos.le
    _ = rmsVecNorm f * rmsVecNorm g := by
        rw [rmsVecNorm_def, rmsVecNorm_def, div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]

private lemma rmsVecNorm_sq_eq_uniformInner {P : Type*} [Fintype P] (z : P → ℝ) :
    rmsVecNorm z ^ 2 = ProductFourier.uniformInner z z := by
  rw [rmsVecNorm_sq, ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ sq (z p)

private lemma unifOrthoOpNorm_le_unifAdjoint {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q ℝ) (hcol : ∃ c' : ℝ, unifAdjoint M *ᵥ (1 : P → ℝ) = c' • (1 : Q → ℝ)) :
    unifOrthoOpNorm M ≤ unifOrthoOpNorm (unifAdjoint M) := by
  obtain ⟨c', hc'⟩ := hcol
  refine unifOrthoOpNorm_le_of_forall M (unifOrthoOpNorm_nonneg (unifAdjoint M)) fun x hx ↦ ?_
  let y : P → ℝ := M *ᵥ x
  have hy_sum : ∑ p : P, y p = 0 := by
    rcases isEmpty_or_nonempty P with hP | hP; · simp
    rcases isEmpty_or_nonempty Q with hQ | hQ; · simp [y, mulVec, dotProduct]
    have hid := uniformInner_mulVec_eq_unifAdjoint M x (1 : P → ℝ)
    simp only [ProductFourier.uniformInner_def, ProductFourier.uniformExpect_def,
      Pi.one_apply, mul_one] at hid
    rw [show ∑ q : Q, x q * (unifAdjoint M *ᵥ (1 : P → ℝ)) q = 0 by
      rw [hc']; simp [← Finset.mul_sum, hx, mul_comm],
      zero_div, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hid
    exact hid
  have hsq :
      rmsVecNorm y ^ 2 ≤ (unifOrthoOpNorm (unifAdjoint M) * rmsVecNorm x) * rmsVecNorm y := by
    rw [rmsVecNorm_sq_eq_uniformInner y, show y = M *ᵥ x from rfl,
      uniformInner_mulVec_eq_unifAdjoint]
    exact (uniformInner_le_rmsVecNorm_mul x (unifAdjoint M *ᵥ y)).trans
      ((mul_le_mul_of_nonneg_left (rmsVecNorm_mulVec_le_unifOrthoOpNorm_mul _ hy_sum)
        (rmsVecNorm_nonneg x)).trans_eq (by ring))
  rcases eq_or_lt_of_le (rmsVecNorm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]; exact mul_nonneg (unifOrthoOpNorm_nonneg _) (rmsVecNorm_nonneg x)
  · rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hy_pos

/-- Uniform-adjoint invariance of `Matrix.unifOrthoOpNorm` when both `A` and `unifAdjoint A`
have constant row sums (`A *ᵥ 1 = c • 1` and `unifAdjoint A *ᵥ 1 = c' • 1`). -/
theorem unifOrthoOpNorm_unifAdjoint (A : Matrix U V ℝ)
    (hrow : ∃ c : ℝ, A *ᵥ (1 : V → ℝ) = c • (1 : U → ℝ))
    (hcol : ∃ c' : ℝ, unifAdjoint A *ᵥ (1 : U → ℝ) = c' • (1 : V → ℝ)) :
    unifOrthoOpNorm (unifAdjoint A) = unifOrthoOpNorm A := by
  refine le_antisymm ?_ (unifOrthoOpNorm_le_unifAdjoint A hcol)
  have hrow' : ∃ c : ℝ, unifAdjoint (unifAdjoint A) *ᵥ (1 : V → ℝ) = c • (1 : U → ℝ) := by
    simpa only [unifAdjoint_unifAdjoint] using hrow
  simpa only [unifAdjoint_unifAdjoint] using unifOrthoOpNorm_le_unifAdjoint (unifAdjoint A) hrow'

end UnifOrthoOpNorm

/-! ### 6. Bipartite Symmetrization and Detailed Balance -/

section BipartiteSymm

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Bipartite symmetrization $\begin{pmatrix} 0 & A \\ A^* & 0 \end{pmatrix}$ on $U \oplus V$
associated to `A : Matrix U V ℝ` and its uniform-measure adjoint `unifAdjoint A`. -/
def bipartiteSymm (A : Matrix U V ℝ) : Matrix (U ⊕ V) (U ⊕ V) ℝ :=
  Matrix.fromBlocks 0 A (unifAdjoint A) 0

/-- Definitional expansion of `Matrix.bipartiteSymm`. -/
theorem bipartiteSymm_def (A : Matrix U V ℝ) :
    bipartiteSymm A = Matrix.fromBlocks 0 A (unifAdjoint A) 0 := by rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inl_inl (A : Matrix U V ℝ) (u₁ u₂ : U) :
    bipartiteSymm A (Sum.inl u₁) (Sum.inl u₂) = 0 := by rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inl_inr (A : Matrix U V ℝ) (u : U) (v : V) :
    bipartiteSymm A (Sum.inl u) (Sum.inr v) = A u v := by rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inr_inl (A : Matrix U V ℝ) (v : V) (u : U) :
    bipartiteSymm A (Sum.inr v) (Sum.inl u) = unifAdjoint A v u := by rfl

@[simp, grind =]
theorem bipartiteSymm_apply_inr_inr (A : Matrix U V ℝ) (v₁ v₂ : V) :
    bipartiteSymm A (Sum.inr v₁) (Sum.inr v₂) = 0 := by rfl

/-- If both `A` and `unifAdjoint A` are row-stochastic (`*ᵥ 1 = 1`), then `bipartiteSymm A` is
row-stochastic. -/
theorem bipartiteSymm_mulVec_one (A : Matrix U V ℝ) (hrow : A *ᵥ (1 : V → ℝ) = 1)
    (hcol : unifAdjoint A *ᵥ (1 : U → ℝ) = 1) :
    bipartiteSymm A *ᵥ (1 : U ⊕ V → ℝ) = 1 := by
  ext x; cases x with
  | inl u => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congr_fun hrow u
  | inr v => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congr_fun hcol v

/-- Edge-wise detailed-balance identity for `Matrix.unifAdjoint` with vertex weights
$\frac{1}{2|U|}$ on $U$ and $\frac{1}{2|V|}$ on $V$. -/
theorem bipartiteEdgeBalance (A : Matrix U V ℝ) (u : U) (v : V) :
    (1 / 2 : ℝ) * (Fintype.card U : ℝ)⁻¹ * A u v =
      (1 / 2 : ℝ) * (Fintype.card V : ℝ)⁻¹ * unifAdjoint A v u := by
  have hu : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨u⟩)
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨v⟩)
  rw [unifAdjoint_apply]; field_simp [hu, hv]

/-- If `A` has nonnegative entries and both `A` and `unifAdjoint A` satisfy `*ᵥ 1 = 1`, then
`bipartiteSymm A` is row-stochastic. -/
theorem bipartiteSymm_mem_rowStochastic [DecidableEq (U ⊕ V)] (A : Matrix U V ℝ)
    (hnn : ∀ u v, 0 ≤ A u v) (hrow : A *ᵥ (1 : V → ℝ) = 1)
    (hcol : unifAdjoint A *ᵥ (1 : U → ℝ) = 1) :
    bipartiteSymm A ∈ rowStochastic ℝ (U ⊕ V) := by
  refine ⟨fun i j ↦ ?_, bipartiteSymm_mulVec_one A hrow hcol⟩
  rcases i with u | v <;> rcases j with u' | v'
  · simp
  · exact hnn u v'
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hnn u' v)
  · simp

/-- When `|U| = |V|`, every nonnegative biregular `A` yields a doubly stochastic
`bipartiteSymm A`. -/
theorem bipartiteSymm_mem_doublyStochastic_of_card_eq [DecidableEq (U ⊕ V)]
    (hcard : Fintype.card V = Fintype.card U) (A : Matrix U V ℝ) (hnn : ∀ u v, 0 ≤ A u v)
    (hrow : A *ᵥ (1 : V → ℝ) = 1) (hcol : unifAdjoint A *ᵥ (1 : U → ℝ) = 1) :
    bipartiteSymm A ∈ doublyStochastic ℝ (U ⊕ V) := by
  have hadj : unifAdjoint A = Aᵀ := unifAdjoint_eq_transpose_of_card_eq hcard A
  have hsymm : (bipartiteSymm A)ᵀ = bipartiteSymm A := by
    ext i j; rcases i with u | v <;> rcases j with u' | v' <;>
      simp only [transpose_apply, bipartiteSymm_apply_inl_inl, bipartiteSymm_apply_inl_inr,
        bipartiteSymm_apply_inr_inl, bipartiteSymm_apply_inr_inr, hadj]
  have hrow_mem := bipartiteSymm_mem_rowStochastic A hnn hrow hcol
  exact ⟨hrow_mem.1, hrow_mem.2, by rw [← mulVec_transpose, hsymm]; exact hrow_mem.2⟩

end BipartiteSymm

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: the `2 × 2` swap matrix has `unifOrthoOpNorm = 1`. -/
theorem unifOrthoOpNorm_swap_fin_two :
    unifOrthoOpNorm (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) = 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  change unifOrthoOpNorm S = 1
  have hnorm : ∀ x : Fin 2 → ℝ, rmsVecNorm (S *ᵥ x) = rmsVecNorm x := fun x ↦ by
    rw [rmsVecNorm_eq_sqrt_mean_sq, rmsVecNorm_eq_sqrt_mean_sq]; congr 2
    simp only [Fin.sum_univ_two, mulVec, dotProduct, S, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]; ring
  let x : Fin 2 → ℝ := ![1, -1]
  have hx_norm : rmsVecNorm x = 1 := by
    rw [rmsVecNorm_eq_sqrt_mean_sq]; simp [x, Fin.sum_univ_two]
  refine le_antisymm (unifOrthoOpNorm_le_of_forall S zero_le_one fun y _ ↦
    by rw [hnorm y, one_mul]) ?_
  rw [← show rmsVecNorm (S *ᵥ x) = 1 by rw [hnorm x, hx_norm]]
  exact le_csSup (unifOrthoOpNorm_bddAbove S) ⟨x, by simp [x, Fin.sum_univ_two], hx_norm.le, rfl⟩

/-- Separation witness on `Fin 2`: `unifRankOneMatrix (Fin 2) (Fin 2)` has
`unifOrthoOpNorm = 0` and `rmsOpNorm = 1`. -/
theorem exists_unifOrthoOpNorm_lt_rmsOpNorm_fin_two :
    unifOrthoOpNorm (unifRankOneMatrix (Fin 2) (Fin 2)) = 0 ∧
      rmsOpNorm (unifRankOneMatrix (Fin 2) (Fin 2)) = 1 :=
  ⟨unifOrthoOpNorm_unifRankOneMatrix, rmsOpNorm_unifRankOneMatrix⟩

/-- Noncommutativity witness for `Matrix.stepProd` in `Matrix (Fin 2) (Fin 2) ℝ`:
`stepProd f 0 1 = f 1 * f 0 ≠ f 0 * f 1`. -/
theorem stepProd_noncomm_fin_two :
    ∃ f : ℕ → Matrix (Fin 2) (Fin 2) ℝ, stepProd f 0 1 ≠ f 0 * f 1 := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then M₀ else M₁
  refine ⟨f, fun h ↦ ?_⟩
  have h01 : stepProd f 0 1 = M₁ * M₀ := by
    rw [stepProd_succ_right f (by omega), stepProd_self]; simp [f]
  have hf1 : f 1 = M₁ := ite_eq_right_iff.mpr fun h1 ↦ absurd h1 one_ne_zero
  rw [h01, show f 0 = M₀ from rfl, hf1] at h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [M₀, M₁, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses

end Matrix
end
