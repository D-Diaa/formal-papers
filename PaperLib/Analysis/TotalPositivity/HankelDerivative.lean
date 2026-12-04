module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Karlin's Derivative Hankel Criterion for Total Positivity and `k`-Positive Definite Functions

This module develops Karlin's derivative Hankel matrix criterion for `k`-positive semidefinite and
`k`-positive definite real functions `f : ℝ → ℝ`:

1. **Derivative Hankel matrices** (`Real.derivHankelMatrix`): the `k × k` symmetric matrix with
   `(i, j)`-entry `iteratedDeriv (i + j) f x`, with full algebraic and analytic API (symmetry,
   leading principal submatrices, shift invariance, linearity, finite sums, constants, and rank-one
   exponential evaluation).
2. **`k`-positive semidefinite and `k`-positive definite functions** (`Real.IsKPosSemidefFn`,
   `Real.IsKPosDefFn`): order monotonicity, convex-cone closure, unconditional implication
   `IsKPosDefFn k f → IsKPosSemidefFn k f`, and reduction to strictly increasing node tuples.
3. **Karlin's necessary condition** (`Real.IsKPosSemidefFn.derivHankelMatrix_posSemidef`): if
   `1 ≤ k`, `f` is `C^(2k - 2)` on `ℝ`, and `IsKPosSemidefFn k f`, then `derivHankelMatrix f k x`
   is positive semidefinite at every `x : ℝ`, proved by lower-triangular forward-difference
   congruence and an iterated mean value theorem limit.
4. **ECT sampling determinant positivity and Karlin's sufficient condition**
   (`Real.IsECTSystemOn.det_sample_pos`, `Real.det_add_pos_of_derivHankelMatrix_posDef`,
   `Real.isKPosDefFn_of_derivHankelMatrix_posDef`): every Extended Complete Chebyshev system on `ℝ`
   has strictly positive sampling determinants on strictly increasing nodes; iterating this twice
   shows that global positive definiteness of `derivHankelMatrix f k x` implies strict total
   positivity of order `k` for the additive kernel `(x, y) ↦ f (x + y)` and hence `IsKPosDefFn k f`
   by Sylvester's criterion.
5. **Concrete witnesses and strict-hierarchy separations**: rank-one exponentials (`k`-PSD, `1`-PD,
   not `2`-PD), sums of `k` distinct exponentials (`k`-PD via Karlin's criterion, not `(k + 1)`-PD),
   the Gaussian kernel `x ↦ exp (x^2 / 2)` (`k`-PD for all `k`), and `-1` (not `1`-PSD).

## Main declarations

* `Real.derivHankelMatrix`, `Real.derivHankelMatrix_def`, `Real.derivHankelMatrix_apply`,
  `Real.derivHankelMatrix_isSymm`, `Real.derivHankelMatrix_isHermitian`,
  `Real.derivHankelMatrix_leadingPrincipalSubmatrix`, `Real.derivHankelMatrix_comp_add`,
  `Real.derivHankelMatrix_add`, `Real.derivHankelMatrix_sub`, `Real.derivHankelMatrix_smul`,
  `Real.derivHankelMatrix_sum`, `Real.derivHankelMatrix_const`, `Real.derivHankelMatrix_exp_mul`
* `Real.IsKPosSemidefFn`, `Real.isKPosSemidefFn_def`, `Real.isKPosSemidefFn_iff`,
  `Real.IsKPosDefFn`, `Real.isKPosDefFn_def`, `Real.isKPosDefFn_iff`,
  `Real.isKPosSemidefFn_zero`, `Real.isKPosDefFn_zero`, `Real.IsKPosSemidefFn.mono`,
  `Real.IsKPosDefFn.mono`, `Real.IsKPosSemidefFn.add`, `Real.IsKPosSemidefFn.smul`,
  `Real.IsKPosDefFn.add`, `Real.IsKPosDefFn.add_posSemidef`, `Real.IsKPosDefFn.smul`,
  `Real.IsKPosDefFn.isKPosSemidefFn`, `Real.isKPosDefFn_iff_strictMono`
* `Real.IsKPosSemidefFn.derivHankelMatrix_posSemidef`
* `Real.IsECTSystemOn.det_sample_pos`, `Real.det_add_pos_of_derivHankelMatrix_posDef`,
  `Real.isKPosDefFn_of_derivHankelMatrix_posDef`
* `Real.isKPosSemidefFn_exp_mul`, `Real.isKPosDefFn_one_exp_mul`,
  `Real.not_isKPosDefFn_two_exp_mul`, `Real.derivHankelMatrix_sum_exp_mul_posDef`,
  `Real.isKPosDefFn_sum_exp_mul`, `Real.not_isKPosDefFn_succ_sum_exp_mul`,
  `Real.isKPosDefFn_exp_sq_div_two`, `Real.not_isKPosSemidefFn_one_neg_one`
-/

public section

open Filter Set
open scoped ContDiff Matrix Nat Topology

namespace Real

/-! ### 1. Derivative Hankel Matrices -/

section DerivHankel

/-- The `k × k` derivative Hankel matrix of `f : ℝ → ℝ` at `x : ℝ`, with `(i, j)`-entry
`iteratedDeriv (i.1 + j.1) f x`. -/
@[expose]
noncomputable def derivHankelMatrix (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ iteratedDeriv (i.1 + j.1) f x

theorem derivHankelMatrix_def (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    derivHankelMatrix f k x = Matrix.of fun i j ↦ iteratedDeriv (i.1 + j.1) f x := rfl

@[simp, grind =]
theorem derivHankelMatrix_apply (f : ℝ → ℝ) (k : ℕ) (x : ℝ) (i j : Fin k) :
    derivHankelMatrix f k x i j = iteratedDeriv (i.1 + j.1) f x := rfl

/-- The derivative Hankel matrix is symmetric. -/
theorem derivHankelMatrix_isSymm (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    (derivHankelMatrix f k x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, derivHankelMatrix_apply, add_comm]

/-- The derivative Hankel matrix is Hermitian (real symmetric). -/
theorem derivHankelMatrix_isHermitian (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    (derivHankelMatrix f k x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, derivHankelMatrix_apply, add_comm]

/-- The leading `p × p` principal submatrix of `derivHankelMatrix f k x` is
`derivHankelMatrix f p x`. -/
@[simp]
theorem derivHankelMatrix_leadingPrincipalSubmatrix {k p : ℕ} (hp : p ≤ k) (f : ℝ → ℝ) (x : ℝ) :
    (derivHankelMatrix f k x).leadingPrincipalSubmatrix hp = derivHankelMatrix f p x := by
  ext i j
  simp [Matrix.leadingPrincipalSubmatrix_apply, derivHankelMatrix_apply]

/-- Translation invariance of the derivative Hankel matrix. -/
theorem derivHankelMatrix_comp_add (f : ℝ → ℝ) (k : ℕ) (a x : ℝ) :
    derivHankelMatrix (fun t ↦ f (t + a)) k x = derivHankelMatrix f k (x + a) := by
  ext i j
  simp only [derivHankelMatrix_apply]
  exact congrFun (iteratedDeriv_comp_add_const (i.1 + j.1) f a) x

/-- Additivity of `derivHankelMatrix` at a point where both summands are `C^(2k - 2)`. -/
theorem derivHankelMatrix_add {k : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (2 * k - 2 : ℕ) f x) (hg : ContDiffAt ℝ (2 * k - 2 : ℕ) g x) :
    derivHankelMatrix (f + g) k x = derivHankelMatrix f k x + derivHankelMatrix g k x := by
  ext i j
  have hle : ((i.1 + j.1 : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  simp only [derivHankelMatrix_apply, Matrix.add_apply]
  exact iteratedDeriv_add (hf.of_le hle) (hg.of_le hle)

/-- Subtraction law for `derivHankelMatrix` at a point where both functions are `C^(2k - 2)`. -/
theorem derivHankelMatrix_sub {k : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (2 * k - 2 : ℕ) f x) (hg : ContDiffAt ℝ (2 * k - 2 : ℕ) g x) :
    derivHankelMatrix (f - g) k x = derivHankelMatrix f k x - derivHankelMatrix g k x := by
  ext i j
  have hle : ((i.1 + j.1 : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  simp only [derivHankelMatrix_apply, Matrix.sub_apply]
  exact iteratedDeriv_sub (hf.of_le hle) (hg.of_le hle)

/-- Scalar homogeneity of `derivHankelMatrix`. -/
@[simp]
theorem derivHankelMatrix_smul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    derivHankelMatrix (c • f) k x = c • derivHankelMatrix f k x := by
  ext i j
  simp only [derivHankelMatrix_apply, Matrix.smul_apply, iteratedDeriv_const_smul_field]

/-- Finite-sum linearity of `derivHankelMatrix` for `C^(2k - 2)` summands. -/
theorem derivHankelMatrix_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ r ∈ s, ContDiffAt ℝ (2 * k - 2 : ℕ) (f r) x) :
    derivHankelMatrix (fun t ↦ ∑ r ∈ s, f r t) k x = ∑ r ∈ s, derivHankelMatrix (f r) k x := by
  ext i j
  have hle : ((i.1 + j.1 : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  simp only [derivHankelMatrix_apply, Matrix.sum_apply]
  exact iteratedDeriv_fun_sum fun r hr ↦ (hf r hr).of_le hle

/-- The derivative Hankel matrix of a constant function `t ↦ c` has `c` at `(0, 0)` and `0`
elsewhere. -/
theorem derivHankelMatrix_const (c : ℝ) (k : ℕ) (x : ℝ) :
    derivHankelMatrix (fun _ ↦ c) k x =
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then c else 0 := by
  ext i j
  simp only [derivHankelMatrix_apply, Matrix.of_apply]
  by_cases hij : i.1 = 0 ∧ j.1 = 0
  · simp [hij]
  · have hpos : i.1 + j.1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, iteratedDeriv_const,
      ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]

/-- Explicit rank-one formula for the derivative Hankel matrix of `t ↦ Real.exp (a * t)`. -/
theorem derivHankelMatrix_exp_mul (a : ℝ) (k : ℕ) (x : ℝ) :
    derivHankelMatrix (fun t ↦ Real.exp (a * t)) k x =
      Real.exp (a * x) •
        Matrix.vecMulVec (fun i : Fin k ↦ a ^ i.1) (fun i : Fin k ↦ a ^ i.1) := by
  ext i j
  simp only [derivHankelMatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    iteratedDeriv_exp_const_mul, pow_add]
  ring

end DerivHankel

/-! ### 2. `k`-Positive Semidefinite and `k`-Positive Definite Functions -/

section KPosDef

/-- A function `f : ℝ → ℝ` is **`k`-positive semidefinite** if the `k × k` Hankel-type sampling
matrix `(f (x i + x j))` is positive semidefinite for every tuple `x : Fin k → ℝ`. -/
@[expose]
def IsKPosSemidefFn (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Fin k → ℝ, (Matrix.of fun i j ↦ f (x i + x j)).PosSemidef

theorem isKPosSemidefFn_def (k : ℕ) (f : ℝ → ℝ) :
    IsKPosSemidefFn k f ↔ ∀ x : Fin k → ℝ, (Matrix.of fun i j ↦ f (x i + x j)).PosSemidef :=
  Iff.rfl

theorem isKPosSemidefFn_iff {k : ℕ} {f : ℝ → ℝ} :
    IsKPosSemidefFn k f ↔ ∀ x : Fin k → ℝ, (Matrix.of fun i j ↦ f (x i + x j)).PosSemidef :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **`k`-positive definite** if the `k × k` Hankel-type sampling
matrix `(f (x i + x j))` is positive definite for every injective tuple `x : Fin k → ℝ`. -/
@[expose]
def IsKPosDefFn (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ x : Fin k → ℝ, Function.Injective x → (Matrix.of fun i j ↦ f (x i + x j)).PosDef

theorem isKPosDefFn_def (k : ℕ) (f : ℝ → ℝ) :
    IsKPosDefFn k f ↔
      ∀ x : Fin k → ℝ, Function.Injective x → (Matrix.of fun i j ↦ f (x i + x j)).PosDef :=
  Iff.rfl

theorem isKPosDefFn_iff {k : ℕ} {f : ℝ → ℝ} :
    IsKPosDefFn k f ↔
      ∀ x : Fin k → ℝ, Function.Injective x → (Matrix.of fun i j ↦ f (x i + x j)).PosDef :=
  Iff.rfl

/-- Every function is `0`-positive semidefinite. -/
theorem isKPosSemidefFn_zero (f : ℝ → ℝ) : IsKPosSemidefFn 0 f := fun x ↦ by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact i.elim0, fun v ↦ ?_⟩
  simp [Subsingleton.elim v 0]

/-- Every function is `0`-positive definite. -/
theorem isKPosDefFn_zero (f : ℝ → ℝ) : IsKPosDefFn 0 f := fun x _ ↦ by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact i.elim0, fun v hv ↦ ?_⟩
  exact (hv (Subsingleton.elim v 0)).elim

/-- Downward monotonicity of `IsKPosSemidefFn` in the order `k`. -/
theorem IsKPosSemidefFn.mono {k m : ℕ} (h : m ≤ k) {f : ℝ → ℝ} (hf : IsKPosSemidefFn k f) :
    IsKPosSemidefFn m f := fun x ↦ by
  let y : Fin k → ℝ := fun i ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else 0
  have hsub : (Matrix.of fun i j : Fin k ↦ f (y i + y j)).submatrix
      (Fin.castLE h) (Fin.castLE h) = Matrix.of fun i j : Fin m ↦ f (x i + x j) := by
    ext i j
    simp [y, i.isLt, j.isLt]
  rw [← hsub]
  exact (hf y).submatrix (Fin.castLE h)

/-- Downward monotonicity of `IsKPosDefFn` in the order `k`. -/
theorem IsKPosDefFn.mono {k m : ℕ} (h : m ≤ k) {f : ℝ → ℝ} (hf : IsKPosDefFn k f) :
    IsKPosDefFn m f := fun x hx ↦ by
  let M : ℝ := 1 + ∑ i : Fin m, |x i|
  let y : Fin k → ℝ := fun i ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else M + (i.1 : ℝ)
  have hlt : ∀ i : Fin m, x i < M := fun i ↦ by
    have h1 : x i ≤ |x i| := le_abs_self (x i)
    have h2 : |x i| ≤ ∑ l : Fin m, |x l| :=
      Finset.single_le_sum (f := fun l ↦ |x l|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [y, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (hx hij))
    · simp only [y, hi, hj, ↓reduceDIte] at hij
      have := hlt ⟨i.1, hi⟩
      have hnn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
      linarith
    · simp only [y, hi, hj, ↓reduceDIte] at hij
      have := hlt ⟨j.1, hj⟩
      have hnn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      linarith
    · simp only [y, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Nat.cast_injective (add_left_cancel hij))
  have hsub : (Matrix.of fun i j : Fin k ↦ f (y i + y j)).submatrix
      (Fin.castLE h) (Fin.castLE h) = Matrix.of fun i j : Fin m ↦ f (x i + x j) := by
    ext i j
    simp [y, i.isLt, j.isLt]
  rw [← hsub]
  exact (hf y hy_inj).submatrix (Fin.castLE_injective h)

/-- Closure of `IsKPosSemidefFn k` under addition. -/
theorem IsKPosSemidefFn.add {k : ℕ} {f g : ℝ → ℝ} (hf : IsKPosSemidefFn k f)
    (hg : IsKPosSemidefFn k g) : IsKPosSemidefFn k (f + g) := fun x ↦ by
  have heq : (Matrix.of fun i j ↦ (f + g) (x i + x j)) =
      (Matrix.of fun i j ↦ f (x i + x j)) + (Matrix.of fun i j ↦ g (x i + x j)) := by
    ext i j; rfl
  rw [heq]
  exact (hf x).add (hg x)

/-- Closure of `IsKPosSemidefFn k` under nonnegative scalar multiplication. -/
theorem IsKPosSemidefFn.smul {k : ℕ} {f : ℝ → ℝ} (hf : IsKPosSemidefFn k f) {c : ℝ}
    (hc : 0 ≤ c) : IsKPosSemidefFn k (c • f) := fun x ↦ by
  have heq : (Matrix.of fun i j ↦ (c • f) (x i + x j)) =
      c • (Matrix.of fun i j ↦ f (x i + x j)) := by
    ext i j; rfl
  rw [heq]
  exact (hf x).smul hc

/-- Closure of `IsKPosDefFn k` under addition. -/
theorem IsKPosDefFn.add {k : ℕ} {f g : ℝ → ℝ} (hf : IsKPosDefFn k f) (hg : IsKPosDefFn k g) :
    IsKPosDefFn k (f + g) := fun x hx ↦ by
  have heq : (Matrix.of fun i j ↦ (f + g) (x i + x j)) =
      (Matrix.of fun i j ↦ f (x i + x j)) + (Matrix.of fun i j ↦ g (x i + x j)) := by
    ext i j; rfl
  rw [heq]
  exact (hf x hx).add (hg x hx)

/-- Adding a `k`-positive semidefinite function to a `k`-positive definite function yields a
`k`-positive definite function. -/
theorem IsKPosDefFn.add_posSemidef {k : ℕ} {f g : ℝ → ℝ} (hf : IsKPosDefFn k f)
    (hg : IsKPosSemidefFn k g) : IsKPosDefFn k (f + g) := fun x hx ↦ by
  have heq : (Matrix.of fun i j ↦ (f + g) (x i + x j)) =
      (Matrix.of fun i j ↦ f (x i + x j)) + (Matrix.of fun i j ↦ g (x i + x j)) := by
    ext i j; rfl
  rw [heq]
  exact (hf x hx).add_posSemidef (hg x)

/-- Closure of `IsKPosDefFn k` under strictly positive scalar multiplication. -/
theorem IsKPosDefFn.smul {k : ℕ} {f : ℝ → ℝ} (hf : IsKPosDefFn k f) {c : ℝ} (hc : 0 < c) :
    IsKPosDefFn k (c • f) := fun x hx ↦ by
  have heq : (Matrix.of fun i j ↦ (c • f) (x i + x j)) =
      c • (Matrix.of fun i j ↦ f (x i + x j)) := by
    ext i j; rfl
  rw [heq]
  exact (hf x hx).smul hc

/-- Every `k`-positive definite function is unconditionally `k`-positive semidefinite (by factoring
repeated nodes through the distinct values and applying downward monotonicity). -/
theorem IsKPosDefFn.isKPosSemidefFn {k : ℕ} {f : ℝ → ℝ} (hf : IsKPosDefFn k f) :
    IsKPosSemidefFn k f := fun x ↦ by
  classical
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let y : Fin S.card → ℝ := fun a ↦ (e a : ℝ)
  have hy_inj : Function.Injective y := Subtype.val_injective.comp e.injective
  let ψ : Fin k → Fin S.card := fun i ↦ e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hψ_eq : ∀ i : Fin k, y (ψ i) = x i := fun i ↦ by
    simp [y, ψ]
  have hsub : (Matrix.of fun a b : Fin S.card ↦ f (y a + y b)).submatrix ψ ψ =
      Matrix.of fun i j : Fin k ↦ f (x i + x j) := by
    ext i j
    simp [hψ_eq]
  rw [← hsub]
  exact ((hf.mono hcard) y hy_inj).posSemidef.submatrix ψ

/-- A function is `k`-positive definite if and only if `(f (x i + x j))` is positive definite for
every strictly increasing tuple `x : Fin k → ℝ`. -/
theorem isKPosDefFn_iff_strictMono {k : ℕ} {f : ℝ → ℝ} :
    IsKPosDefFn k f ↔
      ∀ x : Fin k → ℝ, StrictMono x → (Matrix.of fun i j ↦ f (x i + x j)).PosDef := by
  classical
  refine ⟨fun hf x hx ↦ hf x hx.injective, fun h x hx ↦ ?_⟩
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hcard
  let y : Fin k → ℝ := fun a ↦ (e a : ℝ)
  have hy : StrictMono y := fun a b hab ↦ e.strictMono hab
  let ψ : Fin k → Fin k := fun i ↦ e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hψ_inj : Function.Injective ψ := fun i j hij ↦
    hx (congrArg Subtype.val (e.symm.injective hij))
  have hψ_eq : ∀ i : Fin k, y (ψ i) = x i := fun i ↦ by
    simp [y, ψ]
  have hsub : (Matrix.of fun a b : Fin k ↦ f (y a + y b)).submatrix ψ ψ =
      Matrix.of fun i j : Fin k ↦ f (x i + x j) := by
    ext i j
    simp [hψ_eq]
  rw [← hsub]
  exact (h y hy).submatrix hψ_inj

end KPosDef

/-! ### 3. Karlin's Necessary Condition via Iterated Forward Differences -/

section KarlinNecessary

private lemma contDiff_iteratedDeriv_of_add {n m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + m : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have h1 : ContDiff ℝ (((n + m : ℕ) + 1 : ℕ) : WithTop ℕ∞) f := by
      simpa [Nat.succ_add] using hf
    exact ih (contDiff_succ_iff_deriv.mp (by simpa using h1)).2.2

private lemma exists_iteratedDeriv_eq_fwdDiff_iter :
    ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ (m : WithTop ℕ∞) f →
      ∀ (x : ℝ) {h : ℝ}, 0 < h →
        ∃ ξ ∈ Icc x (x + m * h), h⁻¹ ^ m * (fwdDiff h)^[m] f x = iteratedDeriv m f ξ
  | 0, f, _, x, _, _ => ⟨x, by simp, by simp⟩
  | m + 1, f, hf, x, h, hh => by
    let g : ℝ → ℝ := fwdDiff h f
    have hg_eq : g = (fun t ↦ f (t + h)) - f := rfl
    have hf_m : ContDiff ℝ (m : WithTop ℕ∞) f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ m))
    have hshift_cd : ContDiff ℝ (m : WithTop ℕ∞) (fun t ↦ f (t + h)) :=
      hf_m.comp (contDiff_id.add contDiff_const)
    have hg_cd : ContDiff ℝ (m : WithTop ℕ∞) g := hshift_cd.sub hf_m
    obtain ⟨η, hη, hη_eq⟩ := exists_iteratedDeriv_eq_fwdDiff_iter m hg_cd x hh
    have hdrv_g : iteratedDeriv m g η = iteratedDeriv m f (η + h) - iteratedDeriv m f η := by
      rw [hg_eq, iteratedDeriv_sub hshift_cd.contDiffAt hf_m.contDiffAt,
        congrFun (iteratedDeriv_comp_add_const m f h) η]
    have hfm_c1 : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedDeriv m f) :=
      contDiff_iteratedDeriv_of_add (n := m) (m := 1) (by simpa using hf)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (iteratedDeriv m f) (lt_add_of_pos_right η hh)
      hfm_c1.continuous.continuousOn
      (hfm_c1.differentiable one_ne_zero).differentiableOn
    refine ⟨ξ, ⟨hη.1.trans hξ.1.le, ?_⟩, ?_⟩
    · have h1 : ξ ≤ x + (m : ℝ) * h + h := hξ.2.le.trans (add_le_add_left hη.2 h)
      push_cast
      linarith
    · rw [iteratedDeriv_succ, hξ_eq, add_sub_cancel_left, ← hdrv_g, ← hη_eq]
      rw [Function.iterate_succ_apply, pow_succ]
      change h⁻¹ ^ m * h⁻¹ * (fwdDiff h)^[m] g x = (h⁻¹ ^ m * (fwdDiff h)^[m] g x) / h
      ring

private lemma tendsto_inv_pow_mul_fwdDiff_iter {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ ^ m * (fwdDiff h)^[m] f x) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedDeriv m f x)) := by
  have hcont : ContinuousAt (iteratedDeriv m f) x := (hf.continuous_iteratedDeriv' m).continuousAt
  have hchoose : ∀ h : ℝ, 0 < h →
      ∃ ξ ∈ Icc x (x + m * h), h⁻¹ ^ m * (fwdDiff h)^[m] f x = iteratedDeriv m f ξ :=
    fun h hh ↦ exists_iteratedDeriv_eq_fwdDiff_iter m hf x hh
  let ξ : ℝ → ℝ := fun h ↦ if hh : 0 < h then (hchoose h hh).choose else x
  have hξ_mem : ∀ h : ℝ, 0 < h → ξ h ∈ Icc x (x + m * h) := fun h hh ↦ by
    simpa [ξ, hh] using (hchoose h hh).choose_spec.1
  have hξ_eq : ∀ h : ℝ, 0 < h → h⁻¹ ^ m * (fwdDiff h)^[m] f x = iteratedDeriv m f (ξ h) :=
    fun h hh ↦ by simpa [ξ, hh] using (hchoose h hh).choose_spec.2
  have hξ_tend : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hupper : Tendsto (fun h : ℝ ↦ x + (m : ℝ) * h) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have : Tendsto (fun h : ℝ ↦ x + (m : ℝ) * h) (𝓝[>] (0 : ℝ)) (𝓝 (x + (m : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_of_mem self_mem_nhdsWithin fun h hh ↦ (hξ_mem h hh).1)
      (eventually_of_mem self_mem_nhdsWithin fun h hh ↦ (hξ_mem h hh).2)
  exact (hcont.tendsto.comp hξ_tend).congr'
    (eventually_of_mem self_mem_nhdsWithin fun h hh ↦ (hξ_eq h hh).symm)

private lemma fwdDiff_iter_eq_real_sum (h : ℝ) (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    (fwdDiff h)^[n] f y =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * f (y + i * h) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

private lemma conj_fwdDiff_matrix_apply {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (r s : Fin k) :
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ f (x + (i.1 + j.1 : ℕ) * h)
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a i ↦
      if i.1 ≤ a.1 then h⁻¹ ^ a.1 * (-1 : ℝ) ^ (a.1 - i.1) * (a.1.choose i.1 : ℝ) else 0
    (D * M * Dᵀ) r s = h⁻¹ ^ (r.1 + s.1) * (fwdDiff h)^[r.1 + s.1] f x := by
  intro M D
  have hsum_fin (a : Fin k) (g : ℕ → ℝ) :
      (∑ i : Fin k, (if i.1 ≤ a.1 then g i.1 else 0)) = ∑ i ∈ Finset.range (a.1 + 1), g i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ a.1 then g i else 0) k,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt a.isLt))]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
    · intro i _ hi
      have hgt : ¬ i ≤ a.1 := fun hle ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hgt]
  have hD_mul : (D * M * Dᵀ) r s =
      ∑ i : Fin k, ∑ j : Fin k, D r i * M i j * D s j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hD_mul]
  have hinner (i : Fin k) :
      (∑ j : Fin k, D r i * M i j * D s j) =
        D r i * (h⁻¹ ^ s.1 * (fwdDiff h)^[s.1] f (x + i.1 * h)) := by
    rw [fwdDiff_iter_eq_real_sum, Finset.mul_sum, Finset.mul_sum, ← hsum_fin s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hDsj : D s j =
        if j.1 ≤ s.1 then h⁻¹ ^ s.1 * (-1 : ℝ) ^ (s.1 - j.1) * (s.1.choose j.1 : ℝ) else 0 := rfl
    have hMij : M i j = f (x + (i.1 + j.1 : ℕ) * h) := rfl
    rw [hDsj, hMij]
    split_ifs with hj
    · push_cast
      rw [show x + (i.1 + j.1 : ℝ) * h = x + (i.1 : ℝ) * h + (j.1 : ℝ) * h by ring]
      ring
    · ring
  simp_rw [hinner]
  have houter :
      (∑ i : Fin k, D r i * (h⁻¹ ^ s.1 * (fwdDiff h)^[s.1] f (x + i.1 * h))) =
        h⁻¹ ^ r.1 * (h⁻¹ ^ s.1 * (fwdDiff h)^[r.1] ((fwdDiff h)^[s.1] f) x) := by
    rw [fwdDiff_iter_eq_real_sum, Finset.mul_sum, Finset.mul_sum, ← hsum_fin r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D, Matrix.of_apply]
    split_ifs with hi <;> ring
  rw [houter, ← Function.iterate_add_apply, pow_add]
  ring

/-- **Karlin's derivative Hankel necessary condition**: if `1 ≤ k`, `f : ℝ → ℝ` is `C^(2k - 2)` on
`ℝ`, and `f` is `k`-positive semidefinite, then `derivHankelMatrix f k x` is positive semidefinite
at every `x : ℝ`. -/
theorem IsKPosSemidefFn.derivHankelMatrix_posSemidef {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * k - 2 : ℕ) f) (hpsd : IsKPosSemidefFn k f) (x : ℝ) :
    (derivHankelMatrix f k x).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨derivHankelMatrix_isHermitian f k x, ?_⟩
  intro v
  let A (h : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun r s ↦ h⁻¹ ^ (r.1 + s.1) * (fwdDiff h)^[r.1 + s.1] f x
  have hA_psd (h : ℝ) : (A h).PosSemidef := by
    let y : Fin k → ℝ := fun i ↦ x / 2 + i.1 * h
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ f (x + (i.1 + j.1 : ℕ) * h)
    have hM_eq : M = Matrix.of fun i j ↦ f (y i + y j) := by
      ext i j
      simp only [M, y, Matrix.of_apply]
      congr 1
      push_cast
      ring
    have hM_psd : M.PosSemidef := hM_eq ▸ hpsd y
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a i ↦
      if i.1 ≤ a.1 then h⁻¹ ^ a.1 * (-1 : ℝ) ^ (a.1 - i.1) * (a.1.choose i.1 : ℝ) else 0
    have hA_eq : A h = D * M * Dᴴ := by
      ext r s
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, conj_fwdDiff_matrix_apply]
      rfl
    rw [hA_eq]
    exact hM_psd.mul_mul_conjTranspose_same D
  have htend_entry (r s : Fin k) :
      Tendsto (fun h : ℝ ↦ A h r s) (𝓝[>] (0 : ℝ)) (𝓝 (derivHankelMatrix f k x r s)) := by
    have hle : ((r.1 + s.1 : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (by omega)
    exact tendsto_inv_pow_mul_fwdDiff_iter (hf.of_le hle) x
  have htend_quad :
      Tendsto (fun h : ℝ ↦ star v ⬝ᵥ (A h *ᵥ v)) (𝓝[>] (0 : ℝ))
        (𝓝 (star v ⬝ᵥ (derivHankelMatrix f k x *ᵥ v))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
    refine tendsto_finsetSum _ fun r _ ↦ tendsto_const_nhds.mul ?_
    exact tendsto_finsetSum _ fun s _ ↦ (htend_entry r s).mul tendsto_const_nhds
  exact ge_of_tendsto htend_quad
    (eventually_of_mem self_mem_nhdsWithin fun h _ ↦ (hA_psd h).dotProduct_mulVec_nonneg v)

end KarlinNecessary

/-! ### 4. ECT Sampling Determinants and Karlin's Sufficient Condition -/

section KarlinSufficient

private lemma det_sample_ne_zero_of_isECTSystemOn {m : ℕ} {u : Fin m → ℝ → ℝ}
    (hu : IsECTSystemOn u Set.univ) {z : Fin m → ℝ} (hz : StrictMono z) :
    (Matrix.of fun i j : Fin m ↦ u i (z j)).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let Z : Finset ℝ := Finset.univ.image z
  have hZ_card : Z.card = m := by
    rw [Finset.card_image_of_injective _ hz.injective, Finset.card_fin]
  let R : ℝ := 1 + ∑ j : Fin m, |z j|
  have hZ_sub : (Z : Set ℝ) ⊆ Ioo (-R) R := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have habs : |z j| ≤ ∑ l : Fin m, |z l| :=
      Finset.single_le_sum (f := fun l ↦ |z l|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    exact abs_lt.mp (by linarith)
  have hZ_zero : ∀ w ∈ Z, (∑ i : Fin m, c i * u i w) = 0 := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    simpa [Matrix.vecMul, dotProduct] using congrFun hc_mul j
  have hlt := (hu.hasNonvanishingWronskiansOn.mono (subset_univ (Ioo (-R) R))).card_zeros_lt
    hc0 hZ_sub hZ_zero
  omega

private lemma det_vandermonde_pos_of_strictMono {m : ℕ} {z : Fin m → ℝ} (hz : StrictMono z) :
    0 < (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (hz (Finset.mem_Ioi.mp hj))

private lemma tendsto_taylor_remainder_div_pow {f : ℝ → ℝ} {s : ℕ}
    (hf : ContDiff ℝ (s : WithTop ℕ∞) f) (z : ℝ) :
    Tendsto (fun t : ℝ ↦ (f (t * z) - taylorWithinEval f s univ 0 (t * z)) / t ^ s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htay := Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hf.contDiffOn
  rw [nhdsWithin_univ] at htay
  have hmul : Tendsto (fun t : ℝ ↦ t * z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * z) (𝓝[>] (0 : ℝ)) (𝓝 (0 * z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const z
    rwa [zero_mul] at h0
  have hcomp : Tendsto
      (fun t : ℝ ↦ z ^ s * ((f (t * z) - taylorWithinEval f s univ 0 (t * z)) / (t * z - 0) ^ s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (htay.comp hmul)
  refine hcomp.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have ht_pos : 0 < t := ht
  by_cases hz : z = 0
  · subst hz
    simp [taylorWithinEval_self]
  · rw [sub_zero, mul_pow]
    have hts : t ^ s ≠ 0 := pow_ne_zero s ht_pos.ne'
    have hzs : z ^ s ≠ 0 := pow_ne_zero s hz
    field_simp

/-- **ECT sampling determinant positivity**: if `u : Fin m → ℝ → ℝ` is an Extended Complete
Chebyshev system on `ℝ` and `z : Fin m → ℝ` is strictly increasing, then the sampling matrix
`(u i (z j))` has strictly positive determinant. -/
theorem IsECTSystemOn.det_sample_pos {m : ℕ} {u : Fin m → ℝ → ℝ}
    (hu : IsECTSystemOn u Set.univ) {z : Fin m → ℝ} (hz : StrictMono z) :
    0 < (Matrix.of fun i j : Fin m ↦ u i (z j)).det := by
  let M (t : ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ u i (t * z j)
  have hM_ne : ∀ t : ℝ, 0 < t → (M t).det ≠ 0 := fun t ht ↦
    det_sample_ne_zero_of_isECTSystemOn hu (hz.const_mul ht)
  have hu_cd : ∀ i : Fin m, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (u i) := fun i ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ hu.1 i x (mem_univ x)
  have hM_cont : Continuous fun t : ℝ ↦ (M t).det := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    exact (hu_cd i).continuous.comp (continuous_id.mul continuous_const)
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde z
  have hV_pos : 0 < V.det := det_vandermonde_pos_of_strictMono hz
  have hVT_unit : IsUnit Vᵀ.det :=
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hV_pos.ne')
  let B : Matrix (Fin m) (Fin m) ℝ := Vᵀ⁻¹
  have hVB : Vᵀ * B = 1 := Matrix.mul_nonsing_inv Vᵀ hVT_unit
  have hB_pos : 0 < B.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
    exact inv_pos.mpr hV_pos
  let A (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
    M t * B * Matrix.diagonal (fun s : Fin m ↦ (s.1 ! : ℝ) / t ^ s.1)
  have hA_tend (i s : Fin m) :
      Tendsto (fun t : ℝ ↦ A t i s) (𝓝[>] (0 : ℝ)) (𝓝 ((smoothWronskianMatrix u 0)ᵀ i s)) := by
    have hui_s : ContDiff ℝ (s.1 : WithTop ℕ∞) (u i) :=
      (hu_cd i).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt s.isLt))
    have hpoly (t : ℝ) :
        (∑ j : Fin m, taylorWithinEval (u i) s.1 univ 0 (t * z j) * B j s) =
          iteratedDeriv s.1 (u i) 0 * t ^ s.1 / (s.1 ! : ℝ) := by
      have hexp (j : Fin m) :
          taylorWithinEval (u i) s.1 univ 0 (t * z j) =
            ∑ r ∈ Finset.range (s.1 + 1),
              ((r ! : ℝ)⁻¹ * iteratedDeriv r (u i) 0 * t ^ r) * (z j) ^ r := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [iteratedDerivWithin_univ, sub_zero, mul_pow, smul_eq_mul]
        ring
      simp_rw [hexp, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hrow (r : ℕ) (hr : r ∈ Finset.range (s.1 + 1)) :
          (∑ j : Fin m, (z j) ^ r * B j s) = if r = s.1 then 1 else 0 := by
        let r' : Fin m := ⟨r, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) s.isLt⟩
        have h1 := congrFun (congrFun hVB r') s
        simpa [Matrix.mul_apply, V, Matrix.vandermonde_apply, Matrix.one_apply, Fin.ext_iff, r']
          using h1
      have hterm :
          (∑ r ∈ Finset.range (s.1 + 1),
              ∑ j : Fin m, ((r ! : ℝ)⁻¹ * iteratedDeriv r (u i) 0 * t ^ r) * (z j) ^ r * B j s) =
            ∑ r ∈ Finset.range (s.1 + 1),
              ((r ! : ℝ)⁻¹ * iteratedDeriv r (u i) 0 * t ^ r) * (if r = s.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hrow r hr]
      rw [hterm]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' (Finset.range (s.1 + 1)) s.1]
      simp [div_eq_inv_mul, mul_comm, mul_left_comm]
    have herr :
        Tendsto (fun t : ℝ ↦
            ∑ j : Fin m, (s.1 ! : ℝ) * B j s *
              ((u i (t * z j) - taylorWithinEval (u i) s.1 univ 0 (t * z j)) / t ^ s.1))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦
        (tendsto_const_nhds.mul (tendsto_taylor_remainder_div_pow hui_s (z j)))
    have hlim :
        Tendsto (fun t : ℝ ↦
            iteratedDeriv s.1 (u i) 0 +
              ∑ j : Fin m, (s.1 ! : ℝ) * B j s *
                ((u i (t * z j) - taylorWithinEval (u i) s.1 univ 0 (t * z j)) / t ^ s.1))
          (𝓝[>] (0 : ℝ)) (𝓝 ((smoothWronskianMatrix u 0)ᵀ i s)) := by
      simpa [smoothWronskianMatrix_apply] using tendsto_const_nhds.add herr
    refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    have hts : t ^ s.1 ≠ 0 := pow_ne_zero s.1 ht_pos.ne'
    have hfac : (s.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s.1)
    have hsplit :
        (∑ j : Fin m, u i (t * z j) * B j s) =
          (∑ j : Fin m, taylorWithinEval (u i) s.1 univ 0 (t * z j) * B j s) +
            ∑ j : Fin m, (u i (t * z j) - taylorWithinEval (u i) s.1 univ 0 (t * z j)) * B j s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hA_apply : A t i s = (∑ j : Fin m, u i (t * z j) * B j s) * ((s.1 ! : ℝ) / t ^ s.1) := by
      dsimp only [A]
      rw [Matrix.mul_diagonal]
      simp [Matrix.mul_apply, M]
    dsimp only
    rw [hA_apply, hsplit, hpoly, add_mul, Finset.sum_mul]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hA_det_tend :
      Tendsto (fun t : ℝ ↦ (A t).det) (𝓝[>] (0 : ℝ)) (𝓝 (smoothWronskian u 0)) := by
    have hmat : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (smoothWronskianMatrix u 0)ᵀ) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun s ↦ hA_tend i s
    have hdet : Tendsto (fun t : ℝ ↦ (A t).det) (𝓝[>] (0 : ℝ))
        (𝓝 (smoothWronskianMatrix u 0)ᵀ.det) :=
      (continuous_id.matrix_det.tendsto _).comp hmat
    rwa [Matrix.det_transpose, ← smoothWronskian_def] at hdet
  have hW_pos : 0 < smoothWronskian u 0 := by
    simpa using hu.2 m le_rfl 0 (mem_univ 0)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (A t).det :=
    hA_det_tend.eventually (lt_mem_nhds hW_pos)
  obtain ⟨t₀, hAt₀_pos, ht₀_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
  have hAt₀_det :
      (A t₀).det = (M t₀).det * B.det * ∏ s : Fin m, ((s.1 ! : ℝ) / t₀ ^ s.1) := by
    simp only [A, Matrix.det_mul, Matrix.det_diagonal]
  have hdiag_pos : 0 < ∏ s : Fin m, ((s.1 ! : ℝ) / t₀ ^ s.1) :=
    Finset.prod_pos fun s _ ↦ div_pos (Nat.cast_pos.mpr (Nat.factorial_pos s.1)) (pow_pos ht₀_pos _)
  have hMt₀_pos : 0 < (M t₀).det := by
    rw [hAt₀_det] at hAt₀_pos
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hAt₀_pos hdiag_pos.le) hB_pos.le
  have hM1_pos : 0 < (M 1).det := by
    by_contra hle
    push Not at hle
    have hM1_neg : (M 1).det < 0 := lt_of_le_of_ne hle (hM_ne 1 zero_lt_one)
    have h0_mem : (0 : ℝ) ∈ uIcc ((M t₀).det) ((M 1).det) := by
      rw [uIcc_of_ge (hM1_neg.le.trans hMt₀_pos.le)]
      exact ⟨hM1_neg.le, hMt₀_pos.le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_uIcc hM_cont.continuousOn h0_mem
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (lt_min ht₀_pos zero_lt_one) ht₁_mem.1
    exact hM_ne t₁ ht₁_pos ht₁_zero
  simpa [M] using hM1_pos

/-- **Strict total positivity of the additive kernel** (Karlin's sufficient condition): if `1 ≤ k`,
`f : ℝ → ℝ` is `C^(2k - 2)` on `ℝ`, and `derivHankelMatrix f k x` is positive definite at every
`x : ℝ`, then for every `m ≤ k` and all strictly increasing `x, y : Fin m → ℝ`,
`0 < (Matrix.of fun i j ↦ f (x i + y j)).det`. -/
theorem det_add_pos_of_derivHankelMatrix_posDef {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * k - 2 : ℕ) f)
    (hpd : ∀ x : ℝ, (derivHankelMatrix f k x).PosDef)
    {m : ℕ} (hm : m ≤ k) {x y : Fin m → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Matrix.of fun i j : Fin m ↦ f (x i + y j)).det := by
  have hstep1 : ∀ (r : ℕ), r ≤ k → ∀ (z : Fin r → ℝ), StrictMono z →
      0 < (Matrix.of fun i j : Fin r ↦ iteratedDeriv i.1 f (z j)).det := by
    intro r hr z hz
    let g : Fin r → ℝ → ℝ := fun i ↦ iteratedDeriv i.1 f
    have hg_ect : IsECTSystemOn g Set.univ := by
      refine ⟨fun i t _ ↦ ?_, fun p hp t _ ↦ ?_⟩
      · have hle : ((i.1 + (r - 1) : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
          Nat.cast_le.mpr (by omega)
        exact (contDiff_iteratedDeriv_of_add (hf.of_le hle)).contDiffAt
      · have hmat :
            smoothWronskianMatrix (fun i : Fin p ↦ g ⟨i.1, lt_of_lt_of_le i.2 hp⟩) t =
              derivHankelMatrix f p t := by
          ext a b
          simp only [smoothWronskianMatrix_apply, derivHankelMatrix_apply, g]
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply]
        rw [smoothWronskian_def, hmat, ← derivHankelMatrix_leadingPrincipalSubmatrix (hp.trans hr)]
        exact (hpd t).leadingPrincipalMinor_pos (hp.trans hr)
    exact hg_ect.det_sample_pos hz
  let u : Fin m → ℝ → ℝ := fun j t ↦ f (t + y j)
  have hu_ect : IsECTSystemOn u Set.univ := by
    refine ⟨fun j t _ ↦ ?_, fun p hp t _ ↦ ?_⟩
    · have hle : ((m - 1 : ℕ) : WithTop ℕ∞) ≤ ((2 * k - 2 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      exact ((hf.of_le hle).comp (contDiff_id.add contDiff_const)).contDiffAt
    · have hmat :
          smoothWronskianMatrix (fun j : Fin p ↦ u ⟨j.1, lt_of_lt_of_le j.2 hp⟩) t =
            Matrix.of fun i j : Fin p ↦
              iteratedDeriv i.1 f (t + y ⟨j.1, lt_of_lt_of_le j.2 hp⟩) := by
        ext i j
        simp only [smoothWronskianMatrix_apply, Matrix.of_apply, u]
        exact congrFun (iteratedDeriv_comp_add_const i.1 f (y ⟨j.1, lt_of_lt_of_le j.2 hp⟩)) t
      rw [smoothWronskian_def, hmat]
      have hz_mono : StrictMono (fun j : Fin p ↦ t + y ⟨j.1, lt_of_lt_of_le j.2 hp⟩) :=
        fun a b hab ↦ by
          have hlt : (⟨a.1, lt_of_lt_of_le a.2 hp⟩ : Fin m) < ⟨b.1, lt_of_lt_of_le b.2 hp⟩ := hab
          linarith [hy hlt]
      exact hstep1 p (hp.trans hm) _ hz_mono
  have hdet := hu_ect.det_sample_pos hx
  have htr :
      (Matrix.of fun i j : Fin m ↦ u i (x j))ᵀ = Matrix.of fun i j : Fin m ↦ f (x i + y j) := by
    ext i j
    simp [u]
  rw [← htr, Matrix.det_transpose]
  exact hdet

/-- **Karlin's derivative Hankel sufficient condition**: if `1 ≤ k`, `f : ℝ → ℝ` is `C^(2k - 2)` on
`ℝ`, and `derivHankelMatrix f k x` is positive definite at every `x : ℝ`, then `f` is `k`-positive
definite. -/
theorem isKPosDefFn_of_derivHankelMatrix_posDef {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * k - 2 : ℕ) f)
    (hpd : ∀ x : ℝ, (derivHankelMatrix f k x).PosDef) :
    IsKPosDefFn k f := by
  rw [isKPosDefFn_iff_strictMono]
  intro x hx
  have hherm : (Matrix.of fun i j : Fin k ↦ f (x i + x j)).IsHermitian := by
    ext i j
    simp [add_comm]
  rw [hherm.posDef_iff_leadingPrincipalMinor_pos]
  intro p hp
  have hx' : StrictMono (x ∘ Fin.castLE hp) := fun _ _ hab ↦ hx hab
  have hsub : (Matrix.of fun i j : Fin k ↦ f (x i + x j)).leadingPrincipalSubmatrix hp =
      Matrix.of fun i j : Fin p ↦ f ((x ∘ Fin.castLE hp) i + (x ∘ Fin.castLE hp) j) := rfl
  rw [Matrix.leadingPrincipalMinor_def, hsub]
  exact det_add_pos_of_derivHankelMatrix_posDef hk hf hpd hp hx' hx'

end KarlinSufficient

/-! ### 5. Concrete Witnesses and Hierarchy Separations -/

section Witnesses

/-- Every single exponential `x ↦ Real.exp (a * x)` is `k`-positive semidefinite for all `k`. -/
theorem isKPosSemidefFn_exp_mul (k : ℕ) (a : ℝ) :
    IsKPosSemidefFn k (fun x ↦ Real.exp (a * x)) := fun x ↦ by
  let u : Fin k → ℝ := fun i ↦ Real.exp (a * x i)
  have hmat : (Matrix.of fun i j ↦ Real.exp (a * (x i + x j))) = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply, u, mul_add, Real.exp_add]
  rw [hmat]
  simpa using Matrix.posSemidef_vecMulVec_self_star u

/-- Every single exponential `x ↦ Real.exp (a * x)` is `1`-positive definite. -/
theorem isKPosDefFn_one_exp_mul (a : ℝ) :
    IsKPosDefFn 1 (fun x ↦ Real.exp (a * x)) := fun x _ ↦ by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [add_comm], fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  rw [show star v ⬝ᵥ (Matrix.of fun i j : Fin 1 ↦ Real.exp (a * (x i + x j))) *ᵥ v =
      Real.exp (a * (x 0 + x 0)) * (v 0) ^ 2 by
    simp [dotProduct, Matrix.mulVec]; ring]
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hv0)

/-- No single exponential `x ↦ Real.exp (a * x)` is `2`-positive definite (its sampling matrices
have rank `1`). -/
theorem not_isKPosDefFn_two_exp_mul (a : ℝ) :
    ¬ IsKPosDefFn 2 (fun x ↦ Real.exp (a * x)) := by
  intro h
  have hdet := (h ![0, 1] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)).det_pos
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add,
    mul_zero, Real.exp_zero, one_mul, ← Real.exp_add] at hdet
  have hring : a * (1 + 1) = a * 1 + a * 1 := by ring
  linarith [congrArg Real.exp hring]

private lemma dotProduct_mulVec_sum_vecMulVec {m n : ℕ} (w : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (Matrix.of fun i j ↦ ∑ r : Fin m, w r * (U r i * U r j)) *ᵥ v =
      ∑ r : Fin m, w r * (U *ᵥ v) r ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply]
  symm
  calc
    (∑ r : Fin m, w r * (∑ i : Fin n, U r i * v i) ^ 2)
      = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, v i * (w r * (U r i * U r j) * v j) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n, v i * (w r * (U r i * U r j) * v j) :=
        Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, v i * (w r * (U r i * U r j) * v j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, v i * ∑ j : Fin n, (∑ r : Fin m, w r * (U r i * U r j)) * v j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]

/-- The `k × k` derivative Hankel matrix of a sum of `k` exponentials with distinct exponents
`a : Fin k → ℝ` is positive definite at every `x : ℝ`. -/
theorem derivHankelMatrix_sum_exp_mul_posDef {k : ℕ} {a : Fin k → ℝ} (ha : Function.Injective a)
    (x : ℝ) :
    (derivHankelMatrix (fun t ↦ ∑ r : Fin k, Real.exp (a r * t)) k x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨derivHankelMatrix_isHermitian _ k x, fun v hv ↦ ?_⟩
  have hcd : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      ContDiffAt ℝ (2 * k - 2 : ℕ) (fun t ↦ Real.exp (a r * t)) x := fun r _ ↦
    ((contDiffAt_const (c := a r)).mul contDiffAt_id).exp
  have hmat :
      derivHankelMatrix (fun t ↦ ∑ r : Fin k, Real.exp (a r * t)) k x =
        Matrix.of fun i j ↦ ∑ r : Fin k,
          Real.exp (a r * x) * (Matrix.vandermonde a r i * Matrix.vandermonde a r j) := by
    rw [derivHankelMatrix_sum _ hcd]
    ext i j
    simp [derivHankelMatrix_exp_mul, Matrix.vandermonde_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  rw [hmat, dotProduct_mulVec_sum_vecMulVec]
  have hv_ne : Matrix.vandermonde a *ᵥ v ≠ 0 := fun h0 ↦
    hv (Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha) h0)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k, (Matrix.vandermonde a *ᵥ v) r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  refine lt_of_lt_of_le (mul_pos (Real.exp_pos (a r₀ * x)) (sq_pos_of_ne_zero hr₀)) ?_
  exact Finset.single_le_sum (f := fun r ↦ Real.exp (a r * x) * (Matrix.vandermonde a *ᵥ v) r ^ 2)
    (fun r _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ r₀)

/-- Any sum of `k` exponentials with distinct exponents `a : Fin k → ℝ` is `k`-positive definite
(via Karlin's derivative Hankel criterion). -/
theorem isKPosDefFn_sum_exp_mul {k : ℕ} {a : Fin k → ℝ} (ha : Function.Injective a) :
    IsKPosDefFn k (fun t ↦ ∑ r : Fin k, Real.exp (a r * t)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isKPosDefFn_zero _
  · have hf : ContDiff ℝ (2 * k - 2 : ℕ) (fun t ↦ ∑ r : Fin k, Real.exp (a r * t)) :=
      ContDiff.sum fun r _ ↦ (contDiff_const.mul contDiff_id).exp
    exact isKPosDefFn_of_derivHankelMatrix_posDef hk hf (derivHankelMatrix_sum_exp_mul_posDef ha)

/-- No sum of `k` exponentials is `(k + 1)`-positive definite (strict separation of `IsKPosDefFn k`
from `IsKPosDefFn (k + 1)` for every `k : ℕ`). -/
theorem not_isKPosDefFn_succ_sum_exp_mul {k : ℕ} (a : Fin k → ℝ) :
    ¬ IsKPosDefFn (k + 1) (fun t ↦ ∑ r : Fin k, Real.exp (a r * t)) := by
  intro h
  let x : Fin (k + 1) → ℝ := fun i ↦ (i.1 : ℝ)
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hpd := h x hx
  let U : Matrix (Fin k) (Fin (k + 1)) ℝ := Matrix.of fun r i ↦ Real.exp (a r * x i)
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin (k + 1) → ℝ) := by simp
  have hnot_inj : ¬ Function.Injective U.mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  simp only [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v₁, v₂, hv_eq, hv_neq⟩ := hnot_inj
  let v : Fin (k + 1) → ℝ := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hv_neq
  have hUv : U *ᵥ v = 0 := by
    have : U.mulVecLin v = 0 := by rw [map_sub, hv_eq, sub_self]
    simpa [Matrix.mulVecLin_apply] using this
  have hv_pos := hpd.dotProduct_mulVec_pos hv_ne
  have hmat :
      (Matrix.of fun i j : Fin (k + 1) ↦ ∑ r : Fin k, Real.exp (a r * (x i + x j))) =
        Matrix.of fun i j ↦ ∑ r : Fin k, (1 : ℝ) * (U r i * U r j) := by
    ext i j
    simp only [Matrix.of_apply, one_mul, U, mul_add, Real.exp_add]
  rw [hmat, dotProduct_mulVec_sum_vecMulVec] at hv_pos
  simp [hUv] at hv_pos

/-- The Gaussian kernel `x ↦ Real.exp (x ^ 2 / 2)` is `k`-positive definite for every `k : ℕ`. -/
theorem isKPosDefFn_exp_sq_div_two (k : ℕ) :
    IsKPosDefFn k (fun x ↦ Real.exp (x ^ 2 / 2)) := by
  rw [isKPosDefFn_iff_strictMono]
  intro x hx
  let K : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ Real.exp (x i * x j)
  have hK_herm : K.IsHermitian := by
    ext i j
    simp [K, mul_comm]
  have hK_pd : K.PosDef := by
    rw [hK_herm.posDef_iff_leadingPrincipalMinor_pos]
    intro p hp
    have hx' : StrictMono (x ∘ Fin.castLE hp) := fun _ _ hab ↦ hx hab
    have hect := isECTSystemOn_exp hx' Set.univ
    have hsub : K.leadingPrincipalSubmatrix hp =
        Matrix.of fun i j : Fin p ↦ Real.exp ((x ∘ Fin.castLE hp) i * (x ∘ Fin.castLE hp) j) := rfl
    rw [Matrix.leadingPrincipalMinor_def, hsub]
    exact hect.det_sample_pos hx'
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ Real.exp (x i ^ 2 / 2)
  have hD_inj : Function.Injective D.mulVec := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    simp only [D, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (Real.exp_pos _).ne' hi
  have hmat : (Matrix.of fun i j : Fin k ↦ Real.exp ((x i + x j) ^ 2 / 2)) = Dᴴ * K * D := by
    ext i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [D, K]
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, ← Real.exp_add]
    congr 1
    ring
  rw [hmat]
  exact hK_pd.conjTranspose_mul_mul_same hD_inj

/-- The constant function `-1` is not `1`-positive semidefinite. -/
theorem not_isKPosSemidefFn_one_neg_one : ¬ IsKPosSemidefFn 1 (fun _ ↦ (-1 : ℝ)) := by
  intro h
  have h0 := (h (fun _ ↦ 0)).dotProduct_mulVec_nonneg (fun _ ↦ 1)
  simp [dotProduct, Matrix.mulVec] at h0
  linarith

end Witnesses

end Real
