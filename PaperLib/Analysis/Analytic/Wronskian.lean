module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wronskian Determinants, Sylvester Reduction, and Bôcher's Analytic Criterion

This module develops the Wronskian matrix and Wronskian determinant of finite families of
one-variable functions over normed fields, establishes their algebraic and regularity properties
together with the Leibniz lower-triangular factorization and Sylvester's multiplicative reduction,
proves Bôcher's analytic Wronskian linear-independence criterion and compact zero-set finiteness
over `ℝ` and `ℂ` (`[RCLike 𝕜]`), and records both the monomial family witness and Peano's `C²`
counterexample showing sharpness of analyticity.

## Main declarations

* `Wronskian.matrix`, `Wronskian.det`: the `n × n` Wronskian matrix `(Dⁱ φⱼ(x))_{0 ≤ i, j < n}`
  and its determinant over a nontrivially normed field `𝕜`.
* `Wronskian.det_zero`, `Wronskian.det_one`, `Wronskian.det_two`, `Wronskian.det_comp_perm`,
  `Wronskian.det_comp_perm_eq_zero_iff`: low-order evaluations and signed column-permutation
  equivariance.
* `Wronskian.mulVec_matrix_eq_zero`, `Wronskian.det_eq_zero_of_sum_smul_eventuallyEq_zero`,
  `Wronskian.det_eq_zero_of_not_linearIndependent`, `Wronskian.linearIndependent_of_det_ne_zero`:
  vanishing of the Wronskian on `C^{n-1}` linearly dependent families and the contrapositive
  linear-independence criterion.
* `Wronskian.continuousOn_det`, `Wronskian.contDiffOn_det`, `Wronskian.det_analyticOnNhd`,
  `Wronskian.det_analyticOnNhd_of_isOpen`: `C⁰`, `Cᵏ`, and analytic regularity of the Wronskian.
* `Wronskian.leibnizMatrix`, `Wronskian.matrix_mul_left`, `Wronskian.det_mul_left`,
  `Wronskian.det_cons_one`, `Wronskian.det_cons_mul`: lower-triangular Leibniz factorization,
  multiplicative scaling `W(g φ)(x) = g(x)ⁿ W(φ)(x)`, constant-head reduction
  `W(1, ψ)(x) = W(ψ')(x)`, and Sylvester's reduction `W(g, g ψ)(x) = g(x)^{n+1} W(ψ')(x)`.
* `AnalyticOnNhd.exists_wronskian_ne_zero_of_linearIndependent`,
  `AnalyticOnNhd.linearIndependent_iff_exists_wronskian_ne_zero`,
  `AnalyticOnNhd.finite_wronskian_eq_zero_of_isCompact`: Bôcher's analytic Wronskian criterion on
  connected open sets over `[RCLike 𝕜]` and finiteness of Wronskian zeros on compact subsets.
* `Wronskian.det_monomial`, `Wronskian.det_monomial_pos`, `Wronskian.peanoPair`,
  `Wronskian.peanoPair_sharpness`: constant factorial Wronskian of monomials and Peano's `C²`
  linearly independent pair `(x³, |x| x²)` with identically zero Wronskian on `ℝ`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Wronskian

/-! ### Wronskian matrix, determinant, and algebraic properties -/

section Basic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `n × n` Wronskian matrix of a tuple `φ : Fin n → 𝕜 → 𝕜` at `x : 𝕜`, whose `(i, j)` entry
is the `i`-th iterated derivative `iteratedDeriv i (φ j) x`. -/
noncomputable def matrix {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (x : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (φ j) x

theorem matrix_def {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (x : 𝕜) :
    matrix φ x = Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (φ j) x := by
  rfl

@[simp, grind =]
theorem matrix_apply {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (x : 𝕜) (i j : Fin n) :
    matrix φ x i j = iteratedDeriv (i : ℕ) (φ j) x := by
  rfl

/-- The Wronskian matrix at `x` depends only on the germs of `φ j` at `x`. -/
theorem matrix_congr_nhds {n : ℕ} {φ₁ φ₂ : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (h : ∀ j, φ₁ j =ᶠ[𝓝 x] φ₂ j) : matrix φ₁ x = matrix φ₂ x := by
  ext i j
  simp only [matrix_apply]
  exact (h j).iteratedDeriv_eq (i : ℕ)

/-- If two function tuples agree on an open set `U`, their Wronskian matrices agree at every
point of `U`. -/
theorem matrix_congr_of_isOpen {n : ℕ} {φ₁ φ₂ : Fin n → 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (h : ∀ j, Set.EqOn (φ₁ j) (φ₂ j) U) {x : 𝕜} (hx : x ∈ U) :
    matrix φ₁ x = matrix φ₂ x :=
  matrix_congr_nhds fun j ↦ Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (h j)

/-- The Wronskian determinant `det (matrix φ x)` of `φ : Fin n → 𝕜 → 𝕜` at `x : 𝕜`. -/
noncomputable def det {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (matrix φ x).det

theorem det_def {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (x : 𝕜) : det φ x = (matrix φ x).det := by
  rfl

/-- The Wronskian determinant at `x` depends only on the germs of `φ j` at `x`. -/
theorem det_congr_nhds {n : ℕ} {φ₁ φ₂ : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (h : ∀ j, φ₁ j =ᶠ[𝓝 x] φ₂ j) : det φ₁ x = det φ₂ x := by
  rw [det_def, det_def, matrix_congr_nhds h]

/-- If two function tuples agree on an open set `U`, their Wronskian determinants agree at every
point of `U`. -/
theorem det_congr_of_isOpen {n : ℕ} {φ₁ φ₂ : Fin n → 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (h : ∀ j, Set.EqOn (φ₁ j) (φ₂ j) U) {x : 𝕜} (hx : x ∈ U) :
    det φ₁ x = det φ₂ x := by
  rw [det_def, det_def, matrix_congr_of_isOpen hU h hx]

@[simp, grind =]
theorem det_zero (φ : Fin 0 → 𝕜 → 𝕜) (x : 𝕜) : det φ x = 1 := by
  simp [det_def]

@[simp, grind =]
theorem det_one (φ : Fin 1 → 𝕜 → 𝕜) (x : 𝕜) : det φ x = φ 0 x := by
  simp [det_def]

/-- Explicit formula for the Wronskian of two functions:
`W(φ₀, φ₁)(x) = φ₀(x) φ₁'(x) - φ₀'(x) φ₁(x)`. -/
theorem det_two (φ : Fin 2 → 𝕜 → 𝕜) (x : 𝕜) :
    det φ x = φ 0 x * deriv (φ 1) x - deriv (φ 0) x * φ 1 x := by
  rw [det_def, Matrix.det_fin_two]
  simp [mul_comm]

/-- Permuting the tuple `φ` by `σ : Equiv.Perm (Fin n)` permutes the columns of `matrix φ x`. -/
theorem matrix_comp_perm {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (σ : Equiv.Perm (Fin n)) (x : 𝕜) :
    matrix (φ ∘ σ) x = (matrix φ x).submatrix id σ := by
  ext i j
  rfl

/-- Permuting the tuple `φ` by `σ : Equiv.Perm (Fin n)` multiplies the Wronskian determinant by
the sign of `σ`. -/
theorem det_comp_perm {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (σ : Equiv.Perm (Fin n)) (x : 𝕜) :
    det (φ ∘ σ) x = Equiv.Perm.sign σ * det φ x := by
  rw [det_def, matrix_comp_perm, Matrix.det_permute', det_def]

/-- Vanishing of the Wronskian determinant is invariant under permutations of the tuple `φ`. -/
@[simp, grind =]
theorem det_comp_perm_eq_zero_iff {n : ℕ} (φ : Fin n → 𝕜 → 𝕜) (σ : Equiv.Perm (Fin n)) (x : 𝕜) :
    det (φ ∘ σ) x = 0 ↔ det φ x = 0 := by
  rw [det_comp_perm, mul_eq_zero]
  have hunit : IsUnit ((Equiv.Perm.sign σ : ℤ) : 𝕜) :=
    (Int.castRingHom 𝕜).isUnit_map (Equiv.Perm.sign σ).isUnit
  exact or_iff_right hunit.ne_zero

private lemma iteratedDeriv_finset_sum_smul {ι : Type*} (s : Finset ι) (k : ℕ) (c : ι → 𝕜)
    (f : ι → 𝕜 → 𝕜) {x : 𝕜} (hf : ∀ j ∈ s, ContDiffAt 𝕜 k (f j) x) :
    iteratedDeriv k (fun y ↦ ∑ j ∈ s, c j • f j y) x =
      ∑ j ∈ s, c j • iteratedDeriv k (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha IH =>
    have hfa : ContDiffAt 𝕜 k (fun y ↦ c a • f a y) x :=
      (hf a (Finset.mem_insert_self a s)).const_smul (c a)
    have hfs : ContDiffAt 𝕜 k (fun y ↦ ∑ j ∈ s, c j • f j y) x :=
      ContDiffAt.sum fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).const_smul (c j)
    have hcongr : (fun y ↦ ∑ j ∈ insert a s, c j • f j y) =
        fun y ↦ c a • f a y + ∑ j ∈ s, c j • f j y := by
      ext y
      exact Finset.sum_insert ha
    rw [hcongr, iteratedDeriv_fun_add hfa hfs, iteratedDeriv_fun_const_smul_field,
      IH (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

/-- If each `φ j` is `C^{n-1}` at `x` and `∑ j, c j • φ j` vanishes in a neighborhood of `x`,
then `c` lies in the kernel of `matrix φ x`. -/
theorem mulVec_matrix_eq_zero {n : ℕ} {φ : Fin n → 𝕜 → 𝕜} {c : Fin n → 𝕜} {x : 𝕜}
    (hφ : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (φ j) x)
    (hsum : (fun y ↦ ∑ j, c j • φ j y) =ᶠ[𝓝 x] 0) :
    matrix φ x *ᵥ c = 0 := by
  ext i
  have hi : ((i : ℕ) : ℕ∞ω) ≤ (n - 1 : ℕ) :=
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.isLt)
  have hzero : iteratedDeriv (i : ℕ) (fun y ↦ ∑ j, c j • φ j y) x = 0 := by
    rw [hsum.iteratedDeriv_eq (i : ℕ)]
    simp [Pi.zero_def]
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ j : Fin n, matrix φ x i j * c j
        = ∑ j : Fin n, c j • iteratedDeriv (i : ℕ) (φ j) x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [matrix_apply, smul_eq_mul, mul_comm]
    _ = iteratedDeriv (i : ℕ) (fun y ↦ ∑ j, c j • φ j y) x :=
          (iteratedDeriv_finset_sum_smul Finset.univ (i : ℕ) c φ
            fun j _ ↦ (hφ j).of_le hi).symm
    _ = 0 := hzero

/-- If each `φ j` is `C^{n-1}` at `x` and a nontrivial linear combination `∑ j, c j • φ j`
(`c ≠ 0`) vanishes in a neighborhood of `x`, then `det φ x = 0`. -/
theorem det_eq_zero_of_sum_smul_eventuallyEq_zero {n : ℕ} {φ : Fin n → 𝕜 → 𝕜} {c : Fin n → 𝕜}
    {x : 𝕜} (hφ : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (φ j) x) (hc : c ≠ 0)
    (hsum : (fun y ↦ ∑ j, c j • φ j y) =ᶠ[𝓝 x] 0) :
    det φ x = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, mulVec_matrix_eq_zero hφ hsum⟩

/-- If `U` is open, each `φ j` is `C^{n-1}` on `U`, and the restrictions `(φ j)|_U` are linearly
dependent over `𝕜`, then `det φ x = 0` for every `x ∈ U`. -/
theorem det_eq_zero_of_not_linearIndependent {n : ℕ} {U : Set 𝕜} (hU : IsOpen U)
    {φ : Fin n → 𝕜 → 𝕜} (hφ : ∀ j, ContDiffOn 𝕜 (n - 1 : ℕ) (φ j) U)
    (hdep : ¬ LinearIndependent 𝕜 (fun j ↦ Set.domRestrict U (φ j))) {x : 𝕜} (hx : x ∈ U) :
    det φ x = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hdep
  have hc_ne : c ≠ 0 := fun h ↦ hcj₀ (by simp [h])
  have hsum : (fun y ↦ ∑ j, c j • φ j y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa [Set.domRestrict] using congr_fun hc_sum ⟨y, hy⟩
  exact det_eq_zero_of_sum_smul_eventuallyEq_zero
    (fun j ↦ (hφ j).contDiffAt (hU.mem_nhds hx)) hc_ne hsum

/-- Nonvanishing of the Wronskian determinant at a single point `x` of an open set `U` implies
linear independence of `(φ j)|_U` over `𝕜` whenever each `φ j` is `C^{n-1}` on `U`. -/
theorem linearIndependent_of_det_ne_zero {n : ℕ} {U : Set 𝕜} (hU : IsOpen U)
    {φ : Fin n → 𝕜 → 𝕜} (hφ : ∀ j, ContDiffOn 𝕜 (n - 1 : ℕ) (φ j) U) {x : 𝕜} (hx : x ∈ U)
    (hdet : det φ x ≠ 0) :
    LinearIndependent 𝕜 (fun j ↦ Set.domRestrict U (φ j)) := by
  by_contra hdep
  exact hdet (det_eq_zero_of_not_linearIndependent hU hφ hdep hx)

/-! ### Regularity of the Wronskian determinant -/

private lemma contDiffOn_iteratedDeriv_of_isOpen {U : Set 𝕜} (hU : IsOpen U) :
    ∀ (r : ℕ) {k m : ℕ∞ω} {f : 𝕜 → 𝕜},
      k + r ≤ m → ContDiffOn 𝕜 m f U → ContDiffOn 𝕜 k (iteratedDeriv r f) U
  | 0, k, m, f, hkm, hf => by
    rw [iteratedDeriv_zero]
    exact hf.of_le (by simpa using hkm)
  | r + 1, k, m, f, hkm, hf => by
    rw [iteratedDeriv_succ']
    have hderiv : ContDiffOn 𝕜 (k + r) (deriv f) U :=
      hf.deriv_of_isOpen hU (by simpa [add_assoc] using hkm)
    exact contDiffOn_iteratedDeriv_of_isOpen hU r le_rfl hderiv

private lemma analyticOnNhd_iteratedDeriv_of_isOpen {U : Set 𝕜} (hU : IsOpen U) :
    ∀ (r : ℕ) {f : 𝕜 → 𝕜}, AnalyticOnNhd 𝕜 f U → AnalyticOnNhd 𝕜 (iteratedDeriv r f) U
  | 0, f, hf => by
    rw [iteratedDeriv_zero]
    exact hf
  | r + 1, f, hf => by
    rw [iteratedDeriv_succ']
    exact analyticOnNhd_iteratedDeriv_of_isOpen hU r (hf.deriv_of_isOpen hU)

/-- If `U` is open and each `φ j` belongs to `C^m(U)` with `k + (n - 1) ≤ m`, then `det φ`
belongs to `C^k(U)`. -/
theorem contDiffOn_det {n : ℕ} {U : Set 𝕜} (hU : IsOpen U) {k m : ℕ∞ω}
    (hkm : k + (n - 1 : ℕ) ≤ m) {φ : Fin n → 𝕜 → 𝕜} (hφ : ∀ j, ContDiffOn 𝕜 m (φ j) U) :
    ContDiffOn 𝕜 k (det φ) U := by
  have heq : det φ = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) • ∏ i : Fin n, iteratedDeriv (σ i : ℕ) (φ i) x := by
    ext x
    simp [det_def, Matrix.det_apply']
  rw [heq]
  refine ContDiffOn.sum fun σ _ ↦ (?_ : ContDiffOn 𝕜 k _ U).const_smul
    ((Equiv.Perm.sign σ : ℤ) : 𝕜)
  have hprod : ∀ (s : Finset (Fin n)),
      ContDiffOn 𝕜 k (fun x ↦ ∏ i ∈ s, iteratedDeriv (σ i : ℕ) (φ i) x) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha IH =>
      have ha_le : k + ((σ a : ℕ) : ℕ∞ω) ≤ m :=
        (add_le_add_right (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (σ a).isLt)) k).trans hkm
      simpa only [Finset.prod_insert ha] using
        (contDiffOn_iteratedDeriv_of_isOpen hU (σ a : ℕ) ha_le (hφ a)).mul IH
  exact hprod Finset.univ

/-- If `U` is open and each `φ j` is `C^{n-1}` on `U`, then `det φ` is continuous on `U`. -/
theorem continuousOn_det {n : ℕ} {U : Set 𝕜} (hU : IsOpen U) {φ : Fin n → 𝕜 → 𝕜}
    (hφ : ∀ j, ContDiffOn 𝕜 (n - 1 : ℕ) (φ j) U) :
    ContinuousOn (det φ) U :=
  (contDiffOn_det (k := 0) hU (by simp) hφ).continuousOn

/-- Over a nontrivially normed field `𝕜`, if `U` is open and each `φ j` is analytic on `U`,
then `det φ` is analytic on `U`. -/
theorem det_analyticOnNhd_of_isOpen {n : ℕ} {U : Set 𝕜} (hU : IsOpen U) {φ : Fin n → 𝕜 → 𝕜}
    (hφ : ∀ j, AnalyticOnNhd 𝕜 (φ j) U) :
    AnalyticOnNhd 𝕜 (det φ) U := by
  intro x hx
  have heq : det φ = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) • ∏ i : Fin n, iteratedDeriv (σ i : ℕ) (φ i) y := by
    ext y
    simp [det_def, Matrix.det_apply']
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.fun_smul ?_
  have hprod : ∀ (s : Finset (Fin n)),
      AnalyticAt 𝕜 (fun y ↦ ∏ i ∈ s, iteratedDeriv (σ i : ℕ) (φ i) y) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | @insert a s ha IH =>
      simpa only [Finset.prod_insert ha, smul_eq_mul] using
        (analyticOnNhd_iteratedDeriv_of_isOpen hU (σ a : ℕ) (hφ a) x hx).fun_smul IH
  exact hprod Finset.univ

/-- Over a complete nontrivially normed field `𝕜`, if each `φ j` is analytic on a neighborhood of
every point of `U`, then `det φ` is analytic on a neighborhood of every point of `U`. -/
theorem det_analyticOnNhd [CompleteSpace 𝕜] {n : ℕ} {U : Set 𝕜} {φ : Fin n → 𝕜 → 𝕜}
    (hφ : ∀ j, AnalyticOnNhd 𝕜 (φ j) U) :
    AnalyticOnNhd 𝕜 (det φ) U := by
  intro x hx
  have heq : det φ = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : 𝕜) • ∏ i : Fin n, deriv^[σ i] (φ i) y := by
    ext y
    simp [det_def, Matrix.det_apply', iteratedDeriv_eq_iterate]
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.fun_smul ?_
  have hprod : ∀ (s : Finset (Fin n)),
      AnalyticAt 𝕜 (fun y ↦ ∏ i ∈ s, deriv^[σ i] (φ i) y) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | @insert a s ha IH =>
      simpa only [Finset.prod_insert ha, smul_eq_mul] using
        ((hφ a x hx).iterated_deriv (σ a : ℕ)).fun_smul IH
  exact hprod Finset.univ

/-! ### Leibniz product scaling and Sylvester's Wronskian reduction -/

/-- The `n × n` lower-triangular Leibniz matrix of a scalar factor `g : 𝕜 → 𝕜` at `x : 𝕜`, with
entries `L_{i, r} = (i.choose r) * D^{i - r} g(x)` for `r ≤ i` and `0` for `i < r`. -/
noncomputable def leibnizMatrix (n : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun (i r : Fin n) ↦
    if (r : ℕ) ≤ (i : ℕ) then ((i : ℕ).choose (r : ℕ) : 𝕜) * iteratedDeriv ((i : ℕ) - (r : ℕ)) g x
    else 0

theorem leibnizMatrix_def (n : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) :
    leibnizMatrix n g x = Matrix.of fun (i r : Fin n) ↦
      if (r : ℕ) ≤ (i : ℕ) then
        ((i : ℕ).choose (r : ℕ) : 𝕜) * iteratedDeriv ((i : ℕ) - (r : ℕ)) g x
      else 0 := by
  rfl

@[simp, grind =]
theorem leibnizMatrix_apply (n : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) (i r : Fin n) :
    leibnizMatrix n g x i r =
      if (r : ℕ) ≤ (i : ℕ) then
        ((i : ℕ).choose (r : ℕ) : 𝕜) * iteratedDeriv ((i : ℕ) - (r : ℕ)) g x
      else 0 := by
  rfl

/-- The Leibniz matrix `leibnizMatrix n g x` is lower triangular. -/
theorem isLowerTriangular_leibnizMatrix (n : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) :
    (leibnizMatrix n g x).IsLowerTriangular := by
  intro i r hir
  have hlt : (i : ℕ) < (r : ℕ) := hir
  simp [leibnizMatrix_apply, Nat.not_le.mpr hlt]

/-- The determinant of `leibnizMatrix n g x` equals `g x ^ n`. -/
@[simp, grind =]
theorem det_leibnizMatrix (n : ℕ) (g : 𝕜 → 𝕜) (x : 𝕜) :
    (leibnizMatrix n g x).det = g x ^ n := by
  rw [Matrix.det_of_isLowerTriangular (leibnizMatrix n g x)
    (isLowerTriangular_leibnizMatrix n g x)]
  simp

/-- Lower-triangular Leibniz factorization of the Wronskian matrix under left multiplication by a
scalar factor `g`: `matrix (fun j y ↦ g y * φ j y) x = leibnizMatrix n g x * matrix φ x`. -/
theorem matrix_mul_left {n : ℕ} {g : 𝕜 → 𝕜} {φ : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 (n - 1 : ℕ) g x)
    (hφ : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (φ j) x) :
    matrix (fun j y ↦ g y * φ j y) x = leibnizMatrix n g x * matrix φ x := by
  ext i j
  have hi : ((i : ℕ) : ℕ∞ω) ≤ (n - 1 : ℕ) :=
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.isLt)
  have hmul_comm : (fun y ↦ g y * φ j y) = fun y ↦ φ j y * g y := by
    ext y; ring
  rw [matrix_apply, hmul_comm, iteratedDeriv_fun_mul ((hφ j).of_le hi) (hg.of_le hi),
    Matrix.mul_apply]
  let F : ℕ → 𝕜 := fun r ↦
    if r ≤ (i : ℕ) then
      ((i : ℕ).choose r : 𝕜) * iteratedDeriv ((i : ℕ) - r) g x * iteratedDeriv r (φ j) x
    else 0
  have hF_fin : ∑ r : Fin n, leibnizMatrix n g x i r * matrix φ x r j = ∑ r : Fin n, F (r : ℕ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [F, leibnizMatrix_apply, matrix_apply, ite_mul, zero_mul]
  rw [hF_fin, Fin.sum_univ_eq_sum_range F n]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri : r ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [F, hri, ↓reduceIte]
    ring
  · intro r _ hnot
    have hri : ¬ r ≤ (i : ℕ) := fun hle ↦
      hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [F, hri]

/-- Multiplicative scaling of the Wronskian determinant under a common `C^{n-1}` factor `g`:
`W(g φ₀, …, g φ_{n-1})(x) = g(x)ⁿ W(φ₀, …, φ_{n-1})(x)`. -/
theorem det_mul_left {n : ℕ} {g : 𝕜 → 𝕜} {φ : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 (n - 1 : ℕ) g x)
    (hφ : ∀ j, ContDiffAt 𝕜 (n - 1 : ℕ) (φ j) x) :
    det (fun j y ↦ g y * φ j y) x = g x ^ n * det φ x := by
  rw [det_def, matrix_mul_left hg hφ, Matrix.det_mul, det_leibnizMatrix, det_def]

/-- Multiplicative scaling of the Wronskian determinant on an open set `U` where `g` and `φ j` are
`C^{n-1}`. -/
theorem det_mul_left_of_contDiffOn {n : ℕ} {U : Set 𝕜} (hU : IsOpen U) {g : 𝕜 → 𝕜}
    {φ : Fin n → 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 (n - 1 : ℕ) g U)
    (hφ : ∀ j, ContDiffOn 𝕜 (n - 1 : ℕ) (φ j) U) {x : 𝕜} (hx : x ∈ U) :
    det (fun j y ↦ g y * φ j y) x = g x ^ n * det φ x :=
  det_mul_left (hg.contDiffAt (hU.mem_nhds hx)) fun j ↦ (hφ j).contDiffAt (hU.mem_nhds hx)

/-- Prepending the constant function `1` reduces an `(n + 1) × (n + 1)` Wronskian to the `n × n`
Wronskian of the derivatives: `W(1, ψ₀, …, ψ_{n-1})(x) = W(ψ₀', …, ψ_{n-1}')(x)`. -/
@[simp, grind =]
theorem det_cons_one {n : ℕ} (ψ : Fin n → 𝕜 → 𝕜) (x : 𝕜) :
    det (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ) x = det (fun j ↦ deriv (ψ j)) x := by
  rw [det_def, det_def, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hsub : (matrix (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ) x).submatrix
      Fin.succ Fin.succ = matrix (fun j ↦ deriv (ψ j)) x := by
    ext i j
    simp [iteratedDeriv_succ']
  have htail : ∑ k : Fin n, (-1) ^ (k.succ : ℕ) *
      matrix (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ) x k.succ 0 *
      ((matrix (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ) x).submatrix
        k.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [iteratedDeriv_const]
  rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub, htail, add_zero]
  simp

/-- Sylvester's Wronskian reduction: for `Cⁿ` functions `g` and `ψ₀, …, ψ_{n-1}` at `x`,
`W(g, g ψ₀, …, g ψ_{n-1})(x) = g(x)^{n+1} W(ψ₀', …, ψ_{n-1}')(x)`. -/
theorem det_cons_mul {n : ℕ} {g : 𝕜 → 𝕜} {ψ : Fin n → 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 n g x) (hψ : ∀ j, ContDiffAt 𝕜 n (ψ j) x) :
    det (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) g (fun j y ↦ g y * ψ j y)) x =
      g x ^ (n + 1) * det (fun j ↦ deriv (ψ j)) x := by
  have hcongr : Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) g (fun j y ↦ g y * ψ j y) =
      fun (k : Fin (n + 1)) y ↦
        g y * Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ k y := by
    ext k y
    refine Fin.cases ?_ ?_ k <;> simp
  have hcons : ∀ k : Fin (n + 1),
      ContDiffAt 𝕜 ((n + 1) - 1 : ℕ)
        (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (fun _ ↦ 1) ψ k) x := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa using contDiffAt_const (c := (1 : 𝕜))
    · intro j
      simpa using hψ j
  rw [hcongr, det_mul_left (by simpa using hg) hcons, det_cons_one]

/-- Sylvester's Wronskian reduction on an open set `U` where `g` and `ψ j` belong to `Cⁿ(U)`. -/
theorem det_cons_mul_of_contDiffOn {n : ℕ} {U : Set 𝕜} (hU : IsOpen U) {g : 𝕜 → 𝕜}
    {ψ : Fin n → 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 n g U) (hψ : ∀ j, ContDiffOn 𝕜 n (ψ j) U)
    {x : 𝕜} (hx : x ∈ U) :
    det (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) g (fun j y ↦ g y * ψ j y)) x =
      g x ^ (n + 1) * det (fun j ↦ deriv (ψ j)) x :=
  det_cons_mul (hg.contDiffAt (hU.mem_nhds hx)) fun j ↦ (hψ j).contDiffAt (hU.mem_nhds hx)

/-- Monomial Wronskian formula: for every `n : ℕ` and `x : 𝕜`, the Wronskian of the monomial
family `(1, y, y², …, y^{n-1})` equals `∏ j : Fin n, j!`. -/
@[simp]
theorem det_monomial (n : ℕ) (x : 𝕜) :
    det (fun (j : Fin n) (y : 𝕜) ↦ y ^ (j : ℕ)) x = ∏ j : Fin n, ((j : ℕ).factorial : 𝕜) := by
  rw [det_def]
  have hupper : (matrix (fun (j : Fin n) (y : 𝕜) ↦ y ^ (j : ℕ)) x).IsUpperTriangular := by
    intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    simp [matrix_apply, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [matrix_apply, iteratedDeriv_pow, Nat.descFactorial_self]

end Basic

end Wronskian

/-! ### Bôcher's analytic Wronskian criterion and compact zero-set finiteness -/

namespace AnalyticOnNhd

/-- **Bôcher's Analytic Wronskian Criterion**: over `𝕜` (`ℝ` or `ℂ`, modeled via `[RCLike 𝕜]`), if
`U ⊆ 𝕜` is open and connected, each `φ j : 𝕜 → 𝕜` (`j : Fin n`) is analytic on a neighborhood of
`U`, and the restrictions `(φ j)|_U` are linearly independent over `𝕜`, then there exists `x ∈ U`
such that `Wronskian.det φ x ≠ 0`. -/
theorem exists_wronskian_ne_zero_of_linearIndependent {𝕜 : Type*} [RCLike 𝕜] :
    ∀ {n : ℕ} {U : Set 𝕜}, IsOpen U → IsConnected U → {φ : Fin n → 𝕜 → 𝕜} →
      (∀ j, AnalyticOnNhd 𝕜 (φ j) U) →
      LinearIndependent 𝕜 (fun j ↦ Set.domRestrict U (φ j)) →
      ∃ x ∈ U, Wronskian.det φ x ≠ 0
  | 0, U, _, hU_conn, _, _, _ => by
    obtain ⟨x, hx⟩ := hU_conn.nonempty
    exact ⟨x, hx, by simp⟩
  | n + 1, U, hU_open, hU_conn, φ, hφ, hlin => by
    by_contra! hzero
    have hφ0_ne_zero : Set.domRestrict U (φ 0) ≠ 0 := hlin.ne_zero 0
    have hex_ne : ∃ x₁ ∈ U, φ 0 x₁ ≠ 0 := by
      by_contra! hall
      apply hφ0_ne_zero
      ext ⟨y, hy⟩
      exact hall y hy
    obtain ⟨x₁, hx₁U, hx₁_ne⟩ := hex_ne
    have hnhds : U ∩ {y | φ 0 y ≠ 0} ∈ 𝓝 x₁ :=
      Filter.inter_mem (hU_open.mem_nhds hx₁U)
        ((hφ 0 x₁ hx₁U).continuousAt.eventually_ne hx₁_ne)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set V : Set 𝕜 := Metric.ball x₁ δ
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hx₁V : x₁ ∈ V := Metric.mem_ball_self hδ
    have hVU : V ⊆ U := fun y hy ↦ (hball hy).1
    have hφ0_V : ∀ y ∈ V, φ 0 y ≠ 0 := fun y hy ↦ (hball hy).2
    have hV_conn : IsConnected V :=
      (convex_ball x₁ δ).isConnected (Metric.nonempty_ball.mpr hδ)
    let ψ : Fin n → 𝕜 → 𝕜 := fun j y ↦ φ j.succ y / φ 0 y
    have hψ : ∀ j, AnalyticOnNhd 𝕜 (ψ j) V := fun j ↦
      ((hφ j.succ).mono hVU).div ((hφ 0).mono hVU) hφ0_V
    have hψ_deriv : ∀ j, AnalyticOnNhd 𝕜 (deriv (ψ j)) V := fun j ↦ (hψ j).deriv
    have hdet_ψ : ∀ x ∈ V, Wronskian.det (fun j ↦ deriv (ψ j)) x = 0 := by
      intro x hxV
      have heq_on : ∀ k : Fin (n + 1),
          Set.EqOn (φ k)
            (Fin.cons (α := fun _ ↦ 𝕜 → 𝕜) (φ 0) (fun j y ↦ φ 0 y * ψ j y) k) V := by
        intro k y hyV
        refine Fin.cases ?_ ?_ k
        · rfl
        · intro j
          simp only [Fin.cons_succ, ψ]
          exact (mul_div_cancel₀ (φ j.succ y) (hφ0_V y hyV)).symm
      have hdet_eq : Wronskian.det φ x =
          (φ 0 x) ^ (n + 1) * Wronskian.det (fun j ↦ deriv (ψ j)) x := by
        rw [Wronskian.det_congr_of_isOpen hV_open heq_on hxV]
        exact Wronskian.det_cons_mul ((hφ 0 x (hVU hxV)).contDiffAt)
          fun j ↦ (hψ j x hxV).contDiffAt
      have hzero_x : (φ 0 x) ^ (n + 1) * Wronskian.det (fun j ↦ deriv (ψ j)) x = 0 := by
        rw [← hdet_eq]
        exact hzero x (hVU hxV)
      exact (mul_eq_zero.mp hzero_x).resolve_left (pow_ne_zero (n + 1) (hφ0_V x hxV))
    have hdep_deriv : ¬ LinearIndependent 𝕜 (fun j ↦ Set.domRestrict V (deriv (ψ j))) := by
      intro hlin_deriv
      obtain ⟨x, hxV, hne⟩ :=
        exists_wronskian_ne_zero_of_linearIndependent hV_open hV_conn hψ_deriv hlin_deriv
      exact hne (hdet_ψ x hxV)
    rw [Fintype.not_linearIndependent_iff] at hdep_deriv
    obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hdep_deriv
    let Ψ : 𝕜 → 𝕜 := fun y ↦ ∑ j : Fin n, c j * ψ j y
    have hΨ_diffAt : ∀ y ∈ V, DifferentiableAt 𝕜 Ψ y := fun y hyV ↦
      DifferentiableAt.fun_sum fun j _ ↦ ((hψ j y hyV).differentiableAt).const_mul (c j)
    have hΨ_diffOn : DifferentiableOn 𝕜 Ψ V :=
      fun y hyV ↦ (hΨ_diffAt y hyV).differentiableWithinAt
    have hΨ_deriv_zero : V.EqOn (deriv Ψ) 0 := by
      intro y hyV
      have hsum_deriv : deriv Ψ y = ∑ j : Fin n, c j * deriv (ψ j) y := by
        unfold Ψ
        rw [deriv_fun_sum fun j _ ↦ ((hψ j y hyV).differentiableAt).const_mul (c j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact deriv_const_mul (c j) (hψ j y hyV).differentiableAt
      have hy_zero : ∑ j : Fin n, c j * deriv (ψ j) y = 0 := by
        simpa [Set.domRestrict] using congr_fun hc_sum ⟨y, hyV⟩
      rw [Pi.zero_apply, hsum_deriv, hy_zero]
    let a : 𝕜 := Ψ x₁
    have hΨ_const : ∀ y ∈ V, Ψ y = a := fun y hyV ↦
      hV_open.is_const_of_deriv_eq_zero hV_conn.isPreconnected hΨ_diffOn hΨ_deriv_zero hyV hx₁V
    let c' : Fin (n + 1) → 𝕜 := Fin.cons (-a) c
    let F : 𝕜 → 𝕜 := fun y ↦ ∑ k : Fin (n + 1), c' k • φ k y
    have hF_analytic : AnalyticOnNhd 𝕜 F U := fun y hyU ↦
      Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ analyticAt_const.fun_smul (hφ k y hyU)
    have hF_V : ∀ y ∈ V, F y = 0 := by
      intro y hyV
      have hmul_ψ : ∑ j : Fin n, c j * φ j.succ y = φ 0 y * Ψ y := by
        simp only [Ψ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcancel : φ 0 y * ψ j y = φ j.succ y :=
          mul_div_cancel₀ (φ j.succ y) (hφ0_V y hyV)
        calc
          c j * φ j.succ y = c j * (φ 0 y * ψ j y) := by rw [hcancel]
          _ = φ 0 y * (c j * ψ j y) := by ring
      simp only [F, smul_eq_mul, Fin.sum_univ_succ, c', Fin.cons_zero, Fin.cons_succ]
      rw [hmul_ψ, hΨ_const y hyV]
      ring
    have hF_ev : F =ᶠ[𝓝 x₁] 0 :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hx₁V) hF_V
    have hF_U : Set.EqOn F 0 U :=
      hF_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU_conn.isPreconnected hx₁U hF_ev
    have hlin_zero : ∑ k : Fin (n + 1), c' k • Set.domRestrict U (φ k) = 0 := by
      ext ⟨y, hyU⟩
      simpa [F, Set.domRestrict] using hF_U hyU
    have hc'_zero := Fintype.linearIndependent_iff.mp hlin c' hlin_zero j₀.succ
    exact hcj₀ (by simpa [c'] using hc'_zero)

/-- Equivalence form of Bôcher's analytic Wronskian criterion on a connected open set `U`:
analytic functions `φ₀, …, φ_{n-1}` on `U` are linearly independent on `U` over `𝕜` (`ℝ` or `ℂ`)
if and only if their Wronskian determinant is nonzero at some point of `U`. -/
theorem linearIndependent_iff_exists_wronskian_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {U : Set 𝕜} (hU_open : IsOpen U) (hU_conn : IsConnected U) {φ : Fin n → 𝕜 → 𝕜}
    (hφ : ∀ j, AnalyticOnNhd 𝕜 (φ j) U) :
    LinearIndependent 𝕜 (fun j ↦ Set.domRestrict U (φ j)) ↔
      ∃ x ∈ U, Wronskian.det φ x ≠ 0 := by
  refine ⟨exists_wronskian_ne_zero_of_linearIndependent hU_open hU_conn hφ, ?_⟩
  rintro ⟨x, hxU, hdet⟩
  exact Wronskian.linearIndependent_of_det_ne_zero hU_open
    (fun j ↦ (hφ j).contDiffOn hU_open.uniqueDiffOn) hxU hdet

/-- On a connected open set `U` over `𝕜` (`ℝ` or `ℂ`), the Wronskian determinant of a linearly
independent analytic family `φ : Fin n → 𝕜 → 𝕜` vanishes at only finitely many points in any
compact subset `K ⊆ U`. -/
theorem finite_wronskian_eq_zero_of_isCompact {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {U K : Set 𝕜}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    {φ : Fin n → 𝕜 → 𝕜} (hφ : ∀ j, AnalyticOnNhd 𝕜 (φ j) U)
    (hlin : LinearIndependent 𝕜 (fun j ↦ Set.domRestrict U (φ j))) :
    {x ∈ K | Wronskian.det φ x = 0}.Finite := by
  obtain ⟨x₀, hx₀U, hdet₀⟩ :=
    exists_wronskian_ne_zero_of_linearIndependent hU_open hU_conn hφ hlin
  have hf : AnalyticOnNhd 𝕜 (Wronskian.det φ) U := Wronskian.det_analyticOnNhd hφ
  let V : 𝕜 → Set 𝕜 := fun x ↦ interior {y | y ∈ ({x}ᶜ : Set 𝕜) → Wronskian.det φ y ≠ 0}
  have hcov : K ⊆ ⋃ x, V x := by
    intro x hxK
    refine Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
    rcases (hf x (hKU hxK)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      exact hdet₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU_conn.isPreconnected (hKU hxK) hzero hx₀U)
    · exact eventually_nhdsWithin_iff.mp hne
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V (fun _ ↦ isOpen_interior) hcov
  refine t.finite_toSet.subset fun y hy ↦ ?_
  rcases Set.mem_iUnion₂.mp (ht hy.1) with ⟨x, hxt, hyx⟩
  have heq : y = x := by
    by_contra hne
    exact interior_subset hyx (Set.mem_compl_singleton_iff.mpr hne) hy.2
  exact Finset.mem_coe.mpr (heq ▸ hxt)

end AnalyticOnNhd

/-! ### Real monomial positivity and Peano's `C²` sharpness counterexample -/

namespace Wronskian

/-- Over `ℝ`, the Wronskian determinant of the monomial family `(1, y, …, y^{n-1})` is strictly
positive at every `x : ℝ`. -/
theorem det_monomial_pos (n : ℕ) (x : ℝ) :
    0 < det (fun (j : Fin n) (y : ℝ) ↦ y ^ (j : ℕ)) x := by
  rw [det_monomial]
  exact Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (j : ℕ))

/-- Peano's `C²` pair `(x³, |x| x²)` on `ℝ`, whose restrictions to `(-1, 1)` are linearly
independent over `ℝ` even though its Wronskian vanishes identically on `ℝ`. -/
def peanoPair : Fin 2 → ℝ → ℝ :=
  ![fun x ↦ x ^ 3, fun x ↦ |x| * x ^ 2]

theorem peanoPair_def : peanoPair = ![fun x ↦ x ^ 3, fun x ↦ |x| * x ^ 2] := by
  rfl

@[simp, grind =]
theorem peanoPair_zero (x : ℝ) : peanoPair 0 x = x ^ 3 := by
  rfl

@[simp, grind =]
theorem peanoPair_one (x : ℝ) : peanoPair 1 x = |x| * x ^ 2 := by
  rfl

private lemma hasDerivAt_abs_mul_pow {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| * y ^ m) (((m + 1 : ℕ) : ℝ) * (|x| * x ^ (m - 1))) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ |y| * y ^ m) =ᶠ[𝓝 x] fun y ↦ -(y ^ (m + 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < 0)
      rw [abs_of_neg hy, pow_succ]
      ring
    refine ((hasDerivAt_pow (m + 1) x).neg.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [abs_of_neg hx, Nat.add_sub_cancel, hpow]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, zero_mul, mul_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| * (0 + t) ^ m - 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ |t| * t ^ (m - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, sub_zero, smul_eq_mul]
      have hpow : t ^ m = t ^ (m - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hpow]
      field_simp [ht]
    have hcont : Continuous (fun t : ℝ ↦ |t| * t ^ (m - 1)) :=
      continuous_abs.mul (continuous_pow (m - 1))
    have htend : Tendsto (fun t : ℝ ↦ |t| * t ^ (m - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| * t ^ (m - 1)) (𝓝 (0 : ℝ))
          (𝓝 (|(0 : ℝ)| * (0 : ℝ) ^ (m - 1))) := hcont.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact htend.congr' hslope.symm
  · have hev : (fun y : ℝ ↦ |y| * y ^ m) =ᶠ[𝓝 x] fun y ↦ y ^ (m + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
      rw [abs_of_pos hy, pow_succ]
      ring
    refine ((hasDerivAt_pow (m + 1) x).congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [abs_of_pos hx, Nat.add_sub_cancel, hpow]
    ring

private lemma hasDerivAt_peanoPair_one (x : ℝ) :
    HasDerivAt (peanoPair 1) (3 * (|x| * x)) x := by
  simpa [peanoPair_def] using hasDerivAt_abs_mul_pow (by decide : 1 ≤ 2) x

/-- Both components of `peanoPair` belong to `C²(ℝ)`. -/
theorem contDiff_peanoPair : ∀ j : Fin 2, ContDiff ℝ 2 (peanoPair j) := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 3)
    exact contDiff_id.pow 3
  · have hderiv1 : deriv (peanoPair 1) = fun x : ℝ ↦ 3 * (|x| * x) :=
      funext fun x ↦ (hasDerivAt_peanoPair_one x).deriv
    have hdiff1 : Differentiable ℝ (peanoPair 1) :=
      fun x ↦ (hasDerivAt_peanoPair_one x).differentiableAt
    have hhas2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 3 * (|y| * y)) (6 * |x|) x := fun x ↦ by
      have h1 := hasDerivAt_abs_mul_pow (le_refl 1) x
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at h1
      exact (h1.const_mul 3).congr_deriv (by norm_num; ring)
    have hderiv2 : deriv (fun y : ℝ ↦ 3 * (|y| * y)) = fun x : ℝ ↦ 6 * |x| :=
      funext fun x ↦ (hhas2 x).deriv
    have hc1 : ContDiff ℝ 1 (fun y : ℝ ↦ 3 * (|y| * y)) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (hhas2 x).differentiableAt, ?_⟩
      rw [hderiv2]
      exact continuous_const.mul continuous_abs
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff1, by simp, ?_⟩
    rwa [hderiv1]

/-- The restrictions of `peanoPair` to `(-1, 1)` are linearly independent over `ℝ`. -/
theorem linearIndependent_peanoPair :
    LinearIndependent ℝ (fun j ↦ Set.domRestrict (Set.Ioo (-1 : ℝ) 1) (peanoPair j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpos : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hneg : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h1 : c 0 * peanoPair 0 (1 / 2) + c 1 * peanoPair 1 (1 / 2) = 0 := by
    simpa [Fin.sum_univ_two, Set.domRestrict] using congr_fun hc ⟨1 / 2, hpos⟩
  have h2 : c 0 * peanoPair 0 (-1 / 2) + c 1 * peanoPair 1 (-1 / 2) = 0 := by
    simpa [Fin.sum_univ_two, Set.domRestrict] using congr_fun hc ⟨-1 / 2, hneg⟩
  rw [peanoPair_zero, peanoPair_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [peanoPair_zero, peanoPair_one, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at h2
  exact Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩

/-- The Wronskian determinant of `peanoPair` vanishes identically on `ℝ`. -/
@[simp, grind =]
theorem det_peanoPair (x : ℝ) : det peanoPair x = 0 := by
  rw [det_two]
  have hd0 : deriv (peanoPair 0) x = 3 * x ^ 2 := by
    change deriv (fun y : ℝ ↦ y ^ 3) x = 3 * x ^ 2
    simp
  have hd1 : deriv (peanoPair 1) x = 3 * (|x| * x) :=
    (hasDerivAt_peanoPair_one x).deriv
  rw [peanoPair_zero, peanoPair_one, hd0, hd1]
  ring

/-- The function `x ↦ |x| x²` is not real-analytic on `(-1, 1)`, by Bôcher's analytic Wronskian
criterion applied to `peanoPair`. -/
theorem not_analyticOnNhd_peanoPair_one :
    ¬ AnalyticOnNhd ℝ (peanoPair 1) (Set.Ioo (-1 : ℝ) 1) := by
  intro han1
  have han : ∀ j : Fin 2, AnalyticOnNhd ℝ (peanoPair j) (Set.Ioo (-1 : ℝ) 1) :=
    Fin.forall_fin_two.mpr ⟨analyticOnNhd_id.pow 3, han1⟩
  obtain ⟨x, _, hne⟩ :=
    AnalyticOnNhd.exists_wronskian_ne_zero_of_linearIndependent isOpen_Ioo
      (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)) han linearIndependent_peanoPair
  exact hne (det_peanoPair x)

/-- Summary of Peano's smoothness-sharpness counterexample: `peanoPair` consists of `C²(ℝ)`
functions that are linearly independent on `(-1, 1)` yet have identically zero Wronskian on `ℝ`,
so `peanoPair 1` cannot be real-analytic on `(-1, 1)`. -/
theorem peanoPair_sharpness :
    (∀ j, ContDiff ℝ 2 (peanoPair j)) ∧
      LinearIndependent ℝ (fun j ↦ Set.domRestrict (Set.Ioo (-1 : ℝ) 1) (peanoPair j)) ∧
      (∀ x : ℝ, det peanoPair x = 0) ∧
      ¬ AnalyticOnNhd ℝ (peanoPair 1) (Set.Ioo (-1 : ℝ) 1) :=
  ⟨contDiff_peanoPair, linearIndependent_peanoPair, det_peanoPair,
    not_analyticOnNhd_peanoPair_one⟩

end Wronskian

end
