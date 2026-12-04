module

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.FinCases

/-!
# Monotone Ordered Median Functionals and Linear Programming Duality

Theory of ordered median (ordered weighted average) functionals on `Fin n → ℝ` under standard Lean
axioms (Nickel and Puerto, *Location Theory: A Unified Approach*, Springer, 2005; Ogryczak and
Tamir, *Math. Program.*, 2003; Blanco, El Haj Ben Ali, and Puerto, *Comput. Optim. Appl.*, 2014):

1. **Ordered median functional and algebraic laws**:
   - `Optimization.orderedMedian`: for a weight vector `lam : Fin n → ℝ` and an argument vector
     `x : Fin n → ℝ`, the inner product `∑ k : Fin n, lam k * x (Tuple.sort x k)` of `lam` with the
     nondecreasing rearrangement of `x`.
   - Permutation invariance (`orderedMedian_comp_perm`), monotone-rearrangement evaluation
     (`orderedMedian_eq_of_monotone`, `orderedMedian_of_monotone`), linearity in weights
     (`orderedMedian_add_weights`, `orderedMedian_scale_weights`), nonnegativity
     (`orderedMedian_nonneg`), nonnegative homogeneity (`orderedMedian_smul_of_nonneg`), and
     translation equivariance (`orderedMedian_const`, `orderedMedian_add_const`).
2. **Order-statistic monotonicity and supremum-norm Lipschitz continuity**:
   - `Optimization.apply_sort_mono` and `Optimization.abs_apply_sort_sub_le`: coordinatewise
     monotonicity and $\ell_\infty$ nonexpansiveness of the sorting map `k ↦ x (Tuple.sort x k)`.
   - `Optimization.orderedMedian_mono` and `Optimization.abs_orderedMedian_sub_le`: coordinatewise
     monotonicity and $\ell_\infty$ Lipschitz bound with constant `∑ k, lam k` for nonnegative
     weights `∀ k, 0 ≤ lam k`.
3. **Rearrangement maximization, Birkhoff–von Neumann relaxation, sublinearity, and convexity**:
   - `Optimization.sum_mul_comp_perm_le_orderedMedian`, `Optimization.orderedMedian_eq_sup'_perm`:
     for `Monotone lam`, `orderedMedian lam x` maximizes `∑ k, lam k * x (σ k)` over all
     permutations `σ : Equiv.Perm (Fin n)` via Hardy–Littlewood–Pólya rearrangement.
   - `Optimization.orderedMedian_add_le` and `Optimization.convexOn_orderedMedian`: subadditivity
     and joint convexity of `orderedMedian lam` on `Fin n → ℝ` when `Monotone lam`.
   - `Optimization.sum_doublyStochastic_le_orderedMedian`,
     `Optimization.exists_doublyStochastic_eq_orderedMedian`, and
     `Optimization.orderedMedian_eq_sSup_doublyStochastic`: assignment relaxation over the Birkhoff
     polytope `doublyStochastic ℝ (Fin n)`.
4. **Linear programming dual representation**:
   - `Optimization.IsOrderedMedianDualFeasible`: coupling constraints `lam k * x i ≤ u i + v k` for
     all `i k : Fin n`.
   - `Optimization.orderedMedian_le_of_isOrderedMedianDualFeasible`: unconditional weak duality
     bound `orderedMedian lam x ≤ (∑ i, u i) + (∑ k, v k)` for arbitrary weights `lam`.
   - `Optimization.exists_isOrderedMedianDualFeasible_eq` and
     `Optimization.orderedMedian_eq_sInf_dual`: exact strong linear programming duality attainment
     when `Monotone lam`, proved via unrestricted-variable inequality LP strong duality and the
     Birkhoff–von Neumann upper bound.
5. **Classical weight specializations, concrete witnesses, and monotonicity sharpness**:
   - `Optimization.orderedMedian_const_one` (total sum / median weight `1`) and
     `Optimization.orderedMedian_single_last` with `Optimization.monotone_single_last_weights`
     (maximum / center weight `(0, …, 0, 1)`).
   - Concrete `Fin 3` evaluation and dual attainment witnesses (`orderedMedian_fin3_witness`,
     `isOrderedMedianDualFeasible_fin3_witness`) and `Fin 2` counterexamples showing that both
     subadditivity (`not_orderedMedian_add_le_fin2_antitone`) and strong LP duality
     (`not_exists_isOrderedMedianDualFeasible_eq_fin2_antitone`) fail without `Monotone lam`.

## Main declarations

- `Optimization.orderedMedian`, `Optimization.orderedMedian_def`,
  `Optimization.orderedMedian_eq_of_monotone`, `Optimization.orderedMedian_of_monotone`,
  `Optimization.orderedMedian_comp_perm`, `Optimization.orderedMedian_zero`,
  `Optimization.orderedMedian_zero_left`, `Optimization.orderedMedian_add_weights`,
  `Optimization.orderedMedian_scale_weights`, `Optimization.orderedMedian_nonneg`,
  `Optimization.orderedMedian_smul_of_nonneg`, `Optimization.orderedMedian_const`,
  `Optimization.orderedMedian_add_const`.
- `Optimization.apply_sort_mono`, `Optimization.abs_apply_sort_sub_le`,
  `Optimization.orderedMedian_mono`, `Optimization.abs_orderedMedian_sub_le`.
- `Optimization.sum_mul_comp_perm_le_orderedMedian`, `Optimization.orderedMedian_eq_sup'_perm`,
  `Optimization.orderedMedian_add_le`, `Optimization.convexOn_orderedMedian`,
  `Optimization.sum_doublyStochastic_le_orderedMedian`,
  `Optimization.exists_doublyStochastic_eq_orderedMedian`,
  `Optimization.orderedMedian_eq_sSup_doublyStochastic`.
- `Optimization.IsOrderedMedianDualFeasible`, `Optimization.isOrderedMedianDualFeasible_def`,
  `Optimization.isOrderedMedianDualFeasible_iff`, `Optimization.IsOrderedMedianDualFeasible.le_add`,
  `Optimization.orderedMedian_le_of_isOrderedMedianDualFeasible`,
  `Optimization.exists_isOrderedMedianDualFeasible_eq`,
  `Optimization.orderedMedian_eq_sInf_dual`.
- `Optimization.orderedMedian_const_one`, `Optimization.monotone_single_last_weights`,
  `Optimization.orderedMedian_single_last`, `Optimization.orderedMedian_fin3_witness`,
  `Optimization.isOrderedMedianDualFeasible_fin3_witness`,
  `Optimization.not_orderedMedian_add_le_fin2_antitone`,
  `Optimization.not_exists_isOrderedMedianDualFeasible_eq_fin2_antitone`.
-/

public section

namespace Optimization

open Finset Matrix

/-! ### 1. Core definition and algebraic properties -/

section Basic

/-- Ordered median (ordered weighted average) functional on `Fin n → ℝ`: pairs the weight vector
`lam` with the nondecreasingly sorted coordinates `k ↦ x (Tuple.sort x k)`. -/
@[expose] noncomputable def orderedMedian {n : ℕ} (lam x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, lam k * x (Tuple.sort x k)

/-- Explicit sum representation of `orderedMedian`. -/
lemma orderedMedian_def {n : ℕ} (lam x : Fin n → ℝ) :
    orderedMedian lam x = ∑ k : Fin n, lam k * x (Tuple.sort x k) := rfl

/-- Any permutation `σ` sorting `x` nondecreasingly computes `orderedMedian lam x`. -/
theorem orderedMedian_eq_of_monotone {n : ℕ} (lam : Fin n → ℝ) {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    orderedMedian lam x = ∑ k : Fin n, lam k * x (σ k) := by
  have hEq : x ∘ Tuple.sort x = x ∘ σ := Tuple.unique_monotone (Tuple.monotone_sort x) hσ
  simp only [orderedMedian_def]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (lam k * ·) (congrFun hEq k)

/-- On an already nondecreasing tuple `x`, `orderedMedian lam x` reduces to the standard inner
product `∑ k, lam k * x k`. -/
theorem orderedMedian_of_monotone {n : ℕ} (lam : Fin n → ℝ) {x : Fin n → ℝ} (hx : Monotone x) :
    orderedMedian lam x = ∑ k : Fin n, lam k * x k :=
  orderedMedian_eq_of_monotone (σ := Equiv.refl (Fin n)) lam hx

/-- Permutation invariance of `orderedMedian` in its argument tuple `x`. -/
@[simp]
theorem orderedMedian_comp_perm {n : ℕ} (lam x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedMedian lam (x ∘ σ) = orderedMedian lam x := by
  have hEq : (x ∘ σ) ∘ Tuple.sort (x ∘ σ) = x ∘ Tuple.sort x :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  simp only [orderedMedian_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change lam k * ((x ∘ σ) ∘ Tuple.sort (x ∘ σ)) k = lam k * (x ∘ Tuple.sort x) k
    rw [hEq]

/-- The ordered median of the zero vector is `0`. -/
@[simp]
theorem orderedMedian_zero {n : ℕ} (lam : Fin n → ℝ) : orderedMedian lam 0 = 0 := by
  simp [orderedMedian_def]

/-- The ordered median with zero weights vanishes identically. -/
@[simp]
theorem orderedMedian_zero_left {n : ℕ} (x : Fin n → ℝ) : orderedMedian 0 x = 0 := by
  simp [orderedMedian_def]

/-- Linearity (additivity) of `orderedMedian` in the weight vector `lam`. -/
theorem orderedMedian_add_weights {n : ℕ} (lam₁ lam₂ x : Fin n → ℝ) :
    orderedMedian (lam₁ + lam₂) x = orderedMedian lam₁ x + orderedMedian lam₂ x := by
  simp [orderedMedian_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `orderedMedian` in the weight vector `lam`. -/
theorem orderedMedian_scale_weights {n : ℕ} (lam x : Fin n → ℝ) (c : ℝ) :
    orderedMedian (c • lam) x = c * orderedMedian lam x := by
  simp only [orderedMedian_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Nonnegativity of `orderedMedian lam x` when both weights `lam` and entries `x` are
nonnegative. -/
theorem orderedMedian_nonneg {n : ℕ} {lam x : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ orderedMedian lam x := by
  rw [orderedMedian_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (hx (Tuple.sort x k))

/-- Positive homogeneity of `orderedMedian` in the argument vector `x` for `0 ≤ c`. -/
theorem orderedMedian_smul_of_nonneg {n : ℕ} (lam x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    orderedMedian lam (c • x) = c * orderedMedian lam x := by
  have hmono : Monotone ((c • x) ∘ Tuple.sort x) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) hc
  rw [orderedMedian_eq_of_monotone lam hmono, orderedMedian_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Evaluation of `orderedMedian` on a constant vector `fun _ ↦ c`. -/
@[simp]
theorem orderedMedian_const {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) :
    orderedMedian lam (fun _ ↦ c) = (∑ k : Fin n, lam k) * c := by
  rw [orderedMedian_of_monotone lam monotone_const, ← Finset.sum_mul]

/-- Translation equivariance of `orderedMedian` along constant shifts `x i + c`. -/
theorem orderedMedian_add_const {n : ℕ} (lam x : Fin n → ℝ) (c : ℝ) :
    orderedMedian lam (fun i ↦ x i + c) = orderedMedian lam x + (∑ k : Fin n, lam k) * c := by
  have hmono : Monotone ((fun i ↦ x i + c) ∘ Tuple.sort x) := fun i j hij ↦
    add_le_add_left (Tuple.monotone_sort x hij) c
  rw [orderedMedian_eq_of_monotone lam hmono, orderedMedian_def]
  calc
    (∑ k : Fin n, lam k * (x (Tuple.sort x k) + c))
      = ∑ k : Fin n, (lam k * x (Tuple.sort x k) + lam k * c) :=
        Finset.sum_congr rfl fun k _ ↦ mul_add (lam k) (x (Tuple.sort x k)) c
    _ = (∑ k : Fin n, lam k * x (Tuple.sort x k)) + ∑ k : Fin n, lam k * c :=
        Finset.sum_add_distrib
    _ = (∑ k : Fin n, lam k * x (Tuple.sort x k)) + (∑ k : Fin n, lam k) * c := by
        rw [Finset.sum_mul]

end Basic

/-! ### 2. Order-statistic monotonicity and supremum-norm Lipschitz continuity -/

section MonotonicityAndLipschitz

private lemma card_filter_comp_perm_le {n : ℕ} (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (a : ℝ)
    [DecidablePred (· ≤ a)] :
    #{j : Fin n | f (σ j) ≤ a} = #{i : Fin n | f i ≤ a} := by
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h)
    fun i hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
  · simpa using hj
  · simpa using hi

/-- Coordinatewise monotonicity of the nondecreasing rearrangement `k ↦ x (Tuple.sort x k)`: if
`x i ≤ y i` for all `i`, then every order statistic of `x` is bounded by the corresponding order
statistic of `y`. -/
theorem apply_sort_mono {n : ℕ} {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i) (k : Fin n) :
    x (Tuple.sort x k) ≤ y (Tuple.sort y k) := by
  classical
  set a : ℝ := y (Tuple.sort y k)
  have hk_lt : (k : ℕ) < #{j : Fin n | (y ∘ Tuple.sort y) j ≤ a} :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort y)).mpr le_rfl
  have hcard_y : #{j : Fin n | (y ∘ Tuple.sort y) j ≤ a} = #{i : Fin n | y i ≤ a} :=
    card_filter_comp_perm_le y (Tuple.sort y) a
  have hcard_le : #{i : Fin n | y i ≤ a} ≤ #{i : Fin n | x i ≤ a} := by
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hxy i).trans hi
  have hcard_x : #{i : Fin n | x i ≤ a} = #{j : Fin n | (x ∘ Tuple.sort x) j ≤ a} :=
    (card_filter_comp_perm_le x (Tuple.sort x) a).symm
  have hk_x : (k : ℕ) < #{j : Fin n | (x ∘ Tuple.sort x) j ≤ a} := by
    omega
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).mp hk_x

/-- Nonexpansiveness of the sorting operator `k ↦ x (Tuple.sort x k)` in the supremum norm. -/
theorem abs_apply_sort_sub_le {n : ℕ} {x y : Fin n → ℝ} {Δ : ℝ}
    (hΔ : ∀ i, |x i - y i| ≤ Δ) (k : Fin n) :
    |x (Tuple.sort x k) - y (Tuple.sort y k)| ≤ Δ := by
  have h_shift : ∀ z : Fin n → ℝ, z (Tuple.sort z k) + Δ =
      (fun i ↦ z i + Δ) (Tuple.sort (fun i ↦ z i + Δ) k) := by
    intro z
    have hmono : Monotone ((fun i ↦ z i + Δ) ∘ Tuple.sort z) := fun i j hij ↦
      add_le_add_left (Tuple.monotone_sort z hij) Δ
    have hEq := Tuple.unique_monotone hmono (Tuple.monotone_sort (fun i ↦ z i + Δ))
    exact congrFun hEq k
  have hxy : ∀ i : Fin n, x i ≤ y i + Δ := fun i ↦ by
    have h := (abs_sub_le_iff.mp (hΔ i)).1
    linarith
  have hyx : ∀ i : Fin n, y i ≤ x i + Δ := fun i ↦ by
    have h := (abs_sub_le_iff.mp (hΔ i)).2
    linarith
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 : x (Tuple.sort x k) ≤ (fun i ↦ y i + Δ) (Tuple.sort (fun i ↦ y i + Δ) k) :=
      apply_sort_mono hxy k
    linarith [h_shift y]
  · have h2 : y (Tuple.sort y k) ≤ (fun i ↦ x i + Δ) (Tuple.sort (fun i ↦ x i + Δ) k) :=
      apply_sort_mono hyx k
    linarith [h_shift x]

/-- Pointwise monotonicity of `orderedMedian lam` under nonnegative weights `∀ k, 0 ≤ lam k`. -/
theorem orderedMedian_mono {n : ℕ} {lam x y : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hxy : ∀ i, x i ≤ y i) :
    orderedMedian lam x ≤ orderedMedian lam y := by
  rw [orderedMedian_def, orderedMedian_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (apply_sort_mono hxy k) (hlam k)

/-- Supremum-norm Lipschitz bound for `orderedMedian lam` under nonnegative weights
`∀ k, 0 ≤ lam k`, with Lipschitz constant `∑ k, lam k`. -/
theorem abs_orderedMedian_sub_le {n : ℕ} {lam x y : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {Δ : ℝ} (hΔ : ∀ i, |x i - y i| ≤ Δ) :
    |orderedMedian lam x - orderedMedian lam y| ≤ (∑ k : Fin n, lam k) * Δ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hle : orderedMedian lam x ≤ orderedMedian lam (fun i ↦ y i + Δ) :=
      orderedMedian_mono hlam fun i ↦ by linarith [(abs_sub_le_iff.mp (hΔ i)).1]
    rw [orderedMedian_add_const] at hle
    linarith
  · have hle : orderedMedian lam y ≤ orderedMedian lam (fun i ↦ x i + Δ) :=
      orderedMedian_mono hlam fun i ↦ by linarith [(abs_sub_le_iff.mp (hΔ i)).2]
    rw [orderedMedian_add_const] at hle
    linarith

end MonotonicityAndLipschitz

/-! ### 3. Rearrangement, Birkhoff–von Neumann relaxation, sublinearity, and convexity -/

section RearrangementAndBirkhoff

/-- Hardy–Littlewood–Pólya rearrangement upper bound: for `Monotone lam`, pairing `lam` with any
permutation of `x` never exceeds `orderedMedian lam x`. -/
theorem sum_mul_comp_perm_le_orderedMedian {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ k : Fin n, lam k * x (σ k)) ≤ orderedMedian lam x := by
  let g : Fin n → ℝ := x ∘ Tuple.sort x
  let ρ : Equiv.Perm (Fin n) := (Tuple.sort x)⁻¹ * σ
  have hfg : Monovary lam g := hlam.monovary (Tuple.monotone_sort x)
  have hle : (∑ k : Fin n, lam k * g (ρ k)) ≤ ∑ k : Fin n, lam k * g k :=
    hfg.sum_mul_comp_perm_le_sum_mul
  rw [orderedMedian_def]
  refine le_trans ?_ hle
  refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [g, ρ]

/-- Variational representation of `orderedMedian lam x` for `Monotone lam` as the maximum over the
symmetric group `Equiv.Perm (Fin n)`. -/
theorem orderedMedian_eq_sup'_perm {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) :
    orderedMedian lam x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin n) ↦ ∑ k : Fin n, lam k * x (σ k)) := by
  refine le_antisymm ?_ ?_
  · rw [orderedMedian_def]
    exact Finset.le_sup' (f := fun σ : Equiv.Perm (Fin n) ↦ ∑ k : Fin n, lam k * x (σ k))
      (Finset.mem_univ (Tuple.sort x))
  · exact Finset.sup'_le Finset.univ_nonempty _ fun σ _ ↦
      sum_mul_comp_perm_le_orderedMedian hlam x σ

/-- Subadditivity of `orderedMedian lam` when `lam` is nondecreasing. -/
theorem orderedMedian_add_le {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam) (x y : Fin n → ℝ) :
    orderedMedian lam (x + y) ≤ orderedMedian lam x + orderedMedian lam y := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (x + y)
  calc
    orderedMedian lam (x + y)
      = ∑ k : Fin n, lam k * (x (σ k) + y (σ k)) := by
        simp [orderedMedian_def, σ]
    _ = (∑ k : Fin n, lam k * x (σ k)) + ∑ k : Fin n, lam k * y (σ k) := by
        simp [mul_add, Finset.sum_add_distrib]
    _ ≤ orderedMedian lam x + orderedMedian lam y :=
        add_le_add (sum_mul_comp_perm_le_orderedMedian hlam x σ)
          (sum_mul_comp_perm_le_orderedMedian hlam y σ)

/-- Joint convexity of `orderedMedian lam` on `Fin n → ℝ` for nondecreasing weights `lam`. -/
theorem convexOn_orderedMedian {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam) :
    ConvexOn ℝ Set.univ (orderedMedian lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    orderedMedian lam (a • x + b • y)
      ≤ orderedMedian lam (a • x) + orderedMedian lam (b • y) :=
        orderedMedian_add_le hlam (a • x) (b • y)
    _ = a • orderedMedian lam x + b • orderedMedian lam y := by
        rw [orderedMedian_smul_of_nonneg lam x ha, orderedMedian_smul_of_nonneg lam y hb]
        simp [smul_eq_mul]

private lemma sum_permMatrix_eq {n : ℕ} (lam x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ k : Fin n, lam k * x i * (σ.permMatrix ℝ) i k) =
      ∑ k : Fin n, lam k * x (σ.symm k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (∑ i : Fin n, x i * (σ.permMatrix ℝ) i k) = (x ᵥ* σ.permMatrix ℝ) k := by
    simp [Matrix.vecMul, dotProduct]
  calc
    (∑ i : Fin n, lam k * x i * (σ.permMatrix ℝ) i k)
      = lam k * ∑ i : Fin n, x i * (σ.permMatrix ℝ) i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = lam k * (x ᵥ* σ.permMatrix ℝ) k := by rw [hvec]
    _ = lam k * x (σ.symm k) := by rw [Matrix.vecMul_permMatrix, Function.comp_apply]

/-- Birkhoff–von Neumann assignment upper bound: for `Monotone lam` and any doubly stochastic
matrix `S ∈ doublyStochastic ℝ (Fin n)`, the bilinear assignment objective
`∑ i, ∑ k, lam k * x i * S i k` is bounded above by `orderedMedian lam x`. -/
theorem sum_doublyStochastic_le_orderedMedian {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ doublyStochastic ℝ (Fin n)) :
    (∑ i : Fin n, ∑ k : Fin n, lam k * x i * S i k) ≤ orderedMedian lam x := by
  obtain ⟨w, hw_nonneg, hw_sum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hS
  have hexpand :
      (∑ i : Fin n, ∑ k : Fin n,
          lam k * x i * (∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ) i k) =
        ∑ σ : Equiv.Perm (Fin n), w σ *
          (∑ i : Fin n, ∑ k : Fin n, lam k * x i * (σ.permMatrix ℝ) i k) := by
    calc
      (∑ i : Fin n, ∑ k : Fin n,
          lam k * x i * (∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ) i k)
        = ∑ i : Fin n, ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
            w σ * (lam k * x i * (σ.permMatrix ℝ) i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ k : Fin n,
            w σ * (lam k * x i * (σ.permMatrix ℝ) i k) := by
          have h1 :
              (∑ i : Fin n, ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
                  w σ * (lam k * x i * (σ.permMatrix ℝ) i k)) =
                ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
                  w σ * (lam k * x i * (σ.permMatrix ℝ) i k) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [h1, Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm (Fin n), w σ *
            (∑ i : Fin n, ∑ k : Fin n, lam k * x i * (σ.permMatrix ℝ) i k) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Finset.mul_sum]
  rw [hexpand]
  calc
    (∑ σ : Equiv.Perm (Fin n), w σ *
        (∑ i : Fin n, ∑ k : Fin n, lam k * x i * (σ.permMatrix ℝ) i k))
      = ∑ σ : Equiv.Perm (Fin n), w σ * (∑ k : Fin n, lam k * x (σ.symm k)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [sum_permMatrix_eq]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * orderedMedian lam x :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (sum_mul_comp_perm_le_orderedMedian hlam x σ.symm)
            (hw_nonneg σ)
    _ = (∑ σ : Equiv.Perm (Fin n), w σ) * orderedMedian lam x := (Finset.sum_mul _ _ _).symm
    _ = orderedMedian lam x := by rw [hw_sum, one_mul]

/-- Exact permutation-matrix attainment of `orderedMedian lam x` over the Birkhoff polytope
`doublyStochastic ℝ (Fin n)` (valid for arbitrary weights `lam`). -/
theorem exists_doublyStochastic_eq_orderedMedian {n : ℕ} (lam x : Fin n → ℝ) :
    ∃ S ∈ doublyStochastic ℝ (Fin n),
      (∑ i : Fin n, ∑ k : Fin n, lam k * x i * S i k) = orderedMedian lam x := by
  let σ : Equiv.Perm (Fin n) := (Tuple.sort x).symm
  refine ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, ?_⟩
  rw [sum_permMatrix_eq]
  simp [σ, orderedMedian_def]

/-- Supremum characterization of `orderedMedian lam x` over `doublyStochastic ℝ (Fin n)` for
`Monotone lam`. -/
theorem orderedMedian_eq_sSup_doublyStochastic {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) :
    orderedMedian lam x =
      sSup ((fun S : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, ∑ k : Fin n, lam k * x i * S i k) ''
        (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  obtain ⟨S₀, hS₀, hEq⟩ := exists_doublyStochastic_eq_orderedMedian lam x
  have hmax : IsGreatest
      ((fun S : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, ∑ k : Fin n, lam k * x i * S i k) ''
        (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
      (orderedMedian lam x) := by
    refine ⟨⟨S₀, hS₀, hEq⟩, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact sum_doublyStochastic_le_orderedMedian hlam x hS
  exact hmax.csSup_eq.symm

end RearrangementAndBirkhoff

/-! ### 4. Linear programming dual representation -/

section LPDuality

/-- Dual feasibility for the assignment linear program of `orderedMedian lam x`: potentials
`u, v : Fin n → ℝ` satisfying `lam k * x i ≤ u i + v k` for all `i, k : Fin n`. -/
@[expose] def IsOrderedMedianDualFeasible {n : ℕ} (lam x u v : Fin n → ℝ) : Prop :=
  ∀ i k : Fin n, lam k * x i ≤ u i + v k

/-- Definitional expansion of `IsOrderedMedianDualFeasible`. -/
lemma isOrderedMedianDualFeasible_def {n : ℕ} (lam x u v : Fin n → ℝ) :
    IsOrderedMedianDualFeasible lam x u v = (∀ i k : Fin n, lam k * x i ≤ u i + v k) := rfl

/-- Pointwise equivalence for `IsOrderedMedianDualFeasible`. -/
@[simp, grind =]
lemma isOrderedMedianDualFeasible_iff {n : ℕ} {lam x u v : Fin n → ℝ} :
    IsOrderedMedianDualFeasible lam x u v ↔ ∀ i k : Fin n, lam k * x i ≤ u i + v k := .rfl

/-- Pointwise coupling inequality extracted from `IsOrderedMedianDualFeasible`. -/
theorem IsOrderedMedianDualFeasible.le_add {n : ℕ} {lam x u v : Fin n → ℝ}
    (h : IsOrderedMedianDualFeasible lam x u v) (i k : Fin n) :
    lam k * x i ≤ u i + v k := h i k

/-- Weak linear programming duality for `orderedMedian`: for ANY weight vector `lam` (without
monotonicity assumptions), every dual-feasible pair `(u, v)` bounds `orderedMedian lam x` above by
`(∑ i, u i) + (∑ k, v k)`. -/
theorem orderedMedian_le_of_isOrderedMedianDualFeasible {n : ℕ} {lam x u v : Fin n → ℝ}
    (h : IsOrderedMedianDualFeasible lam x u v) :
    orderedMedian lam x ≤ (∑ i : Fin n, u i) + ∑ k : Fin n, v k := by
  calc
    orderedMedian lam x
      = ∑ k : Fin n, lam k * x (Tuple.sort x k) := orderedMedian_def lam x
    _ ≤ ∑ k : Fin n, (u (Tuple.sort x k) + v k) :=
        Finset.sum_le_sum fun k _ ↦ h (Tuple.sort x k) k
    _ = (∑ k : Fin n, u (Tuple.sort x k)) + ∑ k : Fin n, v k := Finset.sum_add_distrib
    _ = (∑ i : Fin n, u i) + ∑ k : Fin n, v k := by
        rw [Equiv.sum_comp (Tuple.sort x) u]

private def dualConstraintMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun p q ↦
    match q with
    | Sum.inl i => if i = p.1 then 1 else 0
    | Sum.inr k => if k = p.2 then 1 else 0

private lemma dualConstraintMatrix_mulVec {n : ℕ} (w : Fin n ⊕ Fin n → ℝ) (p : Fin n × Fin n) :
    (dualConstraintMatrix n *ᵥ w) p = w (Sum.inl p.1) + w (Sum.inr p.2) := by
  simp [dualConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma dualConstraintMatrix_transpose_mulVec_inl {n : ℕ} (y : Fin n × Fin n → ℝ)
    (i : Fin n) :
    ((dualConstraintMatrix n)ᵀ *ᵥ y) (Sum.inl i) = ∑ k : Fin n, y (i, k) := by
  simp only [dualConstraintMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [ha.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma dualConstraintMatrix_transpose_mulVec_inr {n : ℕ} (y : Fin n × Fin n → ℝ)
    (k : Fin n) :
    ((dualConstraintMatrix n)ᵀ *ᵥ y) (Sum.inr k) = ∑ i : Fin n, y (i, k) := by
  simp only [dualConstraintMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Strong linear programming duality for monotone ordered medians (Ogryczak–Tamir representation):
for `Monotone lam` and every `x : Fin n → ℝ`, there exist potentials `u, v : Fin n → ℝ` satisfying
`IsOrderedMedianDualFeasible lam x u v` and `(∑ i, u i) + (∑ k, v k) = orderedMedian lam x`. -/
theorem exists_isOrderedMedianDualFeasible_eq {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) :
    ∃ u v : Fin n → ℝ, IsOrderedMedianDualFeasible lam x u v ∧
      (∑ i : Fin n, u i) + (∑ k : Fin n, v k) = orderedMedian lam x := by
  let A := dualConstraintMatrix n
  let b : Fin n × Fin n → ℝ := fun p ↦ lam p.2 * x p.1
  let c : Fin n ⊕ Fin n → ℝ := fun _ ↦ 1
  have hc_dot : ∀ w : Fin n ⊕ Fin n → ℝ,
      c ⬝ᵥ w = (∑ i : Fin n, w (Sum.inl i)) + ∑ k : Fin n, w (Sum.inr k) := by
    intro w
    simp [c, dotProduct, Fintype.sum_sum_type]
  have hfeas : ∃ w : Fin n ⊕ Fin n → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b w := by
    refine ⟨Sum.elim (fun i ↦ ∑ k : Fin n, |lam k * x i|) (fun _ ↦ 0), ?_⟩
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    rintro ⟨i, k⟩
    rw [dualConstraintMatrix_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, b]
    exact (le_abs_self (lam k * x i)).trans
      (Finset.single_le_sum (fun k' _ ↦ abs_nonneg (lam k' * x i)) (Finset.mem_univ k))
  have hbdd : BddBelow
      ((c ⬝ᵥ ·) '' {w : Fin n ⊕ Fin n → ℝ |
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b w}) := by
    refine ⟨orderedMedian lam x, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [hc_dot]
    refine orderedMedian_le_of_isOrderedMedianDualFeasible fun i k ↦ ?_
    have hwik := hw.le_mulVec (i, k)
    rwa [dualConstraintMatrix_mulVec] at hwik
  obtain ⟨w, y, hw_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hfeas hbdd
  have huv_feas : IsOrderedMedianDualFeasible lam x (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    intro i k
    have hwik := hw_opt.isUnrestrictedIneqPrimalFeasible.le_mulVec (i, k)
    rwa [dualConstraintMatrix_mulVec] at hwik
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ y (i, k)
  have hS : S ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i k ↦ hy_opt.isUnrestrictedIneqDualFeasible.nonneg (i, k), fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := congrFun hy_opt.isUnrestrictedIneqDualFeasible.transpose_mulVec_eq (Sum.inl i)
      rw [dualConstraintMatrix_transpose_mulVec_inl] at hi
      exact hi
    · have hk := congrFun hy_opt.isUnrestrictedIneqDualFeasible.transpose_mulVec_eq (Sum.inr k)
      rw [dualConstraintMatrix_transpose_mulVec_inr] at hk
      exact hk
  have hby_le : b ⬝ᵥ y ≤ orderedMedian lam x := by
    have hby_eq : b ⬝ᵥ y = ∑ i : Fin n, ∑ k : Fin n, lam k * x i * S i k := by
      simp [b, S, dotProduct, Fintype.sum_prod_type]
    rw [hby_eq]
    exact sum_doublyStochastic_le_orderedMedian hlam x hS
  refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, huv_feas, ?_⟩
  refine le_antisymm ?_ (orderedMedian_le_of_isOrderedMedianDualFeasible huv_feas)
  have hw_sum :
      (∑ i : Fin n, (w ∘ Sum.inl) i) + (∑ k : Fin n, (w ∘ Sum.inr) k) = c ⬝ᵥ w :=
    (hc_dot w).symm
  linarith

/-- Infimum characterization of `orderedMedian lam x` over all dual-feasible potential pairs
`(u, v)` when `Monotone lam`. -/
theorem orderedMedian_eq_sInf_dual {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    (x : Fin n → ℝ) :
    orderedMedian lam x =
      sInf ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (∑ i : Fin n, p.1 i) + ∑ k : Fin n, p.2 k) ''
        {p : (Fin n → ℝ) × (Fin n → ℝ) | IsOrderedMedianDualFeasible lam x p.1 p.2}) := by
  obtain ⟨u, v, huv, hEq⟩ := exists_isOrderedMedianDualFeasible_eq hlam x
  have hmin : IsLeast
      ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (∑ i : Fin n, p.1 i) + ∑ k : Fin n, p.2 k) ''
        {p : (Fin n → ℝ) × (Fin n → ℝ) | IsOrderedMedianDualFeasible lam x p.1 p.2})
      (orderedMedian lam x) := by
    refine ⟨⟨(u, v), huv, hEq⟩, ?_⟩
    rintro _ ⟨⟨u', v'⟩, huv', rfl⟩
    exact orderedMedian_le_of_isOrderedMedianDualFeasible huv'
  exact hmin.csInf_eq.symm

end LPDuality

/-! ### 5. Classical weight specializations, concrete witnesses, and monotonicity sharpness -/

section SpecializationsAndWitnesses

/-- Unit weights `fun _ ↦ 1` recover the coordinate sum (classical median objective). -/
theorem orderedMedian_const_one {n : ℕ} (x : Fin n → ℝ) :
    orderedMedian (fun _ ↦ 1) x = ∑ i : Fin n, x i := by
  simp only [orderedMedian_def, one_mul]
  exact Equiv.sum_comp (Tuple.sort x) x

/-- The indicator weight on the largest rank `(0, …, 0, 1)` is nondecreasing on `Fin n`. -/
theorem monotone_single_last_weights (n : ℕ) :
    Monotone (fun k : Fin n ↦ if (k : ℕ) + 1 = n then (1 : ℝ) else 0) := by
  intro i j hij
  dsimp only
  have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
  have hj_lt : (j : ℕ) < n := j.isLt
  split_ifs with hi hj
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- Indicator weight on the largest rank `(0, …, 0, 1)` recovers the coordinate maximum
`Finset.univ.sup' Finset.univ_nonempty x` (classical center objective). -/
theorem orderedMedian_single_last {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    orderedMedian (fun k : Fin n ↦ if (k : ℕ) + 1 = n then (1 : ℝ) else 0) x =
      Finset.univ.sup' Finset.univ_nonempty x := by
  let kMax : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hkMax_iff : ∀ k : Fin n, (k : ℕ) + 1 = n ↔ k = kMax := by
    intro k
    constructor
    · intro hk
      ext
      dsimp [kMax]
      omega
    · rintro rfl
      have hn : 0 < n := NeZero.pos n
      dsimp [kMax]
      omega
  have hsum :
      orderedMedian (fun k : Fin n ↦ if (k : ℕ) + 1 = n then (1 : ℝ) else 0) x =
        x (Tuple.sort x kMax) := by
    rw [orderedMedian_def]
    calc
      (∑ k : Fin n, (if (k : ℕ) + 1 = n then (1 : ℝ) else 0) * x (Tuple.sort x k))
        = ∑ k : Fin n, if k = kMax then x (Tuple.sort x k) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k = kMax
          · subst hk
            have hk1 : (kMax : ℕ) + 1 = n := (hkMax_iff kMax).mpr rfl
            simp [hk1]
          · have hk1 : ¬ ((k : ℕ) + 1 = n) := fun h ↦ hk ((hkMax_iff k).mp h)
            simp [hk, hk1]
      _ = x (Tuple.sort x kMax) := by simp
  rw [hsum]
  refine le_antisymm (Finset.le_sup' x (Finset.mem_univ (Tuple.sort x kMax))) ?_
  refine Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ ?_
  let k : Fin n := (Tuple.sort x).symm i
  have hk_le : k ≤ kMax := by
    change (k : ℕ) ≤ n - 1
    have hk_lt : (k : ℕ) < n := k.isLt
    omega
  have hsort_le : (x ∘ Tuple.sort x) k ≤ (x ∘ Tuple.sort x) kMax :=
    Tuple.monotone_sort x hk_le
  simpa [k] using hsort_le

/-- Concrete evaluation witness on `Fin 3`: for monotone weights `![1, 2, 4]` and unsorted input
`![5, 1, 3]` (sorted order `1 ≤ 3 ≤ 5`), `orderedMedian ![1, 2, 4] ![5, 1, 3] = 27`. -/
theorem orderedMedian_fin3_witness :
    orderedMedian ![1, 2, 4] ![5, 1, 3] = 27 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hmono : Monotone ((![5, 1, 3] : Fin 3 → ℝ) ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hσ0, hσ1, hσ2] at hij ⊢; norm_num
  rw [orderedMedian_eq_of_monotone ![1, 2, 4] hmono, Fin.sum_univ_three]
  simp only [hσ0, hσ1, hσ2, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete primal-dual optimality witness on `Fin 3`: potentials `u = ![10, 1, 4]` and
`v = ![0, 2, 10]` are dual feasible for `lam = ![1, 2, 4]` and `x = ![5, 1, 3]` and attain the
exact value `orderedMedian ![1, 2, 4] ![5, 1, 3] = 27`. -/
theorem isOrderedMedianDualFeasible_fin3_witness :
    IsOrderedMedianDualFeasible ![1, 2, 4] ![5, 1, 3] ![10, 1, 4] ![0, 2, 10] ∧
      (∑ i : Fin 3, (![10, 1, 4] : Fin 3 → ℝ) i) +
        (∑ k : Fin 3, (![0, 2, 10] : Fin 3 → ℝ) k) =
        orderedMedian ![1, 2, 4] ![5, 1, 3] := by
  refine ⟨?_, ?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num
  · rw [orderedMedian_fin3_witness, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

private lemma orderedMedian_fin2_two_zero_zero_one :
    orderedMedian ![2, 0] ![0, 1] = 0 := by
  have hmono : Monotone (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [orderedMedian_of_monotone ![2, 0] hmono, Fin.sum_univ_two]
  norm_num

/-- Sharpness of `Monotone lam` for subadditivity (`orderedMedian_add_le`): for the non-monotone
nonnegative weight vector `lam = ![2, 0]` on `Fin 2` (twice the minimum coordinate), subadditivity
fails on `x = ![0, 1]` and `y = ![1, 0]` (`2 > 0 + 0`). -/
theorem not_orderedMedian_add_le_fin2_antitone :
    ¬ (orderedMedian ![2, 0] (![0, 1] + ![1, 0]) ≤
        orderedMedian ![2, 0] ![0, 1] + orderedMedian ![2, 0] ![1, 0]) := by
  have h10 : orderedMedian ![2, 0] ![1, 0] = 0 := by
    have hcomp : (![1, 0] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1 := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp, orderedMedian_comp_perm, orderedMedian_fin2_two_zero_zero_one]
  have hsum_eq : (![0, 1] + ![1, 0] : Fin 2 → ℝ) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> norm_num
  have h11 : orderedMedian ![2, 0] (![0, 1] + ![1, 0]) = 2 := by
    rw [hsum_eq, orderedMedian_const, Fin.sum_univ_two]
    norm_num
  rw [h11, orderedMedian_fin2_two_zero_zero_one, h10]
  norm_num

/-- Sharpness of `Monotone lam` for strong LP duality (`exists_isOrderedMedianDualFeasible_eq`):
for `lam = ![2, 0]` and `x = ![0, 1]` on `Fin 2`, every dual-feasible pair `(u, v)` satisfies
`(∑ i, u i) + (∑ k, v k) ≥ 2 > 0 = orderedMedian ![2, 0] ![0, 1]`, producing a strict duality
gap. -/
theorem not_exists_isOrderedMedianDualFeasible_eq_fin2_antitone :
    ¬ ∃ u v : Fin 2 → ℝ, IsOrderedMedianDualFeasible ![2, 0] ![0, 1] u v ∧
      (∑ i : Fin 2, u i) + (∑ k : Fin 2, v k) = orderedMedian ![2, 0] ![0, 1] := by
  rintro ⟨u, v, huv, hEq⟩
  have h10 : (2 : ℝ) ≤ u 1 + v 0 := by
    simpa using huv 1 0
  have h01 : (0 : ℝ) ≤ u 0 + v 1 := by
    simpa using huv 0 1
  rw [orderedMedian_fin2_two_zero_zero_one, Fin.sum_univ_two, Fin.sum_univ_two] at hEq
  linarith

end SpecializationsAndWitnesses

end Optimization
