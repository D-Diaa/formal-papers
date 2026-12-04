/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Block-Coordinate Frank–Wolfe Optimization, Product Curvature, and Expected Sublinear Rates

Projection-free block-coordinate conditional-gradient optimization over Cartesian products
`Set.univ.pi M ⊆ ∀ i : Fin n, E i` of convex subsets in real vector spaces, following
Lacoste-Julien, Jaggi, Schmidt, and Pletscher (2013) and Jaggi (2013):

1. **Open-loop block step sizes**: `Optimization.blockFrankWolfeStepSize`
   (`γ_k = 2n / (k + 2n)`), initial and boundary evaluations, recovery of
   `TauCeti.frankWolfeStepSize` at `n = 1`, unit-interval bounds, and nonnegativity of the
   one-step contraction factor `1 - γ_k / n`.
2. **Coordinate-block convex updates and product differentials**: `Optimization.blockConvexUpdate`
   updating block `i` toward `s ∈ M i` with step size `γ`, single-coordinate perturbation
   identity `Optimization.blockConvexUpdate_eq_add_smul_single`, product convexity preservation
   `Optimization.blockConvexUpdate_mem_pi`, and block-sum linear functional
   `Optimization.productLinearForm`.
3. **Block linearization gap and additive product decomposition**:
   `Optimization.blockFrankWolfeGap`, exact linear-minimization evaluation
   `Optimization.blockFrankWolfeGap_eq_of_isLinearMin`, additive product-domain decomposition
   `Optimization.frankWolfeGap_pi_eq_sum_blockFrankWolfeGap`, and primal suboptimality bound
   `Optimization.sub_le_sum_block_gap`.
4. **Block and product Jaggi curvature**: `Optimization.HasBlockJaggiCurvatureOn`, exact
   supremum curvature constants `Optimization.blockJaggiCurvature` and
   `Optimization.productJaggiCurvature`, sharpness and upper-bound characterizations, and
   dominance by ambient `TauCeti.HasJaggiCurvatureOn`.
5. **Uniform stochastic trajectory and `O(n / (k + 2n))` expected suboptimality rate**:
   finite-horizon uniform block-sampling law `Optimization.uniformBCFWPathPMF` on
   `Fin k → Fin n`, recursive trajectory `Optimization.uniformBCFWIter`, one-step expected
   recurrence `Optimization.uniformBCFW_one_step_expected_sub_le`, and expected primal
   suboptimality bound `Optimization.expected_sub_le_of_uniformBCFW` for all `k : ℕ`.
6. **Concrete two-block quadratic witnesses**: exact curvature constant `2` per block (total
   product curvature `4`), sharpness failure at constant `1`, and instantiated expected
   convergence bound on `Set.Icc (0 : ℝ) 1` over `Fin 2 → ℝ`.

## Main declarations

* `Optimization.blockFrankWolfeStepSize`, `Optimization.blockConvexUpdate`,
  `Optimization.productLinearForm`: open-loop block step size, single-block convex update, and
  summed product linear functional.
* `Optimization.blockFrankWolfeGap`, `Optimization.frankWolfeGap_pi_eq_sum_blockFrankWolfeGap`,
  `Optimization.frankWolfeGap_pi_eq_sum_of_isLinearMin`, `Optimization.sub_le_sum_block_gap`:
  coordinate-block Frank–Wolfe duality gap and additive decomposition over `Set.univ.pi M`.
* `Optimization.HasBlockJaggiCurvatureOn`, `Optimization.blockJaggiCurvature`,
  `Optimization.productJaggiCurvature`,
  `Optimization.hasBlockJaggiCurvatureOn_blockJaggiCurvature`,
  `Optimization.hasBlockJaggiCurvatureOn_of_hasJaggiCurvatureOn`: block-coordinate and total
  product Jaggi curvature predicates and supremum constants.
* `Optimization.uniformBCFWPathPMF`, `Optimization.integral_uniformBCFWPathPMF`,
  `Optimization.uniformBCFWIter`, `Optimization.uniformBCFWIter_mem_pi`,
  `Optimization.uniformBCFW_one_step_expected_sub_le`,
  `Optimization.expected_sub_le_of_uniformBCFW`: uniform block-sampling path measure, trajectory
  feasibility, one-step expected recurrence, and global sublinear convergence rate.
* `Optimization.hasBlockJaggiCurvatureOn_fin2_sum_sq`,
  `Optimization.not_hasBlockJaggiCurvatureOn_fin2_sum_sq_one`,
  `Optimization.blockJaggiCurvature_fin2_sum_sq`,
  `Optimization.productJaggiCurvature_fin2_sum_sq`,
  `Optimization.expected_sq_norm_le_uniformBCFW_fin2`: two-block sharpness and non-vacuity
  witnesses on `Fin 2 → ℝ`.
-/

public section

noncomputable section

open Set BigOperators
open scoped ENNReal

namespace Optimization

/-! ### Open-loop block step sizes -/

section StepSize

/-- Open-loop *block-coordinate Frank–Wolfe step size* `γ_k = 2n / (k + 2n)` for `n` blocks at
iteration `k : ℕ`. -/
def blockFrankWolfeStepSize (n k : ℕ) : ℝ :=
  (2 * (n : ℝ)) / ((k : ℝ) + 2 * (n : ℝ))

/-- Defining formula of `blockFrankWolfeStepSize`. -/
theorem blockFrankWolfeStepSize_def (n k : ℕ) :
    blockFrankWolfeStepSize n k = (2 * (n : ℝ)) / ((k : ℝ) + 2 * (n : ℝ)) := by
  rfl

/-- At iteration `k = 0` with `n ≠ 0`, the block step size equals `1`. -/
@[simp, grind =]
theorem blockFrankWolfeStepSize_zero {n : ℕ} [NeZero n] :
    blockFrankWolfeStepSize n 0 = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [blockFrankWolfeStepSize_def, Nat.cast_zero, zero_add, div_self (mul_ne_zero two_ne_zero hn)]

/-- For `n = 0` blocks, `blockFrankWolfeStepSize 0 k` vanishes. -/
@[simp, grind =]
theorem blockFrankWolfeStepSize_zero_left (k : ℕ) :
    blockFrankWolfeStepSize 0 k = 0 := by
  simp [blockFrankWolfeStepSize]

/-- For a single block `n = 1`, `blockFrankWolfeStepSize 1 k` coincides with the standard
conditional-gradient step size `TauCeti.frankWolfeStepSize k = 2 / (k + 2)`. -/
@[simp, grind =]
theorem blockFrankWolfeStepSize_one_left (k : ℕ) :
    blockFrankWolfeStepSize 1 k = TauCeti.frankWolfeStepSize k := by
  rw [blockFrankWolfeStepSize_def, TauCeti.frankWolfeStepSize_def]
  norm_num

/-- For `n ≠ 0`, every open-loop block step size `2n / (k + 2n)` is strictly positive. -/
theorem blockFrankWolfeStepSize_pos {n : ℕ} [NeZero n] (k : ℕ) :
    0 < blockFrankWolfeStepSize n k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [blockFrankWolfeStepSize_def]
  positivity

/-- Every open-loop block step size is nonnegative. -/
theorem blockFrankWolfeStepSize_nonneg (n k : ℕ) :
    0 ≤ blockFrankWolfeStepSize n k := by
  rw [blockFrankWolfeStepSize_def]
  positivity

/-- Every open-loop block step size is at most `1`. -/
theorem blockFrankWolfeStepSize_le_one (n k : ℕ) :
    blockFrankWolfeStepSize n k ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [blockFrankWolfeStepSize_def, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Every open-loop block step size lies in `[0, 1]`. -/
theorem blockFrankWolfeStepSize_mem_Icc (n k : ℕ) :
    blockFrankWolfeStepSize n k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨blockFrankWolfeStepSize_nonneg n k, blockFrankWolfeStepSize_le_one n k⟩

/-- For `n ≠ 0`, the expected one-step contraction coefficient `1 - γ_k / n` is nonnegative. -/
theorem one_sub_div_natCast_blockFrankWolfeStepSize_nonneg {n : ℕ} [NeZero n] (k : ℕ) :
    0 ≤ 1 - blockFrankWolfeStepSize n k / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hdiv : blockFrankWolfeStepSize n k / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact (blockFrankWolfeStepSize_le_one n k).trans hn1
  linarith

end StepSize

/-! ### Coordinate-block convex updates and product differentials -/

section BlockUpdate

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Coordinate-block convex combination updating block `i : Fin n` of `x` to
`(1 - γ) • x i + γ • s` while leaving all other blocks `j ≠ i` unchanged. -/
def blockConvexUpdate (x : ∀ i, E i) (i : Fin n) (s : E i) (γ : ℝ) : ∀ j, E j :=
  Function.update x i ((1 - γ) • x i + γ • s)

/-- Defining formula of `blockConvexUpdate`. -/
theorem blockConvexUpdate_def (x : ∀ i, E i) (i : Fin n) (s : E i) (γ : ℝ) :
    blockConvexUpdate x i s γ = Function.update x i ((1 - γ) • x i + γ • s) := by
  rfl

@[simp, grind =]
theorem blockConvexUpdate_apply_same (x : ∀ i, E i) (i : Fin n) (s : E i) (γ : ℝ) :
    blockConvexUpdate x i s γ i = (1 - γ) • x i + γ • s := by
  simp [blockConvexUpdate]

@[simp, grind =]
theorem blockConvexUpdate_apply_ne (x : ∀ i, E i) {i j : Fin n} (s : E i) (γ : ℝ) (hij : j ≠ i) :
    blockConvexUpdate x i s γ j = x j := by
  simp [blockConvexUpdate, hij]

@[simp, grind =]
theorem blockConvexUpdate_zero (x : ∀ i, E i) (i : Fin n) (s : E i) :
    blockConvexUpdate x i s 0 = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

@[simp, grind =]
theorem blockConvexUpdate_one (x : ∀ i, E i) (i : Fin n) (s : E i) :
    blockConvexUpdate x i s 1 = Function.update x i s := by
  simp [blockConvexUpdate]

/-- Updating block `i` toward its current coordinate `x i` leaves `x` unchanged for every `γ`. -/
theorem blockConvexUpdate_self (x : ∀ i, E i) (i : Fin n) (γ : ℝ) :
    blockConvexUpdate x i (x i) γ = x := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [blockConvexUpdate_apply_same, sub_smul, one_smul, sub_add_cancel]
  · exact blockConvexUpdate_apply_ne x (x i) γ hj

/-- Representation of `blockConvexUpdate x i s γ` as a single-block rank-one perturbation
`x + γ • Pi.single i (s - x i)` in the product space `∀ j, E j`. -/
theorem blockConvexUpdate_eq_add_smul_single (x : ∀ i, E i) (i : Fin n) (s : E i) (γ : ℝ) :
    blockConvexUpdate x i s γ = x + γ • Pi.single i (s - x i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [blockConvexUpdate_apply_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      sub_smul, smul_sub, one_smul]
    abel
  · simp [hj]

/-- Coordinate-block updates with `s ∈ M i` and `γ ∈ [0, 1]` preserve membership in the Cartesian
product `Set.univ.pi M` whenever each block `M i` is convex. -/
theorem blockConvexUpdate_mem_pi {M : ∀ i, Set (E i)} (hM : ∀ i, Convex ℝ (M i))
    {x : ∀ i, E i} (hx : x ∈ Set.univ.pi M) {i : Fin n} {s : E i} (hs : s ∈ M i)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    blockConvexUpdate x i s γ ∈ Set.univ.pi M := by
  intro j _
  by_cases hj : j = i
  · subst hj
    rw [blockConvexUpdate_apply_same]
    exact (hM j) (hx j trivial) hs (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel 1 γ)
  · rw [blockConvexUpdate_apply_ne x s γ hj]
    exact hx j trivial

/-- Product linear functional `v ↦ ∑ i, df x i (v i)` assembled from block partial differentials
`df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ` at `x`. -/
def productLinearForm (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (x : ∀ i, E i) :
    (∀ i, E i) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (df x i).comp (LinearMap.proj i)

/-- Decomposition of `productLinearForm df x` as a sum of coordinate-projected linear maps. -/
theorem productLinearForm_def (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (x : ∀ i, E i) :
    productLinearForm df x = ∑ i : Fin n, (df x i).comp (LinearMap.proj i) := by
  rfl

@[simp, grind =]
theorem productLinearForm_apply (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (x v : ∀ i, E i) :
    productLinearForm df x v = ∑ i : Fin n, df x i (v i) := by
  simp [productLinearForm]

end BlockUpdate

/-! ### Block linearization gap and additive product decomposition -/

section BlockGap

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Coordinate-block *Frank–Wolfe linearization duality gap*
`sup_{z ∈ M i} df x i (x i - z)` on block `i : Fin n`, defined via `TauCeti.frankWolfeGap`. -/
def blockFrankWolfeGap (M : ∀ i, Set (E i)) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (x : ∀ i, E i) (i : Fin n) : ℝ :=
  TauCeti.frankWolfeGap (M i) (fun _ ↦ df x i) (x i)

/-- Defining formula of `blockFrankWolfeGap` in terms of `TauCeti.frankWolfeGap`. -/
theorem blockFrankWolfeGap_def (M : ∀ i, Set (E i)) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ)
    (x : ∀ i, E i) (i : Fin n) :
    blockFrankWolfeGap M df x i = TauCeti.frankWolfeGap (M i) (fun _ ↦ df x i) (x i) := by
  rfl

private lemma bddAbove_block_image_of_isLinearMin {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x : ∀ i, E i} {i : Fin n} {s : E i}
    (hmin : ∀ z ∈ M i, df x i s ≤ df x i z) :
    BddAbove ((fun z ↦ df x i (x i - z)) '' M i) := by
  refine ⟨df x i (x i - s), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [map_sub]
  linarith [hmin z hz]

/-- Whenever `s ∈ M i` minimizes `z ↦ df x i z` over `M i`, the `i`-th block Frank–Wolfe gap
equals `df x i (x i - s)`. -/
theorem blockFrankWolfeGap_eq_of_isLinearMin {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x : ∀ i, E i} {i : Fin n} {s : E i}
    (hs : s ∈ M i) (hmin : ∀ z ∈ M i, df x i s ≤ df x i z) :
    blockFrankWolfeGap M df x i = df x i (x i - s) := by
  have hbdd := bddAbove_block_image_of_isLinearMin (M := M) (df := df) (x := x) hmin
  rw [blockFrankWolfeGap_def]
  refine le_antisymm ?_ (TauCeti.le_frankWolfeGap (df := fun _ ↦ df x i) hbdd hs)
  refine (TauCeti.frankWolfeGap_le_iff (df := fun _ ↦ df x i) ⟨s, hs⟩ hbdd).2 fun z hz ↦ ?_
  simp only [map_sub]
  linarith [hmin z hz]

/-- When `x i ∈ M i` and `s ∈ M i` minimizes `z ↦ df x i z` over `M i`, both `df x i (x i - s)`
and `blockFrankWolfeGap M df x i` are nonnegative. -/
theorem blockFrankWolfeGap_nonneg_of_isLinearMin {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x : ∀ i, E i} {i : Fin n} {s : E i}
    (hx : x i ∈ M i) (hs : s ∈ M i) (hmin : ∀ z ∈ M i, df x i s ≤ df x i z) :
    0 ≤ df x i (x i - s) ∧ 0 ≤ blockFrankWolfeGap M df x i := by
  have hnn : 0 ≤ df x i (x i - s) := by
    rw [map_sub]
    linarith [hmin (x i) hx]
  exact ⟨hnn, by rwa [blockFrankWolfeGap_eq_of_isLinearMin hs hmin]⟩

/-- **Additive decomposition of the Frank–Wolfe duality gap on product domains.** When every block
`M i` is nonempty and its linearization image `z ↦ df x i (x i - z)` is bounded above, the global
Frank–Wolfe gap on `Set.univ.pi M` equals the sum of the block Frank–Wolfe gaps. -/
theorem frankWolfeGap_pi_eq_sum_blockFrankWolfeGap {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x : ∀ i, E i}
    (hne : ∀ i, (M i).Nonempty)
    (hbdd : ∀ i, BddAbove ((fun z ↦ df x i (x i - z)) '' M i)) :
    TauCeti.frankWolfeGap (Set.univ.pi M) (productLinearForm df) x =
      ∑ i : Fin n, blockFrankWolfeGap M df x i := by
  choose z₀ hz₀ using hne
  have hpi_ne : (Set.univ.pi M).Nonempty := ⟨z₀, fun i _ ↦ hz₀ i⟩
  have hpt_le : ∀ z ∈ Set.univ.pi M,
      productLinearForm df x (x - z) ≤ ∑ i : Fin n, blockFrankWolfeGap M df x i := by
    intro z hz
    rw [productLinearForm_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.sub_apply, blockFrankWolfeGap_def]
    exact TauCeti.le_frankWolfeGap (df := fun _ ↦ df x i) (hbdd i) (hz i trivial)
  have hpi_bdd : BddAbove ((fun z ↦ productLinearForm df x (x - z)) '' Set.univ.pi M) := by
    refine ⟨∑ i : Fin n, blockFrankWolfeGap M df x i, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hpt_le z hz
  refine le_antisymm
    ((TauCeti.frankWolfeGap_le_iff hpi_ne hpi_bdd).2 hpt_le) ?_
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hz₀_val : productLinearForm df x (x - z₀) = 0 := by simp [productLinearForm]
    linarith [TauCeti.le_frankWolfeGap hpi_bdd (show z₀ ∈ Set.univ.pi M from fun i _ ↦ hz₀ i)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex : ∀ i : Fin n, ∃ w ∈ M i,
        blockFrankWolfeGap M df x i - ε / (n : ℝ) < df x i (x i - w) := fun i ↦ by
      have hδ : 0 < ε / (n : ℝ) := div_pos hε hn_pos
      have hlt : blockFrankWolfeGap M df x i - ε / (n : ℝ) <
          sSup ((fun z ↦ df x i (x i - z)) '' M i) := by
        rw [← TauCeti.frankWolfeGap_def (M i) (fun _ ↦ df x i) (x i), ← blockFrankWolfeGap_def]
        linarith
      obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ :=
        exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨z₀ i, hz₀ i⟩) hlt
      exact ⟨w, hw, hw_gt⟩
    choose w hw_mem hw_gt using hex
    have hw_pi : w ∈ Set.univ.pi M := fun i _ ↦ hw_mem i
    have hle_gap := TauCeti.le_frankWolfeGap hpi_bdd hw_pi
    have hsum_gt : (∑ i : Fin n, blockFrankWolfeGap M df x i) - ε ≤
        productLinearForm df x (x - w) := by
      have hsum_le : ∑ i : Fin n, (blockFrankWolfeGap M df x i - ε / (n : ℝ)) ≤
          ∑ i : Fin n, df x i (x i - w i) :=
        Finset.sum_le_sum fun i _ ↦ (hw_gt i).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hsum_le
      simpa [productLinearForm_apply] using hsum_le
    linarith

/-- Product duality-gap decomposition specialized to block linear-minimization witnesses
`s : ∀ i, E i`. -/
theorem frankWolfeGap_pi_eq_sum_of_isLinearMin {M : ∀ i, Set (E i)}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x s : ∀ i, E i}
    (hs : ∀ i, s i ∈ M i ∧ ∀ z ∈ M i, df x i (s i) ≤ df x i z) :
    TauCeti.frankWolfeGap (Set.univ.pi M) (productLinearForm df) x =
      ∑ i : Fin n, df x i (x i - s i) := by
  rw [frankWolfeGap_pi_eq_sum_blockFrankWolfeGap (fun i ↦ ⟨s i, (hs i).1⟩)
    (fun i ↦ bddAbove_block_image_of_isLinearMin (hs i).2)]
  exact Finset.sum_congr rfl fun i _ ↦ blockFrankWolfeGap_eq_of_isLinearMin (hs i).1 (hs i).2

/-- **Block-sum primal suboptimality certificate.** Under first-order convexity of `f` on
`Set.univ.pi M` with block differentials `df`, any block linear-minimization tuple `s` at
`x ∈ Set.univ.pi M` bounds `f x - f z ≤ ∑ i, df x i (x i - s i)` for every `z ∈ Set.univ.pi M`. -/
theorem sub_le_sum_block_gap {M : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x z s : ∀ i, E i}
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx : x ∈ Set.univ.pi M) (hz : z ∈ Set.univ.pi M)
    (hs : ∀ i, s i ∈ M i ∧ ∀ w_i ∈ M i, df x i (s i) ≤ df x i w_i) :
    f x - f z ≤ ∑ i : Fin n, df x i (x i - s i) := by
  have hconv := hsupp x hx z hz
  have hneg : ∑ i : Fin n, df x i (x i - z i) = -∑ i : Fin n, df x i (z i - x i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_neg, neg_sub]
  have hdom : ∑ i : Fin n, df x i (x i - z i) ≤ ∑ i : Fin n, df x i (x i - s i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [map_sub]
    linarith [(hs i).2 (z i) (hz i trivial)]
  linarith

end BlockGap

/-! ### Block and product Jaggi curvature -/

section BlockCurvature

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- *Block-coordinate Jaggi curvature condition* on `Set.univ.pi M` with block constants
`Cblock : Fin n → ℝ`: each `Cblock i ≥ 0`, and for every `x ∈ Set.univ.pi M`, block `i : Fin n`,
`s ∈ M i`, and `γ ∈ [0, 1]`,
`f (blockConvexUpdate x i s γ) ≤ f x + γ * df x i (s - x i) + Cblock i / 2 * γ ^ 2`. -/
def HasBlockJaggiCurvatureOn (M : ∀ i, Set (E i)) (Cblock : Fin n → ℝ)
    (f : (∀ i, E i) → ℝ) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) : Prop :=
  (∀ i, 0 ≤ Cblock i) ∧
    ∀ x ∈ Set.univ.pi M, ∀ (i : Fin n), ∀ s ∈ M i, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      f (blockConvexUpdate x i s γ) ≤ f x + γ * df x i (s - x i) + Cblock i / 2 * γ ^ 2

/-- Defining equivalence for `HasBlockJaggiCurvatureOn`. -/
theorem hasBlockJaggiCurvatureOn_def (M : ∀ i, Set (E i)) (Cblock : Fin n → ℝ)
    (f : (∀ i, E i) → ℝ) (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) :
    HasBlockJaggiCurvatureOn M Cblock f df ↔
      (∀ i, 0 ≤ Cblock i) ∧
        ∀ x ∈ Set.univ.pi M, ∀ (i : Fin n), ∀ s ∈ M i, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          f (blockConvexUpdate x i s γ) ≤ f x + γ * df x i (s - x i) + Cblock i / 2 * γ ^ 2 := by
  rfl

/-- Characterization of `HasBlockJaggiCurvatureOn` (implicit-argument variant of
`hasBlockJaggiCurvatureOn_def`). -/
theorem hasBlockJaggiCurvatureOn_iff {M : ∀ i, Set (E i)} {Cblock : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} :
    HasBlockJaggiCurvatureOn M Cblock f df ↔
      (∀ i, 0 ≤ Cblock i) ∧
        ∀ x ∈ Set.univ.pi M, ∀ (i : Fin n), ∀ s ∈ M i, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
          f (blockConvexUpdate x i s γ) ≤ f x + γ * df x i (s - x i) + Cblock i / 2 * γ ^ 2 :=
  hasBlockJaggiCurvatureOn_def M Cblock f df

/-- Nonnegativity `0 ≤ Cblock i` of every coordinate curvature constant. -/
theorem HasBlockJaggiCurvatureOn.nonneg {M : ∀ i, Set (E i)} {Cblock : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : HasBlockJaggiCurvatureOn M Cblock f df) (i : Fin n) :
    0 ≤ Cblock i := by
  exact h.1 i

/-- Single-block quadratic upper-bound projection of `HasBlockJaggiCurvatureOn`. -/
theorem HasBlockJaggiCurvatureOn.bound {M : ∀ i, Set (E i)} {Cblock : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : HasBlockJaggiCurvatureOn M Cblock f df) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi M)
    (i : Fin n) {s : E i} (hs : s ∈ M i) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    f (blockConvexUpdate x i s γ) ≤ f x + γ * df x i (s - x i) + Cblock i / 2 * γ ^ 2 := by
  exact h.2 x hx i s hs γ hγ

/-- Monotonicity of `HasBlockJaggiCurvatureOn` under shrinking block sets `M' i ⊆ M i` and
increasing curvature bounds `Cblock i ≤ Cblock' i`. -/
theorem HasBlockJaggiCurvatureOn.mono {M M' : ∀ i, Set (E i)} {Cblock Cblock' : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : HasBlockJaggiCurvatureOn M Cblock f df) (hsub : ∀ i, M' i ⊆ M i)
    (hle : ∀ i, Cblock i ≤ Cblock' i) :
    HasBlockJaggiCurvatureOn M' Cblock' f df := by
  refine ⟨fun i ↦ (h.1 i).trans (hle i), fun x hx i s hs γ hγ ↦ ?_⟩
  have hxM : x ∈ Set.univ.pi M := fun j _ ↦ hsub j (hx j trivial)
  refine (h.2 x hxM i s (hsub i hs) γ hγ).trans ?_
  have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hi := hle i
  nlinarith

/-- Exact supremum *coordinate-block Jaggi curvature constant* `C_f^{(i)}` of `(f, df)` on block
`i : Fin n` over `Set.univ.pi M`. -/
def blockJaggiCurvature (M : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (i : Fin n) : ℝ :=
  sSup { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
    q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) }

/-- Defining formula of `blockJaggiCurvature`. -/
theorem blockJaggiCurvature_def (M : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (i : Fin n) :
    blockJaggiCurvature M f df i =
      sSup { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
        q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) } := by
  rfl

/-- Total *product Jaggi curvature constant* `C_f^⊗ = ∑ i, blockJaggiCurvature M f df i` across
all `n` coordinate blocks. -/
def productJaggiCurvature (M : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i : Fin n, blockJaggiCurvature M f df i

/-- Defining formula of `productJaggiCurvature`. -/
theorem productJaggiCurvature_def (M : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) :
    productJaggiCurvature M f df = ∑ i : Fin n, blockJaggiCurvature M f df i := by
  rfl

private lemma zero_mem_blockCurvatureSet {M : ∀ i, Set (E i)}
    (hne : (Set.univ.pi M).Nonempty) (f : (∀ i, E i) → ℝ)
    (df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ) (i : Fin n) :
    (0 : ℝ) ∈ { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
      q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) } := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, x i, hx i trivial, 1, ⟨one_pos, le_rfl⟩, ?_⟩
  simp [blockConvexUpdate_self]

/-- Nonnegativity of `blockJaggiCurvature M f df i` whenever the defining difference-quotient set
is bounded above (attained at `s = x i`, `γ = 1` when `Set.univ.pi M` is nonempty, and via
`sSup ∅ = 0` otherwise). -/
theorem blockJaggiCurvature_nonneg {M : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {i : Fin n}
    (hbdd : BddAbove { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
      q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) }) :
    0 ≤ blockJaggiCurvature M f df i := by
  by_cases hne : (Set.univ.pi M).Nonempty
  · rw [blockJaggiCurvature_def]
    exact le_csSup hbdd (zero_mem_blockCurvatureSet hne f df i)
  · have hemp : { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
        q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) } = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact hne ⟨x, hx⟩
    rw [blockJaggiCurvature_def, hemp, Real.sSup_empty]

/-- Least-upper-bound property of `blockJaggiCurvature M f df i` for any nonnegative upper bound
`C` on the block curvature ratios over `γ ∈ (0, 1]`. -/
theorem blockJaggiCurvature_le_of_upper_bound {M : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {i : Fin n} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Set.univ.pi M, ∀ s ∈ M i, ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) ≤ C) :
    blockJaggiCurvature M f df i ≤ C := by
  rw [blockJaggiCurvature_def]
  set S := { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
    q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) }
  rcases S.eq_empty_or_nonempty with hemp | hSno
  · rw [hemp, Real.sSup_empty]
    exact hC0
  · refine csSup_le hSno ?_
    rintro _ ⟨x, hx, s, hs, γ, hγ, rfl⟩
    exact hC x hx s hs γ hγ

/-- Whenever every block's curvature-ratio set has a finite upper bound `C i`, the exact supremum
constants `blockJaggiCurvature M f df` satisfy `HasBlockJaggiCurvatureOn`. -/
theorem hasBlockJaggiCurvatureOn_blockJaggiCurvature {M : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (hbdd : ∀ i, ∃ C : ℝ, ∀ x ∈ Set.univ.pi M, ∀ s ∈ M i, ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) ≤ C) :
    HasBlockJaggiCurvatureOn M (blockJaggiCurvature M f df) f df := by
  have hBddSet : ∀ i, BddAbove { q : ℝ | ∃ x ∈ Set.univ.pi M, ∃ s ∈ M i,
      ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
      q = 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) } := fun i ↦ by
    obtain ⟨C, hC⟩ := hbdd i
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, s, hs, γ, hγ, rfl⟩
    exact hC x hx s hs γ hγ
  refine ⟨fun i ↦ blockJaggiCurvature_nonneg (hBddSet i), fun x hx i s hs γ hγ ↦ ?_⟩
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · simp
  · have hmem : 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) ∈
        { q : ℝ | ∃ x' ∈ Set.univ.pi M, ∃ s' ∈ M i, ∃ γ' ∈ Set.Ioc (0 : ℝ) 1,
          q = 2 / γ' ^ 2 * (f (blockConvexUpdate x' i s' γ') - f x' - γ' * df x' i (s' - x' i)) } :=
      ⟨x, hx, s, hs, γ, ⟨hγ_pos, hγ.2⟩, rfl⟩
    have hle : 2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i)) ≤
        blockJaggiCurvature M f df i := by
      rw [blockJaggiCurvature_def]
      exact le_csSup (hBddSet i) hmem
    have hsq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ_pos
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hsq_pos.le zero_le_two)
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    have hsimp : γ ^ 2 / 2 *
        (2 / γ ^ 2 * (f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i))) =
        f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i) := by
      field_simp [hγ_ne]
    linarith

/-- Minimality of `blockJaggiCurvature M f df i` among all valid `HasBlockJaggiCurvatureOn`
bounds `Cblock`. -/
theorem blockJaggiCurvature_le_of_hasBlockJaggiCurvatureOn {M : ∀ i, Set (E i)}
    {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : HasBlockJaggiCurvatureOn M Cblock f df) (i : Fin n) :
    blockJaggiCurvature M f df i ≤ Cblock i := by
  refine blockJaggiCurvature_le_of_upper_bound (h.nonneg i) fun x hx s hs γ hγ ↦ ?_
  have hb := h.bound hx i hs ⟨hγ.1.le, hγ.2⟩
  have hsub : f (blockConvexUpdate x i s γ) - f x - γ * df x i (s - x i) ≤
    Cblock i / 2 * γ ^ 2 := by
    linarith
  have hsq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ.1
  have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_two hsq_pos.le)
  have hγ_ne : γ ≠ 0 := hγ.1.ne'
  have hrhs : 2 / γ ^ 2 * (Cblock i / 2 * γ ^ 2) = Cblock i := by field_simp [hγ_ne]
  linarith

/-- Minimality of `productJaggiCurvature M f df` relative to `∑ i, Cblock i` under
`HasBlockJaggiCurvatureOn M Cblock f df`. -/
theorem productJaggiCurvature_le_sum_of_hasBlockJaggiCurvatureOn {M : ∀ i, Set (E i)}
    {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : HasBlockJaggiCurvatureOn M Cblock f df) :
    productJaggiCurvature M f df ≤ ∑ i : Fin n, Cblock i :=
  Finset.sum_le_sum fun i _ ↦ blockJaggiCurvature_le_of_hasBlockJaggiCurvatureOn h i

/-- **Ambient Jaggi curvature dominates every coordinate-block Jaggi curvature.** If `(f, df)`
satisfies `TauCeti.HasJaggiCurvatureOn` on `Set.univ.pi M` with constant `Ccurv`, then every
coordinate block satisfies `HasBlockJaggiCurvatureOn` with constant `Ccurv`. -/
theorem hasBlockJaggiCurvatureOn_of_hasJaggiCurvatureOn {M : ∀ i, Set (E i)} {Ccurv : ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : TauCeti.HasJaggiCurvatureOn (Set.univ.pi M) Ccurv f (productLinearForm df)) :
    HasBlockJaggiCurvatureOn M (fun _ ↦ Ccurv) f df := by
  rw [TauCeti.hasJaggiCurvatureOn_iff] at h
  refine ⟨fun _ ↦ h.1, fun x hx i s hs γ hγ ↦ ?_⟩
  let y : ∀ j, E j := Function.update x i s
  have hy : y ∈ Set.univ.pi M := by
    intro j _
    by_cases hj : j = i
    · subst hj; simpa [y] using hs
    · simpa [y, hj] using hx j trivial
  have hsub_single : y - x = Pi.single i (s - x i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [y]
    · simp [y, hj]
  have hupd : blockConvexUpdate x i s γ = x + γ • (y - x) := by
    rw [blockConvexUpdate_eq_add_smul_single, hsub_single]
  have hlin : productLinearForm df x (y - x) = df x i (s - x i) := by
    rw [hsub_single, productLinearForm_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hupd, ← hlin]
  exact h.2 x hx y hy γ hγ

/-- Under ambient `TauCeti.HasJaggiCurvatureOn` on `Set.univ.pi M` with constant `Ccurv`, the
total product curvature satisfies `productJaggiCurvature M f df ≤ n * Ccurv`. -/
theorem productJaggiCurvature_le_mul_of_hasJaggiCurvatureOn {M : ∀ i, Set (E i)} {Ccurv : ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ}
    (h : TauCeti.HasJaggiCurvatureOn (Set.univ.pi M) Ccurv f (productLinearForm df)) :
    productJaggiCurvature M f df ≤ (n : ℝ) * Ccurv := by
  refine (productJaggiCurvature_le_sum_of_hasBlockJaggiCurvatureOn
    (hasBlockJaggiCurvatureOn_of_hasJaggiCurvatureOn h)).trans_eq ?_
  simp [nsmul_eq_mul]

end BlockCurvature

/-! ### Uniform stochastic trajectory and expected sublinear convergence rate -/

section StochasticTrajectory

/-- Uniform probability mass function on `k`-step block-selection paths `Fin k → Fin n` (`n ≠ 0`),
assigning weight `(n ^ k)⁻¹` to each path via `PMF.ofFintype`. -/
def uniformBCFWPathPMF (n : ℕ) [NeZero n] (k : ℕ) : PMF (Fin k → Fin n) :=
  PMF.ofFintype (fun _ ↦ ((n ^ k : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hne0 : ((n ^ k : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n))
    exact ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top (n ^ k)))

/-- Defining `PMF.ofFintype` representation of `uniformBCFWPathPMF`. -/
theorem uniformBCFWPathPMF_def (n : ℕ) [NeZero n] (k : ℕ) :
    ⇑(uniformBCFWPathPMF n k) = fun _ ↦ ((n ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rfl

@[simp, grind =]
theorem uniformBCFWPathPMF_apply (n : ℕ) [NeZero n] (k : ℕ) (ω : Fin k → Fin n) :
    uniformBCFWPathPMF n k ω = ((n ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rfl

/-- Bochner expectation of any real observable `φ : (Fin k → Fin n) → ℝ` under
`(uniformBCFWPathPMF n k).toMeasure` equals the uniform finite average
`((n ^ k : ℕ) : ℝ)⁻¹ * ∑ ω, φ ω`. -/
theorem integral_uniformBCFWPathPMF {n : ℕ} [NeZero n] (k : ℕ) (φ : (Fin k → Fin n) → ℝ) :
    ∫ ω, φ ω ∂(uniformBCFWPathPMF n k).toMeasure =
      ((n ^ k : ℕ) : ℝ)⁻¹ * ∑ ω : Fin k → Fin n, φ ω := by
  rw [PMF.integral_eq_sum]
  simp only [uniformBCFWPathPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum]

section Iterates

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Sample-path iterate `x^{(k)}(ω)` of *uniform block-coordinate Frank–Wolfe* starting at `x₀`
with block linear-minimization oracle `oracle` and open-loop step size
`blockFrankWolfeStepSize n`. -/
def uniformBCFWIter (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i) :
    ∀ k : ℕ, (Fin k → Fin n) → ∀ i, E i
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
      let xk := uniformBCFWIter x₀ oracle k (Fin.init ω)
      blockConvexUpdate xk (ω (Fin.last k)) (oracle xk (ω (Fin.last k)))
        (blockFrankWolfeStepSize n k)

@[simp, grind =]
theorem uniformBCFWIter_zero (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (ω : Fin 0 → Fin n) :
    uniformBCFWIter x₀ oracle 0 ω = x₀ := by
  rfl

@[simp, grind =]
theorem uniformBCFWIter_succ (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (k : ℕ) (ω : Fin (k + 1) → Fin n) :
    uniformBCFWIter x₀ oracle (k + 1) ω =
      blockConvexUpdate (uniformBCFWIter x₀ oracle k (Fin.init ω)) (ω (Fin.last k))
        (oracle (uniformBCFWIter x₀ oracle k (Fin.init ω)) (ω (Fin.last k)))
        (blockFrankWolfeStepSize n k) := by
  rfl

/-- Appending block choice `i : Fin n` to path `ω : Fin k → Fin n` via `Fin.snoc ω i` performs
a single coordinate-block update on block `i` from `uniformBCFWIter x₀ oracle k ω`. -/
theorem uniformBCFWIter_snoc (x₀ : ∀ i, E i) (oracle : (∀ i, E i) → ∀ i, E i)
    (k : ℕ) (ω : Fin k → Fin n) (i : Fin n) :
    uniformBCFWIter x₀ oracle (k + 1) (Fin.snoc ω i) =
      blockConvexUpdate (uniformBCFWIter x₀ oracle k ω) i
        (oracle (uniformBCFWIter x₀ oracle k ω) i) (blockFrankWolfeStepSize n k) := by
  rw [uniformBCFWIter_succ, Fin.init_snoc, Fin.snoc_last]

/-- Every sample-path iterate of `uniformBCFWIter` remains in the convex product domain
`Set.univ.pi M` whenever `x₀ ∈ Set.univ.pi M` and `oracle` maps feasible points into `M i`. -/
theorem uniformBCFWIter_mem_pi {M : ∀ i, Set (E i)} (hM : ∀ i, Convex ℝ (M i))
    {x₀ : ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi M) {oracle : (∀ i, E i) → ∀ i, E i}
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i, oracle x i ∈ M i) (k : ℕ) (ω : Fin k → Fin n) :
    uniformBCFWIter x₀ oracle k ω ∈ Set.univ.pi M := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [uniformBCFWIter_succ]
    have hxk := ih (Fin.init ω)
    exact blockConvexUpdate_mem_pi hM hxk (horacle _ hxk (ω (Fin.last k)))
      (blockFrankWolfeStepSize_mem_Icc n k)

/-- If `xStar` minimizes `f` over `Set.univ.pi M`, the expected primal suboptimality along
`uniformBCFWIter` is nonnegative at every step `k : ℕ`. -/
theorem expected_sub_nonneg_of_uniformBCFW [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {f : (∀ i, E i) → ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i} (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i, oracle x i ∈ M i)
    (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x) (k : ℕ) :
    0 ≤ ∫ ω, f (uniformBCFWIter x₀ oracle k ω) ∂(uniformBCFWPathPMF n k).toMeasure - f xStar := by
  rw [integral_uniformBCFWPathPMF]
  have hn_ne : ((n ^ k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n))
  have hconst : f xStar = ((n ^ k : ℕ) : ℝ)⁻¹ * ∑ _ω : Fin k → Fin n, f xStar := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]
  conv_rhs => rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ ↦ ?_)
  exact sub_nonneg.mpr (hmin _ (uniformBCFWIter_mem_pi hM hx₀ horacle k ω))

private lemma one_step_block_avg_sub_le [NeZero n] {M : ∀ i, Set (E i)} {Cblock : Fin n → ℝ}
    {f : (∀ i, E i) → ℝ} {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x z : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx : x ∈ Set.univ.pi M) (hz : z ∈ Set.univ.pi M)
    (horacle : ∀ y ∈ Set.univ.pi M, ∀ i,
      oracle y i ∈ M i ∧ ∀ w_i ∈ M i, df y i (oracle y i) ≤ df y i w_i)
    (k : ℕ) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n,
        f (blockConvexUpdate x i (oracle x i) (blockFrankWolfeStepSize n k))) - f z ≤
      (1 - blockFrankWolfeStepSize n k / (n : ℝ)) * (f x - f z) +
        (∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2 := by
  set γ := blockFrankWolfeStepSize n k
  have hγ := blockFrankWolfeStepSize_mem_Icc n k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_step : ∑ i : Fin n, f (blockConvexUpdate x i (oracle x i) γ) ≤
      (n : ℝ) * f x - γ * ∑ i : Fin n, df x i (x i - oracle x i) +
        (∑ i : Fin n, Cblock i) / 2 * γ ^ 2 := by
    have heach : ∑ i : Fin n, f (blockConvexUpdate x i (oracle x i) γ) ≤
        ∑ i : Fin n, (f x - γ * df x i (x i - oracle x i) + Cblock i / 2 * γ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := hcurv.bound hx i (horacle x hx i).1 hγ
      have hneg : df x i (oracle x i - x i) = -df x i (x i - oracle x i) := by
        rw [← map_neg, neg_sub]
      rw [hneg] at hb
      linarith
    refine heach.trans_eq ?_
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hgap := sub_le_sum_block_gap hsupp hx hz (horacle x hx)
  have hγ_gap : γ * (f x - f z) ≤ γ * ∑ i : Fin n, df x i (x i - oracle x i) :=
    mul_le_mul_of_nonneg_left hgap hγ.1
  have hdiv := mul_le_mul_of_nonneg_left hsum_step (inv_nonneg.mpr hn_pos.le)
  have hinv_γ : (n : ℝ)⁻¹ * (γ * (f x - f z)) ≤
      (n : ℝ)⁻¹ * (γ * ∑ i : Fin n, df x i (x i - oracle x i)) :=
    mul_le_mul_of_nonneg_left hγ_gap (inv_nonneg.mpr hn_pos.le)
  have halg :
      (n : ℝ)⁻¹ * ((n : ℝ) * f x - γ * (f x - f z) + (∑ i : Fin n, Cblock i) / 2 * γ ^ 2) - f z =
        (1 - γ / (n : ℝ)) * (f x - f z) + (∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * γ ^ 2 := by
    field_simp [hn_pos.ne']
    ring
  linarith

/-- **One-step expected suboptimality recurrence for uniform BCFW.** Under block Jaggi curvature
`Cblock`, first-order convexity on `Set.univ.pi M`, and an exact block LMO `oracle`, every
comparator `z ∈ Set.univ.pi M` and step `k : ℕ` satisfy
`E[f(x^{(k+1)})] - f(z) ≤ (1 - γ_k / n) (E[f(x^{(k)})] - f(z)) + (∑ i, Cblock i) / (2n) * γ_k^2`.
-/
theorem uniformBCFW_one_step_expected_sub_le [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ z : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx₀ : x₀ ∈ Set.univ.pi M) (hz : z ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ w_i ∈ M i, df x i (oracle x i) ≤ df x i w_i)
    (k : ℕ) :
    ∫ ω, f (uniformBCFWIter x₀ oracle (k + 1) ω) ∂(uniformBCFWPathPMF n (k + 1)).toMeasure - f z ≤
      (1 - blockFrankWolfeStepSize n k / (n : ℝ)) *
        (∫ ω, f (uniformBCFWIter x₀ oracle k ω) ∂(uniformBCFWPathPMF n k).toMeasure - f z) +
        (∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2 := by
  rw [integral_uniformBCFWPathPMF, integral_uniformBCFWPathPMF]
  have hsum_split : ∑ ω' : Fin (k + 1) → Fin n, f (uniformBCFWIter x₀ oracle (k + 1) ω') =
      ∑ ω : Fin k → Fin n, ∑ i : Fin n,
        f (blockConvexUpdate (uniformBCFWIter x₀ oracle k ω) i
          (oracle (uniformBCFWIter x₀ oracle k ω) i) (blockFrankWolfeStepSize n k)) := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin n)), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.snocEquiv_apply, uniformBCFWIter_snoc]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnk_ne : ((n ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n))
  have hpow : (((n ^ (k + 1) : ℕ) : ℝ))⁻¹ = ((n ^ k : ℕ) : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    rw [pow_succ, Nat.cast_mul, mul_inv]
  rw [hsum_split, hpow, mul_assoc, Finset.mul_sum]
  have hlhs_eq : ((n ^ k : ℕ) : ℝ)⁻¹ * ∑ ω : Fin k → Fin n,
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          f (blockConvexUpdate (uniformBCFWIter x₀ oracle k ω) i
            (oracle (uniformBCFWIter x₀ oracle k ω) i) (blockFrankWolfeStepSize n k))) - f z =
      ((n ^ k : ℕ) : ℝ)⁻¹ * ∑ ω : Fin k → Fin n,
        (((n : ℝ)⁻¹ * ∑ i : Fin n,
          f (blockConvexUpdate (uniformBCFWIter x₀ oracle k ω) i
            (oracle (uniformBCFWIter x₀ oracle k ω) i)
            (blockFrankWolfeStepSize n k))) - f z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hnk_ne]
  rw [hlhs_eq]
  have hsum_le : ∑ ω : Fin k → Fin n,
        (((n : ℝ)⁻¹ * ∑ i : Fin n,
          f (blockConvexUpdate (uniformBCFWIter x₀ oracle k ω) i
            (oracle (uniformBCFWIter x₀ oracle k ω) i) (blockFrankWolfeStepSize n k))) - f z) ≤
      ∑ ω : Fin k → Fin n,
        ((1 - blockFrankWolfeStepSize n k / (n : ℝ)) *
          (f (uniformBCFWIter x₀ oracle k ω) - f z) +
          (∑ i : Fin n, Cblock i) / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2) := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    exact one_step_block_avg_sub_le hcurv hsupp
      (uniformBCFWIter_mem_pi hM hx₀ (fun y hy i ↦ (horacle y hy i).1) k ω) hz horacle k
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hn_ne, hnk_ne]

/-- **Expected sublinear convergence rate of uniform block-coordinate Frank–Wolfe**
(Lacoste-Julien, Jaggi, Schmidt, and Pletscher, 2013). Under block Jaggi curvature `Cblock`,
first-order convexity on `Set.univ.pi M`, an exact block LMO `oracle`, and a minimizer
`xStar ∈ Set.univ.pi M` of `f` on `Set.univ.pi M`, for all `k : ℕ`,
`E[f(x^{(k)})] - f(xStar) ≤ (2n / (k + 2n)) * ((∑ i, Cblock i) + (f x₀ - f xStar))`. -/
theorem expected_sub_le_of_uniformBCFW [NeZero n] {M : ∀ i, Set (E i)}
    (hM : ∀ i, Convex ℝ (M i)) {Cblock : Fin n → ℝ} {f : (∀ i, E i) → ℝ}
    {df : (∀ i, E i) → ∀ i, E i →ₗ[ℝ] ℝ} {x₀ xStar : ∀ i, E i}
    {oracle : (∀ i, E i) → ∀ i, E i}
    (hcurv : HasBlockJaggiCurvatureOn M Cblock f df)
    (hsupp : ∀ y ∈ Set.univ.pi M, ∀ w ∈ Set.univ.pi M,
      f y + ∑ i : Fin n, df y i (w i - y i) ≤ f w)
    (hx₀ : x₀ ∈ Set.univ.pi M)
    (horacle : ∀ x ∈ Set.univ.pi M, ∀ i,
      oracle x i ∈ M i ∧ ∀ z ∈ M i, df x i (oracle x i) ≤ df x i z)
    (hxStar : xStar ∈ Set.univ.pi M)
    (hmin : ∀ x ∈ Set.univ.pi M, f xStar ≤ f x) (k : ℕ) :
    ∫ ω, f (uniformBCFWIter x₀ oracle k ω) ∂(uniformBCFWPathPMF n k).toMeasure - f xStar ≤
      blockFrankWolfeStepSize n k * ((∑ i : Fin n, Cblock i) + (f x₀ - f xStar)) := by
  set Csum : ℝ := ∑ i : Fin n, Cblock i
  set Ctot : ℝ := Csum + (f x₀ - f xStar)
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ ↦ hcurv.nonneg i
  have hh0_nn : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hmin x₀ hx₀)
  have hCtot_nn : 0 ≤ Ctot := add_nonneg hCsum_nn hh0_nn
  have hCsum_le : Csum ≤ Ctot := le_add_of_nonneg_right hh0_nn
  induction k with
  | zero =>
    rw [integral_uniformBCFWPathPMF, blockFrankWolfeStepSize_zero, one_mul]
    simp only [pow_zero, Nat.cast_one, inv_one, one_mul, uniformBCFWIter_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    linarith
  | succ k ih =>
    have hstep := uniformBCFW_one_step_expected_sub_le hM hcurv hsupp hx₀ hxStar horacle k
    have h1m := one_sub_div_natCast_blockFrankWolfeStepSize_nonneg (n := n) k
    have hmul_ih := mul_le_mul_of_nonneg_left ih h1m
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hquad_le : Csum / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2 ≤
        Ctot / (2 * (n : ℝ)) * blockFrankWolfeStepSize n k ^ 2 := by
      have hsq : 0 ≤ blockFrankWolfeStepSize n k ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hCsum_le (by positivity)) hsq
    set d : ℝ := (k : ℝ) + 2 * (n : ℝ)
    have hd_pos : 0 < d := by positivity
    have hγ_eq : blockFrankWolfeStepSize n k = (2 * (n : ℝ)) / d := by
      rw [blockFrankWolfeStepSize_def]
    have hcomb : ∫ ω, f (uniformBCFWIter x₀ oracle (k + 1) ω)
          ∂(uniformBCFWPathPMF n (k + 1)).toMeasure - f xStar ≤
        (2 * (n : ℝ)) * (d - 1) / d ^ 2 * Ctot := by
      have halg : (1 - ((2 * (n : ℝ)) / d) / (n : ℝ)) * (((2 * (n : ℝ)) / d) * Ctot) +
          Ctot / (2 * (n : ℝ)) * ((2 * (n : ℝ)) / d) ^ 2 =
          (2 * (n : ℝ)) * (d - 1) / d ^ 2 * Ctot := by
        field_simp [hn_pos.ne', hd_pos.ne']
        ring
      rw [hγ_eq] at hstep hmul_ih hquad_le
      linarith
    refine hcomb.trans ?_
    have hd_next : blockFrankWolfeStepSize n (k + 1) = (2 * (n : ℝ)) / (d + 1) := by
      rw [blockFrankWolfeStepSize_def]
      simp only [d, Nat.cast_add, Nat.cast_one]
      ring
    rw [hd_next]
    refine mul_le_mul_of_nonneg_right ?_ hCtot_nn
    rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hsq_ineq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    nlinarith

end Iterates

end StochasticTrajectory

/-! ### Concrete two-block quadratic witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the separable quadratic `x ↦ x 0 ^ 2 + x 1 ^ 2` on the unit
box `Set.univ.pi (fun _ ↦ Set.Icc 0 1)` satisfies `HasBlockJaggiCurvatureOn` with block curvature
constant `2` on each coordinate. -/
theorem hasBlockJaggiCurvatureOn_fin2_sum_sq :
    HasBlockJaggiCurvatureOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) (fun _ ↦ 2)
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      (fun x i ↦ (2 * x i) • LinearMap.id) := by
  refine ⟨fun _ ↦ by norm_num, fun x hx i s hs γ _ ↦ ?_⟩
  have hxi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i trivial
  have hdiff_sq : (s - x i) ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2, hs.1, hs.2]
  have hterm : (s - x i) ^ 2 * γ ^ 2 ≤ (2 : ℝ) / 2 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  fin_cases i
  · simp only [Fin.zero_eta] at hxi hdiff_sq hterm ⊢
    have h0 : blockConvexUpdate x 0 s γ 0 = (1 - γ) * x 0 + γ * s := by simp
    have h1 : blockConvexUpdate x 0 s γ 1 = x 1 := blockConvexUpdate_apply_ne x s γ (by decide)
    rw [h0, h1]
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    linarith [show ((1 - γ) * x 0 + γ * s) ^ 2 =
      x 0 ^ 2 + γ * (2 * x 0 * (s - x 0)) + (s - x 0) ^ 2 * γ ^ 2 by ring]
  · simp only [Fin.mk_one] at hxi hdiff_sq hterm ⊢
    have h0 : blockConvexUpdate x 1 s γ 0 = x 0 := blockConvexUpdate_apply_ne x s γ (by decide)
    have h1 : blockConvexUpdate x 1 s γ 1 = (1 - γ) * x 1 + γ * s := by simp
    rw [h0, h1]
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    linarith [show ((1 - γ) * x 1 + γ * s) ^ 2 =
      x 1 ^ 2 + γ * (2 * x 1 * (s - x 1)) + (s - x 1) ^ 2 * γ ^ 2 by ring]

/-- Sharpness witness on `Fin 2 → ℝ`: `x ↦ x 0 ^ 2 + x 1 ^ 2` on `[0, 1]^2` fails
`HasBlockJaggiCurvatureOn` when the block curvature bound is lowered from `2` to `1`. -/
theorem not_hasBlockJaggiCurvatureOn_fin2_sum_sq_one :
    ¬ HasBlockJaggiCurvatureOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      (fun x i ↦ (2 * x i) • LinearMap.id) := by
  intro h
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hb := h.bound h0_mem 0 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  have hu0 : blockConvexUpdate (0 : Fin 2 → ℝ) 0 1 1 0 = 1 := by simp
  have hu1 : blockConvexUpdate (0 : Fin 2 → ℝ) 0 1 1 1 = 0 :=
    blockConvexUpdate_apply_ne (0 : Fin 2 → ℝ) 1 1 (by decide)
  rw [hu0, hu1] at hb
  simp only [Pi.zero_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at hb
  norm_num at hb

/-- Exact block Jaggi curvature evaluation `C_f^{(i)} = 2` for each block `i : Fin 2` of
`x ↦ x 0 ^ 2 + x 1 ^ 2` on `[0, 1]^2`. -/
theorem blockJaggiCurvature_fin2_sum_sq (i : Fin 2) :
    blockJaggiCurvature (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      (fun x j ↦ (2 * x j) • LinearMap.id) i = 2 := by
  refine le_antisymm
    (blockJaggiCurvature_le_of_hasBlockJaggiCurvatureOn hasBlockJaggiCurvatureOn_fin2_sum_sq i) ?_
  rw [blockJaggiCurvature_def]
  have hbdd : BddAbove { q : ℝ | ∃ x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ γ ∈ Set.Ioc (0 : ℝ) 1,
      q = 2 / γ ^ 2 * (((blockConvexUpdate x i s γ 0) ^ 2 + (blockConvexUpdate x i s γ 1) ^ 2) -
        (x 0 ^ 2 + x 1 ^ 2) - γ * (((2 * x i) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (s - x i))) } := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, s, hs, γ, hγ, rfl⟩
    have hb := hasBlockJaggiCurvatureOn_fin2_sum_sq.bound hx i hs ⟨hγ.1.le, hγ.2⟩
    have hsq : 0 < γ ^ 2 := sq_pos_of_pos hγ.1
    have hγ_ne : γ ≠ 0 := hγ.1.ne'
    have hsub : (blockConvexUpdate x i s γ 0 ^ 2 + blockConvexUpdate x i s γ 1 ^ 2) -
        (x 0 ^ 2 + x 1 ^ 2) - γ * (((2 * x i) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (s - x i)) ≤
        2 / 2 * γ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_two hsq.le)
    have hrhs : 2 / γ ^ 2 * (2 / 2 * γ ^ 2) = 2 := by field_simp [hγ_ne]
    linarith
  refine le_csSup hbdd ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
    1, ⟨one_pos, le_rfl⟩, ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta]
    have hu0 : blockConvexUpdate (0 : Fin 2 → ℝ) 0 1 1 0 = 1 := by simp
    have hu1 : blockConvexUpdate (0 : Fin 2 → ℝ) 0 1 1 1 = 0 :=
      blockConvexUpdate_apply_ne (0 : Fin 2 → ℝ) 1 1 (by decide)
    rw [hu0, hu1]
    simp
  · simp only [Fin.mk_one]
    have hu0 : blockConvexUpdate (0 : Fin 2 → ℝ) 1 1 1 0 = 0 :=
      blockConvexUpdate_apply_ne (0 : Fin 2 → ℝ) 1 1 (by decide)
    have hu1 : blockConvexUpdate (0 : Fin 2 → ℝ) 1 1 1 1 = 1 := by simp
    rw [hu0, hu1]
    simp

/-- Exact total product Jaggi curvature `C_f^⊗ = 4` for `x ↦ x 0 ^ 2 + x 1 ^ 2` on `[0, 1]^2`. -/
theorem productJaggiCurvature_fin2_sum_sq :
    productJaggiCurvature (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
      (fun x j ↦ (2 * x j) • LinearMap.id) = 4 := by
  rw [productJaggiCurvature_def, Fin.sum_univ_two, blockJaggiCurvature_fin2_sum_sq,
    blockJaggiCurvature_fin2_sum_sq]
  norm_num

/-- Concrete joint instantiation of `expected_sub_le_of_uniformBCFW` on `[0, 1]^2 ⊆ Fin 2 → ℝ`
starting at `(1, 1)` with exact block LMO `0` and global minimizer `(0, 0)`, yielding expected
value at most `6 * blockFrankWolfeStepSize 2 k = 24 / (k + 4)` for all `k : ℕ`. -/
theorem expected_sq_norm_le_uniformBCFW_fin2 (k : ℕ) :
    ∫ ω, ((uniformBCFWIter (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 0) k ω 0) ^ 2 +
        (uniformBCFWIter (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 0) k ω 1) ^ 2)
      ∂(uniformBCFWPathPMF 2 k).toMeasure ≤
      blockFrankWolfeStepSize 2 k * 6 := by
  have hmain := expected_sub_le_of_uniformBCFW
    (M := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    (fun _ ↦ convex_Icc 0 1)
    hasBlockJaggiCurvatureOn_fin2_sum_sq
    (fun y _ w _ ↦ by
      rw [Fin.sum_univ_two]
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
      nlinarith [sq_nonneg (w 0 - y 0), sq_nonneg (w 1 - y 1)])
    (x₀ := fun _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (oracle := fun _ _ ↦ 0) (fun x hx i ↦ ⟨⟨le_rfl, zero_le_one⟩, fun z hz ↦ by
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (hx i trivial).1) hz.1⟩)
    (xStar := 0) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun x _ ↦ by simp only [Pi.zero_apply]; norm_num; positivity) k
  rw [Fin.sum_univ_two] at hmain
  norm_num at hmain ⊢
  linarith

end Witnesses

end Optimization

end

end
