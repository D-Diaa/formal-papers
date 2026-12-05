module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dynamic Regret, Block Partitions, Projected Gradient Bounds, and Shrunk-Set Geometry

Foundational infrastructure for non-stationary online convex optimization (Besbes–Gur–Zeevi
block-partition analysis, biased and stochastic projected gradient dynamic regret bounds, and
Flaxman–Kalai–McMahan shrunk-set geometry) in complete real inner product spaces:

1. **Dynamic regret, function sup-variation, and horizon block partitions**: `dynamicRegret`,
   `functionSupVariation`, `blockStart`, `blockEnd`, `blockRange`, `numBlocks`, partition summation
   identity `sum_blockRange_eq_sum_range`, block cardinality and block-count estimates, and the
   Besbes–Gur–Zeevi block-comparator variation bound
   `sum_block_comparator_sub_le_two_mul_variation`.
2. **Projected gradient descent and expected regret bounds**: one-step projected gradient descent
   inequality `inner_le_projectedGradient_step` via `Optimization.metricProj`, block-restarted
   telescoping bound `sum_block_inner_projectedGradient_le`, pathwise biased dynamic regret bound
   `dynamicRegret_projectedGradient_le`, and expected stochastic biased dynamic regret bound
   `integral_dynamicRegret_projectedGradient_le`.
3. **Shrunk feasible set geometry**: `shrunkSet`, membership, inclusion, interior ball margin
   `shrunkSet_add_closedBall_subset`, nonemptiness/closedness/convexity closure properties, and
   Lipschitz convex minimization gap bounds `shrunkSet_smul_le_add_of_convex_lipschitz` and
   `shrunkSet_le_add_of_convex_lipschitz`.
4. **Nontrivial concrete witnesses** on `EuclideanSpace ℝ (Fin 2)`: shrunk unit ball separation and
   optimality gap witness, deterministic time-varying projected gradient dynamic regret witness, and
   stochastic biased projected gradient dynamic regret witness on `Bool × Bool`.

## Main declarations

- `Optimization.dynamicRegret`, `Optimization.dynamicRegret_def`,
  `Optimization.dynamicRegret_zero`, `Optimization.dynamicRegret_succ`,
  `Optimization.functionSupVariation`, `Optimization.functionSupVariation_def`,
  `Optimization.functionSupVariation_zero`, `Optimization.functionSupVariation_one`,
  `Optimization.functionSupVariation_nonneg`.
- `Optimization.blockStart`, `Optimization.blockStart_def`, `Optimization.blockStart_zero`,
  `Optimization.blockEnd`, `Optimization.blockEnd_def`, `Optimization.blockEnd_zero`,
  `Optimization.blockRange`, `Optimization.blockRange_def`, `Optimization.mem_blockRange`,
  `Optimization.numBlocks`, `Optimization.numBlocks_def`, `Optimization.numBlocks_zero`,
  `Optimization.sum_blockRange_eq_sum_range`, `Optimization.card_blockRange_le`,
  `Optimization.numBlocks_le_div_add_one`, `Optimization.numBlocks_le_two_mul_div`,
  `Optimization.sum_block_comparator_sub_le_two_mul_variation`.
- `Optimization.inner_le_projectedGradient_step`,
  `Optimization.sum_block_inner_projectedGradient_le`,
  `Optimization.dynamicRegret_projectedGradient_le`,
  `Optimization.integral_dynamicRegret_projectedGradient_le`.
- `Optimization.shrunkSet`, `Optimization.shrunkSet_def`, `Optimization.shrunkSet_zero`,
  `Optimization.mem_shrunkSet_iff`, `Optimization.shrunkSet_subset`,
  `Optimization.shrunkSet_nonempty`, `Optimization.shrunkSet_isClosed`,
  `Optimization.shrunkSet_convex`, `Optimization.shrunkSet_add_closedBall_subset`,
  `Optimization.shrunkSet_smul_le_add_of_convex_lipschitz`,
  `Optimization.shrunkSet_le_add_of_convex_lipschitz`,
  `Optimization.abs_sub_le_of_shrunkSet_minimizer`.
- `Optimization.shrunkSet_closedBall_witness`,
  `Optimization.dynamicRegret_projectedGradient_closedBall_witness`,
  `Optimization.integral_dynamicRegret_projectedGradient_witness`.

## References

- O. Besbes, Y. Gur, and A. Zeevi, *Non-stationary stochastic optimization*, Operations Research
  63(5) (2015), 1227–1244.
- A. D. Flaxman, A. T. Kalai, and H. B. McMahan, *Online convex optimization in the bandit
  setting: gradient descent without a gradient*, SODA (2005), 385–394.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Pointwise

namespace Optimization

/-! ### Dynamic Regret, Function Sup-Variation, and Horizon Block Partitions -/

section DynamicRegretAndVariation

/-- Dynamic regret of iterate sequence `x` against comparator sequence `xStar` over horizon `T`. -/
def dynamicRegret {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t (xStar t))

/-- Definitional unfolding of `Optimization.dynamicRegret`. -/
theorem dynamicRegret_def {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) (T : ℕ) :
    dynamicRegret f x xStar T = ∑ t ∈ Finset.range T, (f t (x t) - f t (xStar t)) := rfl

/-- Over horizon `0`, `Optimization.dynamicRegret` vanishes. -/
@[simp] theorem dynamicRegret_zero {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) :
    dynamicRegret f x xStar 0 = 0 := by simp [dynamicRegret_def]

/-- Successor recurrence for `Optimization.dynamicRegret`. -/
theorem dynamicRegret_succ {E : Type*} (f : ℕ → E → ℝ) (x xStar : ℕ → E) (T : ℕ) :
    dynamicRegret f x xStar (T + 1) =
      dynamicRegret f x xStar T + (f T (x T) - f T (xStar T)) := by
  rw [dynamicRegret_def, Finset.sum_range_succ, dynamicRegret_def]

/-- Cumulative supremum functional variation `∑_{t=0}^{T-2} sup_{x ∈ X} |f_{t+1}(x) - f_t(x)|`
over a feasible set `X` and horizon `T`. -/
noncomputable def functionSupVariation {E : Type*} (f : ℕ → E → ℝ) (X : Set E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1), sSup ((fun x ↦ |f (t + 1) x - f t x|) '' X)

/-- Definitional unfolding of `Optimization.functionSupVariation`. -/
theorem functionSupVariation_def {E : Type*} (f : ℕ → E → ℝ) (X : Set E) (T : ℕ) :
    functionSupVariation f X T =
      ∑ t ∈ Finset.range (T - 1), sSup ((fun x ↦ |f (t + 1) x - f t x|) '' X) := rfl

/-- At horizon `0`, `Optimization.functionSupVariation` is `0`. -/
@[simp] theorem functionSupVariation_zero {E : Type*} (f : ℕ → E → ℝ) (X : Set E) :
    functionSupVariation f X 0 = 0 := by simp [functionSupVariation_def]

/-- At horizon `1`, `Optimization.functionSupVariation` is `0`. -/
@[simp] theorem functionSupVariation_one {E : Type*} (f : ℕ → E → ℝ) (X : Set E) :
    functionSupVariation f X 1 = 0 := by simp [functionSupVariation_def]

private lemma sSup_abs_sub_nonneg {E : Type*} (f : ℕ → E → ℝ) (X : Set E) (t : ℕ) :
    0 ≤ sSup ((fun x ↦ |f (t + 1) x - f t x|) '' X) :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- `Optimization.functionSupVariation` is always nonnegative. -/
theorem functionSupVariation_nonneg {E : Type*} (f : ℕ → E → ℝ) (X : Set E) (T : ℕ) :
    0 ≤ functionSupVariation f X T :=
  Finset.sum_nonneg fun t _ ↦ sSup_abs_sub_nonneg f X t

end DynamicRegretAndVariation

section BlockPartitions

/-- Start index `j * Δ` of the `j`-th block of size `Δ`. -/
def blockStart (Δ j : ℕ) : ℕ := j * Δ

/-- Definitional unfolding of `Optimization.blockStart`. -/
theorem blockStart_def (Δ j : ℕ) : blockStart Δ j = j * Δ := rfl

/-- The `0`-th block starts at `0`. -/
@[simp] theorem blockStart_zero (Δ : ℕ) : blockStart Δ 0 = 0 := by simp [blockStart_def]

/-- Exclusive end index `min T ((j + 1) * Δ)` of the `j`-th block over horizon `T`. -/
def blockEnd (T Δ j : ℕ) : ℕ := min T ((j + 1) * Δ)

/-- Definitional unfolding of `Optimization.blockEnd`. -/
theorem blockEnd_def (T Δ j : ℕ) : blockEnd T Δ j = min T ((j + 1) * Δ) := rfl

/-- At horizon `0`, `Optimization.blockEnd` is `0`. -/
@[simp] theorem blockEnd_zero (Δ j : ℕ) : blockEnd 0 Δ j = 0 := by simp [blockEnd_def]

/-- Index finset `[blockStart Δ j, blockEnd T Δ j)` of the `j`-th horizon block. -/
def blockRange (T Δ j : ℕ) : Finset ℕ := Finset.Ico (blockStart Δ j) (blockEnd T Δ j)

/-- Definitional unfolding of `Optimization.blockRange`. -/
theorem blockRange_def (T Δ j : ℕ) :
    blockRange T Δ j = Finset.Ico (blockStart Δ j) (blockEnd T Δ j) := rfl

/-- Membership characterization for `Optimization.blockRange`. -/
@[simp, grind =] theorem mem_blockRange {T Δ j t : ℕ} :
    t ∈ blockRange T Δ j ↔ blockStart Δ j ≤ t ∧ t < blockEnd T Δ j := Finset.mem_Ico

/-- Number of blocks `⌈T / Δ⌉ = (T + Δ - 1) / Δ` partitioning `[0, T)` into blocks of length
at most `Δ`. -/
def numBlocks (T Δ : ℕ) : ℕ := (T + Δ - 1) / Δ

/-- Definitional unfolding of `Optimization.numBlocks`. -/
theorem numBlocks_def (T Δ : ℕ) : numBlocks T Δ = (T + Δ - 1) / Δ := rfl

/-- At horizon `0`, `Optimization.numBlocks` is `0`. -/
@[simp] theorem numBlocks_zero (Δ : ℕ) : numBlocks 0 Δ = 0 := by
  rw [numBlocks_def, zero_add]
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp
  · exact Nat.div_eq_of_lt (Nat.pred_lt hΔ.ne')

private lemma pairwiseDisjoint_blockRange (T Δ : ℕ) :
    (Finset.range (numBlocks T Δ) : Set ℕ).PairwiseDisjoint (blockRange T Δ) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [mem_blockRange, blockStart_def, blockEnd_def, lt_min_iff] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (j₁ + 1) * Δ ≤ j₂ * Δ := Nat.mul_le_mul_right Δ hlt; omega
  · have hle : (j₂ + 1) * Δ ≤ j₁ * Δ := Nat.mul_le_mul_right Δ hlt; omega

private lemma biUnion_blockRange_eq_range {T Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (Finset.range (numBlocks T Δ)).biUnion (blockRange T Δ) = Finset.range T := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_blockRange, blockStart_def, blockEnd_def,
    lt_min_iff]
  refine ⟨fun ⟨j, _, _, htT, _⟩ ↦ htT, fun htT ↦ ?_⟩
  have hdm := Nat.div_add_mod t Δ
  have hmod : t % Δ < Δ := Nat.mod_lt t hΔ
  have hcomm : Δ * (t / Δ) = t / Δ * Δ := Nat.mul_comm Δ (t / Δ)
  refine ⟨t / Δ, ?_, by omega, htT, ?_⟩
  · rw [numBlocks_def, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hΔ, Nat.succ_mul]; omega
  · rw [Nat.add_mul, one_mul]; omega

/-- Partition identity: summing a function `a` over all `numBlocks T Δ` blocks `blockRange T Δ j`
equals summing `a` over `Finset.range T` whenever `1 ≤ Δ`. -/
theorem sum_blockRange_eq_sum_range {M : Type*} [AddCommMonoid M] (a : ℕ → M)
    {T Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, a t =
      ∑ t ∈ Finset.range T, a t := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_blockRange T Δ), biUnion_blockRange_eq_range hΔ]

/-- Every block `blockRange T Δ j` has cardinality at most `Δ`. -/
theorem card_blockRange_le (T Δ j : ℕ) : (blockRange T Δ j).card ≤ Δ := by
  rw [blockRange_def, Nat.card_Ico, blockStart_def, blockEnd_def]
  have hle : min T ((j + 1) * Δ) ≤ (j + 1) * Δ := min_le_right _ _
  have hmul : (j + 1) * Δ - j * Δ = Δ := by rw [Nat.add_mul, one_mul]; omega
  omega

/-- For `1 ≤ Δ`, the block count satisfies `(numBlocks T Δ : ℝ) ≤ (T : ℝ) / (Δ : ℝ) + 1`. -/
theorem numBlocks_le_div_add_one {T Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (numBlocks T Δ : ℝ) ≤ (T : ℝ) / (Δ : ℝ) + 1 := by
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hnat : numBlocks T Δ * Δ ≤ T + Δ := by
    rw [numBlocks_def]
    exact (Nat.div_mul_le_self (T + Δ - 1) Δ).trans (Nat.sub_le _ _)
  have hreal : (numBlocks T Δ : ℝ) * (Δ : ℝ) ≤ (T : ℝ) + (Δ : ℝ) := by exact_mod_cast hnat
  calc (numBlocks T Δ : ℝ) ≤ ((T : ℝ) + (Δ : ℝ)) / (Δ : ℝ) := (le_div_iff₀ hΔ_pos).mpr hreal
    _ = (T : ℝ) / (Δ : ℝ) + 1 := by rw [add_div, div_self hΔ_pos.ne']

/-- For `1 ≤ Δ ≤ T`, the block count satisfies `(numBlocks T Δ : ℝ) ≤ 2 * (T : ℝ) / (Δ : ℝ)`. -/
theorem numBlocks_le_two_mul_div {T Δ : ℕ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) :
    (numBlocks T Δ : ℝ) ≤ 2 * (T : ℝ) / (Δ : ℝ) := by
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 : (1 : ℝ) ≤ (T : ℝ) / (Δ : ℝ) := (one_le_div hΔ_pos).mpr (by exact_mod_cast hΔT)
  calc (numBlocks T Δ : ℝ) ≤ (T : ℝ) / (Δ : ℝ) + 1 := numBlocks_le_div_add_one hΔ
    _ ≤ (T : ℝ) / (Δ : ℝ) + (T : ℝ) / (Δ : ℝ) := by linarith
    _ = 2 * (T : ℝ) / (Δ : ℝ) := by ring

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Ico a b, (g (s + 1) - g s) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma dynamicRegret_eq_block_split {E : Type*} {f : ℕ → E → ℝ} {x xStar xTilde : ℕ → E}
    {T Δ : ℕ} (hΔ : 1 ≤ Δ) :
    dynamicRegret f x xStar T =
      ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, (f t (x t) - f t (xTilde j)) +
        ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) := by
  rw [dynamicRegret_def, ← sum_blockRange_eq_sum_range (fun t ↦ f t (x t) - f t (xStar t)) hΔ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma abs_sub_le_sum_sSup {E : Type*} {f : ℕ → E → ℝ} {X : Set E} {T : ℕ}
    (hbdd : ∀ t < T - 1, BddAbove ((fun x ↦ |f (t + 1) x - f t x|) '' X))
    {x : E} (hx : x ∈ X) {a b : ℕ} (hab : a ≤ b) (hbT : b < T) :
    |f b x - f a x| ≤ ∑ s ∈ Finset.Ico a b, sSup ((fun u ↦ |f (s + 1) u - f s u|) '' X) := by
  rw [← sum_Ico_sub_succ hab (fun t ↦ f t x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
  rw [Finset.mem_Ico] at hs; exact le_csSup (hbdd s (by omega)) ⟨x, hx, rfl⟩

/-- **Besbes–Gur–Zeevi block-comparator variation bound**: if `xStar t` minimizes `f t` on `X` for
each `t < T` and `xTilde j` minimizes `∑_{t ∈ B_j} f t` on `X` for each block `j < numBlocks T Δ`,
then the block-wise comparator gap is bounded by `2 * Δ * functionSupVariation f X T`. -/
theorem sum_block_comparator_sub_le_two_mul_variation {E : Type*} (X : Set E)
    (f : ℕ → E → ℝ) {Δ T : ℕ} (hΔ : 1 ≤ Δ) (xStar xTilde : ℕ → E)
    (hxStar : ∀ t < T, xStar t ∈ X ∧ ∀ x ∈ X, f t (xStar t) ≤ f t x)
    (hxTilde : ∀ j < numBlocks T Δ,
      xTilde j ∈ X ∧
        ∀ x ∈ X, (∑ t ∈ blockRange T Δ j, f t (xTilde j)) ≤ ∑ t ∈ blockRange T Δ j, f t x)
    (hbdd : ∀ t < T - 1, BddAbove ((fun x ↦ |f (t + 1) x - f t x|) '' X)) :
    ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) ≤
      2 * (Δ : ℝ) * functionSupVariation f X T := by
  let V : ℕ → ℝ := fun s ↦ sSup ((fun x ↦ |f (s + 1) x - f s x|) '' X)
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (blockStart Δ j) (blockEnd T Δ j - 1)
  have hblock : ∀ j ∈ Finset.range (numBlocks T Δ),
      ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) ≤
        2 * (Δ : ℝ) * ∑ s ∈ I j, V s := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_lt : blockStart Δ j < blockEnd T Δ j := by
      rw [blockStart_def, blockEnd_def, lt_min_iff]
      have hmul : (j + 1) * Δ ≤ T + Δ - 1 := by
        rw [numBlocks_def] at hj; exact (Nat.le_div_iff_mul_le hΔ).mp hj
      rw [Nat.add_mul, one_mul] at hmul ⊢; omega
    have ht₀_lt : blockStart Δ j < T := lt_of_lt_of_le hj_lt (min_le_left _ _)
    obtain ⟨hx₀_mem, hx₀_min⟩ := hxStar (blockStart Δ j) ht₀_lt
    have hopt : ∑ t ∈ blockRange T Δ j, f t (xTilde j) ≤
        ∑ t ∈ blockRange T Δ j, f t (xStar (blockStart Δ j)) :=
      (hxTilde j hj).2 (xStar (blockStart Δ j)) hx₀_mem
    have hsplit : ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) ≤
        ∑ t ∈ blockRange T Δ j, (f t (xStar (blockStart Δ j)) - f t (xStar t)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
    have hterm : ∀ t ∈ blockRange T Δ j,
        f t (xStar (blockStart Δ j)) - f t (xStar t) ≤ 2 * ∑ s ∈ I j, V s := by
      intro t ht
      rw [mem_blockRange] at ht
      have ht_T : t < T := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have hxt_mem : xStar t ∈ X := (hxStar t ht_T).1
      have h1 : f t (xStar (blockStart Δ j)) - f (blockStart Δ j) (xStar (blockStart Δ j)) ≤
          ∑ s ∈ Finset.Ico (blockStart Δ j) t, V s :=
        (le_abs_self _).trans (abs_sub_le_sum_sSup hbdd hx₀_mem ht.1 ht_T)
      have h2 : f (blockStart Δ j) (xStar t) - f t (xStar t) ≤
          ∑ s ∈ Finset.Ico (blockStart Δ j) t, V s := by
        rw [← neg_sub (f t (xStar t))]
        exact (neg_le_abs _).trans (abs_sub_le_sum_sSup hbdd hxt_mem ht.1 ht_T)
      have hmin₀ : f (blockStart Δ j) (xStar (blockStart Δ j)) - f (blockStart Δ j) (xStar t) ≤
          0 := sub_nonpos.mpr (hx₀_min (xStar t) hxt_mem)
      have hsum_le : ∑ s ∈ Finset.Ico (blockStart Δ j) t, V s ≤ ∑ s ∈ I j, V s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_pred_of_lt ht.2))
          fun s _ _ ↦ sSup_abs_sub_nonneg f X s
      linarith
    calc ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t))
        ≤ ∑ t ∈ blockRange T Δ j, (f t (xStar (blockStart Δ j)) - f t (xStar t)) := hsplit
      _ ≤ ∑ _ ∈ blockRange T Δ j, (2 * ∑ s ∈ I j, V s) := Finset.sum_le_sum hterm
      _ = ((blockRange T Δ j).card : ℝ) * (2 * ∑ s ∈ I j, V s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * (2 * ∑ s ∈ I j, V s) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_blockRange_le T Δ j) ?_
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ ↦ sSup_abs_sub_nonneg f X s)
      _ = 2 * (Δ : ℝ) * ∑ s ∈ I j, V s := by ring
  have hdisj : (Finset.range (numBlocks T Δ) : Set ℕ).PairwiseDisjoint I := fun j₁ hj₁ j₂ hj₂ hne ↦
    (pairwiseDisjoint_blockRange T Δ hj₁ hj₂ hne).mono
      (Finset.Ico_subset_Ico_right (Nat.sub_le _ 1)) (Finset.Ico_subset_Ico_right (Nat.sub_le _ 1))
  have hbiUnion_sub : (Finset.range (numBlocks T Δ)).biUnion I ⊆ Finset.range (T - 1) := by
    intro s hs
    rw [Finset.mem_biUnion] at hs; rcases hs with ⟨j, _, hsj⟩; rw [Finset.mem_Ico] at hsj
    have hle : blockEnd T Δ j ≤ T := min_le_left _ _
    rw [Finset.mem_range]; omega
  calc ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t))
      ≤ ∑ j ∈ Finset.range (numBlocks T Δ), (2 * (Δ : ℝ) * ∑ s ∈ I j, V s) :=
        Finset.sum_le_sum hblock
    _ = 2 * (Δ : ℝ) * ∑ s ∈ (Finset.range (numBlocks T Δ)).biUnion I, V s := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
    _ ≤ 2 * (Δ : ℝ) * ∑ s ∈ Finset.range (T - 1), V s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub
          fun s _ _ ↦ sSup_abs_sub_nonneg f X s) (by positivity)
    _ = 2 * (Δ : ℝ) * functionSupVariation f X T := rfl

end BlockPartitions

/-! ### Projected Gradient Step Inequality and Block-Restarted Dynamic Regret Bounds -/

section ProjectedGradientRegret

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One-step projected gradient descent inequality**: for a closed convex set `X`, `y ∈ X`,
`x g : E`, and step size `0 < η`, letting `x' := metricProj X (x - η • g)`,
`⟪g, x - y⟫_ℝ ≤ (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2) / (2 * η) + (η / 2) * ‖g‖ ^ 2`. -/
theorem inner_le_projectedGradient_step {X : Set E} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (x : E) {y : E} (hy : y ∈ X) (g : E) {η : ℝ} (hη : 0 < η) :
    ⟪g, x - y⟫_ℝ ≤
      (‖x - y‖ ^ 2 - ‖metricProj X (x - η • g) - y‖ ^ 2) / (2 * η) + (η / 2) * ‖g‖ ^ 2 := by
  set x' := metricProj X (x - η • g)
  have hvi : ⟪(x - η • g) - x', y - x'⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨y, hy⟩ hclosed hconv (x - η • g) hy
  have hvi' : η * ⟪g, x' - y⟫_ℝ ≤ ⟪x - x', x' - y⟫_ℝ := by
    rw [show (x - η • g) - x' = (x - x') - η • g by abel, show y - x' = -(x' - y) by abel,
      inner_neg_right, inner_sub_left, real_inner_smul_left] at hvi
    linarith
  have hpyth : ‖x - y‖ ^ 2 = ‖x - x'‖ ^ 2 + 2 * ⟪x - x', x' - y⟫_ℝ + ‖x' - y‖ ^ 2 := by
    rw [show x - y = (x - x') + (x' - y) by abel, norm_add_sq_real]
  have hsq : 0 ≤ ‖η • g - (x - x')‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow, real_inner_smul_left] at hsq
  have hsplit : ⟪g, x - y⟫_ℝ = ⟪g, x' - y⟫_ℝ + ⟪g, x - x'⟫_ℝ := by
    rw [← inner_add_right, show (x' - y) + (x - x') = x - y by abel]
  have hscaled : 2 * η * ⟪g, x - y⟫_ℝ ≤ ‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
    rw [hsplit]; linarith
  have hdiv : ⟪g, x - y⟫_ℝ ≤ (‖x - y‖ ^ 2 - ‖x' - y‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2) / (2 * η) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine hdiv.trans_eq ?_; field_simp [hη.ne']

private lemma iterate_mem_of_metricProj {X : Set E} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {x g : ℕ → E} {η : ℝ} (hx0 : x 0 ∈ X)
    (hstep : ∀ t, x (t + 1) = metricProj X (x t - η • g t)) : ∀ t, x t ∈ X := fun t ↦ by
  induction t with
  | zero => exact hx0
  | succ k _ => rw [hstep k]; exact metricProj_mem ⟨x 0, hx0⟩ hclosed hconv _

/-- **Block-restarted projected gradient telescoping bound**: for `x 0 ∈ X`, updates
`x (t + 1) = metricProj X (x t - η • g t)`, block comparators `xTilde j ∈ X`, and diameter `D`
(`0 ≤ D`, `∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D`), the linearized regret against block comparators
satisfies `∑ j, ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ ≤ numBlocks T Δ * D^2 / (2η) +
(η/2) * ∑_{t < T} ‖g t‖^2`. -/
theorem sum_block_inner_projectedGradient_le {X : Set E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {x g xTilde : ℕ → E} {T Δ : ℕ} {D η : ℝ} (hx0 : x 0 ∈ X)
    (hstep : ∀ t, x (t + 1) = metricProj X (x t - η • g t))
    (hxTilde : ∀ j < numBlocks T Δ, xTilde j ∈ X) (hD : 0 ≤ D)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D) (hη : 0 < η) (hΔ : 1 ≤ Δ) :
    ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ ≤
      (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hx_mem : ∀ t, x t ∈ X := iterate_mem_of_metricProj hclosed hconv hx0 hstep
  have hblock : ∀ j ∈ Finset.range (numBlocks T Δ),
      ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ ≤
        D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ blockRange T Δ j, ‖g t‖ ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_mem : xTilde j ∈ X := hxTilde j hj
    have hstep_sum : ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ ≤
        ∑ t ∈ blockRange T Δ j,
          ((‖x t - xTilde j‖ ^ 2 - ‖x (t + 1) - xTilde j‖ ^ 2) / (2 * η) +
            (η / 2) * ‖g t‖ ^ 2) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simpa [hstep t] using inner_le_projectedGradient_step hclosed hconv (x t) hj_mem (g t) hη
    have htele : ∑ t ∈ blockRange T Δ j,
        (‖x t - xTilde j‖ ^ 2 - ‖x (t + 1) - xTilde j‖ ^ 2) ≤ D ^ 2 := by
      rw [blockRange_def]
      rcases le_or_gt (blockStart Δ j) (blockEnd T Δ j) with hle | hlt
      · have hrew : ∑ t ∈ Finset.Ico (blockStart Δ j) (blockEnd T Δ j),
            (‖x t - xTilde j‖ ^ 2 - ‖x (t + 1) - xTilde j‖ ^ 2) =
            ∑ t ∈ Finset.Ico (blockStart Δ j) (blockEnd T Δ j),
              (-(‖x (t + 1) - xTilde j‖ ^ 2) - -(‖x t - xTilde j‖ ^ 2)) :=
          Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hrew, sum_Ico_sub_succ hle (fun t ↦ -(‖x t - xTilde j‖ ^ 2))]
        have hdiff_le : ‖x (blockStart Δ j) - xTilde j‖ ≤ D :=
          hdiam (x (blockStart Δ j)) (hx_mem _) (xTilde j) hj_mem
        have hsq_le : ‖x (blockStart Δ j) - xTilde j‖ ^ 2 ≤ D ^ 2 := by
          simpa [sq] using mul_le_mul hdiff_le hdiff_le (norm_nonneg _) hD
        linarith [sq_nonneg ‖x (blockEnd T Δ j) - xTilde j‖]
      · rw [Finset.Ico_eq_empty_of_le hlt.le, Finset.sum_empty]; exact sq_nonneg D
    calc ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ
        ≤ (∑ t ∈ blockRange T Δ j,
            (‖x t - xTilde j‖ ^ 2 - ‖x (t + 1) - xTilde j‖ ^ 2)) / (2 * η) +
          (η / 2) * ∑ t ∈ blockRange T Δ j, ‖g t‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hstep_sum
            exact hstep_sum
      _ ≤ D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ blockRange T Δ j, ‖g t‖ ^ 2 := by gcongr
  calc ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ
      ≤ ∑ j ∈ Finset.range (numBlocks T Δ),
          (D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ blockRange T Δ j, ‖g t‖ ^ 2) :=
        Finset.sum_le_sum hblock
    _ = (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) +
          (η / 2) * ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, ‖g t‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]; ring
    _ = (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
        rw [sum_blockRange_eq_sum_range (fun t ↦ ‖g t‖ ^ 2) hΔ]

/-- **Pathwise biased projected gradient dynamic regret master bound**: for closed convex `X` of
diameter `D`, projected gradient iterates `x (t + 1) = metricProj X (x t - η • g t)` with
`x 0 ∈ X`, subgradient surrogate `grad t` with `f t (x t) - f t y ≤ ⟪grad t, x t - y⟫_ℝ`,
instantaneous comparators `xStar t`, and block comparators `xTilde j`, `dynamicRegret f x xStar T`
is bounded by `numBlocks T Δ * D^2 / (2η) + (η/2) * ∑ ‖g t‖^2 + D * ∑ ‖g t - grad t‖ +
2 * Δ * functionSupVariation f X T`. -/
theorem dynamicRegret_projectedGradient_le {X : Set E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : ℕ → E → ℝ} {x g grad xStar xTilde : ℕ → E}
    {T Δ : ℕ} {D η : ℝ} (hx0 : x 0 ∈ X)
    (hstep : ∀ t, x (t + 1) = metricProj X (x t - η • g t))
    (hsubgrad : ∀ t < T, ∀ y ∈ X, f t (x t) - f t y ≤ ⟪grad t, x t - y⟫_ℝ)
    (hxStar : ∀ t < T, xStar t ∈ X ∧ ∀ u ∈ X, f t (xStar t) ≤ f t u)
    (hxTilde : ∀ j < numBlocks T Δ,
      xTilde j ∈ X ∧
        ∀ u ∈ X, (∑ t ∈ blockRange T Δ j, f t (xTilde j)) ≤ ∑ t ∈ blockRange T Δ j, f t u)
    (hbdd : ∀ t < T - 1, BddAbove ((fun u ↦ |f (t + 1) u - f t u|) '' X))
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D) (hη : 0 < η) (hΔ : 1 ≤ Δ) :
    dynamicRegret f x xStar T ≤
      (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 +
        D * ∑ t ∈ Finset.range T, ‖g t - grad t‖ + 2 * (Δ : ℝ) * functionSupVariation f X T := by
  have hx_mem : ∀ t, x t ∈ X := iterate_mem_of_metricProj hclosed hconv hx0 hstep
  have hD : 0 ≤ D := (norm_nonneg (0 : E)).trans (by simpa using hdiam (x 0) hx0 (x 0) hx0)
  have hdecomp := dynamicRegret_eq_block_split (f := f) (x := x) (xStar := xStar) (xTilde := xTilde)
    (T := T) hΔ
  have hfirst :
      ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, (f t (x t) - f t (xTilde j)) ≤
        ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, ⟪g t, x t - xTilde j⟫_ℝ +
          D * ∑ t ∈ Finset.range T, ‖g t - grad t‖ := by
    have hinner :
        ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, (f t (x t) - f t (xTilde j)) ≤
          ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j,
            (⟪g t, x t - xTilde j⟫_ℝ + D * ‖g t - grad t‖) := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_range] at hj
      rw [mem_blockRange, blockEnd_def, lt_min_iff] at ht
      have hsg := hsubgrad t ht.2.1 (xTilde j) (hxTilde j hj).1
      have hdiff_split : ⟪grad t, x t - xTilde j⟫_ℝ =
          ⟪g t, x t - xTilde j⟫_ℝ - ⟪g t - grad t, x t - xTilde j⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      have hcs : -⟪g t - grad t, x t - xTilde j⟫_ℝ ≤ D * ‖g t - grad t‖ := by
        have h1 : -⟪g t - grad t, x t - xTilde j⟫_ℝ ≤ ‖g t - grad t‖ * ‖x t - xTilde j‖ := by
          rw [← inner_neg_left]
          exact (real_inner_le_norm (-(g t - grad t)) (x t - xTilde j)).trans_eq (by rw [norm_neg])
        have h2 : ‖g t - grad t‖ * ‖x t - xTilde j‖ ≤ ‖g t - grad t‖ * D :=
          mul_le_mul_of_nonneg_left (hdiam (x t) (hx_mem t) (xTilde j) (hxTilde j hj).1)
            (norm_nonneg _)
        linarith
      linarith
    refine hinner.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_blockRange_eq_sum_range (fun t ↦ ‖g t - grad t‖) hΔ]
  have hpg := sum_block_inner_projectedGradient_le hclosed hconv hx0 hstep
    (fun j hj ↦ (hxTilde j hj).1) hD hdiam hη hΔ
  have hcomp := sum_block_comparator_sub_le_two_mul_variation X f hΔ xStar xTilde
    hxStar hxTilde hbdd
  linarith

/-- **Expected biased projected gradient dynamic regret master bound**: on a probability space
`(Ω, P)`, under zero-mean gradient noise orthogonality
`∫ ω, ⟪g t ω - err t ω - grad t ω, x t ω - xTilde j⟫_ℝ ∂P = 0` on each block and integrability,
expected dynamic regret is bounded by `numBlocks T Δ * D^2 / (2η) + (η/2) * ∑ E[‖g t‖^2] +
D * ∑ E[‖err t‖] + 2 * Δ * functionSupVariation f X T`. -/
theorem integral_dynamicRegret_projectedGradient_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Set E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : ℕ → E → ℝ} {x g grad err : ℕ → Ω → E}
    {xStar xTilde : ℕ → E} {T Δ : ℕ} {D η : ℝ}
    (hx0 : ∀ ω, x 0 ω ∈ X)
    (hstep : ∀ ω t, x (t + 1) ω = metricProj X (x t ω - η • g t ω))
    (hsubgrad : ∀ ω, ∀ t < T, ∀ y ∈ X, f t (x t ω) - f t y ≤ ⟪grad t ω, x t ω - y⟫_ℝ)
    (hxStar : ∀ t < T, xStar t ∈ X ∧ ∀ u ∈ X, f t (xStar t) ≤ f t u)
    (hxTilde : ∀ j < numBlocks T Δ,
      xTilde j ∈ X ∧
        ∀ u ∈ X, (∑ t ∈ blockRange T Δ j, f t (xTilde j)) ≤ ∑ t ∈ blockRange T Δ j, f t u)
    (hbdd : ∀ t < T - 1, BddAbove ((fun u ↦ |f (t + 1) u - f t u|) '' X))
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ D) (hη : 0 < η) (hΔ : 1 ≤ Δ)
    (horth : ∀ j < numBlocks T Δ, ∀ t ∈ blockRange T Δ j,
      ∫ ω, ⟪g t ω - err t ω - grad t ω, x t ω - xTilde j⟫_ℝ ∂P = 0)
    (hint_regret : Integrable (fun ω ↦ dynamicRegret f (fun t ↦ x t ω) xStar T) P)
    (hint_g_sq : ∀ t < T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P)
    (hint_err : ∀ t < T, Integrable (fun ω ↦ ‖err t ω‖) P)
    (hint_inner_g : ∀ j < numBlocks T Δ, ∀ t ∈ blockRange T Δ j,
      Integrable (fun ω ↦ ⟪g t ω, x t ω - xTilde j⟫_ℝ) P)
    (hint_inner_err : ∀ j < numBlocks T Δ, ∀ t ∈ blockRange T Δ j,
      Integrable (fun ω ↦ ⟪err t ω, x t ω - xTilde j⟫_ℝ) P)
    (hint_inner_grad : ∀ j < numBlocks T Δ, ∀ t ∈ blockRange T Δ j,
      Integrable (fun ω ↦ ⟪grad t ω, x t ω - xTilde j⟫_ℝ) P) :
    ∫ ω, dynamicRegret f (fun t ↦ x t ω) xStar T ∂P ≤
      (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P +
        D * ∑ t ∈ Finset.range T, ∫ ω, ‖err t ω‖ ∂P +
        2 * (Δ : ℝ) * functionSupVariation f X T := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hD : 0 ≤ D := (norm_nonneg (0 : E)).trans (by simpa using hdiam _ (hx0 ω₀) _ (hx0 ω₀))
  have hx_mem : ∀ ω t, x t ω ∈ X := fun ω ↦
    iterate_mem_of_metricProj hclosed hconv (hx0 ω) (hstep ω)
  have hint_grad_all : Integrable (fun ω ↦ ∑ j ∈ Finset.range (numBlocks T Δ),
      ∑ t ∈ blockRange T Δ j, ⟪grad t ω, x t ω - xTilde j⟫_ℝ) P := integrable_finsetSum _
    fun j hj ↦ integrable_finsetSum _ fun t ht ↦ hint_inner_grad j (Finset.mem_range.mp hj) t ht
  have hpt_regret : ∀ ω, dynamicRegret f (fun t ↦ x t ω) xStar T ≤
      ∑ j ∈ Finset.range (numBlocks T Δ), ∑ t ∈ blockRange T Δ j, ⟪grad t ω, x t ω - xTilde j⟫_ℝ +
        ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) := fun ω ↦ by
    rw [dynamicRegret_eq_block_split (xTilde := xTilde) hΔ]; gcongr with j hj t ht
    rw [Finset.mem_range] at hj; rw [mem_blockRange, blockEnd_def, lt_min_iff] at ht
    exact hsubgrad ω t ht.2.1 (xTilde j) (hxTilde j hj).1
  have hint_step1 : ∫ ω, dynamicRegret f (fun t ↦ x t ω) xStar T ∂P ≤
      ∑ j ∈ Finset.range (numBlocks T Δ),
        ∑ t ∈ blockRange T Δ j, ∫ ω, ⟪grad t ω, x t ω - xTilde j⟫_ℝ ∂P +
        ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, (f t (xTilde j) - f t (xStar t)) := by
    refine (integral_mono hint_regret (hint_grad_all.add (integrable_const _))
      hpt_regret).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_grad_all (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1; rw [integral_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun t ht ↦ hint_inner_grad j (Finset.mem_range.mp hj) t ht]
    exact Finset.sum_congr rfl fun j hj ↦
      integral_finsetSum _ fun t ht ↦ hint_inner_grad j (Finset.mem_range.mp hj) t ht
  have hgrad_split : ∀ j ∈ Finset.range (numBlocks T Δ), ∀ t ∈ blockRange T Δ j,
      ∫ ω, ⟪grad t ω, x t ω - xTilde j⟫_ℝ ∂P =
        ∫ ω, ⟪g t ω, x t ω - xTilde j⟫_ℝ ∂P - ∫ ω, ⟪err t ω, x t ω - xTilde j⟫_ℝ ∂P := by
    intro j hj t ht; rw [Finset.mem_range] at hj
    have hg := hint_inner_g j hj t ht; have herr := hint_inner_err j hj t ht
    have h1 := integral_sub (hg.sub herr) (hint_inner_grad j hj t ht)
    have h2 := integral_sub hg herr
    dsimp only [Pi.sub_apply] at h1; have horth_jt := horth j hj t ht
    simp_rw [inner_sub_left] at horth_jt; linarith
  have hsum_g :
      ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, ∫ ω, ⟪g t ω, x t ω - xTilde j⟫_ℝ ∂P ≤
        (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) +
          (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂P := by
    have hint_sum_g : Integrable (fun ω ↦ ∑ j ∈ Finset.range (numBlocks T Δ),
        ∑ t ∈ blockRange T Δ j, ⟪g t ω, x t ω - xTilde j⟫_ℝ) P := integrable_finsetSum _
      fun j hj ↦ integrable_finsetSum _ fun t ht ↦ hint_inner_g j (Finset.mem_range.mp hj) t ht
    have hint_rhs : Integrable (fun ω ↦ (numBlocks T Δ : ℝ) * D ^ 2 / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2) P := (integrable_const _).add
      ((integrable_finsetSum _ fun t ht ↦ hint_g_sq t (Finset.mem_range.mp ht)).const_mul _)
    have hrew : ∑ j ∈ Finset.range (numBlocks T Δ),
        ∑ t ∈ blockRange T Δ j, ∫ ω, ⟪g t ω, x t ω - xTilde j⟫_ℝ ∂P =
        ∫ ω, ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, ⟪g t ω, x t ω - xTilde j⟫_ℝ ∂P := by
      symm; rw [integral_finsetSum _ fun j hj ↦
        integrable_finsetSum _ fun t ht ↦ hint_inner_g j (Finset.mem_range.mp hj) t ht]
      exact Finset.sum_congr rfl fun j hj ↦
        integral_finsetSum _ fun t ht ↦ hint_inner_g j (Finset.mem_range.mp hj) t ht
    rw [hrew]
    refine (integral_mono hint_sum_g hint_rhs fun ω ↦
      sum_block_inner_projectedGradient_le hclosed hconv (hx0 ω) (hstep ω)
        (fun j hj ↦ (hxTilde j hj).1) hD hdiam hη hΔ).trans_eq ?_
    rw [integral_add (integrable_const _)
      ((integrable_finsetSum _ fun t ht ↦ hint_g_sq t (Finset.mem_range.mp ht)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun t ht ↦ hint_g_sq t (Finset.mem_range.mp ht)]
  have hsum_err :
      ∑ j ∈ Finset.range (numBlocks T Δ),
        ∑ t ∈ blockRange T Δ j, (- ∫ ω, ⟪err t ω, x t ω - xTilde j⟫_ℝ ∂P) ≤
        D * ∑ t ∈ Finset.range T, ∫ ω, ‖err t ω‖ ∂P := by
    have hterm : ∀ j ∈ Finset.range (numBlocks T Δ), ∀ t ∈ blockRange T Δ j,
        - ∫ ω, ⟪err t ω, x t ω - xTilde j⟫_ℝ ∂P ≤ D * ∫ ω, ‖err t ω‖ ∂P := fun j hj t ht ↦ by
      rw [Finset.mem_range] at hj; have ht' := ht
      rw [mem_blockRange, blockEnd_def, lt_min_iff] at ht'
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono (hint_inner_err j hj t ht).neg ((hint_err t ht'.2.1).const_mul D)
        fun ω ↦ ?_
      have hcs : -⟪err t ω, x t ω - xTilde j⟫_ℝ ≤ ‖err t ω‖ * ‖x t ω - xTilde j‖ := by
        rw [← inner_neg_left]
        exact (real_inner_le_norm (-err t ω) (x t ω - xTilde j)).trans_eq (by rw [norm_neg])
      exact hcs.trans <| (mul_le_mul_of_nonneg_left
        (hdiam (x t ω) (hx_mem ω t) (xTilde j) (hxTilde j hj).1) (norm_nonneg _)).trans_eq
        (mul_comm _ D)
    refine (Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum (hterm j hj)).trans_eq ?_
    rw [sum_blockRange_eq_sum_range (fun t ↦ D * ∫ ω, ‖err t ω‖ ∂P) hΔ, ← Finset.mul_sum]
  have hsum_grad :
      ∑ j ∈ Finset.range (numBlocks T Δ),
        ∑ t ∈ blockRange T Δ j, ∫ ω, ⟪grad t ω, x t ω - xTilde j⟫_ℝ ∂P =
        ∑ j ∈ Finset.range (numBlocks T Δ),
          ∑ t ∈ blockRange T Δ j, ∫ ω, ⟪g t ω, x t ω - xTilde j⟫_ℝ ∂P +
          ∑ j ∈ Finset.range (numBlocks T Δ),
            ∑ t ∈ blockRange T Δ j, (- ∫ ω, ⟪err t ω, x t ω - xTilde j⟫_ℝ ∂P) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hgrad_split j hj t ht, sub_eq_add_neg]
  have hcomp := sum_block_comparator_sub_le_two_mul_variation X f hΔ xStar xTilde
    hxStar hxTilde hbdd
  linarith

end ProjectedGradientRegret

/-! ### Shrunk Feasible Set Geometry -/

section ShrunkSet

/-- The shrunk feasible set `shrunkSet X δ r = (1 - δ / r) • X`. -/
noncomputable def shrunkSet {E : Type*} [SMul ℝ E] (X : Set E) (δ r : ℝ) : Set E :=
  (1 - δ / r) • X

/-- Definitional unfolding of `Optimization.shrunkSet`. -/
theorem shrunkSet_def {E : Type*} [SMul ℝ E] (X : Set E) (δ r : ℝ) :
    shrunkSet X δ r = (1 - δ / r) • X := rfl

/-- Shrinking by `δ = 0` leaves `X` unchanged. -/
@[simp] theorem shrunkSet_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) (r : ℝ) :
    shrunkSet X 0 r = X := by simp [shrunkSet_def]

/-- Membership characterization for `Optimization.shrunkSet` when `0 < r` and `δ < r`. -/
theorem mem_shrunkSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {δ r : ℝ}
    (hr : 0 < r) (hδr : δ < r) {x : E} :
    x ∈ shrunkSet X δ r ↔ (1 - δ / r)⁻¹ • x ∈ X := by
  have hpos : 0 < 1 - δ / r := sub_pos.mpr ((div_lt_one hr).mpr hδr)
  rw [shrunkSet_def, Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne']

/-- For a convex set `X` containing `0`, `shrunkSet X δ r ⊆ X` whenever `0 < r` and `0 ≤ δ ≤ r`. -/
theorem shrunkSet_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hconv : Convex ℝ X) (hx0 : (0 : E) ∈ X) {δ r : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hδr : δ ≤ r) : shrunkSet X δ r ⊆ X := by
  rintro x ⟨y, hy, rfl⟩
  have hmem := hconv hy hx0 (sub_nonneg.mpr ((div_le_one hr).mpr hδr))
    (div_nonneg hδ hr.le) (sub_add_cancel 1 (δ / r))
  simpa using hmem

/-- Shrinking preserves nonemptiness. -/
theorem shrunkSet_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hne : X.Nonempty) (δ r : ℝ) : (shrunkSet X δ r).Nonempty := by
  obtain ⟨x, hx⟩ := hne; exact ⟨(1 - δ / r) • x, x, hx, rfl⟩

/-- Shrinking preserves convexity. -/
theorem shrunkSet_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hconv : Convex ℝ X) (δ r : ℝ) : Convex ℝ (shrunkSet X δ r) := hconv.smul (1 - δ / r)

/-- For closed `X`, `0 < r`, and `δ < r`, `shrunkSet X δ r` is closed. -/
theorem shrunkSet_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hclosed : IsClosed X) {δ r : ℝ} (hr : 0 < r) (hδr : δ < r) :
    IsClosed (shrunkSet X δ r) := by
  have heq : shrunkSet X δ r = (fun x : E ↦ (1 - δ / r)⁻¹ • x) ⁻¹' X := by
    ext x; exact mem_shrunkSet_iff hr hδr
  rw [heq]; exact hclosed.preimage (continuous_const_smul _)

/-- Interior ball margin property: if `X` is convex and `Metric.closedBall 0 r ⊆ X` (`0 < r`),
then for `0 ≤ δ ≤ r`, `x ∈ shrunkSet X δ r`, and `‖u‖ ≤ 1`, the perturbed point `x + δ • u`
remains in `X`. -/
theorem shrunkSet_add_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hconv : Convex ℝ X) {r : ℝ} (hball : Metric.closedBall (0 : E) r ⊆ X)
    {δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r) :
    ∀ x ∈ shrunkSet X δ r, ∀ u : E, ‖u‖ ≤ 1 → x + δ • u ∈ X := by
  rintro _ ⟨y, hy, rfl⟩ u hu
  have hru : r • u ∈ X := hball <| by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  have hmem := hconv hy hru (sub_nonneg.mpr ((div_le_one hr).mpr hδr))
    (div_nonneg hδ hr.le) (sub_add_cancel 1 (δ / r))
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at hmem

/-- Pointwise shrinkage approximation bound for a convex `L₀`-Lipschitz function on `X` of
diameter `D`: for `x ∈ X`, `f ((1 - δ / r) • x) ≤ f x + (δ / r) * L₀ * D`. -/
theorem shrunkSet_smul_le_add_of_convex_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hx0 : (0 : E) ∈ X) {δ r L₀ D : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hL₀ : 0 ≤ L₀) (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : E → ℝ} (hfconv : ConvexOn ℝ X f) (hflip : ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ L₀ * ‖x - y‖) :
    ∀ x ∈ X, f ((1 - δ / r) • x) ≤ f x + (δ / r) * L₀ * D := fun x hx ↦ by
  have hdiv_nonneg : 0 ≤ δ / r := div_nonneg hδ hr.le
  have hconv_ineq := hfconv.2 hx hx0 (sub_nonneg.mpr ((div_le_one hr).mpr hδr))
    hdiv_nonneg (sub_add_cancel 1 (δ / r))
  rw [show (1 - δ / r) • x + (δ / r) • (0 : E) = (1 - δ / r) • x by simp] at hconv_ineq
  simp only [smul_eq_mul] at hconv_ineq
  have hgap : f 0 - f x ≤ L₀ * D := (le_abs_self _).trans <|
    (hflip 0 hx0 x hx).trans (mul_le_mul_of_nonneg_left (hdiam 0 hx0 x hx) hL₀)
  have hmul : (δ / r) * (f 0 - f x) ≤ (δ / r) * (L₀ * D) :=
    mul_le_mul_of_nonneg_left hgap hdiv_nonneg
  linarith

/-- Minimizer approximation bound on `shrunkSet X δ r`: if `xδ` minimizes `f` on
`shrunkSet X δ r` and `xStar ∈ X`, then `f xδ ≤ f xStar + (δ / r) * L₀ * D`. -/
theorem shrunkSet_le_add_of_convex_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hx0 : (0 : E) ∈ X) {δ r L₀ D : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hL₀ : 0 ≤ L₀) (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : E → ℝ} (hfconv : ConvexOn ℝ X f) (hflip : ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ L₀ * ‖x - y‖)
    {xδ xStar : E} (hxδ : ∀ y ∈ shrunkSet X δ r, f xδ ≤ f y) (hxStar : xStar ∈ X) :
    f xδ ≤ f xStar + (δ / r) * L₀ * D :=
  (hxδ ((1 - δ / r) • xStar) ⟨xStar, hxStar, rfl⟩).trans
    (shrunkSet_smul_le_add_of_convex_lipschitz hx0 hr hδ hδr hL₀ hdiam hfconv hflip xStar hxStar)

/-- Two-sided optimality gap for minimizers `xδ ∈ shrunkSet X δ r` and `xStar ∈ X` of a convex
`L₀`-Lipschitz objective `f` on `X`: `0 ≤ f xδ - f xStar` and
`f xδ - f xStar ≤ (δ / r) * L₀ * D`. -/
theorem abs_sub_le_of_shrunkSet_minimizer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hx0 : (0 : E) ∈ X) {δ r L₀ D : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hL₀ : 0 ≤ L₀) (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : E → ℝ} (hfconv : ConvexOn ℝ X f) (hflip : ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ L₀ * ‖x - y‖)
    {xδ xStar : E} (hxδ_mem : xδ ∈ shrunkSet X δ r) (hxδ_min : ∀ y ∈ shrunkSet X δ r, f xδ ≤ f y)
    (hxStar_mem : xStar ∈ X) (hxStar_min : ∀ y ∈ X, f xStar ≤ f y) :
    0 ≤ f xδ - f xStar ∧ f xδ - f xStar ≤ (δ / r) * L₀ * D := by
  have hxδ_X : xδ ∈ X := shrunkSet_subset hfconv.1 hx0 hr hδ hδr hxδ_mem
  exact ⟨sub_nonneg.mpr (hxStar_min xδ hxδ_X), sub_le_iff_le_add'.mpr <| by
    have hhi := shrunkSet_le_add_of_convex_lipschitz hx0 hr hδ hδr hL₀ hdiam hfconv hflip hxδ_min
      hxStar_mem
    linarith⟩

end ShrunkSet

/-! ### Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma witness_e₀_norm :
    ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma witness_e₁_norm :
    ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

private lemma closedBall_unit_diam :
    ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u - v‖ ≤ 2 := by
  intro u hu v hv; rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  exact (norm_sub_le u v).trans (by linarith)

private lemma witness_blockRange_two_one {j : ℕ} (hj : j < numBlocks 2 1) :
    blockRange 2 1 j = {j} := by
  have hj2 : j < 2 := by simpa [numBlocks_def] using hj
  rw [blockRange_def, blockStart_def, blockEnd_def, mul_one, mul_one,
    min_eq_right (by omega : j + 1 ≤ 2), Nat.Ico_succ_singleton]

private lemma witness_altLinear_hxStar :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ if t = 0 then ⟪e₀, x⟫_ℝ else ⟪-e₀, x⟫_ℝ
    let xStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then -e₀ else e₀
    ∀ t < 2, xStar t ∈ X ∧ ∀ u ∈ X, f t (xStar t) ≤ f t u := by
  intro X e₀ f xStar t _
  have he₀_mem : e₀ ∈ X := by rw [Metric.mem_closedBall, dist_zero_right, witness_e₀_norm]
  have hneg_mem : -e₀ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, witness_e₀_norm]
  have hcs_bound : ∀ u ∈ X, |⟪e₀, u⟫_ℝ| ≤ 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact (abs_real_inner_le_norm e₀ u).trans (by rw [witness_e₀_norm, one_mul]; exact hu)
  by_cases ht : t = 0
  · refine ⟨by simp [xStar, ht, hneg_mem], fun u hu ↦ ?_⟩
    have hval : f t (xStar t) = -1 := by
      simp only [f, xStar, ht, ↓reduceIte]
      rw [inner_neg_right, real_inner_self_eq_norm_sq, witness_e₀_norm]; norm_num
    rw [hval]; simp only [f, ht, ↓reduceIte]; linarith [neg_abs_le ⟪e₀, u⟫_ℝ, hcs_bound u hu]
  · refine ⟨by simp [xStar, ht, he₀_mem], fun u hu ↦ ?_⟩
    have hval : f t (xStar t) = -1 := by
      simp only [f, xStar, ht, ↓reduceIte]
      rw [inner_neg_left, real_inner_self_eq_norm_sq, witness_e₀_norm]; norm_num
    rw [hval]; simp only [f, ht, ↓reduceIte, inner_neg_left]
    linarith [le_abs_self ⟪e₀, u⟫_ℝ, hcs_bound u hu]

private lemma witness_altLinear_hxTilde :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ if t = 0 then ⟪e₀, x⟫_ℝ else ⟪-e₀, x⟫_ℝ
    let xStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then -e₀ else e₀
    ∀ j < numBlocks 2 1, xStar j ∈ X ∧
      ∀ u ∈ X, (∑ t ∈ blockRange 2 1 j, f t (xStar j)) ≤ ∑ t ∈ blockRange 2 1 j, f t u := by
  intro X e₀ f xStar j hj
  have hj2 : j < 2 := by simpa [numBlocks_def] using hj
  have h := witness_altLinear_hxStar j hj2
  refine ⟨h.1, fun u hu ↦ ?_⟩
  simpa only [witness_blockRange_two_one hj, Finset.sum_singleton] using h.2 u hu

private lemma witness_altLinear_hbdd :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ if t = 0 then ⟪e₀, x⟫_ℝ else ⟪-e₀, x⟫_ℝ
    ∀ t < 2 - 1, BddAbove ((fun u ↦ |f (t + 1) u - f t u|) '' X) := by
  intro X e₀ f t ht
  have ht0 : t = 0 := by omega
  subst ht0; refine ⟨2, ?_⟩; rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hdiff : |f 1 u - f 0 u| = 2 * |⟪e₀, u⟫_ℝ| := by
    simp only [f, Nat.one_ne_zero, ↓reduceIte, inner_neg_left]
    rw [show -⟪e₀, u⟫_ℝ - ⟪e₀, u⟫_ℝ = -(2 * ⟪e₀, u⟫_ℝ) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num)]
  have hcs : |⟪e₀, u⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm e₀ u).trans (by rw [witness_e₀_norm, one_mul]; exact hu)
  linarith

/-- Concrete `[Nontrivial]` shrunk-set witness on `X = Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`: strict shrinkage, interior ball inclusion
`shrunkSet_add_closedBall_subset`, and nonzero optimality gap satisfying
`shrunkSet_le_add_of_convex_lipschitz`. -/
theorem shrunkSet_closedBall_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ
    let xδ : EuclideanSpace ℝ (Fin 2) := -((1 / 2 : ℝ) • e₀)
    let xStar : EuclideanSpace ℝ (Fin 2) := -e₀
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (1 / 2 : ℝ) • e₀ ∈ shrunkSet X (1 / 2) 1 ∧
      e₀ ∉ shrunkSet X (1 / 2) 1 ∧
      shrunkSet X (1 / 2) 1 ⊆ X ∧
      (∀ x ∈ shrunkSet X (1 / 2) 1, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
        x + (1 / 2 : ℝ) • u ∈ X) ∧
      xδ ∈ shrunkSet X (1 / 2) 1 ∧
      xStar ∈ X ∧
      f xStar < f xδ ∧
      f xδ ≤ f xStar + ((1 / 2 : ℝ) / 1) * 1 * 2 := by
  intro X e₀ f xδ xStar
  have he₀_mem : e₀ ∈ X := by rw [Metric.mem_closedBall, dist_zero_right, witness_e₀_norm]
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have hconv : Convex ℝ X := convex_closedBall 0 1
  have hhalf_eq : (1 - (1 / 2 : ℝ) / 1) = 1 / 2 := by norm_num
  have hhalf_mem : (1 / 2 : ℝ) • e₀ ∈ shrunkSet X (1 / 2) 1 :=
    ⟨e₀, he₀_mem, by rw [hhalf_eq]⟩
  have he₀_notMem : e₀ ∉ shrunkSet X (1 / 2) 1 := by
    rw [mem_shrunkSet_iff one_pos (by norm_num), Metric.mem_closedBall, dist_zero_right, norm_smul,
      witness_e₀_norm]
    norm_num
  have hsub := shrunkSet_subset hconv hx0 one_pos (δ := 1 / 2) (by norm_num) (by norm_num)
  have hball_sub := shrunkSet_add_closedBall_subset hconv (Set.Subset.refl X)
    one_pos (δ := 1 / 2) (by norm_num) (by norm_num)
  have hxδ_mem : xδ ∈ shrunkSet X (1 / 2) 1 := ⟨-e₀, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, witness_e₀_norm], by
    simp only [xδ, smul_neg, hhalf_eq]⟩
  have hxStar_mem : xStar ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, witness_e₀_norm]
  have hfconv : ConvexOn ℝ X f := ⟨hconv, fun x _ y _ a b _ _ _ ↦ by
    simp only [f, inner_add_right, real_inner_smul_right, smul_eq_mul, le_rfl]⟩
  have hflip : ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ 1 * ‖x - y‖ := fun x _ y _ ↦ by
    simp only [f, ← inner_sub_right, one_mul]
    exact (abs_real_inner_le_norm e₀ (x - y)).trans (by rw [witness_e₀_norm, one_mul])
  have hfxδ : f xδ = -(1 / 2 : ℝ) := by
    simp only [f, xδ]; rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      witness_e₀_norm]; norm_num
  have hfxStar : f xStar = -1 := by
    simp only [f, xStar]; rw [inner_neg_right, real_inner_self_eq_norm_sq, witness_e₀_norm]
    norm_num
  have hxδ_min : ∀ y ∈ shrunkSet X (1 / 2) 1, f xδ ≤ f y := fun y hy ↦ by
    rw [mem_shrunkSet_iff one_pos (by norm_num), Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num)] at hy
    have hnorm_y : ‖y‖ ≤ 1 / 2 := by nlinarith
    have h1 : |f y| ≤ 1 * ‖y‖ :=
      (abs_real_inner_le_norm e₀ y).trans_eq (by rw [witness_e₀_norm, one_mul])
    linarith [neg_abs_le (f y)]
  have hbound := shrunkSet_le_add_of_convex_lipschitz hx0 one_pos (by norm_num) (by norm_num)
    zero_le_one closedBall_unit_diam hfconv hflip hxδ_min hxStar_mem
  exact ⟨inferInstance, hhalf_mem, he₀_notMem, hsub, hball_sub, hxδ_mem, hxStar_mem,
    by linarith, hbound⟩

/-- Concrete `[Nontrivial]` deterministic projected gradient dynamic regret witness on
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` over `T = 2`, `Δ = 1`, `η = 1 / 2`, with
strictly positive `dynamicRegret` and `functionSupVariation`. -/
theorem dynamicRegret_projectedGradient_closedBall_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ if t = 0 then ⟪e₀, x⟫_ℝ else ⟪-e₀, x⟫_ℝ
    let grad : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then e₀ else -e₀
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec 0 (fun t xt ↦ metricProj X (xt - (1 / 2 : ℝ) • grad t))
    let xStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then -e₀ else e₀
    0 < dynamicRegret f x xStar 2 ∧ 0 < functionSupVariation f X 2 ∧
      dynamicRegret f x xStar 2 ≤
        (numBlocks 2 1 : ℝ) * 2 ^ 2 / (2 * (1 / 2)) +
          ((1 / 2 : ℝ) / 2) * ∑ t ∈ Finset.range 2, ‖grad t‖ ^ 2 +
          2 * ∑ t ∈ Finset.range 2, ‖grad t - grad t‖ +
          2 * (1 : ℝ) * functionSupVariation f X 2 := by
  intro X e₀ f grad x xStar
  have he₀_mem : e₀ ∈ X := by rw [Metric.mem_closedBall, dist_zero_right, witness_e₀_norm]
  have hx0 : x 0 ∈ X := Metric.mem_closedBall_self zero_le_one
  have hx1_eq : x 1 = -((1 / 2 : ℝ) • e₀) := by
    have hmem : -((1 / 2 : ℝ) • e₀) ∈ X := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num), witness_e₀_norm]; norm_num
    change metricProj X (0 - (1 / 2 : ℝ) • e₀) = -((1 / 2 : ℝ) • e₀)
    rw [zero_sub, ← smul_neg]; simpa [smul_neg] using metricProj_eq_self hmem
  have hreg_pos : 0 < dynamicRegret f x xStar 2 := by
    rw [dynamicRegret_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hx0_eq : x 0 = 0 := rfl
    have h0 : f 0 (x 0) - f 0 (xStar 0) = 1 := by
      rw [hx0_eq]; simp only [f, xStar, ↓reduceIte, inner_zero_right, zero_sub]
      rw [inner_neg_right, real_inner_self_eq_norm_sq, witness_e₀_norm]; norm_num
    have h1 : f 1 (x 1) - f 1 (xStar 1) = 3 / 2 := by
      simp only [f, Nat.one_ne_zero, ↓reduceIte, hx1_eq, xStar]
      rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, inner_neg_left,
        real_inner_self_eq_norm_sq, witness_e₀_norm]; norm_num
    linarith
  have hvar_pos : 0 < functionSupVariation f X 2 := by
    rw [functionSupVariation_def]; simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton]
    have hmem_val : |f 1 e₀ - f 0 e₀| = 2 := by
      simp only [f, Nat.one_ne_zero, ↓reduceIte]
      rw [inner_neg_left, real_inner_self_eq_norm_sq, witness_e₀_norm]; norm_num
    linarith [le_csSup (witness_altLinear_hbdd 0 (by omega)) ⟨e₀, he₀_mem, rfl⟩]
  have hsubgrad : ∀ t < 2, ∀ y ∈ X, f t (x t) - f t y ≤ ⟪grad t, x t - y⟫_ℝ := fun t _ y _ ↦ by
    by_cases ht : t = 0 <;> simp [f, grad, ht, inner_sub_right]
  refine ⟨hreg_pos, hvar_pos, ?_⟩
  simpa using dynamicRegret_projectedGradient_le Metric.isClosed_closedBall (convex_closedBall 0 1)
    hx0 (fun _ ↦ rfl) hsubgrad witness_altLinear_hxStar witness_altLinear_hxTilde
    witness_altLinear_hbdd closedBall_unit_diam (by norm_num) (le_refl 1)

private noncomputable def twoBoolUniform : Measure (Bool × Bool) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, false) + Measure.dirac (true, true))

private lemma isProbabilityMeasure_twoBoolUniform : IsProbabilityMeasure twoBoolUniform := by
  refine ⟨?_⟩
  simp only [twoBoolUniform, smul_apply, smul_eq_mul, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_twoBoolUniform (h : Bool × Bool → ℝ) :
    ∫ ω, h ω ∂twoBoolUniform =
      (4⁻¹ : ℝ) * (h (false, false) + h (false, true) + h (true, false) + h (true, true)) := by
  have hi : ∀ p, Integrable h (Measure.dirac p) := fun _ ↦ integrable_dirac (by simp)
  have h12 : Integrable h (Measure.dirac (false, false) + Measure.dirac (false, true)) :=
    (hi _).add_measure (hi _)
  rw [twoBoolUniform, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_add_measure (h12.add_measure (hi _)) (hi _), integral_add_measure h12 (hi _),
    integral_add_measure (hi _) (hi _)]
  simp [integral_dirac, mul_add, add_assoc]

/-- Concrete `[Nontrivial]` stochastic biased projected gradient dynamic regret witness on
`Bool × Bool` with uniform probability measure and feasible set `Metric.closedBall 0 1` in
`EuclideanSpace ℝ (Fin 2)`, exercising `integral_dynamicRegret_projectedGradient_le` with nonzero
bias `err` and nonzero orthogonal gradient noise. -/
theorem integral_dynamicRegret_projectedGradient_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ if t = 0 then ⟪e₀, x⟫_ℝ else ⟪-e₀, x⟫_ℝ
    let grad : ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
      fun t _ ↦ if t = 0 then e₀ else -e₀
    let err : ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ (1 / 4 : ℝ) • e₁
    let g : ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ grad t ω + err t ω +
      (if (if t = 0 then ω.1 else ω.2) then (1 / 4 : ℝ) • e₁ else -(1 / 4 : ℝ) • e₁)
    let x : ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ Nat.rec 0 (fun s xs ↦ metricProj X (xs - (1 / 2 : ℝ) • g s ω)) t
    let xStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then -e₀ else e₀
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P),
      (∀ t < 2, 0 < ∫ ω, ‖err t ω‖ ∂P) ∧
      (∀ j < numBlocks 2 1, ∀ t ∈ blockRange 2 1 j,
        ∫ ω, ⟪g t ω - err t ω - grad t ω, x t ω - xStar j⟫_ℝ ∂P = 0) ∧
      ∫ ω, dynamicRegret f (fun t ↦ x t ω) xStar 2 ∂P ≤
        (numBlocks 2 1 : ℝ) * 2 ^ 2 / (2 * (1 / 2)) +
          ((1 / 2 : ℝ) / 2) * ∑ t ∈ Finset.range 2, ∫ ω, ‖g t ω‖ ^ 2 ∂P +
          2 * ∑ t ∈ Finset.range 2, ∫ ω, ‖err t ω‖ ∂P +
          2 * (1 : ℝ) * functionSupVariation f X 2 := by
  intro X e₀ e₁ f grad err g x xStar
  let P := twoBoolUniform
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_twoBoolUniform
  have herr_pos : ∀ t < 2, 0 < ∫ ω, ‖err t ω‖ ∂P := fun t _ ↦ by
    dsimp only [err]
    rw [integral_const, probReal_univ, one_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), witness_e₁_norm]; norm_num
  have horth : ∀ j < numBlocks 2 1, ∀ t ∈ blockRange 2 1 j,
      ∫ ω, ⟪g t ω - err t ω - grad t ω, x t ω - xStar j⟫_ℝ ∂P = 0 := by
    intro j hj t ht
    have hj2 : j < 2 := by simpa [numBlocks_def] using hj
    rw [witness_blockRange_two_one hj, Finset.mem_singleton] at ht; subst t
    have hdiff : ∀ ω, g j ω - err j ω - grad j ω =
        (if (if j = 0 then ω.1 else ω.2) then (1 / 4 : ℝ) • e₁ else -(1 / 4 : ℝ) • e₁) :=
      fun ω ↦ by simp only [g]; abel
    simp_rw [hdiff]; rw [integral_twoBoolUniform]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h0 : ∀ ω, x 0 ω = 0 := fun _ ↦ rfl
      simp only [h0, zero_sub, ↓reduceIte, Bool.false_eq_true, inner_neg_right,
        real_inner_smul_left]; ring
    · have hx1_indep : ∀ b₀ b₂ : Bool, x 1 (b₀, b₂) = x 1 (b₀, false) := fun b₀ b₂ ↦ by
        simp [x, g, grad, err]
      simp only [Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
      rw [hx1_indep false true, hx1_indep true true]; simp only [real_inner_smul_left]; ring
  have hsubgrad : ∀ ω, ∀ t < 2, ∀ y ∈ X, f t (x t ω) - f t y ≤ ⟪grad t ω, x t ω - y⟫_ℝ :=
    fun ω t _ y _ ↦ by by_cases ht : t = 0 <;> simp [f, grad, ht, inner_sub_right]
  have hint_all : ∀ φ : Bool × Bool → ℝ, Integrable φ P := fun _ ↦ Integrable.of_finite
  refine ⟨P, hP, herr_pos, horth, ?_⟩
  simpa using integral_dynamicRegret_projectedGradient_le P Metric.isClosed_closedBall
    (convex_closedBall 0 1) (fun _ ↦ Metric.mem_closedBall_self zero_le_one) (fun _ _ ↦ rfl)
    hsubgrad witness_altLinear_hxStar witness_altLinear_hxTilde witness_altLinear_hbdd
    closedBall_unit_diam (by norm_num) (le_refl 1) horth (hint_all _) (fun _ _ ↦ hint_all _)
    (fun _ _ ↦ hint_all _) (fun _ _ _ _ ↦ hint_all _) (fun _ _ _ _ ↦ hint_all _)
    (fun _ _ _ _ ↦ hint_all _)
end Witnesses
end Optimization
