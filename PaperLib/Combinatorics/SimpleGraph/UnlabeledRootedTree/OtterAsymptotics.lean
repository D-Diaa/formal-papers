module

public import PaperLib.Combinatorics.SimpleGraph.UnlabeledRootedTree.Ordered
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledRootedTree.Unlabeled
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generating Series, Convergence Bounds, and Uniform Entropy of Unlabeled Rooted Trees

This module develops the generating-series theory of unlabeled unordered rooted trees
(OEIS A000081, `PaperLib.SimpleGraph.unlabeledRootedTreeCount`) and proves unconditional
convergence,
radius, and uniform-entropy bounds under standard Lean axioms:

1. **Generating series and singularity constants**: `PaperLib.SimpleGraph.otterSeries`,
   `PaperLib.SimpleGraph.otterSeriesDerivScaled`, radius of convergence
   `PaperLib.SimpleGraph.otterRadius`,
   growth constant `PaperLib.SimpleGraph.otterGrowthConst`, residual sums
   `PaperLib.SimpleGraph.otterResidualSum`
   and `PaperLib.SimpleGraph.otterDerivResidual`, and Otter prefactor
   `PaperLib.SimpleGraph.otterPrefactor`.
2. **Unconditional bounds, summability, entropy, and separation witnesses**: Catalan and
   `4 ^ (n - 1)` upper bounds on `unlabeledRootedTreeCount`, convergence on `[0, 1 / 4)` and
   divergence at `4 / 5` giving `1 / 4 ≤ otterRadius ≤ 4 / 5`, strict positivity of `otterRadius`,
   `otterGrowthConst`, and `otterPrefactor`, summability of the residual sums at `otterRadius`,
   exact uniform unlabeled tree entropy `H₂(uniform(UnlabeledRootedTree (n + 1))) = log₂ a_{n+1}`
   with linear lower and upper bounds (`k ≤ H₂(uniform(UnlabeledRootedTree (3 * k + 2)))` and
   `H₂(uniform(UnlabeledRootedTree (n + 1))) ≤ 2 * n`), strict separation from ordered rooted
   trees at `n = 4`, and impossibility of Otter-type asymptotics for labeled trees or purely
   polynomial asymptotics for unlabeled trees.

## Main declarations

- `PaperLib.SimpleGraph.otterSeries`, `PaperLib.SimpleGraph.otterSeriesDerivScaled`,
  `PaperLib.SimpleGraph.otterRadius`,
  `PaperLib.SimpleGraph.otterGrowthConst`, `PaperLib.SimpleGraph.otterResidualSum`,
  `PaperLib.SimpleGraph.otterDerivResidual`, `PaperLib.SimpleGraph.otterPrefactor`.
- `PaperLib.SimpleGraph.unlabeledRootedTreeCount_le_ordered`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_le_catalan`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_le_four_pow_sub_one`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_le_four_pow`,
  `PaperLib.SimpleGraph.quarter_le_otterRadius`,
  `PaperLib.SimpleGraph.not_summable_otterSeries_four_fifths`,
  `PaperLib.SimpleGraph.otterRadius_le_four_fifths`,
  `PaperLib.SimpleGraph.otterRadius_pos`, `PaperLib.SimpleGraph.otterRadius_lt_one`,
  `PaperLib.SimpleGraph.otterGrowthConst_pos`,
  `PaperLib.SimpleGraph.five_quarters_le_otterGrowthConst`,
  `PaperLib.SimpleGraph.otterGrowthConst_le_four`,
  `PaperLib.SimpleGraph.logb_two_five_quarters_le_otterGrowthConst`,
  `PaperLib.SimpleGraph.logb_two_otterGrowthConst_le_two`,
  `PaperLib.SimpleGraph.otterPrefactor_pos`,
  `PaperLib.SimpleGraph.summable_otterSeries_of_mem_Ico`,
  `PaperLib.SimpleGraph.summable_otterSeriesDerivScaled_of_mem_Ico`,
  `PaperLib.SimpleGraph.summable_otterResidualSum_at_otterRadius`,
  `PaperLib.SimpleGraph.summable_otterDerivResidual_at_otterRadius`.
- `PaperLib.SimpleGraph.instNonemptyUnlabeledRootedTreeSucc`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_unlabeledRootedTree`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_unlabeledRootedTree_nonneg`,
  `PaperLib.SimpleGraph.le_pmfEntropyBase_uniform_unlabeledRootedTree_three_mul_add_two`,
  `PaperLib.SimpleGraph.pmfEntropyBase_uniform_unlabeledRootedTree_le`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_four_lt_ordered`,
  `PaperLib.SimpleGraph.not_isEquivalent_labeledTreeCount_exp_poly`,
  `PaperLib.SimpleGraph.not_isEquivalent_unlabeledRootedTreeCount_poly`.
## References

* G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
  Acta Math. 68 (1937), 145–254, `doi:10.1007/bf02546665`.
* R. Otter, *The number of trees*, Ann. of Math. (2) 49 (1948), 583–599,
  `doi:10.2307/1969046`.
* P. Flajolet and A. Odlyzko, *The average height of binary trees and other simple trees*,
  J. Comput. System Sci. 25 (1982), no. 2, 171–213,
  `doi:10.1016/0022-0000(82)90004-6`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* F. Harary and E. M. Palmer, *Graphical Enumeration*, Academic Press, 1973,
  `doi:10.1016/c2013-0-10826-4`.
-/

public section

open scoped Asymptotics Topology

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Tree Generating Series, Radius of Convergence, and Otter Constants -/

section Definitions

/-- Generating series $T(x) = \sum_{n=0}^{\infty} a_n x^n$ of unlabeled unordered rooted trees
(OEIS A000081). -/
@[expose] noncomputable def otterSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (unlabeledRootedTreeCount n : ℝ) * x ^ n

/-- Definitional unfolding of `otterSeries`. -/
theorem otterSeries_def (x : ℝ) :
    otterSeries x = ∑' n : ℕ, (unlabeledRootedTreeCount n : ℝ) * x ^ n := rfl

/-- The generating series `otterSeries` vanishes at `0`. -/
@[simp]
theorem otterSeries_zero : otterSeries 0 = 0 := by
  rw [otterSeries_def]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  cases n with | zero => simp [unlabeledRootedTreeCount_zero] | succ _ => simp

/-- Scaled derivative series $S(x) = x T'(x) = \sum_{n=0}^{\infty} n a_n x^n$. -/
@[expose] noncomputable def otterSeriesDerivScaled (x : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (unlabeledRootedTreeCount n : ℝ) * x ^ n

/-- Definitional unfolding of `otterSeriesDerivScaled`. -/
theorem otterSeriesDerivScaled_def (x : ℝ) : otterSeriesDerivScaled x =
    ∑' n : ℕ, (n : ℝ) * (unlabeledRootedTreeCount n : ℝ) * x ^ n := rfl

/-- The scaled derivative series `otterSeriesDerivScaled` vanishes at `0`. -/
@[simp]
theorem otterSeriesDerivScaled_zero : otterSeriesDerivScaled 0 = 0 := by
  rw [otterSeriesDerivScaled_def]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  cases n with | zero => simp | succ _ => simp

/-- Radius of convergence $\rho$ of the unlabeled rooted-tree generating series `otterSeries`. -/
@[expose] noncomputable def otterRadius : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n)}

/-- Definitional unfolding of `otterRadius`. -/
theorem otterRadius_def : otterRadius =
    sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n)} := rfl

/-- Exponential growth base $d = \rho^{-1}$ of unlabeled rooted trees. -/
@[expose] noncomputable def otterGrowthConst : ℝ := otterRadius⁻¹

/-- Definitional unfolding of `otterGrowthConst`. -/
theorem otterGrowthConst_def : otterGrowthConst = otterRadius⁻¹ := rfl

/-- Pólya residual sum $R(x) = \sum_{k=0}^{\infty} T(x^{k+2}) / (k + 2)$. -/
@[expose] noncomputable def otterResidualSum (x : ℝ) : ℝ :=
  ∑' k : ℕ, otterSeries (x ^ (k + 2)) / ((k : ℝ) + 2)

/-- Definitional unfolding of `otterResidualSum`. -/
theorem otterResidualSum_def (x : ℝ) :
    otterResidualSum x = ∑' k : ℕ, otterSeries (x ^ (k + 2)) / ((k : ℝ) + 2) := rfl

/-- The residual sum `otterResidualSum` vanishes at `0`. -/
@[simp]
theorem otterResidualSum_zero : otterResidualSum 0 = 0 := by
  rw [otterResidualSum_def]; refine (tsum_congr fun _ ↦ ?_).trans tsum_zero; simp

/-- Derivative residual sum $R_1(x) = \sum_{k=0}^{\infty} S(x^{k+2})$. -/
@[expose] noncomputable def otterDerivResidual (x : ℝ) : ℝ :=
  ∑' k : ℕ, otterSeriesDerivScaled (x ^ (k + 2))

/-- Definitional unfolding of `otterDerivResidual`. -/
theorem otterDerivResidual_def (x : ℝ) :
    otterDerivResidual x = ∑' k : ℕ, otterSeriesDerivScaled (x ^ (k + 2)) := rfl

/-- The derivative residual sum `otterDerivResidual` vanishes at `0`. -/
@[simp]
theorem otterDerivResidual_zero : otterDerivResidual 0 = 0 := by
  rw [otterDerivResidual_def]; refine (tsum_congr fun _ ↦ ?_).trans tsum_zero; simp

/-- Otter asymptotic prefactor $c = \sqrt{1 + R_1(\rho)} / \sqrt{2\pi}$. -/
@[expose] noncomputable def otterPrefactor : ℝ :=
  Real.sqrt (1 + otterDerivResidual otterRadius) / Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `otterPrefactor`. -/
theorem otterPrefactor_def : otterPrefactor =
    Real.sqrt (1 + otterDerivResidual otterRadius) / Real.sqrt (2 * Real.pi) := rfl

end Definitions

/-! ### 2. Unconditional Combinatorial, Convergence, Entropy, and Sharpness Bounds -/

section UnconditionalBounds

/-- Forgetting canonical sibling ordering embeds `UnlabeledRootedTree n` into `OrderedRootedTree n`,
so `unlabeledRootedTreeCount n ≤ Fintype.card (OrderedRootedTree n)`. -/
theorem unlabeledRootedTreeCount_le_ordered (n : ℕ) :
    unlabeledRootedTreeCount n ≤ Fintype.card (OrderedRootedTree n) := by
  rw [unlabeledRootedTreeCount_def]
  let f : UnlabeledRootedTree n → OrderedRootedTree n := fun t ↦ ⟨t.1, t.2.1⟩
  exact Fintype.card_le_of_injective f fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : OrderedRootedTree n → CanonTree) h)

/-- For every `n ≥ 1`, `unlabeledRootedTreeCount n ≤ catalan (n - 1)`. -/
theorem unlabeledRootedTreeCount_le_catalan {n : ℕ} (hn : 1 ≤ n) :
    unlabeledRootedTreeCount n ≤ catalan (n - 1) := by
  rw [← fintypeCard_orderedRootedTree n hn]; exact unlabeledRootedTreeCount_le_ordered n

/-- For every `n ≥ 1`, `unlabeledRootedTreeCount n ≤ 4 ^ (n - 1)`. -/
theorem unlabeledRootedTreeCount_le_four_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    unlabeledRootedTreeCount n ≤ 4 ^ (n - 1) := by
  calc unlabeledRootedTreeCount n ≤ catalan (n - 1) := unlabeledRootedTreeCount_le_catalan hn
    _ ≤ (n - 1).centralBinom := by rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _
    _ ≤ 4 ^ (n - 1) := Nat.centralBinom_le_four_pow (n - 1)

/-- For every `n : ℕ`, `unlabeledRootedTreeCount n ≤ 4 ^ n`. -/
theorem unlabeledRootedTreeCount_le_four_pow (n : ℕ) :
    unlabeledRootedTreeCount n ≤ 4 ^ n := by
  cases n with
  | zero => simp [unlabeledRootedTreeCount_zero]
  | succ m =>
    exact (unlabeledRootedTreeCount_le_four_pow_sub_one (Nat.succ_pos m)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le (m + 1) 1))

/-- For `0 ≤ x < 1 / 4`, the generating series `otterSeries x` converges. -/
theorem summable_otterSeries_of_nonneg_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 4) :
    Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
    (fun n ↦ ?_) (summable_geometric_of_lt_one (by linarith) (by linarith : 4 * x < 1))
  calc (unlabeledRootedTreeCount n : ℝ) * x ^ n ≤ (4 : ℝ) ^ n * x ^ n := by
        gcongr; exact_mod_cast unlabeledRootedTreeCount_le_four_pow n
    _ = (4 * x) ^ n := (mul_pow 4 x n).symm

/-- At `x = 4 / 5`, the generating series of unlabeled rooted trees diverges because
`2 ^ k ≤ unlabeledRootedTreeCount (3 * k + 2)`. -/
theorem not_summable_otterSeries_four_fifths :
    ¬ Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * ((4 / 5 : ℝ) ^ n)) := by
  intro hsum
  have hlim := hsum.tendsto_atTop_zero.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
      Filter.Tendsto (fun k : ℕ ↦ 3 * k + 2) Filter.atTop Filter.atTop)
  have hge : ∀ k : ℕ, (16 / 25 : ℝ) ≤
      (unlabeledRootedTreeCount (3 * k + 2) : ℝ) * ((4 / 5 : ℝ) ^ (3 * k + 2)) := by
    intro k
    have h2 : (2 : ℝ) ^ k ≤ (unlabeledRootedTreeCount (3 * k + 2) : ℝ) := by
      exact_mod_cast two_pow_le_unlabeledRootedTreeCount_three_mul_add_two k
    have hmp : (2 : ℝ) ^ k * ((4 / 5 : ℝ) ^ 3) ^ k = (2 * (4 / 5 : ℝ) ^ 3) ^ k :=
      (mul_pow 2 ((4 / 5 : ℝ) ^ 3) k).symm
    have hpow : (2 : ℝ) ^ k * (4 / 5 : ℝ) ^ (3 * k + 2) = (16 / 25 : ℝ) * (128 / 125 : ℝ) ^ k := by
      rw [pow_add, pow_mul]
      calc (2 : ℝ) ^ k * (((4 / 5 : ℝ) ^ 3) ^ k * (4 / 5 : ℝ) ^ 2)
          = ((2 : ℝ) ^ k * ((4 / 5 : ℝ) ^ 3) ^ k) * (4 / 5 : ℝ) ^ 2 := by ring
        _ = (2 * (4 / 5 : ℝ) ^ 3) ^ k * (4 / 5 : ℝ) ^ 2 := by rw [hmp]
        _ = (16 / 25 : ℝ) * (128 / 125 : ℝ) ^ k := by norm_num; ring
    have h128 : (1 : ℝ) ≤ (128 / 125 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (16 / 25 : ℝ) = (16 / 25 : ℝ) * 1 := by ring
      _ ≤ (16 / 25 : ℝ) * (128 / 125 : ℝ) ^ k := by gcongr
      _ = (2 : ℝ) ^ k * (4 / 5 : ℝ) ^ (3 * k + 2) := hpow.symm
      _ ≤ (unlabeledRootedTreeCount (3 * k + 2) : ℝ) * (4 / 5 : ℝ) ^ (3 * k + 2) := by gcongr
  have hle : (16 / 25 : ℝ) ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
  linarith

private lemma otterRadius_set_nonempty :
    {x : ℝ | 0 ≤ x ∧ Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n)}.Nonempty :=
  ⟨0, le_rfl, summable_otterSeries_of_nonneg_of_lt le_rfl (by norm_num)⟩

private lemma otterRadius_set_mem_le {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧
      Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n)}) :
    x ≤ 4 / 5 := by
  by_contra! hgt; apply not_summable_otterSeries_four_fifths
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hgt.le n)
      (Nat.cast_nonneg _)) hx.2

private lemma otterRadius_set_bddAbove :
    BddAbove {x : ℝ | 0 ≤ x ∧ Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n)} :=
  ⟨4 / 5, fun _ hx ↦ otterRadius_set_mem_le hx⟩

/-- Unconditional lower bound on the radius of convergence: `1 / 4 ≤ otterRadius`. -/
theorem quarter_le_otterRadius : (1 / 4 : ℝ) ≤ otterRadius := by
  have hzero : (0 : ℝ) ≤ otterRadius := by
    rw [otterRadius_def]; exact le_csSup otterRadius_set_bddAbove
      ⟨le_rfl, summable_otterSeries_of_nonneg_of_lt le_rfl (by norm_num)⟩
  by_contra! hlt
  have hy0 : 0 ≤ (otterRadius + 1 / 4) / 2 := by linarith
  have hy1 : (otterRadius + 1 / 4) / 2 < 1 / 4 := by linarith
  have hy_le : (otterRadius + 1 / 4) / 2 ≤ otterRadius := by
    rw [otterRadius_def]
    exact le_csSup otterRadius_set_bddAbove ⟨hy0, summable_otterSeries_of_nonneg_of_lt hy0 hy1⟩
  linarith

/-- Unconditional upper bound on the radius of convergence: `otterRadius ≤ 4 / 5`. -/
theorem otterRadius_le_four_fifths : otterRadius ≤ 4 / 5 := by
  rw [otterRadius_def]; exact csSup_le otterRadius_set_nonempty fun _ hx ↦ otterRadius_set_mem_le hx

/-- The convergence radius `otterRadius` is strictly positive. -/
theorem otterRadius_pos : 0 < otterRadius :=
  lt_of_lt_of_le (by norm_num) quarter_le_otterRadius

/-- The convergence radius `otterRadius` is strictly less than `1`. -/
theorem otterRadius_lt_one : otterRadius < 1 :=
  lt_of_le_of_lt otterRadius_le_four_fifths (by norm_num)

/-- The exponential growth base `otterGrowthConst = otterRadius⁻¹` is strictly positive. -/
theorem otterGrowthConst_pos : 0 < otterGrowthConst := by
  rw [otterGrowthConst_def]; exact inv_pos.mpr otterRadius_pos

/-- Unconditional lower bound on the growth constant: `5 / 4 ≤ otterGrowthConst`. -/
theorem five_quarters_le_otterGrowthConst : (5 / 4 : ℝ) ≤ otterGrowthConst := by
  rw [otterGrowthConst_def, show (5 / 4 : ℝ) = (4 / 5)⁻¹ by norm_num]
  exact (inv_le_inv₀ (by norm_num) otterRadius_pos).mpr otterRadius_le_four_fifths

/-- Unconditional upper bound on the growth constant: `otterGrowthConst ≤ 4`. -/
theorem otterGrowthConst_le_four : otterGrowthConst ≤ 4 := by
  rw [otterGrowthConst_def, show (4 : ℝ) = (1 / 4)⁻¹ by norm_num]
  exact (inv_le_inv₀ otterRadius_pos (by norm_num)).mpr quarter_le_otterRadius

/-- Unconditional lower bound on the binary entropy rate:
`Real.logb 2 (5 / 4) ≤ Real.logb 2 otterGrowthConst`. -/
theorem logb_two_five_quarters_le_otterGrowthConst :
    Real.logb 2 (5 / 4) ≤ Real.logb 2 otterGrowthConst :=
  Real.logb_le_logb_of_le one_lt_two (by norm_num) five_quarters_le_otterGrowthConst

/-- Unconditional upper bound on the binary entropy rate:
`Real.logb 2 otterGrowthConst ≤ 2`. -/
theorem logb_two_otterGrowthConst_le_two : Real.logb 2 otterGrowthConst ≤ 2 := by
  calc Real.logb 2 otterGrowthConst ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le one_lt_two otterGrowthConst_pos
          (by linarith [otterGrowthConst_le_four])
    _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num

private lemma otterSeriesDerivScaled_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ otterSeriesDerivScaled x := by
  rw [otterSeriesDerivScaled_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hx n)

/-- The Otter prefactor `otterPrefactor` is strictly positive. -/
theorem otterPrefactor_pos : 0 < otterPrefactor := by
  rw [otterPrefactor_def]
  have hres : 0 ≤ otterDerivResidual otterRadius := by
    rw [otterDerivResidual_def]
    exact tsum_nonneg fun k ↦ otterSeriesDerivScaled_nonneg (pow_nonneg otterRadius_pos.le _)
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by positivity))

/-- For every `x ∈ [0, otterRadius)`, the generating series `otterSeries x` converges. -/
theorem summable_otterSeries_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) otterRadius) :
    Summable (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ) * x ^ n) := by
  obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup otterRadius_set_nonempty hx.2
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le n) (Nat.cast_nonneg _))
    hy_mem.2

/-- For every `x ∈ [0, otterRadius)`, the scaled derivative series `otterSeriesDerivScaled x`
converges. -/
theorem summable_otterSeriesDerivScaled_of_mem_Ico {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) otterRadius) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (unlabeledRootedTreeCount n : ℝ) * x ^ n) := by
  obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup otterRadius_set_nonempty hx.2
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hxy_norm : ‖x / y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx.1 hy_pos.le)]
    exact (div_lt_one hy_pos).mpr hxy
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) * (x / y) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hxy_norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hy_mem.2.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hx.1 _))
    (fun m ↦ ?_) ((summable_nat_add_iff N).mpr hgeom)
  have hbound : (unlabeledRootedTreeCount (m + N) : ℝ) * y ^ (m + N) ≤ 1 :=
    (hN (m + N) (Nat.le_add_left N m)).le
  have hmul : (unlabeledRootedTreeCount (m + N) : ℝ) * x ^ (m + N) ≤ (x / y) ^ (m + N) := by
    calc (unlabeledRootedTreeCount (m + N) : ℝ) * x ^ (m + N)
        = (unlabeledRootedTreeCount (m + N) : ℝ) * (y * (x / y)) ^ (m + N) := by
          conv_lhs => rw [← mul_div_cancel₀ x hy_pos.ne']
      _ = ((unlabeledRootedTreeCount (m + N) : ℝ) * y ^ (m + N)) * (x / y) ^ (m + N) := by
          rw [mul_pow]; ring
      _ ≤ 1 * (x / y) ^ (m + N) := by gcongr; exact pow_nonneg (div_nonneg hx.1 hy_pos.le) _
      _ = (x / y) ^ (m + N) := one_mul _
  calc ((m + N : ℕ) : ℝ) * (unlabeledRootedTreeCount (m + N) : ℝ) * x ^ (m + N)
      = ((m + N : ℕ) : ℝ) * ((unlabeledRootedTreeCount (m + N) : ℝ) * x ^ (m + N)) := by ring
    _ ≤ ((m + N : ℕ) : ℝ) * (x / y) ^ (m + N) := by gcongr

private lemma otterSeries_pow_add_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx2 : x ^ 2 < otterRadius) (k : ℕ) :
    0 ≤ otterSeries (x ^ (k + 2)) ∧
      otterSeries (x ^ (k + 2)) ≤ otterSeries (x ^ 2) * x ^ k := by
  have hxk2_le : x ^ (k + 2) ≤ x ^ 2 := by
    rw [add_comm k 2, pow_add]; exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hx0 hx1)
  have hsum2 := summable_otterSeries_of_mem_Ico ⟨sq_nonneg x, hx2⟩
  have hsumk := summable_otterSeries_of_mem_Ico ⟨pow_nonneg hx0 _, lt_of_le_of_lt hxk2_le hx2⟩
  refine ⟨?_, ?_⟩
  · rw [otterSeries_def]
    exact tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg hx0 _) _)
  · rw [otterSeries_def, otterSeries_def, ← tsum_mul_right]
    refine hsumk.tsum_le_tsum (fun n ↦ ?_) (hsum2.mul_right (x ^ k))
    cases n with
    | zero => simp [unlabeledRootedTreeCount_zero]
    | succ m =>
      have hp : (x ^ k) ^ (m + 1) ≤ x ^ k := by
        simpa [pow_one] using pow_le_pow_of_le_one (pow_nonneg hx0 k) (pow_le_one₀ hx0 hx1)
          (Nat.succ_pos m)
      rw [show x ^ (k + 2) = x ^ 2 * x ^ k by rw [add_comm k 2, pow_add], mul_pow]
      calc
        (unlabeledRootedTreeCount (m + 1) : ℝ) * ((x ^ 2) ^ (m + 1) * (x ^ k) ^ (m + 1))
          = ((unlabeledRootedTreeCount (m + 1) : ℝ) * (x ^ 2) ^ (m + 1)) *
              (x ^ k) ^ (m + 1) := by ring
        _ ≤ ((unlabeledRootedTreeCount (m + 1) : ℝ) * (x ^ 2) ^ (m + 1)) * x ^ k := by gcongr

private lemma otterSeriesDerivScaled_pow_add_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx2 : x ^ 2 < otterRadius) (k : ℕ) :
    0 ≤ otterSeriesDerivScaled (x ^ (k + 2)) ∧
      otterSeriesDerivScaled (x ^ (k + 2)) ≤ otterSeriesDerivScaled (x ^ 2) * x ^ k := by
  have hxk2_le : x ^ (k + 2) ≤ x ^ 2 := by
    rw [add_comm k 2, pow_add]; exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hx0 hx1)
  have hsum2 := summable_otterSeriesDerivScaled_of_mem_Ico ⟨sq_nonneg x, hx2⟩
  have hsumk :=
    summable_otterSeriesDerivScaled_of_mem_Ico ⟨pow_nonneg hx0 _, lt_of_le_of_lt hxk2_le hx2⟩
  refine ⟨otterSeriesDerivScaled_nonneg (pow_nonneg hx0 _), ?_⟩
  rw [otterSeriesDerivScaled_def, otterSeriesDerivScaled_def, ← tsum_mul_right]
  refine hsumk.tsum_le_tsum (fun n ↦ ?_) (hsum2.mul_right (x ^ k))
  cases n with
  | zero => simp
  | succ m =>
    have hp : (x ^ k) ^ (m + 1) ≤ x ^ k := by
      simpa [pow_one] using pow_le_pow_of_le_one (pow_nonneg hx0 k) (pow_le_one₀ hx0 hx1)
        (Nat.succ_pos m)
    rw [show x ^ (k + 2) = x ^ 2 * x ^ k by rw [add_comm k 2, pow_add], mul_pow]
    calc
      ((m + 1 : ℕ) : ℝ) * (unlabeledRootedTreeCount (m + 1) : ℝ) *
          ((x ^ 2) ^ (m + 1) * (x ^ k) ^ (m + 1))
        = (((m + 1 : ℕ) : ℝ) * (unlabeledRootedTreeCount (m + 1) : ℝ) *
            (x ^ 2) ^ (m + 1)) * (x ^ k) ^ (m + 1) := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * (unlabeledRootedTreeCount (m + 1) : ℝ) *
            (x ^ 2) ^ (m + 1)) * x ^ k := by gcongr

private lemma summable_otterResidualSum_of_sq_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx2 : x ^ 2 < otterRadius) :
    Summable (fun k : ℕ ↦ otterSeries (x ^ (k + 2)) / ((k : ℝ) + 2)) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (otterSeries_pow_add_two_le hx0 hx1.le hx2 k).1 (by positivity))
    (fun k ↦ (div_le_self (otterSeries_pow_add_two_le hx0 hx1.le hx2 k).1
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
      (otterSeries_pow_add_two_le hx0 hx1.le hx2 k).2)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left (otterSeries (x ^ 2)))

private lemma summable_otterDerivResidual_of_sq_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx2 : x ^ 2 < otterRadius) :
    Summable (fun k : ℕ ↦ otterSeriesDerivScaled (x ^ (k + 2))) :=
  Summable.of_nonneg_of_le (fun k ↦ (otterSeriesDerivScaled_pow_add_two_le hx0 hx1.le hx2 k).1)
    (fun k ↦ (otterSeriesDerivScaled_pow_add_two_le hx0 hx1.le hx2 k).2)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left (otterSeriesDerivScaled (x ^ 2)))

/-- At `x = otterRadius`, the Pólya residual sum `otterResidualSum otterRadius` converges. -/
theorem summable_otterResidualSum_at_otterRadius :
    Summable (fun k : ℕ ↦ otterSeries (otterRadius ^ (k + 2)) / ((k : ℝ) + 2)) :=
  summable_otterResidualSum_of_sq_lt otterRadius_pos.le otterRadius_lt_one
    (by nlinarith [otterRadius_pos, otterRadius_lt_one])

/-- At `x = otterRadius`, the derivative residual sum `otterDerivResidual otterRadius` converges. -/
theorem summable_otterDerivResidual_at_otterRadius :
    Summable (fun k : ℕ ↦ otterSeriesDerivScaled (otterRadius ^ (k + 2))) :=
  summable_otterDerivResidual_of_sq_lt otterRadius_pos.le otterRadius_lt_one
    (by nlinarith [otterRadius_pos, otterRadius_lt_one])

/-- Every `UnlabeledRootedTree (n + 1)` is nonempty (witnessed by `pathCanonTree (n + 1)`). -/
@[expose] instance instNonemptyUnlabeledRootedTreeSucc (n : ℕ) :
    Nonempty (UnlabeledRootedTree (n + 1)) :=
  ⟨⟨pathCanonTree (n + 1), size_pathCanonTree (Nat.succ_pos n), isCanon_pathCanonTree (n + 1)⟩⟩

/-- Exact base-2 Shannon entropy of the uniform distribution on `(n + 1)`-vertex unlabeled rooted
trees equals `Real.logb 2 (unlabeledRootedTreeCount (n + 1))`. -/
theorem pmfEntropyBase_uniform_unlabeledRootedTree (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (UnlabeledRootedTree (n + 1))) =
      Real.logb 2 (unlabeledRootedTreeCount (n + 1)) := by
  rw [pmfEntropyBase_uniformFintype, unlabeledRootedTreeCount_def]; norm_num

/-- Nonnegativity of uniform unlabeled rooted-tree entropy:
`0 ≤ H₂(uniform(UnlabeledRootedTree (n + 1)))`. -/
theorem pmfEntropyBase_uniform_unlabeledRootedTree_nonneg (n : ℕ) :
    0 ≤ InformationTheory.pmfEntropyBase 2
      (PMF.uniformFintype (UnlabeledRootedTree (n + 1))) :=
  InformationTheory.pmfEntropyBase_nonneg 2 _

/-- Linear lower bound on uniform unlabeled tree entropy at `3 * k + 2` vertices:
`(k : ℝ) ≤ H₂(uniform(UnlabeledRootedTree (3 * k + 2)))`. -/
theorem le_pmfEntropyBase_uniform_unlabeledRootedTree_three_mul_add_two (k : ℕ) :
    (k : ℝ) ≤ InformationTheory.pmfEntropyBase 2
      (PMF.uniformFintype (UnlabeledRootedTree (3 * k + 2))) := by
  rw [pmfEntropyBase_uniform_unlabeledRootedTree (3 * k + 1)]
  have hpow : (2 : ℝ) ^ k ≤ (unlabeledRootedTreeCount (3 * k + 2) : ℝ) := by
    exact_mod_cast two_pow_le_unlabeledRootedTreeCount_three_mul_add_two k
  calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
    _ ≤ Real.logb 2 (unlabeledRootedTreeCount ((3 * k + 1) + 1)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hpow

/-- Linear upper bound on uniform unlabeled tree entropy:
`H₂(uniform(UnlabeledRootedTree (n + 1))) ≤ 2 * n`. -/
theorem pmfEntropyBase_uniform_unlabeledRootedTree_le (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (UnlabeledRootedTree (n + 1))) ≤
      2 * (n : ℝ) := by
  rw [pmfEntropyBase_uniform_unlabeledRootedTree]
  have hpos : (0 : ℝ) < unlabeledRootedTreeCount (n + 1) :=
    Nat.cast_pos.mpr (one_le_unlabeledRootedTreeCount (Nat.succ_pos n))
  have hle : (unlabeledRootedTreeCount (n + 1) : ℝ) ≤
      (Fintype.card (OrderedRootedTree (n + 1)) : ℝ) := by
    exact_mod_cast unlabeledRootedTreeCount_le_ordered (n + 1)
  calc
    Real.logb 2 (unlabeledRootedTreeCount (n + 1))
      ≤ Real.logb 2 (Fintype.card (OrderedRootedTree (n + 1))) :=
        Real.logb_le_logb_of_le one_lt_two hpos hle
    _ = InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (OrderedRootedTree (n + 1))) := by
        rw [pmfEntropyBase_uniformFintype]; norm_num
    _ ≤ 2 * (n : ℝ) := pmfEntropyBase_uniform_orderedRootedTree_le n

/-- Strict separation from ordered rooted trees already occurs at `n = 4`:
`unlabeledRootedTreeCount 4 = 4 < 5 = Fintype.card (OrderedRootedTree 4)`. -/
theorem unlabeledRootedTreeCount_four_lt_ordered :
    unlabeledRootedTreeCount 4 < Fintype.card (OrderedRootedTree 4) := by
  rw [unlabeledRootedTreeCount_four, fintypeCard_orderedRootedTree_four]; decide

/-- Labeled trees on `Fin n` (enumerated by Cayley's `n ^ (n - 2)`) never obey an Otter-type
asymptotic `c * d ^ n * n ^ (-3 / 2)` for any real constants `c, d`. -/
theorem not_isEquivalent_labeledTreeCount_exp_poly (c d : ℝ) :
    ¬ (fun n : ℕ ↦ (Fintype.card {T : SimpleGraph (Fin n) // T.IsTree} : ℝ)) ~[Filter.atTop]
        fun n : ℕ ↦ c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
  intro heqv
  obtain ⟨C, hCpos, hbig⟩ := heqv.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Asymptotics.isBigOWith_iff.mp hbig)
  let B : ℝ := max (C * |c|) |d| + 1
  have hB_ge_one : 1 ≤ B := by
    have := abs_nonneg d; change 1 ≤ max (C * |c|) |d| + 1; linarith [le_max_right (C * |c|) |d|]
  have hCc_lt : C * |c| < B := by
    change C * |c| < max (C * |c|) |d| + 1; linarith [le_max_left (C * |c|) |d|]
  have hd_le : |d| ≤ B := by
    change |d| ≤ max (C * |c|) |d| + 1; linarith [le_max_right (C * |c|) |d|]
  let n : ℕ := max (max N 3) (Nat.ceil (B ^ (4 : ℕ)))
  have hB4_le_n : B ^ (4 : ℕ) ≤ (n : ℝ) :=
    (Nat.le_ceil (B ^ (4 : ℕ))).trans (by exact_mod_cast le_max_right (max N 3) _)
  have : NeZero n := ⟨by omega⟩
  have hbound := hN n (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [fintypeCard_isTree (Fin n), Fintype.card_fin, Nat.cast_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
  have hrpow_le_one : (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have habs_rhs : |c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)| ≤ |c| * |d| ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    calc |c| * |d| ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ |c| * |d| ^ n * 1 := by gcongr
      _ = |c| * |d| ^ n := mul_one _
  have hupper : (n : ℝ) ^ (n - 2) < B ^ (n + 1) := by
    calc (n : ℝ) ^ (n - 2) ≤ C * |c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)| := hbound
      _ ≤ C * (|c| * |d| ^ n) := by gcongr
      _ = (C * |c|) * |d| ^ n := by ring
      _ ≤ (C * |c|) * B ^ n := by gcongr
      _ < B * B ^ n := by gcongr
      _ = B ^ (n + 1) := (pow_succ' B n).symm
  have hlower : B ^ (n + 1) ≤ (n : ℝ) ^ (n - 2) := by
    calc B ^ (n + 1) ≤ B ^ (4 * (n - 2)) := pow_right_mono₀ hB_ge_one (by omega)
      _ = (B ^ 4) ^ (n - 2) := pow_mul B 4 (n - 2)
      _ ≤ (n : ℝ) ^ (n - 2) := by gcongr
  exact (not_lt_of_ge hlower) hupper

/-- Unlabeled rooted-tree counts cannot be asymptotically equivalent to any purely polynomial
function `c * n ^ k`. -/
theorem not_isEquivalent_unlabeledRootedTreeCount_poly (c : ℝ) (k : ℕ) :
    ¬ (fun n : ℕ ↦ (unlabeledRootedTreeCount n : ℝ)) ~[Filter.atTop]
        fun n : ℕ ↦ c * (n : ℝ) ^ k := by
  intro heqv
  obtain ⟨C, hCpos, hbig⟩ := heqv.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Asymptotics.isBigOWith_iff.mp hbig)
  let A : ℝ := C * |c| + 1
  have hbound : ∀ m : ℕ, N ≤ m →
      (1 : ℝ) ≤ A * (2 * (3 : ℝ) ^ k) * ((((m + 1 : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ (m + 1)) := by
    intro m hm
    have hbigm := hN (3 * m + 2) (by omega)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
      abs_pow, abs_of_nonneg (a := ((3 * m + 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)] at hbigm
    have h2m : (2 : ℝ) ^ m ≤ (unlabeledRootedTreeCount (3 * m + 2) : ℝ) := by
      exact_mod_cast two_pow_le_unlabeledRootedTreeCount_three_mul_add_two m
    have h3m_le : ((3 * m + 2 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : ((3 * m + 2 : ℕ) : ℝ) ^ k ≤ (3 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h3m_le k).trans_eq (mul_pow 3 _ k)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiv_le : (1 : ℝ) ≤ A * (3 : ℝ) ^ k * (((m + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ m) := by
      have h1 : (2 : ℝ) ^ m ≤ (C * |c|) * ((3 * m + 2 : ℕ) : ℝ) ^ k :=
        h2m.trans (hbigm.trans (by ring_nf; rfl))
      have h2 :
          (C * |c|) * ((3 * m + 2 : ℕ) : ℝ) ^ k ≤ A * (3 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k := by
        calc (C * |c|) * ((3 * m + 2 : ℕ) : ℝ) ^ k ≤ A * ((3 * m + 2 : ℕ) : ℝ) ^ k := by
              gcongr; change C * |c| ≤ C * |c| + 1; linarith
          _ ≤ A * ((3 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k) := by gcongr
          _ = A * (3 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k := by ring
      calc (1 : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ m := by rw [div_self h2pos.ne']
        _ ≤ (A * (3 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ m := by
            gcongr; exact h1.trans h2
        _ = A * (3 : ℝ) ^ k * (((m + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ m) := by ring
    convert hdiv_le using 1; rw [pow_succ']; ring
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ A * (2 * (3 : ℝ) ^ k) * ((((m + 1 : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ (m + 1)))
      Filter.atTop (𝓝 (A * (2 * (3 : ℝ) ^ k) * 0)) :=
    tendsto_const_nhds.mul ((tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).comp
      (Filter.tendsto_add_atTop_nat 1))
  rw [mul_zero] at htend
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hbound⟩)
  linarith

end UnconditionalBounds

end PaperLib.SimpleGraph
