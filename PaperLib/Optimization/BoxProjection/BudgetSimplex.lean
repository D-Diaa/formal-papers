module

public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Inequality-Budget Simplex Projections and Held–Wolfe–Crowder Sorted Thresholds

Euclidean metric projection onto the inequality-budget simplex
`budgetSimplexSet c = {f : EuclideanSpace ℝ ι | (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ c}` via one-sided
water-filling `(f - μ • 1)₊`, canonical least-multiplier duality (`isLeast_budgetSimplexDualMult`)
covering both strictly positive budgets and the `c = 0` boundary ray, active boundary reduction to
`BoxProjection.boxSimplexProj`, the exact finite-step sorted-threshold formula of Held, Wolfe, and
Crowder (1974) (`hwcPrefixAvg`, `hwcThresholdSet`, `hwcThresholdMult`, `budgetSortedDualMult`), and
concrete `Fin 3` witnesses across inactive, active, and zero-budget boundary regimes.

## Main declarations

- `BoxProjection.budgetSimplexSet`, `BoxProjection.mem_budgetSimplexSet_iff`,
  `BoxProjection.budgetSimplexSet_nonempty_iff`, `BoxProjection.convex_budgetSimplexSet`,
  `BoxProjection.isClosed_budgetSimplexSet`, `BoxProjection.isBounded_budgetSimplexSet`,
  `BoxProjection.isCompact_budgetSimplexSet`, `BoxProjection.isComplete_budgetSimplexSet`:
  inequality-budget simplex geometry and boundary box-simplex inclusion.
- `BoxProjection.budgetPosSum`, `BoxProjection.budgetPosSum_antitone`,
  `BoxProjection.continuous_budgetPosSum`, `BoxProjection.budgetPosSum_eq_zero_of_le`,
  `BoxProjection.exists_budgetPosSum_eq`, `BoxProjection.budgetSimplexDualMult`,
  `BoxProjection.budgetSimplexDualMult_nonneg`,
  `BoxProjection.budgetPosSum_budgetSimplexDualMult_eq`,
  `BoxProjection.isLeast_budgetSimplexDualMult`: shifted positive-part sum and canonical least
  nonnegative dual multiplier.
- `BoxProjection.budgetSimplexProj`, `BoxProjection.budgetSimplexProj_mem`,
  `BoxProjection.inner_sub_budgetSimplexProj_nonpos`,
  `BoxProjection.budgetSimplexProj_eq_hilbertProjection`,
  `BoxProjection.eq_budgetSimplexProj_iff`, `BoxProjection.eq_budgetSimplexProj_of_eq_max`,
  `BoxProjection.budgetSimplexProj_eq_self`, `BoxProjection.budgetSimplexProj_idem`,
  `BoxProjection.lipschitzWith_one_budgetSimplexProj`,
  `BoxProjection.budgetSimplexProj_eq_boxSimplexProj`: Euclidean metric projection onto
  `budgetSimplexSet c`, KKT characterization, `1`-Lipschitz continuity, and box-simplex reduction.
- `BoxProjection.hwcPrefixAvg`, `BoxProjection.hwcThresholdSet`,
  `BoxProjection.hwcThresholdMult`, `BoxProjection.zero_mem_hwcThresholdSet`,
  `BoxProjection.sub_hwcThresholdMult_pos_iff`, `BoxProjection.sum_max_sub_hwcThresholdMult_eq`,
  `BoxProjection.hwcThresholdMult_pos`, `BoxProjection.budgetSortedTuple`,
  `BoxProjection.budgetSortedDualMult`,
  `BoxProjection.budgetSortedDualMult_eq_budgetSimplexDualMult`,
  `BoxProjection.budgetSimplexProj_apply_eq_sorted`: Held–Wolfe–Crowder (1974) sorted-threshold
  algorithm and exact coordinate projection formula.
- `BoxProjection.budgetSimplex_fin3_inside_witness`,
  `BoxProjection.budgetSimplex_fin3_over_witness`,
  `BoxProjection.budgetSimplex_fin3_zero_budget_witness`: three-regime `Fin 3` witnesses and
  `0 < c` boundary sharpness.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BoxProjection

section Geometry

variable {ι : Type*} [Fintype ι]

/-- Inequality-budget simplex `{f : EuclideanSpace ℝ ι | (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ c}`. -/
def budgetSimplexSet (c : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ c}

/-- Definitional unfolding of `budgetSimplexSet`. -/
theorem budgetSimplexSet_def (c : ℝ) :
    budgetSimplexSet (ι := ι) c = {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ c} := rfl

@[simp, grind =] theorem mem_budgetSimplexSet_iff {c : ℝ} {f : EuclideanSpace ℝ ι} :
    f ∈ budgetSimplexSet c ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ c := Iff.rfl

/-- Origin membership in `budgetSimplexSet c` holds if and only if `0 ≤ c`. -/
@[grind =] theorem zero_mem_budgetSimplexSet_iff {c : ℝ} :
    (0 : EuclideanSpace ℝ ι) ∈ budgetSimplexSet c ↔ 0 ≤ c := by simp [mem_budgetSimplexSet_iff]

/-- Nonemptiness characterization of `budgetSimplexSet c`: nonempty if and only if `0 ≤ c`. -/
theorem budgetSimplexSet_nonempty_iff {c : ℝ} :
    (budgetSimplexSet (ι := ι) c).Nonempty ↔ 0 ≤ c :=
  ⟨fun ⟨_, hf⟩ ↦ (Finset.sum_nonneg fun i _ ↦ hf.1 i).trans hf.2,
    fun hc ↦ ⟨0, zero_mem_budgetSimplexSet_iff.mpr hc⟩⟩

/-- At budget `c = 0`, `budgetSimplexSet 0` collapses to `{0}`. -/
@[simp] theorem budgetSimplexSet_zero : budgetSimplexSet (ι := ι) 0 = {0} := by
  ext f; simp only [mem_budgetSimplexSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hnn, hle⟩ ↦ ?_, fun hf ↦ by subst hf; simp⟩
  ext i
  have hsum : ∑ j, f j = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hnn j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum i (Finset.mem_univ i)

/-- Negative budgets yield an empty inequality-budget simplex. -/
theorem budgetSimplexSet_eq_empty_of_lt_zero {c : ℝ} (hc : c < 0) :
    budgetSimplexSet (ι := ι) c = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro f hf
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hf.1 i, hf.2]

/-- Convexity of `budgetSimplexSet c` in `EuclideanSpace ℝ ι`. -/
theorem convex_budgetSimplexSet (c : ℝ) : Convex ℝ (budgetSimplexSet (ι := ι) c) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_budgetSimplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i, x i + b * ∑ i, y i
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = c := by rw [← add_mul, hab, one_mul]

/-- Closedness of `budgetSimplexSet c` in `EuclideanSpace ℝ ι`. -/
theorem isClosed_budgetSimplexSet (c : ℝ) : IsClosed (budgetSimplexSet (ι := ι) c) := by
  have heq : budgetSimplexSet (ι := ι) c =
      (⋂ i : ι, {f : EuclideanSpace ℝ ι | 0 ≤ f i}) ∩
        {f : EuclideanSpace ℝ ι | ∑ i, f i ≤ c} := by ext f; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i) continuous_const)

/-- Boundedness of `budgetSimplexSet c` in `EuclideanSpace ℝ ι`. -/
theorem isBounded_budgetSimplexSet (c : ℝ) :
    Bornology.IsBounded (budgetSimplexSet (ι := ι) c) := by
  let M : ℝ := max 0 c
  let R : ℝ := √(∑ _i : ι, M ^ 2)
  have hb : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    Metric.isBounded_closedBall
  refine hb.subset fun f hf ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfi : f i ≤ M := (Finset.single_le_sum (fun j _ ↦ hf.1 j) (Finset.mem_univ i)).trans
    (hf.2.trans (le_max_right 0 c))
  have habs : |f i| ≤ M := by rw [abs_of_nonneg (hf.1 i)]; exact hfi
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Compactness of `budgetSimplexSet c` in `EuclideanSpace ℝ ι`. -/
theorem isCompact_budgetSimplexSet (c : ℝ) : IsCompact (budgetSimplexSet (ι := ι) c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_budgetSimplexSet c)
    (isBounded_budgetSimplexSet c)

/-- Completeness of `budgetSimplexSet c` in `EuclideanSpace ℝ ι`. -/
theorem isComplete_budgetSimplexSet (c : ℝ) : IsComplete (budgetSimplexSet (ι := ι) c) :=
  (isCompact_budgetSimplexSet c).isComplete

/-- Membership in `boxSimplexSet 0 (const c) c` is equivalent to `0 ≤ f` and `∑ i, f i = c`. -/
theorem mem_boxSimplexSet_zero_const_iff {c : ℝ} {f : EuclideanSpace ℝ ι} :
    f ∈ boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ c) c ↔
      (∀ i, 0 ≤ f i) ∧ ∑ i, f i = c := by
  rw [mem_boxSimplexSet_iff, isBoxSimplexFeasible_iff]
  refine ⟨fun ⟨hb, hs⟩ ↦ ⟨fun i ↦ (hb i).1, hs⟩, fun ⟨hnn, hs⟩ ↦ ⟨fun i ↦ ⟨hnn i, ?_⟩, hs⟩⟩
  calc f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
    _ = c := hs

/-- The equality boundary simplex `boxSimplexSet 0 (const c) c` is contained in
`budgetSimplexSet c`. -/
theorem boxSimplexSet_zero_const_subset_budgetSimplexSet (c : ℝ) :
    boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ c) c ⊆ budgetSimplexSet c := fun _ hf ↦ by
  obtain ⟨hnn, hs⟩ := mem_boxSimplexSet_zero_const_iff.mp hf
  exact ⟨hnn, hs.le⟩

end Geometry

section WaterFilling

variable {ι : Type*} [Fintype ι]

/-- Shifted positive-part sum `S⁺_f(μ) = ∑ i, max 0 (f i - μ)`. -/
def budgetPosSum (f : EuclideanSpace ℝ ι) (μ : ℝ) : ℝ := ∑ i, max 0 (f i - μ)

/-- Definitional unfolding of `budgetPosSum`. -/
theorem budgetPosSum_def (f : EuclideanSpace ℝ ι) (μ : ℝ) :
    budgetPosSum f μ = ∑ i, max 0 (f i - μ) := rfl

/-- Nonnegativity of `budgetPosSum f μ`. -/
theorem budgetPosSum_nonneg (f : EuclideanSpace ℝ ι) (μ : ℝ) : 0 ≤ budgetPosSum f μ :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- Evaluation of `budgetPosSum` at `μ = 0`. -/
@[simp, grind =] theorem budgetPosSum_zero_right (f : EuclideanSpace ℝ ι) :
    budgetPosSum f 0 = ∑ i, max 0 (f i) := by simp [budgetPosSum]

/-- Antitonicity of `μ ↦ budgetPosSum f μ`. -/
theorem budgetPosSum_antitone (f : EuclideanSpace ℝ ι) : Antitone (budgetPosSum f) :=
  fun _ _ hμ ↦ Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 (sub_le_sub_left hμ (f i))

/-- Global `(Fintype.card ι)`-Lipschitz bound for `μ ↦ budgetPosSum f μ`. -/
theorem abs_budgetPosSum_sub_le (f : EuclideanSpace ℝ ι) (μ₁ μ₂ : ℝ) :
    |budgetPosSum f μ₁ - budgetPosSum f μ₂| ≤ (Fintype.card ι : ℝ) * |μ₁ - μ₂| := by
  calc |budgetPosSum f μ₁ - budgetPosSum f μ₂|
      = |∑ i, (max 0 (f i - μ₁) - max 0 (f i - μ₂))| := by
          simp only [budgetPosSum, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |max 0 (f i - μ₁) - max 0 (f i - μ₂)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, |μ₁ - μ₂| := Finset.sum_le_sum fun i _ ↦ by
          have h1 := (abs_max_sub_max_le_max 0 (f i - μ₁) 0 (f i - μ₂)).trans_eq
            (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
          exact h1.trans_eq (by rw [show (f i - μ₁) - (f i - μ₂) = -(μ₁ - μ₂) by ring, abs_neg])
    _ = (Fintype.card ι : ℝ) * |μ₁ - μ₂| := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Continuity of `μ ↦ budgetPosSum f μ`. -/
theorem continuous_budgetPosSum (f : EuclideanSpace ℝ ι) : Continuous (budgetPosSum f) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.max ((continuous_const (y := f i)).sub
    continuous_id)

/-- Vanishing characterization: `budgetPosSum f μ = 0` if and only if `∀ i, f i ≤ μ`. -/
theorem budgetPosSum_eq_zero_iff {f : EuclideanSpace ℝ ι} {μ : ℝ} :
    budgetPosSum f μ = 0 ↔ ∀ i, f i ≤ μ := by
  rw [budgetPosSum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left 0 _]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ max_eq_left (sub_nonpos.mpr (h i))⟩
  linarith [h i (Finset.mem_univ i), le_max_right 0 (f i - μ)]

/-- Upper saturation threshold: `budgetPosSum f μ = 0` whenever `∀ i, f i ≤ μ`. -/
theorem budgetPosSum_eq_zero_of_le {f : EuclideanSpace ℝ ι} {μ : ℝ} (hμ : ∀ i, f i ≤ μ) :
    budgetPosSum f μ = 0 :=
  budgetPosSum_eq_zero_iff.mpr hμ

/-- Strict antitonicity of `budgetPosSum f` where positive: if `μ₁ < μ₂` and
`0 < budgetPosSum f μ₁`, then `budgetPosSum f μ₂ < budgetPosSum f μ₁`. -/
theorem budgetPosSum_lt_of_lt_of_pos {f : EuclideanSpace ℝ ι} {μ₁ μ₂ : ℝ}
    (hlt : μ₁ < μ₂) (hpos : 0 < budgetPosSum f μ₁) :
    budgetPosSum f μ₂ < budgetPosSum f μ₁ := by
  have hex : ∃ i ∈ Finset.univ, 0 < max 0 (f i - μ₁) := by
    by_contra hall; push Not at hall
    have h0 : budgetPosSum f μ₁ = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm (hall i hi) (le_max_left 0 _)
    linarith
  obtain ⟨i, hi, hipos⟩ := hex
  have hfi : 0 < f i - μ₁ := by
    rcases le_total (f i - μ₁) 0 with hle | hge
    · rw [max_eq_left hle] at hipos; exact absurd hipos (lt_irrefl 0)
    · rwa [max_eq_right hge] at hipos
  refine Finset.sum_lt_sum (fun j _ ↦ max_le_max_left 0 (sub_le_sub_left hlt.le (f j))) ⟨i, hi, ?_⟩
  rw [max_eq_right hfi.le]
  exact max_lt hfi (sub_lt_sub_left hlt (f i))

/-- Strict uniqueness of any root solving `budgetPosSum f μ = c` for `0 < c`. -/
theorem eq_of_budgetPosSum_eq_of_pos {f : EuclideanSpace ℝ ι} {c μ₁ μ₂ : ℝ}
    (hc : 0 < c) (h₁ : budgetPosSum f μ₁ = c) (h₂ : budgetPosSum f μ₂ = c) : μ₁ = μ₂ := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · linarith [budgetPosSum_lt_of_lt_of_pos hlt (h₁.symm ▸ hc)]
  · rfl
  · linarith [budgetPosSum_lt_of_lt_of_pos hgt (h₂.symm ▸ hc)]

/-- Intermediate Value Theorem existence of a nonnegative threshold solving `budgetPosSum f μ = c`
whenever `0 ≤ c ≤ ∑ i, max 0 (f i)`. -/
theorem exists_budgetPosSum_eq {f : EuclideanSpace ℝ ι} {c : ℝ}
    (hc0 : 0 ≤ c) (hcf : c ≤ ∑ i, max 0 (f i)) :
    ∃ μ : ℝ, 0 ≤ μ ∧ budgetPosSum f μ = c := by
  let μHi : ℝ := ∑ i, max 0 (f i)
  have hμHi_nn : 0 ≤ μHi := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hμHi_zero : budgetPosSum f μHi = 0 := budgetPosSum_eq_zero_of_le fun i ↦
    (le_max_right 0 (f i)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (f j)) (Finset.mem_univ i))
  have h0 : budgetPosSum f 0 = μHi := budgetPosSum_zero_right f
  obtain ⟨μ, hmem, hμ⟩ := intermediate_value_Icc' hμHi_nn
    (continuous_budgetPosSum f).continuousOn ⟨hμHi_zero.symm ▸ hc0, h0.symm ▸ hcf⟩
  exact ⟨μ, hmem.1, hμ⟩

/-- Canonical one-sided water-filling multiplier for `budgetSimplexSet c`: returns `0` when `c < 0`
or `∑ i, max 0 (f i) ≤ c`, and otherwise the minimal nonnegative threshold with
`budgetPosSum f μ ≤ c`. -/
noncomputable def budgetSimplexDualMult (c : ℝ) (f : EuclideanSpace ℝ ι) : ℝ :=
  if c < 0 ∨ ∑ i, max 0 (f i) ≤ c then 0
  else sInf {μ : ℝ | 0 ≤ μ ∧ budgetPosSum f μ ≤ c}

/-- Definitional unfolding of `budgetSimplexDualMult`. -/
theorem budgetSimplexDualMult_def (c : ℝ) (f : EuclideanSpace ℝ ι) :
    budgetSimplexDualMult c f = if c < 0 ∨ ∑ i, max 0 (f i) ≤ c then 0
      else sInf {μ : ℝ | 0 ≤ μ ∧ budgetPosSum f μ ≤ c} := rfl

/-- When `c < 0`, `budgetSimplexDualMult c f = 0`. -/
theorem budgetSimplexDualMult_of_lt_zero {c : ℝ} (hc : c < 0) (f : EuclideanSpace ℝ ι) :
    budgetSimplexDualMult c f = 0 :=
  ite_eq_left (Or.inl hc)

/-- When `∑ i, max 0 (f i) ≤ c`, `budgetSimplexDualMult c f = 0`. -/
theorem budgetSimplexDualMult_of_sum_le {c : ℝ} {f : EuclideanSpace ℝ ι}
    (hle : ∑ i, max 0 (f i) ≤ c) : budgetSimplexDualMult c f = 0 :=
  ite_eq_left (Or.inr hle)

/-- `budgetSimplexDualMult c f` is the least element of
`{μ : ℝ | 0 ≤ μ ∧ ∑ i, max 0 (f i - μ) ≤ c}` whenever `0 ≤ c`. -/
theorem isLeast_budgetSimplexDualMult {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∑ i, max 0 (f i - μ) ≤ c} (budgetSimplexDualMult c f) := by
  set S : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ budgetPosSum f μ ≤ c}
  change IsLeast S (budgetSimplexDualMult c f)
  by_cases hle : ∑ i, max 0 (f i) ≤ c
  · rw [budgetSimplexDualMult_of_sum_le hle]
    exact ⟨⟨le_rfl, by simpa [budgetPosSum_zero_right] using hle⟩, fun _ hμ ↦ hμ.1⟩
  · have hguard : ¬ (c < 0 ∨ ∑ i, max 0 (f i) ≤ c) := by push Not; exact ⟨hc, not_le.mp hle⟩
    rw [budgetSimplexDualMult, ite_eq_right hguard]
    have hclosed : IsClosed S := isClosed_Ici.inter
      (isClosed_le (continuous_budgetPosSum f) continuous_const)
    have hbdd : BddBelow S := ⟨0, fun _ hμ ↦ hμ.1⟩
    let μHi : ℝ := ∑ i, max 0 (f i)
    have hne : S.Nonempty := ⟨μHi, Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, by
      rw [budgetPosSum_eq_zero_of_le fun i ↦ (le_max_right 0 (f i)).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (f j)) (Finset.mem_univ i))]
      exact hc⟩
    exact ⟨hclosed.csInf_mem hne hbdd, fun _ hμ ↦ csInf_le hbdd hμ⟩

/-- Nonnegativity of `budgetSimplexDualMult c f` (`0 ≤ c`). -/
theorem budgetSimplexDualMult_nonneg {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    0 ≤ budgetSimplexDualMult c f :=
  (isLeast_budgetSimplexDualMult hc f).1.1

/-- Upper budget bound `budgetPosSum f (budgetSimplexDualMult c f) ≤ c` when `0 ≤ c`. -/
theorem budgetPosSum_budgetSimplexDualMult_le {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    budgetPosSum f (budgetSimplexDualMult c f) ≤ c :=
  (isLeast_budgetSimplexDualMult hc f).1.2

/-- Strict positivity of `budgetSimplexDualMult c f` when `0 ≤ c < ∑ i, max 0 (f i)`. -/
theorem budgetSimplexDualMult_pos_of_sum_lt {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ ι}
    (hlt : c < ∑ i, max 0 (f i)) : 0 < budgetSimplexDualMult c f := by
  refine lt_of_le_of_ne (budgetSimplexDualMult_nonneg hc f) fun heq ↦ ?_
  have hle := budgetPosSum_budgetSimplexDualMult_le hc f
  rw [← heq, budgetPosSum_zero_right] at hle
  linarith

/-- In the active regime `0 ≤ c < ∑ i, max 0 (f i)`, `budgetSimplexDualMult c f` solves
`budgetPosSum f (budgetSimplexDualMult c f) = c`. -/
theorem budgetPosSum_budgetSimplexDualMult_eq {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ ι}
    (hlt : c < ∑ i, max 0 (f i)) :
    budgetPosSum f (budgetSimplexDualMult c f) = c := by
  have hleast := isLeast_budgetSimplexDualMult hc f
  have hpos : 0 < budgetSimplexDualMult c f := budgetSimplexDualMult_pos_of_sum_lt hc hlt
  refine le_antisymm hleast.1.2 ?_
  by_contra hlt_c; push Not at hlt_c
  set μ := budgetSimplexDualMult c f
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_budgetPosSum f).continuousAt (x := μ)) (c - budgetPosSum f μ) (sub_pos.mpr hlt_c)
  let ε : ℝ := min (μ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hpos) (half_pos hδ)
  let μ' : ℝ := μ - ε
  have hμ'_nn : 0 ≤ μ' := by linarith [min_le_left (μ / 2) (δ / 2)]
  have hdist : dist μ' μ < δ := by
    rw [Real.dist_eq, show μ' - μ = -ε by ring, abs_neg, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hlt' : budgetPosSum f μ' < c := by
    have hb := hball hdist; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
  linarith [hleast.2 ⟨hμ'_nn, hlt'.le⟩]

/-- Euclidean projection onto `budgetSimplexSet c`, defined coordinatewise by
`max 0 (f i - budgetSimplexDualMult c f)`. -/
noncomputable def budgetSimplexProj (c : ℝ) (f : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ max 0 (f i - budgetSimplexDualMult c f)

/-- Definitional unfolding of `budgetSimplexProj`. -/
theorem budgetSimplexProj_def (c : ℝ) (f : EuclideanSpace ℝ ι) :
    budgetSimplexProj c f = WithLp.toLp 2 fun i ↦ max 0 (f i - budgetSimplexDualMult c f) := rfl

@[simp, grind =] theorem budgetSimplexProj_apply (c : ℝ) (f : EuclideanSpace ℝ ι) (i : ι) :
    budgetSimplexProj c f i = max 0 (f i - budgetSimplexDualMult c f) := rfl

/-- Complementary slackness for `budgetSimplexDualMult` and `budgetSimplexProj` (`0 ≤ c`). -/
theorem budgetSimplexDualMult_mul_sum_sub_eq_zero {c : ℝ} (hc : 0 ≤ c)
    (f : EuclideanSpace ℝ ι) :
    budgetSimplexDualMult c f * (∑ i, budgetSimplexProj c f i - c) = 0 := by
  rcases le_or_gt (∑ i, max 0 (f i)) c with hle | hgt
  · rw [budgetSimplexDualMult_of_sum_le hle, zero_mul]
  · have hsum : ∑ i, budgetSimplexProj c f i = c :=
      budgetPosSum_budgetSimplexDualMult_eq hc hgt
    rw [hsum, sub_self, mul_zero]

/-- Primal membership `budgetSimplexProj c f ∈ budgetSimplexSet c` (`0 ≤ c`). -/
theorem budgetSimplexProj_mem {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    budgetSimplexProj c f ∈ budgetSimplexSet c :=
  ⟨fun _ ↦ le_max_left 0 _, budgetPosSum_budgetSimplexDualMult_le hc f⟩

private lemma kkt_inner_sub_nonpos {c μ : ℝ} {f p y : EuclideanSpace ℝ ι}
    (hμ : 0 ≤ μ) (hp : ∀ i, p i = max 0 (f i - μ))
    (hcompl : μ * (∑ i, p i - c) = 0) (hy : y ∈ budgetSimplexSet c) :
    inner ℝ (f - p) (y - p) ≤ 0 := by
  have hdecomp : inner ℝ (f - p) (y - p) =
      (∑ i, ((f i - μ) - p i) * (y i - p i)) + μ * ∑ i, (y i - p i) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm1 : ∑ i, ((f i - μ) - p i) * (y i - p i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rw [hp i]
    rcases le_total (f i - μ) 0 with hlo | hhi
    · rw [max_eq_left hlo, sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hlo (hy.1 i)
    · rw [max_eq_right hhi, sub_self, zero_mul]
  have hterm2 : μ * ∑ i, (y i - p i) ≤ 0 := by
    have hid : μ * ∑ i, (y i - p i) = μ * (∑ i, y i - c) - μ * (∑ i, p i - c) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hid, hcompl, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hy.2)
  linarith

/-- Obtuse-angle variational inequality for `budgetSimplexProj c f` (`0 ≤ c`). -/
theorem inner_sub_budgetSimplexProj_nonpos {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ budgetSimplexSet c) :
    inner ℝ (f - budgetSimplexProj c f) (y - budgetSimplexProj c f) ≤ 0 :=
  kkt_inner_sub_nonpos (budgetSimplexDualMult_nonneg hc f) (fun _ ↦ rfl)
    (budgetSimplexDualMult_mul_sum_sub_eq_zero hc f) hy

/-- Identification of `budgetSimplexProj c` with `GameTheory.hilbertProjection` (`0 ≤ c`). -/
theorem budgetSimplexProj_eq_hilbertProjection {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    budgetSimplexProj c f =
      GameTheory.hilbertProjection (budgetSimplexSet c)
        (budgetSimplexSet_nonempty_iff.mpr hc)
        (isComplete_budgetSimplexSet c) (convex_budgetSimplexSet c) f :=
  (GameTheory.eq_hilbertProjection_iff (budgetSimplexSet_nonempty_iff.mpr hc)
    (isComplete_budgetSimplexSet c) (convex_budgetSimplexSet c)).mpr
      ⟨budgetSimplexProj_mem hc f, fun _ hy ↦ inner_sub_budgetSimplexProj_nonpos hc f hy⟩

/-- Variational uniqueness characterization of `budgetSimplexProj c f` (`0 ≤ c`). -/
theorem eq_budgetSimplexProj_iff {c : ℝ} (hc : 0 ≤ c) {f p : EuclideanSpace ℝ ι} :
    p = budgetSimplexProj c f ↔
      p ∈ budgetSimplexSet c ∧ ∀ y ∈ budgetSimplexSet c, inner ℝ (f - p) (y - p) ≤ 0 := by
  rw [budgetSimplexProj_eq_hilbertProjection hc f,
    GameTheory.eq_hilbertProjection_iff (budgetSimplexSet_nonempty_iff.mpr hc)
      (isComplete_budgetSimplexSet c) (convex_budgetSimplexSet c)]

/-- One-sided KKT positive-part sufficiency: any vector `p i = max 0 (f i - μ)` with `0 ≤ μ`,
`∑ i, p i ≤ c`, and `μ * (∑ i, p i - c) = 0` equals `budgetSimplexProj c f`. -/
theorem eq_budgetSimplexProj_of_eq_max {c μ : ℝ} {f p : EuclideanSpace ℝ ι}
    (hμ : 0 ≤ μ) (hp : ∀ i, p i = max 0 (f i - μ)) (hsum : ∑ i, p i ≤ c)
    (hcompl : μ * (∑ i, p i - c) = 0) :
    p = budgetSimplexProj c f := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ hp i ▸ le_max_left 0 _
  have hc : 0 ≤ c := (Finset.sum_nonneg fun i _ ↦ hp_nn i).trans hsum
  exact (eq_budgetSimplexProj_iff hc).mpr ⟨⟨hp_nn, hsum⟩,
    fun _ hy ↦ kkt_inner_sub_nonpos hμ hp hcompl hy⟩

/-- Active-budget KKT positive-part sufficiency: if `0 ≤ μ`, `p i = max 0 (f i - μ)`, and
`∑ i, p i = c`, then `p = budgetSimplexProj c f`. -/
theorem eq_budgetSimplexProj_of_eq_max_sum_eq {c μ : ℝ} {f p : EuclideanSpace ℝ ι}
    (hμ : 0 ≤ μ) (hp : ∀ i, p i = max 0 (f i - μ)) (hsum : ∑ i, p i = c) :
    p = budgetSimplexProj c f :=
  eq_budgetSimplexProj_of_eq_max hμ hp hsum.le (by rw [hsum, sub_self, mul_zero])

/-- Points already in `budgetSimplexSet c` are fixed by `budgetSimplexProj c`. -/
@[simp] theorem budgetSimplexProj_eq_self {c : ℝ} {f : EuclideanSpace ℝ ι}
    (hf : f ∈ budgetSimplexSet c) : budgetSimplexProj c f = f := by
  have hc : 0 ≤ c := budgetSimplexSet_nonempty_iff.mp ⟨f, hf⟩
  rw [budgetSimplexProj_eq_hilbertProjection hc f]
  exact GameTheory.hilbertProjection_eq_self (budgetSimplexSet_nonempty_iff.mpr hc)
    (isComplete_budgetSimplexSet c) (convex_budgetSimplexSet c) hf

/-- Idempotence of `budgetSimplexProj c` (`0 ≤ c`). -/
@[simp] theorem budgetSimplexProj_idem {c : ℝ} (hc : 0 ≤ c) (f : EuclideanSpace ℝ ι) :
    budgetSimplexProj c (budgetSimplexProj c f) = budgetSimplexProj c f :=
  budgetSimplexProj_eq_self (budgetSimplexProj_mem hc f)

/-- `1`-Lipschitz non-expansiveness of `budgetSimplexProj c` (`0 ≤ c`). -/
theorem lipschitzWith_one_budgetSimplexProj {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith 1 (budgetSimplexProj (ι := ι) c) := by
  rw [show budgetSimplexProj (ι := ι) c = GameTheory.hilbertProjection (budgetSimplexSet c)
    (budgetSimplexSet_nonempty_iff.mpr hc) (isComplete_budgetSimplexSet c)
    (convex_budgetSimplexSet c) from funext (budgetSimplexProj_eq_hilbertProjection hc)]
  exact GameTheory.lipschitzWith_one_hilbertProjection (budgetSimplexSet c)
    (budgetSimplexSet_nonempty_iff.mpr hc) (isComplete_budgetSimplexSet c)
    (convex_budgetSimplexSet c)

/-- Norm contraction inequality for `budgetSimplexProj c` (`0 ≤ c`). -/
theorem norm_budgetSimplexProj_sub_le {c : ℝ} (hc : 0 ≤ c) (f₁ f₂ : EuclideanSpace ℝ ι) :
    ‖budgetSimplexProj c f₁ - budgetSimplexProj c f₂‖ ≤ ‖f₁ - f₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_budgetSimplexProj hc).dist_le_mul f₁ f₂

/-- Continuity of `budgetSimplexProj c` (`0 ≤ c`). -/
theorem continuous_budgetSimplexProj {c : ℝ} (hc : 0 ≤ c) :
    Continuous (budgetSimplexProj (ι := ι) c) :=
  (lipschitzWith_one_budgetSimplexProj hc).continuous

/-- In the inactive regime `∑ i, max 0 (f i) ≤ c`, `budgetSimplexProj c f` clips negative
coordinates to zero. -/
theorem budgetSimplexProj_of_sum_le {c : ℝ} {f : EuclideanSpace ℝ ι}
    (hle : ∑ i, max 0 (f i) ≤ c) :
    budgetSimplexProj c f = WithLp.toLp 2 (fun i ↦ max 0 (f i)) := by
  ext i; simp [budgetSimplexProj_apply, budgetSimplexDualMult_of_sum_le hle]

/-- In the active regime `0 ≤ c < ∑ i, max 0 (f i)`, `budgetSimplexProj c f` coincides with the
equality box-simplex projection `boxSimplexProj 0 (const c) c f`. -/
theorem budgetSimplexProj_eq_boxSimplexProj {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ ι}
    (hlt : c < ∑ i, max 0 (f i)) :
    budgetSimplexProj c f = boxSimplexProj (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ c) c f := by
  have hp_box : budgetSimplexProj c f ∈ boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ c) c :=
    mem_boxSimplexSet_zero_const_iff.mpr
      ⟨fun _ ↦ le_max_left 0 _, budgetPosSum_budgetSimplexDualMult_eq hc hlt⟩
  have hne : (boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ c) c).Nonempty :=
    ⟨budgetSimplexProj c f, hp_box⟩
  rw [boxSimplexProj_eq_hilbertProjection hne f]
  refine (GameTheory.eq_hilbertProjection_iff hne (isComplete_boxSimplexSet _ _ _)
    (convex_boxSimplexSet _ _ _)).mpr ⟨hp_box, fun _ hy ↦ ?_⟩
  exact inner_sub_budgetSimplexProj_nonpos hc f
    (boxSimplexSet_zero_const_subset_budgetSimplexSet c hy)

end WaterFilling

section HeldWolfeCrowder

/-- Held–Wolfe–Crowder prefix average `(∑_{i ≤ t} f' i - c) / (t + 1)` on `Fin n`. -/
noncomputable def hwcPrefixAvg {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) (t : Fin n) : ℝ :=
  (∑ i : Fin n, (if i ≤ t then f' i else 0) - c) / (t.1 + 1 : ℝ)

/-- Definitional unfolding of `hwcPrefixAvg`. -/
theorem hwcPrefixAvg_def {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) (t : Fin n) :
    hwcPrefixAvg f' c t = (∑ i : Fin n, (if i ≤ t then f' i else 0) - c) / (t.1 + 1 : ℝ) := rfl

/-- Admissible Held–Wolfe–Crowder threshold index set `{t : Fin n | hwcPrefixAvg f' c t < f' t}`. -/
noncomputable def hwcThresholdSet {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ hwcPrefixAvg f' c t < f' t

/-- Definitional unfolding of `hwcThresholdSet`. -/
theorem hwcThresholdSet_def {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) :
    hwcThresholdSet f' c = Finset.univ.filter fun t ↦ hwcPrefixAvg f' c t < f' t := rfl

@[simp, grind =] theorem mem_hwcThresholdSet_iff {n : ℕ} {f' : Fin n → ℝ} {c : ℝ} {t : Fin n} :
    t ∈ hwcThresholdSet f' c ↔ hwcPrefixAvg f' c t < f' t := by simp [hwcThresholdSet]

/-- Held–Wolfe–Crowder threshold multiplier: evaluates `hwcPrefixAvg f' c` at the maximum index of
`hwcThresholdSet f' c`, guarded by `0` when empty. -/
noncomputable def hwcThresholdMult {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) : ℝ :=
  if h : (hwcThresholdSet f' c).Nonempty then
    hwcPrefixAvg f' c ((hwcThresholdSet f' c).max' h)
  else 0

/-- Definitional unfolding of `hwcThresholdMult`. -/
theorem hwcThresholdMult_def {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) :
    hwcThresholdMult f' c = if h : (hwcThresholdSet f' c).Nonempty then
      hwcPrefixAvg f' c ((hwcThresholdSet f' c).max' h) else 0 := rfl

private lemma sum_ite_le_eq_sum_Iic {n : ℕ} (g : Fin n → ℝ) (t : Fin n) :
    (∑ i : Fin n, if i ≤ t then g i else 0) = ∑ i ∈ Finset.Iic t, g i := by
  rw [← Finset.sum_filter]; congr 1; ext i; simp

/-- Evaluation of `hwcPrefixAvg` at index `0`: `hwcPrefixAvg f' c ⟨0, hn⟩ = f' ⟨0, hn⟩ - c`. -/
@[simp, grind =] theorem hwcPrefixAvg_zero {n : ℕ} (f' : Fin n → ℝ) (c : ℝ) (hn : 0 < n) :
    hwcPrefixAvg f' c ⟨0, hn⟩ = f' ⟨0, hn⟩ - c := by
  rw [hwcPrefixAvg, sum_ite_le_eq_sum_Iic]
  have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [hIic, Finset.sum_singleton]; simp

/-- Zero-index membership: whenever `0 < n` and `0 < c`, `⟨0, hn⟩ ∈ hwcThresholdSet f' c`. -/
theorem zero_mem_hwcThresholdSet {n : ℕ} (f' : Fin n → ℝ) {c : ℝ} (hn : 0 < n) (hc : 0 < c) :
    ⟨0, hn⟩ ∈ hwcThresholdSet f' c := by
  rw [mem_hwcThresholdSet_iff, hwcPrefixAvg_zero]; linarith

/-- Nonemptiness of `hwcThresholdSet f' c` whenever `0 < n` and `0 < c`. -/
theorem hwcThresholdSet_nonempty {n : ℕ} (f' : Fin n → ℝ) {c : ℝ} (hn : 0 < n) (hc : 0 < c) :
    (hwcThresholdSet f' c).Nonempty :=
  ⟨⟨0, hn⟩, zero_mem_hwcThresholdSet f' hn hc⟩

/-- For nonpositive budgets `c ≤ 0` and antitone `f'`, `hwcThresholdSet f' c` is empty. -/
theorem hwcThresholdSet_eq_empty_of_nonpos {n : ℕ} {f' : Fin n → ℝ} (hf' : Antitone f')
    {c : ℝ} (hc : c ≤ 0) : hwcThresholdSet f' c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
  rw [mem_hwcThresholdSet_iff, hwcPrefixAvg, sum_ite_le_eq_sum_Iic] at ht
  have hden : (0 : ℝ) < (t.1 + 1 : ℝ) := by positivity
  have hlt := (div_lt_iff₀ hden).mp ht
  have hsum : (t.1 + 1 : ℝ) * f' t ≤ ∑ i ∈ Finset.Iic t, f' i := by
    calc (t.1 + 1 : ℝ) * f' t
        = ∑ _i ∈ Finset.Iic t, f' t := by
            rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ Finset.Iic t, f' i :=
            Finset.sum_le_sum fun i hi ↦ hf' (Finset.mem_Iic.mp hi)
  linarith

/-- For `c ≤ 0` and antitone `f'`, `hwcThresholdMult f' c = 0`. -/
theorem hwcThresholdMult_eq_zero_of_nonpos {n : ℕ} {f' : Fin n → ℝ} (hf' : Antitone f')
    {c : ℝ} (hc : c ≤ 0) : hwcThresholdMult f' c = 0 := by
  simp [hwcThresholdMult, hwcThresholdSet_eq_empty_of_nonpos hf' hc]

/-- Active-prefix characterization of `hwcThresholdMult`: for `0 < n`, `Antitone f'`, and `0 < c`,
`0 < f' i - hwcThresholdMult f' c` holds if and only if `i ≤ t_max`. -/
theorem sub_hwcThresholdMult_pos_iff {n : ℕ} {f' : Fin n → ℝ} (hn : 0 < n) (hf' : Antitone f')
    {c : ℝ} (hc : 0 < c) (i : Fin n) :
    0 < f' i - hwcThresholdMult f' c ↔
      i ≤ (hwcThresholdSet f' c).max' (hwcThresholdSet_nonempty f' hn hc) := by
  set hne := hwcThresholdSet_nonempty f' hn hc
  set tMax := (hwcThresholdSet f' c).max' hne
  have hμ_eq : hwcThresholdMult f' c = hwcPrefixAvg f' c tMax := dite_eq_left hne
  have htMax_mem : hwcPrefixAvg f' c tMax < f' tMax :=
    mem_hwcThresholdSet_iff.mp (Finset.max'_mem _ hne)
  rw [hμ_eq]
  constructor
  · intro hpos
    by_contra hnotle
    have hlt : tMax < i := not_le.mp hnotle
    have ht₁_lt : tMax.1 + 1 < n := by omega
    let t₁ : Fin n := ⟨tMax.1 + 1, ht₁_lt⟩
    have htMax_lt_t₁ : tMax < t₁ := by change tMax.1 < tMax.1 + 1; omega
    have ht₁_le_i : t₁ ≤ i := by change tMax.1 + 1 ≤ i.1; omega
    have ht₁_notMem : t₁ ∉ hwcThresholdSet f' c := fun hm ↦
      (not_le.mpr htMax_lt_t₁) (Finset.le_max' _ t₁ hm)
    have ht₁_ge : f' t₁ ≤ hwcPrefixAvg f' c t₁ :=
      not_lt.mp (ht₁_notMem ∘ mem_hwcThresholdSet_iff.mpr)
    have hIic_succ : Finset.Iic t₁ = insert t₁ (Finset.Iic tMax) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, t₁]; omega
    have ht₁_not_Iic : t₁ ∉ Finset.Iic tMax := by
      simp only [Finset.mem_Iic, Fin.le_def, t₁]; omega
    have hsum_t₁ : ∑ j ∈ Finset.Iic t₁, f' j = f' t₁ + ∑ j ∈ Finset.Iic tMax, f' j := by
      rw [hIic_succ, Finset.sum_insert ht₁_not_Iic]
    set S : ℝ := ∑ j ∈ Finset.Iic tMax, f' j
    set d : ℝ := (tMax.1 : ℝ) + 1
    have hd_pos : 0 < d := by positivity
    have hd1_pos : 0 < d + 1 := by positivity
    have hμ_def : hwcPrefixAvg f' c tMax = (S - c) / d := by
      rw [hwcPrefixAvg, sum_ite_le_eq_sum_Iic]
    have hSc : S - c = d * hwcPrefixAvg f' c tMax := by
      rw [hμ_def, mul_div_cancel₀ _ hd_pos.ne']
    have ht₁_avg : hwcPrefixAvg f' c t₁ = (f' t₁ + S - c) / (d + 1) := by
      rw [hwcPrefixAvg, sum_ite_le_eq_sum_Iic, hsum_t₁]
      have hcast : ((t₁.1 : ℝ) + 1) = d + 1 := by simp [t₁, d, add_assoc]
      rw [hcast]
    rw [ht₁_avg] at ht₁_ge
    have hmul : f' t₁ * (d + 1) ≤ f' t₁ + d * hwcPrefixAvg f' c tMax := by
      linarith [(le_div_iff₀ hd1_pos).mp ht₁_ge, hSc]
    have hft₁_le : f' t₁ ≤ hwcPrefixAvg f' c tMax := by nlinarith
    have hfi_le : f' i ≤ f' t₁ := hf' ht₁_le_i
    linarith
  · intro hle; linarith [hf' hle]

/-- Exact Held–Wolfe–Crowder water-filling sum: for `0 < n`, `Antitone f'`, and `0 < c`,
`∑ i, max 0 (f' i - hwcThresholdMult f' c) = c`. -/
theorem sum_max_sub_hwcThresholdMult_eq {n : ℕ} {f' : Fin n → ℝ} (hn : 0 < n)
    (hf' : Antitone f') {c : ℝ} (hc : 0 < c) :
    ∑ i : Fin n, max 0 (f' i - hwcThresholdMult f' c) = c := by
  set hne := hwcThresholdSet_nonempty f' hn hc
  set tMax := (hwcThresholdSet f' c).max' hne
  set μ := hwcThresholdMult f' c
  have hcongr : ∑ i : Fin n, max 0 (f' i - μ) =
      ∑ i : Fin n, if i ≤ tMax then f' i - μ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : i ≤ tMax
    · have hpos := (sub_hwcThresholdMult_pos_iff hn hf' hc i).mpr hle
      rw [ite_eq_left hle, max_eq_right hpos.le]
    · have hle0 : f' i - μ ≤ 0 :=
        not_lt.mp fun hpos ↦ hle ((sub_hwcThresholdMult_pos_iff hn hf' hc i).mp hpos)
      rw [ite_eq_right hle, max_eq_left hle0]
  rw [hcongr, sum_ite_le_eq_sum_Iic, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Iic,
    nsmul_eq_mul]
  have hμ_eq : μ = (∑ i ∈ Finset.Iic tMax, f' i - c) / (tMax.1 + 1 : ℝ) := by
    change hwcThresholdMult f' c = _
    rw [hwcThresholdMult, dite_eq_left hne, hwcPrefixAvg, sum_ite_le_eq_sum_Iic]
  have hd_ne : ((tMax.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [Nat.cast_add, Nat.cast_one] at hd_ne ⊢
  rw [hμ_eq, mul_div_cancel₀ _ hd_ne]; ring

/-- In the strictly over-budget regime `0 < c < ∑ i, max 0 (f' i)` with `Antitone f'`, the
Held–Wolfe–Crowder multiplier is strictly positive. -/
theorem hwcThresholdMult_pos {n : ℕ} {f' : Fin n → ℝ} (hf' : Antitone f') {c : ℝ}
    (hc : 0 < c) (hsum : c < ∑ i : Fin n, max 0 (f' i)) :
    0 < hwcThresholdMult f' c := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hsum; linarith
    · exact hpos
  have heq := sum_max_sub_hwcThresholdMult_eq hn hf' hc
  by_contra hle; push Not at hle
  have hdom : ∑ i : Fin n, max 0 (f' i) ≤ ∑ i : Fin n, max 0 (f' i - hwcThresholdMult f' c) :=
    Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 (by linarith)
  linarith

section LiftedSortedMultiplier

variable {ι : Type*} [Fintype ι]

/-- Descending rearrangement of `f : EuclideanSpace ℝ ι` on `Fin (Fintype.card ι)`, obtained via
`Fintype.equivFin ι` and `Tuple.sortDesc`. -/
noncomputable def budgetSortedTuple (f : EuclideanSpace ℝ ι) : Fin (Fintype.card ι) → ℝ :=
  let g : Fin (Fintype.card ι) → ℝ := fun k ↦ f ((Fintype.equivFin ι).symm k)
  g ∘ Tuple.sortDesc g

/-- Definitional unfolding of `budgetSortedTuple`. -/
theorem budgetSortedTuple_def (f : EuclideanSpace ℝ ι) :
    budgetSortedTuple f =
      (fun k ↦ f ((Fintype.equivFin ι).symm k)) ∘
        Tuple.sortDesc (fun k ↦ f ((Fintype.equivFin ι).symm k)) := rfl

/-- `budgetSortedTuple f` is antitone. -/
theorem antitone_budgetSortedTuple (f : EuclideanSpace ℝ ι) :
    Antitone (budgetSortedTuple f) := by
  rw [budgetSortedTuple_def]; exact Tuple.antitone_sortDesc _

/-- Any scalar function summed across `budgetSortedTuple f` equals the sum across `f`. -/
theorem sum_comp_budgetSortedTuple (f : EuclideanSpace ℝ ι) (φ : ℝ → ℝ) :
    (∑ k : Fin (Fintype.card ι), φ (budgetSortedTuple f k)) = ∑ i : ι, φ (f i) := by
  let g : Fin (Fintype.card ι) → ℝ := fun k ↦ f ((Fintype.equivFin ι).symm k)
  calc (∑ k, φ (g (Tuple.sortDesc g k)))
      = ∑ k, φ (g k) := Equiv.sum_comp (Tuple.sortDesc g) (φ ∘ g)
    _ = ∑ i, φ (f i) := Equiv.sum_comp (Fintype.equivFin ι).symm (φ ∘ f)

/-- Held–Wolfe–Crowder dual multiplier lifted to `EuclideanSpace ℝ ι` via `budgetSortedTuple`. -/
noncomputable def budgetSortedDualMult (c : ℝ) (f : EuclideanSpace ℝ ι) : ℝ :=
  hwcThresholdMult (budgetSortedTuple f) c

/-- Definitional unfolding of `budgetSortedDualMult`. -/
theorem budgetSortedDualMult_def (c : ℝ) (f : EuclideanSpace ℝ ι) :
    budgetSortedDualMult c f = hwcThresholdMult (budgetSortedTuple f) c := rfl

/-- For `c ≤ 0`, `budgetSortedDualMult c f = 0`. -/
theorem budgetSortedDualMult_eq_zero_of_nonpos {c : ℝ} (hc : c ≤ 0)
    (f : EuclideanSpace ℝ ι) : budgetSortedDualMult c f = 0 :=
  hwcThresholdMult_eq_zero_of_nonpos (antitone_budgetSortedTuple f) hc

/-- Over a nonempty finite index type and for `0 < c`, `budgetSortedDualMult c f` solves the
exact shifted positive-part sum equation `budgetPosSum f (budgetSortedDualMult c f) = c`. -/
theorem budgetPosSum_budgetSortedDualMult_eq [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ ι) :
    budgetPosSum f (budgetSortedDualMult c f) = c := by
  rw [budgetPosSum_def,
    ← sum_comp_budgetSortedTuple f (fun x ↦ max 0 (x - budgetSortedDualMult c f))]
  exact sum_max_sub_hwcThresholdMult_eq Fintype.card_pos (antitone_budgetSortedTuple f) hc

/-- Strict positivity of `budgetSortedDualMult c f` when `0 < c < ∑ i, max 0 (f i)`. -/
theorem budgetSortedDualMult_pos {c : ℝ} (hc : 0 < c) {f : EuclideanSpace ℝ ι}
    (hlt : c < ∑ i, max 0 (f i)) : 0 < budgetSortedDualMult c f := by
  apply hwcThresholdMult_pos (antitone_budgetSortedTuple f) hc
  rwa [sum_comp_budgetSortedTuple f (fun x ↦ max 0 x)]

/-- In the active regime `0 < c < ∑ i, max 0 (f i)`, the Held–Wolfe–Crowder sorted multiplier
coincides with `budgetSimplexDualMult c f`. -/
theorem budgetSortedDualMult_eq_budgetSimplexDualMult {c : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ ι} (hlt : c < ∑ i, max 0 (f i)) :
    budgetSortedDualMult c f = budgetSimplexDualMult c f := by
  have hne : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    simp at hlt; linarith
  exact eq_of_budgetPosSum_eq_of_pos hc (budgetPosSum_budgetSortedDualMult_eq hc f)
    (budgetPosSum_budgetSimplexDualMult_eq hc.le hlt)

/-- Exact Held–Wolfe–Crowder coordinate projection formula in the active regime
`0 < c < ∑ i, max 0 (f i)`. -/
theorem budgetSimplexProj_apply_eq_sorted {c : ℝ} (hc : 0 < c) {f : EuclideanSpace ℝ ι}
    (hlt : c < ∑ i, max 0 (f i)) (i : ι) :
    budgetSimplexProj c f i = max 0 (f i - budgetSortedDualMult c f) := by
  rw [budgetSimplexProj_apply, budgetSortedDualMult_eq_budgetSimplexDualMult hc hlt]

/-- Global two-regime formula for `0 < c`: `budgetSimplexDualMult c f` equals
`max 0 (budgetSortedDualMult c f)` for every `f : EuclideanSpace ℝ ι`. -/
theorem budgetSimplexDualMult_eq_max_zero_sorted {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ ι) :
    budgetSimplexDualMult c f = max 0 (budgetSortedDualMult c f) := by
  by_cases hne : Nonempty ι
  · rcases le_or_gt (∑ i, max 0 (f i)) c with hle | hgt
    · rw [budgetSimplexDualMult_of_sum_le hle]; symm; apply max_eq_left
      by_contra hpos; push Not at hpos
      have heq := budgetPosSum_budgetSortedDualMult_eq hc f
      rcases (budgetPosSum_nonneg f 0).eq_or_lt with h0 | h0pos
      · have hle0 : budgetPosSum f (budgetSortedDualMult c f) ≤ budgetPosSum f 0 :=
          budgetPosSum_antitone f hpos.le
        linarith [budgetPosSum_nonneg f (budgetSortedDualMult c f)]
      · have hlt0 := budgetPosSum_lt_of_lt_of_pos hpos h0pos
        rw [budgetPosSum_zero_right] at hlt0; linarith
    · rw [← budgetSortedDualMult_eq_budgetSimplexDualMult hc hgt,
        max_eq_right (budgetSortedDualMult_pos hc hgt).le]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hle : ∑ i : ι, max 0 (f i) ≤ c := by simp [hc.le]
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    have hempty : hwcThresholdSet (budgetSortedTuple f) c = ∅ := by
      ext t; exact False.elim (Nat.not_lt_zero t.1 (hcard ▸ t.2))
    rw [budgetSimplexDualMult_of_sum_le hle, budgetSortedDualMult, hwcThresholdMult,
      dite_eq_right (by simp [hempty]), max_self]

/-- Global two-regime coordinate projection formula via `max 0 (budgetSortedDualMult c f)` for all
`0 < c` and all `f : EuclideanSpace ℝ ι`. -/
theorem budgetSimplexProj_apply_eq_max_zero_sorted {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ ι) (i : ι) :
    budgetSimplexProj c f i = max 0 (f i - max 0 (budgetSortedDualMult c f)) := by
  rw [budgetSimplexProj_apply, budgetSimplexDualMult_eq_max_zero_sorted hc f]

end LiftedSortedMultiplier

end HeldWolfeCrowder

section Witnesses

/-- Inside-budget witness on `EuclideanSpace ℝ (Fin 3)`: for `f = (1, 1, 0)` and `c = 3`, `f` lies
in `budgetSimplexSet 3`, `budgetSimplexDualMult 3 f = 0`, and `budgetSimplexProj 3 f = f`. -/
theorem budgetSimplex_fin3_inside_witness :
    let f : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    f ∈ budgetSimplexSet 3 ∧ budgetSimplexDualMult 3 f = 0 ∧ budgetSimplexProj 3 f = f := by
  intro f
  have hf_mem : f ∈ budgetSimplexSet 3 :=
    ⟨fun i ↦ by fin_cases i <;> simp [f], by simp [f, Fin.sum_univ_three]; norm_num⟩
  have hsum_le : ∑ i : Fin 3, max 0 (f i) ≤ 3 := by simp [f, Fin.sum_univ_three]; norm_num
  exact ⟨hf_mem, budgetSimplexDualMult_of_sum_le hsum_le, budgetSimplexProj_eq_self hf_mem⟩

/-- Strictly over-budget Held–Wolfe–Crowder witness on `EuclideanSpace ℝ (Fin 3)`: for
`f = (4, 2, 1)` and `c = 4`, `hwcThresholdSet = {0, 1}` (`t_max = 1`), all three dual multipliers
equal `1`, and `budgetSimplexProj 4 f = (3, 1, 0)`. -/
theorem budgetSimplex_fin3_over_witness :
    let f' : Fin 3 → ℝ := ![4, 2, 1]
    let f : EuclideanSpace ℝ (Fin 3) := !₂[4, 2, 1]
    hwcThresholdSet f' 4 = {0, 1} ∧
      (hwcThresholdSet f' 4).max' (hwcThresholdSet_nonempty f' (by decide) (by norm_num)) = 1 ∧
      hwcThresholdMult f' 4 = 1 ∧
      budgetSortedDualMult 4 f = 1 ∧
      budgetSimplexDualMult 4 f = 1 ∧
      budgetSimplexProj 4 f = !₂[3, 1, 0] := by
  intro f' f
  have hset : hwcThresholdSet f' 4 = {0, 1} := by
    ext t
    fin_cases t <;>
      simp [f', hwcThresholdSet_def, hwcPrefixAvg_def, Fin.sum_univ_three] <;> norm_num
  have hmax : (hwcThresholdSet f' 4).max'
      (hwcThresholdSet_nonempty f' (by decide) (by norm_num)) = 1 := by
    have hmem1 : (1 : Fin 3) ∈ hwcThresholdSet f' 4 := by rw [hset]; simp
    have hle1 : ∀ t ∈ hwcThresholdSet f' 4, t ≤ (1 : Fin 3) := by
      intro t ht; rw [hset] at ht; rcases Finset.mem_insert.mp ht with rfl | ht1
      · decide
      · rw [Finset.mem_singleton.mp ht1]
    exact le_antisymm (Finset.max'_le _ _ _ hle1) (Finset.le_max' _ _ hmem1)
  have hhwc : hwcThresholdMult f' 4 = 1 := by
    rw [hwcThresholdMult_def,
      dite_eq_left (hwcThresholdSet_nonempty f' (by decide) (by norm_num)), hmax]
    simp [f', hwcPrefixAvg_def, Fin.sum_univ_three]; norm_num
  have hlt : (4 : ℝ) < ∑ i : Fin 3, max 0 (f i) := by simp [f, Fin.sum_univ_three]; norm_num
  have hpos1 : budgetPosSum f 1 = 4 := by simp [f, budgetPosSum_def, Fin.sum_univ_three]; norm_num
  have hdual : budgetSimplexDualMult 4 f = 1 :=
    eq_of_budgetPosSum_eq_of_pos (by norm_num)
      (budgetPosSum_budgetSimplexDualMult_eq (by norm_num) hlt) hpos1
  have hsort : budgetSortedDualMult 4 f = 1 :=
    (budgetSortedDualMult_eq_budgetSimplexDualMult (by norm_num) hlt).trans hdual
  have hproj : budgetSimplexProj 4 f = !₂[3, 1, 0] := by
    ext i; rw [budgetSimplexProj_apply, hdual]; fin_cases i <;> simp [f] <;> norm_num
  exact ⟨hset, hmax, hhwc, hsort, hdual, hproj⟩

/-- Zero-budget boundary and `0 < c` sharpness witness on `EuclideanSpace ℝ (Fin 3)`: for
`f = (2, -1, 0)` and `c = 0`, `budgetSimplexDualMult 0 f = 2` and `budgetSimplexProj 0 f = 0`,
whereas `budgetSortedDualMult 0 f = 0 ≠ 2`. -/
theorem budgetSimplex_fin3_zero_budget_witness :
    let f : EuclideanSpace ℝ (Fin 3) := !₂[2, -1, 0]
    (0 : ℝ) < ∑ i : Fin 3, max 0 (f i) ∧
      budgetSimplexDualMult 0 f = 2 ∧
      budgetSimplexProj 0 f = 0 ∧
      budgetSortedDualMult 0 f = 0 := by
  intro f
  have hsum_pos : (0 : ℝ) < ∑ i : Fin 3, max 0 (f i) := by simp [f, Fin.sum_univ_three]
  have hisLeast2 : IsLeast {μ : ℝ | 0 ≤ μ ∧ ∑ i, max 0 (f i - μ) ≤ 0} 2 := by
    refine ⟨⟨by norm_num, by simp [f, Fin.sum_univ_three]; norm_num⟩, fun μ hμ ↦ ?_⟩
    have h0 : max 0 (f 0 - μ) ≤ ∑ i : Fin 3, max 0 (f i - μ) :=
      Finset.single_le_sum (fun j _ ↦ le_max_left 0 (f j - μ)) (Finset.mem_univ 0)
    have hf0 : f 0 = 2 := by simp [f]
    linarith [le_max_right 0 (f 0 - μ), hμ.2]
  have hdual : budgetSimplexDualMult 0 f = 2 :=
    (isLeast_budgetSimplexDualMult le_rfl f).unique hisLeast2
  have hproj : budgetSimplexProj 0 f = 0 :=
    Set.mem_singleton_iff.mp (budgetSimplexSet_zero (ι := Fin 3) ▸ budgetSimplexProj_mem le_rfl f)
  exact ⟨hsum_pos, hdual, hproj, budgetSortedDualMult_eq_zero_of_nonpos le_rfl f⟩

end Witnesses

end BoxProjection

end
