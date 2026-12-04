module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Latin Hypercube Sampling and Separable Quadrature

This module develops domain-agnostic Latin hypercube sampling (LHS) on bounded hyperrectangles
$\prod_{r=0}^{d-1} [a_r, b_r] \subset \mathbb{R}^d$, establishing the one-dimensional stratum
partition properties, multivariate one-per-stratum marginal stratification, coordinate-projection
injectivity and exact sample cardinality $N$, dimension-robust $O(N^{-1})$ quadrature error bounds
for additively separable Lipschitz integrands, exactness of midpoint Latin hypercube sampling on
multivariate affine functions, sharpness witnesses, and concrete multidimensional marginal
benchmarks.

## Main declarations

* `PaperLib.SmolyakCollocation.lhsStratumLower`, `PaperLib.SmolyakCollocation.lhsStratumUpper`,
  `PaperLib.SmolyakCollocation.lhsStratumIcc`, `PaperLib.SmolyakCollocation.lhsStratumIco`:
  endpoints and closed or half-open intervals of the $N$-stratum equipartition of
  $[a, b] \subset \mathbb{R}$, with width identity
  `PaperLib.SmolyakCollocation.lhsStratumUpper_sub_lower`, pairwise disjointness
  `PaperLib.SmolyakCollocation.disjoint_lhsStratumIco`, half-open partition identity
  `PaperLib.SmolyakCollocation.iUnion_lhsStratumIco`, and interval-integral additivity
  `PaperLib.SmolyakCollocation.sum_intervalIntegral_lhsStratum` and
  `PaperLib.SmolyakCollocation.sum_intervalIntegral_lhsStratum_of_continuousOn`.
* `PaperLib.SmolyakCollocation.lhsPoint`, `PaperLib.SmolyakCollocation.midpointLhsPoint`,
  `PaperLib.SmolyakCollocation.lhsSampleSet`, `PaperLib.SmolyakCollocation.midpointLhsSampleSet`:
  $N$-point Latin hypercube designs parameterized by coordinate permutations
  $\pi_r \in \mathfrak{S}_N$ and normalized stratum jitters $u_{j,r}$, together with centered
  midpoint designs ($u_{j,r} = 1/2$).
* `PaperLib.SmolyakCollocation.lhsPoint_mem_Icc`, `PaperLib.SmolyakCollocation.lhsPoint_mem_Ioo`,
  `PaperLib.SmolyakCollocation.lhsPoint_mem_lhsStratumIcc`,
  `PaperLib.SmolyakCollocation.lhsPoint_mem_lhsStratumIco_iff`,
  `PaperLib.SmolyakCollocation.existsUnique_lhsPoint_mem_lhsStratumIco`: box containment and unique
  occupancy of every one-dimensional half-open stratum under $u_{j,r} \in [0, 1)$.
* `PaperLib.SmolyakCollocation.injective_lhsPoint_coord`,
  `PaperLib.SmolyakCollocation.card_image_lhsPoint_coord`,
  `PaperLib.SmolyakCollocation.card_lhsSampleSet`,
  `PaperLib.SmolyakCollocation.card_midpointLhsSampleSet`: injectivity of each coordinate
  projection and exact marginal and joint sample cardinality $N$.
* `PaperLib.SmolyakCollocation.abs_lhsQuadrature_sub_integral_le`,
  `PaperLib.SmolyakCollocation.abs_midpointLhsQuadrature_sub_integral_le`,
  `PaperLib.SmolyakCollocation.abs_lhsPoint_separable_sub_integral_le`,
  `PaperLib.SmolyakCollocation.abs_midpointLhsPoint_separable_sub_integral_le`,
  `PaperLib.SmolyakCollocation.abs_lhsPoint_separableFun_sub_integral_le`,
  `PaperLib.SmolyakCollocation.abs_midpointLhsPoint_separableFun_sub_integral_le`: dimension-robust
  $O(N^{-1})$ quadrature error bounds for univariate and additively separable multivariate
  Lipschitz functions.
* `PaperLib.SmolyakCollocation.midpointLhsPoint_affine_exact`,
  `PaperLib.SmolyakCollocation.abs_leftEndpointLhsQuadrature_id_sub_integral`,
  `PaperLib.SmolyakCollocation.midpointTent`,
  `PaperLib.SmolyakCollocation.abs_midpointLhsQuadrature_midpointTent_sub_integral`,
  `PaperLib.SmolyakCollocation.exists_boundary_jitter_card_lhsSampleSet_lt`,
  `PaperLib.SmolyakCollocation.card_midpointLhsSampleSet_bench2D`,
  `PaperLib.SmolyakCollocation.card_midpointLhsSampleSet_bench3D`: affine exactness of midpoint
  LHS, exact $O(N^{-1})$ rate witnesses for general and midpoint LHS, sharpness of half-open jitter
  bounds, and concrete $N = 13, d = 2$ and $N = 27, d = 3$ marginal cardinality benchmarks.

## References

* M. D. McKay, R. J. Beckman, and W. J. Conover, *A Comparison of Three Methods for Selecting
  Values of Input Variables in the Analysis of Output from a Computer Code*, Technometrics (1979),
  `doi:10.2307/1268522`.
* M. L. Stein, *Large Sample Properties of Simulations Using Latin Hypercube Sampling*,
  Technometrics **29** (1987), 143–151, `doi:10.1080/00401706.1987.10488205`.
* A. B. Owen, *A Central Limit Theorem for Latin Hypercube Sampling*, J. R. Stat. Soc. Ser. B
  **54** (1992), 541–551, `doi:10.1111/j.2517-6161.1992.tb01895.x`.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992,
  `doi:10.1137/1.9781611970081`.
* P. Glasserman, *Monte Carlo Methods in Financial Engineering*, Springer, 2003,
  `doi:10.1007/978-0-387-21617-1`.
* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  `doi:10.1007/978-0-387-69033-9`.
-/

public section

open MeasureTheory
open scoped Function NNReal

namespace PaperLib.SmolyakCollocation

/-! ### 1. One-dimensional equipartition strata on `[a, b]` -/

/-- Left endpoint $a + \frac{k}{N}(b - a)$ of the `k`-th one-dimensional Latin hypercube stratum
on `[a, b]`. -/
noncomputable def lhsStratumLower (a b : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  a + ((k : ℝ) / (N : ℝ)) * (b - a)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsStratumLower`. -/
theorem lhsStratumLower_def (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumLower a b N k = a + ((k : ℝ) / (N : ℝ)) * (b - a) := by rfl

/-- Right endpoint $a + \frac{k + 1}{N}(b - a)$ of the `k`-th one-dimensional Latin hypercube
stratum on `[a, b]`. -/
noncomputable def lhsStratumUpper (a b : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  a + (((k : ℝ) + 1) / (N : ℝ)) * (b - a)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsStratumUpper`. -/
theorem lhsStratumUpper_def (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumUpper a b N k = a + (((k : ℝ) + 1) / (N : ℝ)) * (b - a) := by rfl

/-- Closed `k`-th one-dimensional Latin hypercube stratum
$[a + \frac{k}{N}(b - a),\, a + \frac{k + 1}{N}(b - a)]$. -/
noncomputable def lhsStratumIcc (a b : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Icc (lhsStratumLower a b N k) (lhsStratumUpper a b N k)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsStratumIcc`. -/
theorem lhsStratumIcc_def (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumIcc a b N k = Set.Icc (lhsStratumLower a b N k) (lhsStratumUpper a b N k) := by rfl

/-- Half-open `k`-th one-dimensional Latin hypercube stratum
$[a + \frac{k}{N}(b - a),\, a + \frac{k + 1}{N}(b - a))$. -/
noncomputable def lhsStratumIco (a b : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  Set.Ico (lhsStratumLower a b N k) (lhsStratumUpper a b N k)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsStratumIco`. -/
theorem lhsStratumIco_def (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumIco a b N k = Set.Ico (lhsStratumLower a b N k) (lhsStratumUpper a b N k) := by rfl

@[simp, grind =] theorem mem_lhsStratumIcc {a b : ℝ} {N : ℕ} {k : Fin N} {x : ℝ} :
    x ∈ lhsStratumIcc a b N k ↔ lhsStratumLower a b N k ≤ x ∧ x ≤ lhsStratumUpper a b N k := by
  exact Set.mem_Icc

@[simp, grind =] theorem mem_lhsStratumIco {a b : ℝ} {N : ℕ} {k : Fin N} {x : ℝ} :
    x ∈ lhsStratumIco a b N k ↔ lhsStratumLower a b N k ≤ x ∧ x < lhsStratumUpper a b N k := by
  exact Set.mem_Ico

@[simp, grind =] theorem lhsStratumLower_self (a : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumLower a a N k = a := by simp [lhsStratumLower_def]

@[simp, grind =] theorem lhsStratumUpper_self (a : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumUpper a a N k = a := by simp [lhsStratumUpper_def]

@[simp, grind =] theorem lhsStratumLower_mk_zero (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    lhsStratumLower a b N ⟨0, hN⟩ = a := by simp [lhsStratumLower_def]

/-- Every one-dimensional Latin hypercube stratum on `[a, b]` has exact width `(b - a) / N`. -/
@[simp, grind =]
theorem lhsStratumUpper_sub_lower (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumUpper a b N k - lhsStratumLower a b N k = (b - a) / (N : ℝ) := by
  rw [lhsStratumUpper_def, lhsStratumLower_def]; ring

/-- When `a ≤ b`, the left endpoint of each stratum does not exceed its right endpoint. -/
theorem lhsStratumLower_le_upper {a b : ℝ} {N : ℕ} (hab : a ≤ b) (k : Fin N) :
    lhsStratumLower a b N k ≤ lhsStratumUpper a b N k := by
  have hsub : 0 ≤ lhsStratumUpper a b N k - lhsStratumLower a b N k := by
    rw [lhsStratumUpper_sub_lower]
    exact div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  linarith

/-- When `a < b`, the left endpoint of each stratum is strictly less than its right endpoint. -/
theorem lhsStratumLower_lt_upper {a b : ℝ} {N : ℕ} (hab : a < b) (k : Fin N) :
    lhsStratumLower a b N k < lhsStratumUpper a b N k := by
  have hsub : 0 < lhsStratumUpper a b N k - lhsStratumLower a b N k := by
    rw [lhsStratumUpper_sub_lower]
    exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr k.pos)
  linarith

/-- When `a ≤ b`, every stratum left endpoint is bounded below by `a`. -/
theorem le_lhsStratumLower {a b : ℝ} {N : ℕ} (hab : a ≤ b) (k : Fin N) :
    a ≤ lhsStratumLower a b N k := by
  rw [lhsStratumLower_def]
  have hnonneg : 0 ≤ ((k : ℝ) / (N : ℝ)) * (b - a) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) (sub_nonneg.mpr hab)
  linarith

/-- When `a ≤ b`, every stratum right endpoint is bounded above by `b`. -/
theorem lhsStratumUpper_le {a b : ℝ} {N : ℕ} (hab : a ≤ b) (k : Fin N) :
    lhsStratumUpper a b N k ≤ b := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  rw [lhsStratumUpper_def]
  have hmul : (((k : ℝ) + 1) / (N : ℝ)) * (b - a) ≤ 1 * (b - a) :=
    mul_le_mul_of_nonneg_right ((div_le_one hN).mpr hk1) (sub_nonneg.mpr hab)
  linarith

/-- Every half-open stratum `lhsStratumIco a b N k` is contained in `Set.Ico a b`. -/
theorem lhsStratumIco_subset_Ico (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumIco a b N k ⊆ Set.Ico a b := by
  intro x hx
  rw [mem_lhsStratumIco] at hx
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hdiff : 0 < (b - a) / (N : ℝ) := by rw [← lhsStratumUpper_sub_lower a b N k]; linarith
  have hab : a ≤ b := sub_nonneg.mp (le_of_lt ((div_pos_iff_of_pos_right hN).mp hdiff))
  exact ⟨(le_lhsStratumLower hab k).trans hx.1, hx.2.trans_le (lhsStratumUpper_le hab k)⟩

/-- Every closed stratum `lhsStratumIcc a b N k` is contained in `Set.Icc a b`. -/
theorem lhsStratumIcc_subset_Icc (a b : ℝ) (N : ℕ) (k : Fin N) :
    lhsStratumIcc a b N k ⊆ Set.Icc a b := by
  intro x hx
  rw [mem_lhsStratumIcc] at hx
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
  have hdiff : 0 ≤ (b - a) / (N : ℝ) := by rw [← lhsStratumUpper_sub_lower a b N k]; linarith
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hlt) hN]
  exact ⟨(le_lhsStratumLower hab k).trans hx.1, hx.2.trans (lhsStratumUpper_le hab k)⟩

/-- The `N` half-open strata `lhsStratumIco a b N k` are pairwise disjoint. -/
theorem disjoint_lhsStratumIco (a b : ℝ) (N : ℕ) :
    Pairwise (Disjoint on lhsStratumIco a b N) := by
  have hord : ∀ {k₁ k₂ : Fin N}, k₁ < k₂ →
      Disjoint (lhsStratumIco a b N k₁) (lhsStratumIco a b N k₂) := by
    intro k₁ k₂ hlt
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hab : a ≤ b :=
      (lhsStratumIco_subset_Ico a b N k₁ hx₁).1.trans (lhsStratumIco_subset_Ico a b N k₁ hx₁).2.le
    rw [mem_lhsStratumIco] at hx₁ hx₂
    have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((k₁ : ℝ) + 1) / (N : ℝ) ≤ (k₂ : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hk_le (Nat.cast_nonneg N)
    rw [lhsStratumUpper_def] at hx₁
    rw [lhsStratumLower_def] at hx₂
    linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)]
  intro k₁ k₂ hne
  exact (lt_or_gt_of_ne hne).elim hord fun hgt ↦ (hord hgt).symm

/-- For `0 < N`, the union of the `N` half-open strata equals `Set.Ico a b`. -/
theorem iUnion_lhsStratumIco {a b : ℝ} {N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin N, lhsStratumIco a b N k) = Set.Ico a b := by
  refine Set.Subset.antisymm (Set.iUnion_subset (lhsStratumIco_subset_Ico a b N)) fun x hx ↦ ?_
  rcases hx with ⟨hax, hxb⟩
  have hab : 0 < b - a := sub_pos.mpr (hax.trans_lt hxb)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set t : ℝ := (x - a) / (b - a) * (N : ℝ)
  have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hax) hab.le) hNpos.le
  have htN : t < (N : ℝ) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right ((div_lt_one hab).mpr (by linarith)) hNpos
  have htsimp : (t / (N : ℝ)) * (b - a) = x - a := by
    dsimp only [t]; field_simp [hab.ne', hNpos.ne']
  refine Set.mem_iUnion.mpr ⟨⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr htN⟩, mem_lhsStratumIco.mpr ⟨?_, ?_⟩⟩
  · rw [lhsStratumLower_def]
    have hmul : ((⌊t⌋₊ : ℝ) / (N : ℝ)) * (b - a) ≤ (t / (N : ℝ)) * (b - a) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.floor_le ht0) hNpos.le) hab.le
    linarith
  · rw [lhsStratumUpper_def]
    have hmul : (t / (N : ℝ)) * (b - a) < (((⌊t⌋₊ : ℝ) + 1) / (N : ℝ)) * (b - a) :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.lt_floor_add_one t) hNpos) hab
    linarith

private lemma gridNode_mem_uIcc {a b : ℝ} {N k : ℕ} (hk : k ≤ N) :
    a + ((k : ℝ) / (N : ℝ)) * (b - a) ∈ Set.uIcc a b := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab]
      exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hab)]⟩
    · rw [Set.uIcc_of_ge hba]
      exact ⟨by linarith [mul_le_mul_of_nonpos_right ht1 (sub_nonpos.mpr hba)], by nlinarith⟩

/-- For `0 < N` and any `IntervalIntegrable` function `f` on `[a, b]`, the sum of the interval
integrals across the `N` strata equals `∫ x in a..b, f x`. -/
theorem sum_intervalIntegral_lhsStratum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {μ : Measure ℝ} {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (hf : IntervalIntegrable f μ a b) :
    ∑ k : Fin N, ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, f x ∂μ =
      ∫ x in a..b, f x ∂μ := by
  let c : ℕ → ℝ := fun k ↦ a + ((k : ℝ) / (N : ℝ)) * (b - a)
  have hc0 : c 0 = a := by simp [c]
  have hcN : c N = b := by simp [c, div_self (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]
  have hsum : ∑ k : Fin N, ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, f x ∂μ =
      ∑ k ∈ Finset.range N, ∫ x in c k..c (k + 1), f x ∂μ := by
    have hcongr : ∑ k : Fin N, ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, f x ∂μ =
        ∑ k : Fin N, ∫ x in c (k : ℕ)..c ((k : ℕ) + 1), f x ∂μ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show lhsStratumLower a b N k = c (k : ℕ) from rfl,
          show lhsStratumUpper a b N k = c ((k : ℕ) + 1) by simp [lhsStratumUpper_def, c]]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in c k..c (k + 1), f x ∂μ) N]
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals, hc0, hcN]
  exact fun k hk ↦
    hf.mono (Set.uIcc_subset_uIcc (gridNode_mem_uIcc hk.le) (gridNode_mem_uIcc hk)) le_rfl

/-- For `0 < N`, `a ≤ b`, and `ContinuousOn f (Set.Icc a b)`, the sum of the interval integrals
across the `N` strata equals `∫ x in a..b, f x`. -/
theorem sum_intervalIntegral_lhsStratum_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {N : ℕ} (hN : 0 < N) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∑ k : Fin N, ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, f x =
      ∫ x in a..b, f x :=
  sum_intervalIntegral_lhsStratum hN ((Set.uIcc_of_le hab ▸ hf).intervalIntegrable)

/-! ### 2. Multivariate Latin hypercube designs and marginal stratification -/

/-- Coordinate `r` of the `j`-th sample point in an `N`-point Latin hypercube design on
$\prod_{r=0}^{d-1} [a_r, b_r]$, parameterized by coordinate permutations `π` and normalized
stratum jitters `u`. -/
noncomputable def lhsPoint {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (j : Fin N) (r : Fin d) : ℝ :=
  a r + ((((π r j : Fin N) : ℕ) : ℝ) + u j r) / (N : ℝ) * (b r - a r)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsPoint`. -/
theorem lhsPoint_def {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (j : Fin N) (r : Fin d) :
    lhsPoint a b π u j r =
      a r + ((((π r j : Fin N) : ℕ) : ℝ) + u j r) / (N : ℝ) * (b r - a r) := by rfl

/-- Centered (midpoint) `N`-point Latin hypercube design on $\prod_{r=0}^{d-1} [a_r, b_r]$ with
stratum jitter `u j r = 1 / 2`. -/
noncomputable def midpointLhsPoint {d N : ℕ} (a b : Fin d → ℝ)
    (π : Fin d → Equiv.Perm (Fin N)) : Fin N → Fin d → ℝ :=
  lhsPoint a b π (fun _ _ ↦ 1 / 2)

/-- Defining formula for `PaperLib.SmolyakCollocation.midpointLhsPoint`. -/
theorem midpointLhsPoint_def {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N)) :
    midpointLhsPoint a b π = lhsPoint a b π (fun _ _ ↦ 1 / 2) := by rfl

@[simp, grind =]
theorem midpointLhsPoint_apply {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (j : Fin N) (r : Fin d) :
    midpointLhsPoint a b π j r =
      a r + ((((π r j : Fin N) : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b r - a r) := by rfl

/-- Finite sample set `{lhsPoint a b π u j | j : Fin N}` of a Latin hypercube design. -/
noncomputable def lhsSampleSet {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (lhsPoint a b π u)

/-- Defining formula for `PaperLib.SmolyakCollocation.lhsSampleSet`. -/
theorem lhsSampleSet_def {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) :
    lhsSampleSet a b π u = Finset.univ.image (lhsPoint a b π u) := by rfl

/-- Finite sample set of a centered (midpoint) Latin hypercube design. -/
noncomputable def midpointLhsSampleSet {d N : ℕ} (a b : Fin d → ℝ)
    (π : Fin d → Equiv.Perm (Fin N)) : Finset (Fin d → ℝ) :=
  lhsSampleSet a b π (fun _ _ ↦ 1 / 2)

/-- Defining formula for `PaperLib.SmolyakCollocation.midpointLhsSampleSet`. -/
theorem midpointLhsSampleSet_def {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N)) :
    midpointLhsSampleSet a b π = lhsSampleSet a b π (fun _ _ ↦ 1 / 2) := by rfl

@[simp, grind =] theorem mem_lhsSampleSet {d N : ℕ} {a b : Fin d → ℝ}
    {π : Fin d → Equiv.Perm (Fin N)} {u : Fin N → Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ lhsSampleSet a b π u ↔ ∃ j : Fin N, lhsPoint a b π u j = x := by simp [lhsSampleSet_def]

@[simp, grind =] theorem mem_midpointLhsSampleSet {d N : ℕ} {a b : Fin d → ℝ}
    {π : Fin d → Equiv.Perm (Fin N)} {x : Fin d → ℝ} :
    x ∈ midpointLhsSampleSet a b π ↔ ∃ j : Fin N, midpointLhsPoint a b π j = x := by
  simp [midpointLhsSampleSet_def, midpointLhsPoint_def]

/-- Displacement of `lhsPoint a b π u j r` above the lower endpoint of its assigned stratum
`π r j`. -/
theorem lhsPoint_sub_lhsStratumLower {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (j : Fin N) (r : Fin d) :
    lhsPoint a b π u j r - lhsStratumLower (a r) (b r) N (π r j) =
      u j r / (N : ℝ) * (b r - a r) := by rw [lhsPoint_def, lhsStratumLower_def]; ring

/-- Displacement of the upper endpoint of stratum `π r j` above `lhsPoint a b π u j r`. -/
theorem lhsStratumUpper_sub_lhsPoint {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (j : Fin N) (r : Fin d) :
    lhsStratumUpper (a r) (b r) N (π r j) - lhsPoint a b π u j r =
      (1 - u j r) / (N : ℝ) * (b r - a r) := by rw [lhsStratumUpper_def, lhsPoint_def]; ring

/-- Each coordinate of `midpointLhsPoint` is the arithmetic mean of the endpoints of its assigned
stratum. -/
theorem midpointLhsPoint_eq_avg_lhsStratum {d N : ℕ} (a b : Fin d → ℝ)
    (π : Fin d → Equiv.Perm (Fin N)) (j : Fin N) (r : Fin d) :
    midpointLhsPoint a b π j r =
      (lhsStratumLower (a r) (b r) N (π r j) + lhsStratumUpper (a r) (b r) N (π r j)) / 2 := by
  rw [midpointLhsPoint_apply, lhsStratumLower_def, lhsStratumUpper_def]; ring

/-- When `a r ≤ b r` and `u j r ∈ Set.Icc 0 1`, coordinate `r` of sample `j` lies in the closed
stratum `lhsStratumIcc (a r) (b r) N (π r j)`. -/
theorem lhsPoint_mem_lhsStratumIcc {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} {j : Fin N} {r : Fin d} (hab : a r ≤ b r)
    (hu : u j r ∈ Set.Icc 0 1) :
    lhsPoint a b π u j r ∈ lhsStratumIcc (a r) (b r) N (π r j) := by
  rw [mem_lhsStratumIcc]
  have hlow : 0 ≤ lhsPoint a b π u j r - lhsStratumLower (a r) (b r) N (π r j) := by
    rw [lhsPoint_sub_lhsStratumLower]
    exact mul_nonneg (div_nonneg hu.1 (Nat.cast_nonneg N)) (sub_nonneg.mpr hab)
  have hupp : 0 ≤ lhsStratumUpper (a r) (b r) N (π r j) - lhsPoint a b π u j r := by
    rw [lhsStratumUpper_sub_lhsPoint]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hu.2) (Nat.cast_nonneg N)) (sub_nonneg.mpr hab)
  exact ⟨by linarith, by linarith⟩

/-- When `a r ≤ b r` and `u j r ∈ Set.Icc 0 1`, coordinate `r` of `lhsPoint` lies in
`Set.Icc (a r) (b r)`. -/
theorem lhsPoint_mem_Icc {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} {j : Fin N} {r : Fin d} (hab : a r ≤ b r)
    (hu : u j r ∈ Set.Icc 0 1) :
    lhsPoint a b π u j r ∈ Set.Icc (a r) (b r) :=
  lhsStratumIcc_subset_Icc (a r) (b r) N (π r j) (lhsPoint_mem_lhsStratumIcc π hab hu)

/-- When `a r ≤ b r`, coordinate `r` of `midpointLhsPoint` lies in `Set.Icc (a r) (b r)`. -/
theorem midpointLhsPoint_mem_Icc {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    (j : Fin N) {r : Fin d} (hab : a r ≤ b r) :
    midpointLhsPoint a b π j r ∈ Set.Icc (a r) (b r) :=
  lhsPoint_mem_Icc π hab ⟨by norm_num, by norm_num⟩

/-- When `a r < b r` and `u j r ∈ Set.Ioo 0 1`, coordinate `r` of `lhsPoint` lies strictly inside
`Set.Ioo (a r) (b r)`. -/
theorem lhsPoint_mem_Ioo {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} {j : Fin N} {r : Fin d} (hab : a r < b r)
    (hu : u j r ∈ Set.Ioo 0 1) :
    lhsPoint a b π u j r ∈ Set.Ioo (a r) (b r) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr j.pos
  have hlow_pos : 0 < lhsPoint a b π u j r - lhsStratumLower (a r) (b r) N (π r j) := by
    rw [lhsPoint_sub_lhsStratumLower]
    exact mul_pos (div_pos hu.1 hN) (sub_pos.mpr hab)
  have hupp_pos : 0 < lhsStratumUpper (a r) (b r) N (π r j) - lhsPoint a b π u j r := by
    rw [lhsStratumUpper_sub_lhsPoint]
    exact mul_pos (div_pos (sub_pos.mpr hu.2) hN) (sub_pos.mpr hab)
  exact ⟨by linarith [le_lhsStratumLower hab.le (π r j)],
    by linarith [lhsStratumUpper_le hab.le (π r j)]⟩

/-- When `a r < b r`, every coordinate `r` of `midpointLhsPoint` lies strictly inside
`Set.Ioo (a r) (b r)`. -/
theorem midpointLhsPoint_mem_Ioo {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    (j : Fin N) {r : Fin d} (hab : a r < b r) :
    midpointLhsPoint a b π j r ∈ Set.Ioo (a r) (b r) :=
  lhsPoint_mem_Ioo π hab ⟨by norm_num, by norm_num⟩

/-- When `a r < b r` and `u j r ∈ Set.Ico 0 1`, coordinate `r` of sample `j` lies in its assigned
half-open stratum `lhsStratumIco (a r) (b r) N (π r j)`. -/
theorem lhsPoint_mem_lhsStratumIco {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} {j : Fin N} {r : Fin d} (hab : a r < b r)
    (hu : u j r ∈ Set.Ico 0 1) :
    lhsPoint a b π u j r ∈ lhsStratumIco (a r) (b r) N (π r j) := by
  rw [mem_lhsStratumIco]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr j.pos
  have hlow : 0 ≤ lhsPoint a b π u j r - lhsStratumLower (a r) (b r) N (π r j) := by
    rw [lhsPoint_sub_lhsStratumLower]
    exact mul_nonneg (div_nonneg hu.1 hN.le) (sub_nonneg.mpr hab.le)
  have hupp : 0 < lhsStratumUpper (a r) (b r) N (π r j) - lhsPoint a b π u j r := by
    rw [lhsStratumUpper_sub_lhsPoint]
    exact mul_pos (div_pos (sub_pos.mpr hu.2) hN) (sub_pos.mpr hab)
  exact ⟨by linarith, by linarith⟩

/-- Under `a r < b r` and `u j r ∈ Set.Ico 0 1`, coordinate `r` of sample `j` belongs to the
`k`-th half-open stratum if and only if `π r j = k`. -/
theorem lhsPoint_mem_lhsStratumIco_iff {d N : ℕ} {a b : Fin d → ℝ}
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ} {j k : Fin N} {r : Fin d}
    (hab : a r < b r) (hu : u j r ∈ Set.Ico 0 1) :
    lhsPoint a b π u j r ∈ lhsStratumIco (a r) (b r) N k ↔ π r j = k := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ lhsPoint_mem_lhsStratumIco π hab hu⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_lhsStratumIco (a r) (b r) N hne)
    (lhsPoint_mem_lhsStratumIco π hab hu) hmem

/-- Exact one-dimensional marginal stratification: when `a r < b r` and `∀ j, u j r ∈ Set.Ico 0 1`,
every half-open stratum `lhsStratumIco (a r) (b r) N k` contains a unique Latin hypercube sample
index `j : Fin N`. -/
theorem existsUnique_lhsPoint_mem_lhsStratumIco {d N : ℕ} {a b : Fin d → ℝ}
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ} {r : Fin d}
    (hab : a r < b r) (hu : ∀ j, u j r ∈ Set.Ico 0 1) (k : Fin N) :
    ∃! j : Fin N, lhsPoint a b π u j r ∈ lhsStratumIco (a r) (b r) N k := by
  refine ⟨(π r).symm k, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [lhsPoint_mem_lhsStratumIco_iff π hab (hu _), Equiv.apply_symm_apply]
  · dsimp only at hj
    rw [lhsPoint_mem_lhsStratumIco_iff π hab (hu j)] at hj
    exact (π r).injective (by rw [hj, Equiv.apply_symm_apply])

/-- When `a r < b r` and `∀ j, u j r ∈ Set.Ico 0 1`, the `r`-th coordinate projection
`j ↦ lhsPoint a b π u j r` is injective on `Fin N`. -/
theorem injective_lhsPoint_coord {d N : ℕ} {a b : Fin d → ℝ}
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ} {r : Fin d}
    (hab : a r < b r) (hu : ∀ j, u j r ∈ Set.Ico 0 1) :
    Function.Injective (fun j : Fin N ↦ lhsPoint a b π u j r) := by
  intro j₁ j₂ heq
  dsimp only at heq
  have hmem : lhsPoint a b π u j₂ r ∈ lhsStratumIco (a r) (b r) N (π r j₁) :=
    heq ▸ lhsPoint_mem_lhsStratumIco π hab (hu j₁)
  exact (π r).injective ((lhsPoint_mem_lhsStratumIco_iff π hab (hu j₂)).mp hmem).symm

/-- When `a r < b r` and `∀ j, u j r ∈ Set.Ico 0 1`, the image of `Fin N` under the `r`-th
coordinate projection has exact cardinality `N`. -/
theorem card_image_lhsPoint_coord {d N : ℕ} {a b : Fin d → ℝ}
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ} {r : Fin d}
    (hab : a r < b r) (hu : ∀ j, u j r ∈ Set.Ico 0 1) :
    (Finset.univ.image (fun j : Fin N ↦ lhsPoint a b π u j r)).card = N := by
  rw [Finset.card_image_of_injective _ (injective_lhsPoint_coord π hab hu), Finset.card_fin]

/-- When `a r < b r`, the `r`-th coordinate projection of `midpointLhsPoint` takes `N` distinct
values. -/
theorem card_image_midpointLhsPoint_coord {d N : ℕ} {a b : Fin d → ℝ}
    (π : Fin d → Equiv.Perm (Fin N)) {r : Fin d} (hab : a r < b r) :
    (Finset.univ.image (fun j : Fin N ↦ midpointLhsPoint a b π j r)).card = N :=
  card_image_lhsPoint_coord π hab (fun _ ↦ ⟨by norm_num, by norm_num⟩)

/-- Whenever at least one coordinate satisfies `a r < b r` and `∀ j, u j r ∈ Set.Ico 0 1`, the
sample map `lhsPoint a b π u : Fin N → Fin d → ℝ` is injective. -/
theorem injective_lhsPoint {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} (h : ∃ r : Fin d, a r < b r ∧ ∀ j, u j r ∈ Set.Ico 0 1) :
    Function.Injective (lhsPoint a b π u) := by
  rcases h with ⟨r, hab, hu⟩
  exact fun _ _ heq ↦ injective_lhsPoint_coord π hab hu (congr_fun heq r)

/-- Whenever at least one coordinate satisfies `a r < b r` and `∀ j, u j r ∈ Set.Ico 0 1`, the
Latin hypercube sample set `lhsSampleSet a b π u` has exact cardinality `N`. -/
theorem card_lhsSampleSet {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} (h : ∃ r : Fin d, a r < b r ∧ ∀ j, u j r ∈ Set.Ico 0 1) :
    (lhsSampleSet a b π u).card = N := by
  rw [lhsSampleSet_def, Finset.card_image_of_injective _ (injective_lhsPoint π h), Finset.card_fin]

/-- For `0 < d` and `∀ r, a r < b r`, the centered Latin hypercube sample set
`midpointLhsSampleSet a b π` has exact cardinality `N`. -/
theorem card_midpointLhsSampleSet {d N : ℕ} {a b : Fin d → ℝ} (π : Fin d → Equiv.Perm (Fin N))
    (hd : 0 < d) (hab : ∀ r, a r < b r) :
    (midpointLhsSampleSet a b π).card = N :=
  card_lhsSampleSet π ⟨⟨0, hd⟩, hab ⟨0, hd⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-! ### 3. Dimension-robust $O(N^{-1})$ separable Lipschitz quadrature bounds -/

private lemma abs_stratumNode_quadrature_sub_integral_le {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a < b) (π : Equiv.Perm (Fin N)) {xNode : Fin N → ℝ} {M : ℝ}
    (hmem : ∀ j, xNode j ∈ Set.Icc a b)
    (hdist : ∀ j, ∀ x ∈ lhsStratumIcc a b N (π j), |xNode j - x| ≤ M)
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzOnWith L g (Set.Icc a b)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, g (xNode j) - (b - a)⁻¹ * ∫ x in a..b, g x| ≤ (L : ℝ) * M := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg_cont : ContinuousOn g (Set.Icc a b) := hg.continuousOn
  have hsplit : ∫ x in a..b, g x =
      ∑ j : Fin N, ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), g x := by
    rw [← sum_intervalIntegral_lhsStratum_of_continuousOn hN hab.le hg_cont,
      ← Equiv.sum_comp π (fun k ↦ ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, g x)]
  have hcell_eq : ∀ j : Fin N,
      ((b - a) / (N : ℝ)) * g (xNode j) -
          ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), g x =
        ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j),
          (g (xNode j) - g x) := fun j ↦ by
    have hint_g : IntervalIntegrable g volume (lhsStratumLower a b N (π j))
        (lhsStratumUpper a b N (π j)) :=
      (hg_cont.mono (Set.uIcc_of_le (lhsStratumLower_le_upper hab.le (π j)) ▸
        lhsStratumIcc_subset_Icc a b N (π j))).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, lhsStratumUpper_sub_lower, smul_eq_mul]
  have herr_id : (N : ℝ)⁻¹ * ∑ j : Fin N, g (xNode j) - (b - a)⁻¹ * ∫ x in a..b, g x =
      (b - a)⁻¹ * ∑ j : Fin N,
        ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j),
          (g (xNode j) - g x) := by
    rw [hsplit]
    have hsum_cell : ∑ j : Fin N,
        ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), (g (xNode j) - g x) =
        ((b - a) / (N : ℝ)) * (∑ j : Fin N, g (xNode j)) -
          ∑ j : Fin N, ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), g x := by
      simp_rw [← hcell_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_cell]; field_simp [hba_pos.ne', hN_pos.ne']
  rw [herr_id, abs_mul, abs_of_pos (inv_pos.mpr hba_pos)]
  have hcell_bound : ∀ j : Fin N,
      |∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), (g (xNode j) - g x)| ≤
        ((L : ℝ) * M) * ((b - a) / (N : ℝ)) := fun j ↦ by
    have hle := lhsStratumLower_le_upper hab.le (π j)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := lhsStratumLower a b N (π j)) (b := lhsStratumUpper a b N (π j)) (C := (L : ℝ) * M)
      (f := fun x ↦ g (xNode j) - g x) fun x hx ↦ by
        rw [Set.uIoc_of_le hle] at hx
        have hx_strat : x ∈ lhsStratumIcc a b N (π j) := ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hg.dist_le_mul (xNode j) (hmem j) x
          (lhsStratumIcc_subset_Icc a b N (π j) hx_strat)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hdist j x hx_strat) L.2)
    simpa only [Real.norm_eq_abs, lhsStratumUpper_sub_lower,
      abs_of_pos (div_pos hba_pos hN_pos)] using hnorm
  have hsum_le : |∑ j : Fin N,
        ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), (g (xNode j) - g x)| ≤
      (N : ℝ) * (((L : ℝ) * M) * ((b - a) / (N : ℝ))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hcell_bound j).trans_eq (by simp))
  calc (b - a)⁻¹ * |∑ j : Fin N,
        ∫ x in lhsStratumLower a b N (π j)..lhsStratumUpper a b N (π j), (g (xNode j) - g x)|
      ≤ (b - a)⁻¹ * ((N : ℝ) * (((L : ℝ) * M) * ((b - a) / (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hba_pos.le)
    _ = (L : ℝ) * M := by field_simp [hba_pos.ne', hN_pos.ne']

/-- Univariate Latin hypercube quadrature error bound: for `0 < N`, `a < b`, any permutation
`π : Equiv.Perm (Fin N)`, jitters `u j ∈ Set.Icc 0 1`, and `LipschitzOnWith L g (Set.Icc a b)`,
the LHS quadrature error is at most `(L * (b - a)) / N`. -/
theorem abs_lhsQuadrature_sub_integral_le {N : ℕ} {a b : ℝ} {u : Fin N → ℝ} {L : ℝ≥0}
    {g : ℝ → ℝ} (hN : 0 < N) (hab : a < b) (π : Equiv.Perm (Fin N))
    (hu : ∀ j, u j ∈ Set.Icc 0 1) (hg : LipschitzOnWith L g (Set.Icc a b)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, g (a + (((π j : ℕ) : ℝ) + u j) / (N : ℝ) * (b - a)) -
        (b - a)⁻¹ * ∫ x in a..b, g x| ≤ ((L : ℝ) * (b - a)) / (N : ℝ) := by
  let aVec : Fin 1 → ℝ := fun _ ↦ a
  let bVec : Fin 1 → ℝ := fun _ ↦ b
  let πVec : Fin 1 → Equiv.Perm (Fin N) := fun _ ↦ π
  let uVec : Fin N → Fin 1 → ℝ := fun j _ ↦ u j
  have hbound := abs_stratumNode_quadrature_sub_integral_le hN hab π
    (xNode := fun j ↦ lhsPoint aVec bVec πVec uVec j 0) (M := (b - a) / (N : ℝ))
    (fun j ↦ lhsPoint_mem_Icc (a := aVec) (b := bVec) πVec (u := uVec) (j := j) (r := 0)
      hab.le (hu j)) ?_ hg
  · simpa only [lhsPoint_def, aVec, bVec, πVec, uVec, mul_div_assoc] using hbound
  · intro j x hx
    have hj_mem := lhsPoint_mem_lhsStratumIcc (a := aVec) (b := bVec) πVec (u := uVec)
      (j := j) (r := 0) hab.le (hu j)
    rw [mem_lhsStratumIcc] at hj_mem hx
    have hw := lhsStratumUpper_sub_lower a b N (π j)
    exact abs_le.mpr ⟨by linarith [hj_mem.1, hx.2], by linarith [hj_mem.2, hx.1]⟩

/-- Univariate centered (midpoint) Latin hypercube quadrature error bound: when `u j = 1 / 2`, the
quadrature error for `LipschitzOnWith L g (Set.Icc a b)` is at most `(L * (b - a)) / (2 * N)`. -/
theorem abs_midpointLhsQuadrature_sub_integral_le {N : ℕ} {a b : ℝ} {L : ℝ≥0} {g : ℝ → ℝ}
    (hN : 0 < N) (hab : a < b) (π : Equiv.Perm (Fin N))
    (hg : LipschitzOnWith L g (Set.Icc a b)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, g (a + (((π j : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b - a)) -
        (b - a)⁻¹ * ∫ x in a..b, g x| ≤ ((L : ℝ) * (b - a)) / (2 * (N : ℝ)) := by
  let aVec : Fin 1 → ℝ := fun _ ↦ a
  let bVec : Fin 1 → ℝ := fun _ ↦ b
  let πVec : Fin 1 → Equiv.Perm (Fin N) := fun _ ↦ π
  let uHalf : Fin N → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  have hbound := abs_stratumNode_quadrature_sub_integral_le hN hab π
    (xNode := fun j ↦ midpointLhsPoint aVec bVec πVec j 0) (M := (b - a) / (2 * (N : ℝ)))
    (fun j ↦ lhsPoint_mem_Icc (a := aVec) (b := bVec) πVec (u := uHalf) (j := j) (r := 0)
      hab.le ⟨by norm_num, by norm_num⟩) ?_ hg
  · simpa only [midpointLhsPoint_apply, aVec, bVec, πVec, mul_div_assoc] using hbound
  · intro j x hx
    rw [midpointLhsPoint_eq_avg_lhsStratum]
    rw [mem_lhsStratumIcc] at hx
    have hw : (lhsStratumUpper a b N (π j) - lhsStratumLower a b N (π j)) / 2 =
        (b - a) / (2 * (N : ℝ)) := by rw [lhsStratumUpper_sub_lower]; ring
    exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Variant of `PaperLib.SmolyakCollocation.abs_midpointLhsQuadrature_sub_integral_le` under
`∀ j, u j = 1 / 2`. -/
theorem abs_lhsQuadrature_sub_integral_le_of_eq_half {N : ℕ} {a b : ℝ} {u : Fin N → ℝ}
    {L : ℝ≥0} {g : ℝ → ℝ} (hN : 0 < N) (hab : a < b) (π : Equiv.Perm (Fin N))
    (hu : ∀ j, u j = 1 / 2) (hg : LipschitzOnWith L g (Set.Icc a b)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, g (a + (((π j : ℕ) : ℝ) + u j) / (N : ℝ) * (b - a)) -
        (b - a)⁻¹ * ∫ x in a..b, g x| ≤ ((L : ℝ) * (b - a)) / (2 * (N : ℝ)) := by
  simp_rw [hu]
  exact abs_midpointLhsQuadrature_sub_integral_le hN hab π hg

/-- Dimension-robust $O(N^{-1})$ Latin hypercube quadrature error bound for additively separable
Lipschitz functions $\sum_{r=0}^{d-1} g_r(x_r)$ on $\prod_{r=0}^{d-1} [a_r, b_r]$. -/
theorem abs_lhsPoint_separable_sub_integral_le {d N : ℕ} {a b : Fin d → ℝ} {u : Fin N → Fin d → ℝ}
    {L : Fin d → ℝ≥0} {g : Fin d → ℝ → ℝ} (hN : 0 < N) (hab : ∀ r, a r < b r)
    (π : Fin d → Equiv.Perm (Fin N)) (hu : ∀ j r, u j r ∈ Set.Icc 0 1)
    (hg : ∀ r, LipschitzOnWith (L r) (g r) (Set.Icc (a r) (b r))) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, (∑ r : Fin d, g r (lhsPoint a b π u j r)) -
        ∑ r : Fin d, (b r - a r)⁻¹ * ∫ x in a r..b r, g r x| ≤
      (N : ℝ)⁻¹ * ∑ r : Fin d, (L r : ℝ) * (b r - a r) := by
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun r _ ↦
      abs_lhsQuadrature_sub_integral_le hN (hab r) (π r) (fun j ↦ hu j r) (hg r)).trans_eq ?_)
  simp_rw [div_eq_inv_mul, ← Finset.mul_sum]

/-- Dimension-robust $(2 N)^{-1}$ centered Latin hypercube quadrature error bound for additively
separable Lipschitz functions $\sum_{r=0}^{d-1} g_r(x_r)$ on $\prod_{r=0}^{d-1} [a_r, b_r]$. -/
theorem abs_midpointLhsPoint_separable_sub_integral_le {d N : ℕ} {a b : Fin d → ℝ}
    {L : Fin d → ℝ≥0} {g : Fin d → ℝ → ℝ} (hN : 0 < N) (hab : ∀ r, a r < b r)
    (π : Fin d → Equiv.Perm (Fin N))
    (hg : ∀ r, LipschitzOnWith (L r) (g r) (Set.Icc (a r) (b r))) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, (∑ r : Fin d, g r (midpointLhsPoint a b π j r)) -
        ∑ r : Fin d, (b r - a r)⁻¹ * ∫ x in a r..b r, g r x| ≤
      (2 * (N : ℝ))⁻¹ * ∑ r : Fin d, (L r : ℝ) * (b r - a r) := by
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun r _ ↦
      abs_midpointLhsQuadrature_sub_integral_le hN (hab r) (π r) (hg r)).trans_eq ?_)
  simp_rw [div_eq_inv_mul, ← Finset.mul_sum]

/-- Multivariate separable Lipschitz quadrature bound for any function `F : (Fin d → ℝ) → ℝ`
agreeing with $\sum_{r=0}^{d-1} g_r(x_r)$ on the hyperrectangle $\prod_{r=0}^{d-1} [a_r, b_r]$. -/
theorem abs_lhsPoint_separableFun_sub_integral_le {d N : ℕ} {a b : Fin d → ℝ}
    {u : Fin N → Fin d → ℝ} {L : Fin d → ℝ≥0} {g : Fin d → ℝ → ℝ} {F : (Fin d → ℝ) → ℝ}
    (hN : 0 < N) (hab : ∀ r, a r < b r) (π : Fin d → Equiv.Perm (Fin N))
    (hu : ∀ j r, u j r ∈ Set.Icc 0 1)
    (hg : ∀ r, LipschitzOnWith (L r) (g r) (Set.Icc (a r) (b r)))
    (hF : ∀ x, (∀ r, x r ∈ Set.Icc (a r) (b r)) → F x = ∑ r : Fin d, g r (x r)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, F (lhsPoint a b π u j) -
        ∑ r : Fin d, (b r - a r)⁻¹ * ∫ x in a r..b r, g r x| ≤
      (N : ℝ)⁻¹ * ∑ r : Fin d, (L r : ℝ) * (b r - a r) := by
  have hsum : ∑ j : Fin N, F (lhsPoint a b π u j) =
      ∑ j : Fin N, ∑ r : Fin d, g r (lhsPoint a b π u j r) :=
    Finset.sum_congr rfl fun j _ ↦ hF _ fun r ↦ lhsPoint_mem_Icc π (hab r).le (hu j r)
  rw [hsum]
  exact abs_lhsPoint_separable_sub_integral_le hN hab π hu hg

/-- Centered (midpoint) LHS quadrature bound for any function `F : (Fin d → ℝ) → ℝ` agreeing with
$\sum_{r=0}^{d-1} g_r(x_r)$ on $\prod_{r=0}^{d-1} [a_r, b_r]$. -/
theorem abs_midpointLhsPoint_separableFun_sub_integral_le {d N : ℕ} {a b : Fin d → ℝ}
    {L : Fin d → ℝ≥0} {g : Fin d → ℝ → ℝ} {F : (Fin d → ℝ) → ℝ} (hN : 0 < N)
    (hab : ∀ r, a r < b r) (π : Fin d → Equiv.Perm (Fin N))
    (hg : ∀ r, LipschitzOnWith (L r) (g r) (Set.Icc (a r) (b r)))
    (hF : ∀ x, (∀ r, x r ∈ Set.Icc (a r) (b r)) → F x = ∑ r : Fin d, g r (x r)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, F (midpointLhsPoint a b π j) -
        ∑ r : Fin d, (b r - a r)⁻¹ * ∫ x in a r..b r, g r x| ≤
      (2 * (N : ℝ))⁻¹ * ∑ r : Fin d, (L r : ℝ) * (b r - a r) := by
  have hsum : ∑ j : Fin N, F (midpointLhsPoint a b π j) =
      ∑ j : Fin N, ∑ r : Fin d, g r (midpointLhsPoint a b π j r) :=
    Finset.sum_congr rfl fun j _ ↦ hF _ fun r ↦ midpointLhsPoint_mem_Icc π j (hab r).le
  rw [hsum]
  exact abs_midpointLhsPoint_separable_sub_integral_le hN hab π hg

/-! ### 4. Affine exactness, sharpness witnesses, and marginal benchmarks -/

private lemma sum_fin_add_half_eq (N : ℕ) :
    ∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2) = (N : ℝ) * (N : ℝ) / 2 := by
  have hrev : ∑ k : Fin N, (((Fin.rev k : ℕ) : ℝ) + 1 / 2) =
      ∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2) :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin N ↦ (((k : ℕ) : ℝ) + 1 / 2))
  have hpair : ∀ k : Fin N,
      (((k : ℕ) : ℝ) + 1 / 2) + (((Fin.rev k : ℕ) : ℝ) + 1 / 2) = (N : ℝ) := fun k ↦ by
    have hnat : (k : ℕ) + (Fin.rev k : ℕ) + 1 = N := by simp only [Fin.val_rev]; omega
    have hcast : ((k : ℕ) : ℝ) + ((Fin.rev k : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hdouble : 2 * ∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2) = (N : ℝ) * (N : ℝ) := by
    calc 2 * ∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2)
        = (∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2)) +
            ∑ k : Fin N, (((Fin.rev k : ℕ) : ℝ) + 1 / 2) := by rw [hrev, two_mul]
      _ = ∑ k : Fin N, ((((k : ℕ) : ℝ) + 1 / 2) + (((Fin.rev k : ℕ) : ℝ) + 1 / 2)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _k : Fin N, (N : ℝ) := Finset.sum_congr rfl fun k _ ↦ hpair k
      _ = (N : ℝ) * (N : ℝ) := by simp
  linarith

/-- Sum of coordinate `r` across all `N` midpoint Latin hypercube sample points equals
`N * ((a r + b r) / 2)`. -/
theorem sum_midpointLhsPoint_coord {d N : ℕ} (a b : Fin d → ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (r : Fin d) :
    ∑ j : Fin N, midpointLhsPoint a b π j r = (N : ℝ) * ((a r + b r) / 2) := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp_rw [midpointLhsPoint_apply]
    rw [Equiv.sum_comp (π r)
      (fun k : Fin N ↦ a r + (((k : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b r - a r)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_div, sum_fin_add_half_eq]
    field_simp [hNne]; ring

/-- Affine exactness of midpoint Latin hypercube sampling: for any `0 < N`, box endpoints `a, b`,
coordinate permutations `π`, and multivariate affine function
$F(x) = c_0 + \sum_{r=0}^{d-1} c_r x_r$, the empirical average over `midpointLhsPoint` equals
$c_0 + \sum_{r=0}^{d-1} c_r \frac{a_r + b_r}{2}$ with zero error. -/
theorem midpointLhsPoint_affine_exact {d N : ℕ} (hN : 0 < N) (a b : Fin d → ℝ)
    (π : Fin d → Equiv.Perm (Fin N)) (c₀ : ℝ) (c : Fin d → ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, (c₀ + ∑ r : Fin d, c r * midpointLhsPoint a b π j r) =
      c₀ + ∑ r : Fin d, c r * ((a r + b r) / 2) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_midpointLhsPoint_coord]
  rw [mul_add, inv_mul_cancel_left₀ hNne, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by field_simp [hNne]

private lemma integral_id_eq (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have hrefl : ∫ x in a..b, (a + b - x) = ∫ x in a..b, x := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (fun x : ℝ ↦ x) (a + b)
    simpa only [add_sub_cancel_right, add_sub_cancel_left] using hcomp
  have hsum : (∫ x in a..b, x) + ∫ x in a..b, (a + b - x) = (b - a) * (a + b) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ x) volume a b := continuous_id.intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ a + b - x) volume a b :=
      (continuous_const.sub continuous_id).intervalIntegrable a b
    rw [← intervalIntegral.integral_add hi1 hi2]
    simp only [add_sub_cancel, intervalIntegral.integral_const, smul_eq_mul]
  linarith [show (b - a) * (a + b) = b ^ 2 - a ^ 2 by ring]

/-- Exact $O(N^{-1})$ rate witness for general jitter `u ∈ Set.Icc 0 1`: on `[a, b]` with `a < b`
and `g(x) = x`, left-endpoint Latin hypercube sampling (`u = 0`) has exact quadrature error
`(b - a) / (2 * N)`. -/
theorem abs_leftEndpointLhsQuadrature_id_sub_integral {N : ℕ} {a b : ℝ} (hN : 0 < N) (hab : a < b)
    (π : Equiv.Perm (Fin N)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N, (a + (((π j : ℕ) : ℝ) + 0) / (N : ℝ) * (b - a)) -
        (b - a)⁻¹ * ∫ x in a..b, x| = (b - a) / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsum_id : ∑ k : Fin N, ((k : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hsplit : ∑ k : Fin N, (((k : ℕ) : ℝ) + 1 / 2) =
        (∑ k : Fin N, ((k : ℕ) : ℝ)) + (N : ℝ) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    linarith [sum_fin_add_half_eq N]
  have hquad : (N : ℝ)⁻¹ * ∑ j : Fin N, (a + (((π j : ℕ) : ℝ) + 0) / (N : ℝ) * (b - a)) =
      (a + b) / 2 - (b - a) / (2 * (N : ℝ)) := by
    rw [Equiv.sum_comp π (fun k : Fin N ↦ a + (((k : ℕ) : ℝ) + 0) / (N : ℝ) * (b - a))]
    simp only [add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_div, hsum_id]
    field_simp [hNpos.ne']; ring
  have hint : (b - a)⁻¹ * ∫ x in a..b, x = (a + b) / 2 := by
    rw [integral_id_eq]; field_simp [hba.ne']; ring
  rw [hquad, hint, show (a + b) / 2 - (b - a) / (2 * (N : ℝ)) - (a + b) / 2 =
      -((b - a) / (2 * (N : ℝ))) by ring, abs_neg,
    abs_of_pos (div_pos hba (mul_pos zero_lt_two hNpos))]

/-- Periodic stratum-centered sawtooth function on `[a, b]`: minimum distance to the `N` stratum
midpoints, well-defined for `0 < N`. -/
noncomputable def midpointTent (a b : ℝ) (N : ℕ) (hN : 0 < N) (x : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k ↦
    |x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2|

/-- Defining formula for `PaperLib.SmolyakCollocation.midpointTent`. -/
theorem midpointTent_def (a b : ℝ) (N : ℕ) (hN : 0 < N) (x : ℝ) :
    midpointTent a b N hN x =
      (Finset.univ : Finset (Fin N)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k ↦
        |x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2| := by rfl

/-- `PaperLib.SmolyakCollocation.midpointTent a b N hN` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_midpointTent (a b : ℝ) (N : ℕ) (hN : 0 < N) :
    LipschitzWith 1 (midpointTent a b N hN) := by
  refine LipschitzWith.of_le_add fun x y ↦ sub_le_iff_le_add.mp ?_
  rw [midpointTent_def a b N hN y, Finset.le_inf'_iff]
  intro k hk
  have hle : midpointTent a b N hN x ≤
      |x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2| := by
    rw [midpointTent_def]; exact Finset.inf'_le _ hk
  rw [Real.dist_eq]
  have htri := abs_sub_abs_le_abs_sub
    (x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2)
    (y - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2)
  rw [show (x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2) -
      (y - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2) = x - y by ring] at htri
  have habs := le_abs_self (|x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2| -
    |y - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2|)
  linarith

private lemma midpointTent_eq_abs_on_stratum {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (k : Fin N) {x : ℝ} (hx : x ∈ lhsStratumIcc a b N k) :
    midpointTent a b N hN x =
      |x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2| := by
  rw [midpointTent_def]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ k)) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  rcases eq_or_ne j k with rfl | hne_jk
  · exact le_rfl
  · rw [mem_lhsStratumIcc] at hx
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hba : 0 < b - a := sub_pos.mpr hab
    have hxk : |x - (lhsStratumLower a b N k + lhsStratumUpper a b N k) / 2| ≤
        (b - a) / (2 * (N : ℝ)) := by
      have hw : (lhsStratumUpper a b N k - lhsStratumLower a b N k) / 2 =
          (b - a) / (2 * (N : ℝ)) := by rw [lhsStratumUpper_sub_lower]; ring
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases lt_or_gt_of_ne hne_jk with hlt | hgt
    · have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiv : ((j : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤ (k : ℝ) / (N : ℝ) := by
        rw [show ((j : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
          ((j : ℝ) + 1) / (N : ℝ) by field_simp [hNpos.ne']; ring]
        exact div_le_div_of_nonneg_right hj_le hNpos.le
      have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
      have hexp : (((j : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ))) * (b - a) =
          (lhsStratumLower a b N j + lhsStratumUpper a b N j) / 2 - a +
            (b - a) / (2 * (N : ℝ)) := by rw [lhsStratumLower_def, lhsStratumUpper_def]; ring
      have hpos_j := le_abs_self (x - (lhsStratumLower a b N j + lhsStratumUpper a b N j) / 2)
      exact hxk.trans (by rw [lhsStratumLower_def] at hx; linarith [hx.1, hpos_j])
    · have hk_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hdiv : ((k : ℝ) + 1) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
          ((j : ℝ) + 1 / 2) / (N : ℝ) := by
        rw [show ((k : ℝ) + 1) / (N : ℝ) + 1 / (2 * (N : ℝ)) =
          ((k : ℝ) + 1 + 1 / 2) / (N : ℝ) by field_simp [hNpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
      have hexp : (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a) =
          (lhsStratumLower a b N j + lhsStratumUpper a b N j) / 2 - a := by
        rw [lhsStratumLower_def, lhsStratumUpper_def]; ring
      have hexp2 : (((k : ℝ) + 1) / (N : ℝ) + 1 / (2 * (N : ℝ))) * (b - a) =
          lhsStratumUpper a b N k - a + (b - a) / (2 * (N : ℝ)) := by
        rw [lhsStratumUpper_def]; ring
      have hneg := neg_le_abs (x - (lhsStratumLower a b N j + lhsStratumUpper a b N j) / 2)
      exact hxk.trans (by linarith [hx.2, hneg])

/-- Exact $O(N^{-1})$ lower-bound witness for centered (midpoint) Latin hypercube sampling: for
every `0 < N`, `a < b`, and permutation `π`, the `1`-Lipschitz sawtooth `midpointTent a b N hN`
achieves exact midpoint LHS quadrature error `(b - a) / (4 * N)`. -/
theorem abs_midpointLhsQuadrature_midpointTent_sub_integral {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a < b) (π : Equiv.Perm (Fin N)) :
    |(N : ℝ)⁻¹ * ∑ j : Fin N,
          midpointTent a b N hN (a + (((π j : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b - a)) -
        (b - a)⁻¹ * ∫ x in a..b, midpointTent a b N hN x| =
      (b - a) / (4 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hba : 0 < b - a := sub_pos.mpr hab
  have hzero_nodes : ∀ j : Fin N,
      midpointTent a b N hN (a + (((π j : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b - a)) = 0 := fun j ↦ by
    have hmid : a + (((π j : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (b - a) =
        (lhsStratumLower a b N (π j) + lhsStratumUpper a b N (π j)) / 2 := by
      rw [lhsStratumLower_def, lhsStratumUpper_def]; ring
    have hle := lhsStratumLower_le_upper hab.le (π j)
    rw [hmid, midpointTent_eq_abs_on_stratum hab hN (π j) ⟨by linarith, by linarith⟩, sub_self,
      abs_zero]
  have hstratum_int : ∀ k : Fin N,
      ∫ x in lhsStratumLower a b N k..lhsStratumUpper a b N k, midpointTent a b N hN x =
        (b - a) ^ 2 / (4 * (N : ℝ) ^ 2) := fun k ↦ by
    set c := lhsStratumLower a b N k
    set d := lhsStratumUpper a b N k
    set m := (c + d) / 2
    have hcd : c ≤ d := lhsStratumLower_le_upper hab.le k
    have hcm : c ≤ m := by dsimp only [m]; linarith
    have hmd : m ≤ d := by dsimp only [m]; linarith
    have hcongr : ∫ x in c..d, midpointTent a b N hN x = ∫ x in c..d, |x - m| :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hcd] at hx; exact midpointTent_eq_abs_on_stratum hab hN k hx
    have hcont_abs : Continuous fun x : ℝ ↦ |x - m| := (continuous_id.sub continuous_const).abs
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable c m) (hcont_abs.intervalIntegrable m d)]
    have hleft : ∫ x in c..m, |x - m| = (m - c) * m - (m ^ 2 - c ^ 2) / 2 := by
      have hc1 : ∫ x in c..m, |x - m| = ∫ x in c..m, (m - x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hcm] at hx; rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ x) volume c m :=
        continuous_id.intervalIntegrable c m
      rw [hc1, intervalIntegral.integral_sub intervalIntegrable_const hi2,
        intervalIntegral.integral_const, integral_id_eq, smul_eq_mul]
    have hright : ∫ x in m..d, |x - m| = (d ^ 2 - m ^ 2) / 2 - (d - m) * m := by
      have hc2 : ∫ x in m..d, |x - m| = ∫ x in m..d, (x - m) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hmd] at hx; exact abs_of_nonneg (by linarith [hx.1])
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ x) volume m d :=
        continuous_id.intervalIntegrable m d
      rw [hc2, intervalIntegral.integral_sub hi1 intervalIntegrable_const,
        intervalIntegral.integral_const, integral_id_eq, smul_eq_mul]
    rw [hleft, hright]
    calc (m - c) * m - (m ^ 2 - c ^ 2) / 2 + ((d ^ 2 - m ^ 2) / 2 - (d - m) * m)
        = (d - c) ^ 2 / 4 := by dsimp only [m]; ring
      _ = (b - a) ^ 2 / (4 * (N : ℝ) ^ 2) := by rw [lhsStratumUpper_sub_lower a b N k]; ring
  have hcont_tent : ContinuousOn (midpointTent a b N hN) (Set.Icc a b) :=
    (lipschitzWith_midpointTent a b N hN).continuous.continuousOn
  rw [Finset.sum_eq_zero fun j _ ↦ hzero_nodes j, mul_zero, zero_sub, abs_neg,
    ← sum_intervalIntegral_lhsStratum_of_continuousOn hN hab.le hcont_tent]
  simp_rw [hstratum_int]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos_val : 0 < (b - a)⁻¹ * ((N : ℝ) * ((b - a) ^ 2 / (4 * (N : ℝ) ^ 2))) :=
    mul_pos (inv_pos.mpr hba) (mul_pos hNpos (div_pos (sq_pos_of_pos hba) (by positivity)))
  rw [abs_of_pos hpos_val]
  field_simp [hba.ne', hNpos.ne']

/-- Sharpness of the half-open jitter hypothesis `u j r ∈ Set.Ico 0 1` in
`PaperLib.SmolyakCollocation.card_lhsSampleSet`: allowing closed-interval boundary jitters
`u j r ∈ Set.Icc 0 1` permits two distinct sample indices on `[0, 1]` (`N = 2`) to collide at the
stratum boundary `1 / 2`, reducing `(lhsSampleSet a b π u).card` strictly below `2`. -/
theorem exists_boundary_jitter_card_lhsSampleSet_lt :
    ∃ u : Fin 2 → Fin 1 → ℝ, (∀ j r, u j r ∈ Set.Icc 0 1) ∧
      (lhsSampleSet (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ 1) u).card < 2 := by
  let uCol : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 1 else 0
  refine ⟨uCol, fun j _ ↦ by fin_cases j <;> simp [uCol], ?_⟩
  have hcoll :
      lhsPoint (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) uCol 0 =
        lhsPoint (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) uCol 1 := by
    ext r; fin_cases r; norm_num [lhsPoint_def, uCol]
  have hsub :
      lhsSampleSet (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) uCol ⊆
        {lhsPoint (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) uCol 0} := by
    intro x hx
    rcases mem_lhsSampleSet.mp hx with ⟨j, rfl⟩
    fin_cases j
    · exact Finset.mem_singleton_self _
    · dsimp only
      change lhsPoint (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) uCol 1 ∈ _
      exact hcoll ▸ Finset.mem_singleton_self _
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (by simp)

/-- Concrete `N = 13, d = 2` benchmark on `[0.1, 1.4]^2`: for every coordinate-permutation pair
`π`, the centered Latin hypercube design has `13` distinct points in `(0.1, 1.4)^2` and `13`
distinct one-dimensional marginal values in each coordinate. -/
theorem card_midpointLhsSampleSet_bench2D (π : Fin 2 → Equiv.Perm (Fin 13)) :
    (midpointLhsSampleSet (fun _ : Fin 2 ↦ (0.1 : ℝ)) (fun _ : Fin 2 ↦ (1.4 : ℝ)) π).card = 13 ∧
      (∀ r : Fin 2,
        (Finset.univ.image (fun j : Fin 13 ↦
          midpointLhsPoint (fun _ : Fin 2 ↦ (0.1 : ℝ)) (fun _ : Fin 2 ↦ (1.4 : ℝ)) π j r)).card =
          13) ∧
      (∀ j : Fin 13, ∀ r : Fin 2,
        midpointLhsPoint (fun _ : Fin 2 ↦ (0.1 : ℝ)) (fun _ : Fin 2 ↦ (1.4 : ℝ)) π j r ∈
          Set.Ioo (0.1 : ℝ) (1.4 : ℝ)) := by
  let a2 : Fin 2 → ℝ := fun _ ↦ 0.1
  let b2 : Fin 2 → ℝ := fun _ ↦ 1.4
  have hab : ∀ r : Fin 2, a2 r < b2 r := fun _ ↦ by norm_num [a2, b2]
  exact ⟨card_midpointLhsSampleSet π (by decide) hab,
    fun r ↦ card_image_midpointLhsPoint_coord (a := a2) (b := b2) π (hab r),
    fun j r ↦ midpointLhsPoint_mem_Ioo (a := a2) (b := b2) π j (hab r)⟩

/-- Concrete `N = 27, d = 3` benchmark on `[0.1, 1.4]^2 × [1, 8]`: in contrast to a `3 × 3 × 3`
full tensor grid (whose coordinate projections have cardinality `3`), every `27`-point centered
Latin hypercube design has `27` distinct points strictly inside `(0.1, 1.4)^2 × (1, 8)` and `27`
distinct one-dimensional marginal coordinate values in every coordinate `r : Fin 3`. -/
theorem card_midpointLhsSampleSet_bench3D (π : Fin 3 → Equiv.Perm (Fin 27)) :
    (midpointLhsSampleSet ![(0.1 : ℝ), 0.1, 1] ![(1.4 : ℝ), 1.4, 8] π).card = 27 ∧
      (∀ r : Fin 3,
        (Finset.univ.image (fun j : Fin 27 ↦
          midpointLhsPoint ![(0.1 : ℝ), 0.1, 1] ![(1.4 : ℝ), 1.4, 8] π j r)).card = 27) ∧
      (∀ j : Fin 27, ∀ r : Fin 3,
        midpointLhsPoint ![(0.1 : ℝ), 0.1, 1] ![(1.4 : ℝ), 1.4, 8] π j r ∈
          Set.Ioo (![(0.1 : ℝ), 0.1, 1] r) (![(1.4 : ℝ), 1.4, 8] r)) := by
  have hab : ∀ r : Fin 3, ![(0.1 : ℝ), 0.1, 1] r < ![(1.4 : ℝ), 1.4, 8] r := fun r ↦ by
    fin_cases r <;> norm_num
  exact ⟨card_midpointLhsSampleSet π (by decide) hab,
    fun r ↦ card_image_midpointLhsPoint_coord π (hab r),
    fun j r ↦ midpointLhsPoint_mem_Ioo π j (hab r)⟩

end PaperLib.SmolyakCollocation

end
