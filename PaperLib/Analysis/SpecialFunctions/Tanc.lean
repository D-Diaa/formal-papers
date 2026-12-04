module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real Normalized Tangent Cardinal Function

This module defines the real normalized tangent cardinal function `Real.tanc`, given by
$\mathrm{tanc}(z) = \tan(z) / z$ for $z \ne 0$ and $\mathrm{tanc}(0) = 1$, together with its
branch intervals `Real.tancBranch` and continuous branch inverses `Real.tancBranchInv` on every
nonzero branch.

## Main declarations

* `Real.tanc`, `Real.tanc_def`, `Real.tanc_zero`, `Real.tanc_of_ne_zero`, `Real.tanc_neg`,
  `Real.even_tanc`: definition, origin value, and evenness of `Real.tanc`.
* `Real.tanc_eq_sinc_div_cos`, `Real.sinc_eq_tanc_mul_cos`, `Real.tanc_mul_cos`,
  `Real.tanc_ne_zero_iff`, `Real.cos_ne_zero_of_tanc_ne_zero`,
  `Real.sinc_ne_zero_of_tanc_ne_zero`, `Real.sin_ne_zero_of_tanc_ne_zero`, `Real.tanc_pi`,
  `Real.tanc_int_mul_pi`: bridges to `Real.sinc` and `Real.cos`, nonvanishing criteria, and zeros
  at nonzero integer multiples of $\pi$.
* `Real.tancBranch`, `Real.tancBranch_def`, `Real.mem_tancBranch_iff`,
  `Real.mul_pi_mem_tancBranch`, `Real.cos_ne_zero_of_mem_tancBranch`,
  `Real.neg_mem_tancBranch_neg_iff`: open branch intervals $(n\pi - \pi/2, n\pi + \pi/2)$ avoiding
  the poles of $\tan$.
* `Real.hasDerivAt_tanc_of_ne_zero`, `Real.continuousAt_tanc`, `Real.tendsto_tanc_zero`,
  `Real.continuousOn_tanc_branch`, `Real.deriv_tanc_eq_two_mul_sub_sin`,
  `Real.deriv_tanc_pos_of_pos`, `Real.deriv_tanc_neg_of_neg`: differentiability, continuity
  (including at $0$), explicit derivative formula, and strict derivative signs.
* `Real.one_le_tanc_of_abs_lt_pi_div_two`, `Real.tanc_pos_of_abs_lt_pi_div_two`,
  `Real.abs_tanc_sub_one_le_of_abs_le`, `Real.abs_tanc_sub_one_le`,
  `Real.abs_inv_tanc_sub_one_le`: positivity and small-argument quadratic Taylor bounds.
* `Real.strictMonoOn_tanc_branch_of_pos`, `Real.strictAntiOn_tanc_branch_of_neg`,
  `Real.existsUnique_tanc_eq_on_branch`, `Real.tancBranchInv`, `Real.tancBranchInv_mem_branch`,
  `Real.tanc_tancBranchInv`, `Real.tancBranchInv_tanc`, `Real.tancBranchInv_zero`,
  `Real.tancBranchInv_neg`, `Real.strictMono_tancBranchInv_of_pos`,
  `Real.strictAnti_tancBranchInv_of_neg`, `Real.continuous_tancBranchInv`,
  `Real.tendsto_tancBranchInv_zero`: branch monotonicity, bijectivity onto $\mathbb{R}$, and
  continuous branch inverses for all $n \in \mathbb{Z} \setminus \{0\}$.
* `Real.one_lt_tanc_pi_div_four`, `Real.pi_notMem_tancBranch_zero`: nontriviality and
  branch-boundary witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition, symmetry, and bridges to `sinc` and `cos` -/

/-- The normalized tangent cardinal function, defined as `tan z / z` for `z ≠ 0` and `1` at `0`. -/
noncomputable def tanc (z : ℝ) : ℝ :=
  if z = 0 then 1 else tan z / z

/-- Definitional unfolding of `Real.tanc`. -/
theorem tanc_def (z : ℝ) : tanc z = if z = 0 then 1 else tan z / z := rfl

@[simp, grind =]
theorem tanc_zero : tanc 0 = 1 := by
  simp [tanc]

/-- Away from `0`, `tanc z` equals `tan z / z`. -/
theorem tanc_of_ne_zero {z : ℝ} (hz : z ≠ 0) : tanc z = tan z / z := by
  simp [tanc, hz]

@[simp, grind =]
theorem tanc_neg (z : ℝ) : tanc (-z) = tanc z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [tanc_of_ne_zero hz, tanc_of_ne_zero (neg_ne_zero.mpr hz), tan_neg]

/-- `Real.tanc` is an even function on `ℝ`. -/
theorem even_tanc : Function.Even tanc :=
  tanc_neg

/-- Exact algebraic bridge `tanc z = sinc z / cos z`, valid for all `z : ℝ` (including `z = 0` and
poles of `tan` under totalized division by `0`). -/
theorem tanc_eq_sinc_div_cos (z : ℝ) : tanc z = sinc z / cos z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [tanc_of_ne_zero hz, sinc_of_ne_zero hz, tan_eq_sin_div_cos, div_right_comm]

/-- Away from zeros of `cos`, `sinc z = tanc z * cos z`. -/
theorem sinc_eq_tanc_mul_cos {z : ℝ} (hcos : cos z ≠ 0) : sinc z = tanc z * cos z := by
  rw [tanc_eq_sinc_div_cos, div_mul_cancel₀ _ hcos]

/-- Away from zeros of `cos`, `tanc z * cos z = sinc z`. -/
theorem tanc_mul_cos {z : ℝ} (hcos : cos z ≠ 0) : tanc z * cos z = sinc z :=
  (sinc_eq_tanc_mul_cos hcos).symm

/-- Nonvanishing characterization of `Real.tanc`. -/
theorem tanc_ne_zero_iff (z : ℝ) : tanc z ≠ 0 ↔ z = 0 ∨ (sin z ≠ 0 ∧ cos z ≠ 0) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [tanc_of_ne_zero hz, tan_eq_sin_div_cos]
    simp [hz]

/-- If `tanc z ≠ 0`, then `cos z ≠ 0`. -/
theorem cos_ne_zero_of_tanc_ne_zero {z : ℝ} (h : tanc z ≠ 0) : cos z ≠ 0 := by
  intro hcos
  apply h
  rw [tanc_eq_sinc_div_cos, hcos, div_zero]

/-- If `tanc z ≠ 0`, then `sinc z ≠ 0`. -/
theorem sinc_ne_zero_of_tanc_ne_zero {z : ℝ} (h : tanc z ≠ 0) : sinc z ≠ 0 := by
  intro hsinc
  apply h
  rw [tanc_eq_sinc_div_cos, hsinc, zero_div]

/-- If `z ≠ 0` and `tanc z ≠ 0`, then `sin z ≠ 0`. -/
theorem sin_ne_zero_of_tanc_ne_zero {z : ℝ} (hz : z ≠ 0) (h : tanc z ≠ 0) : sin z ≠ 0 := by
  rcases (tanc_ne_zero_iff z).mp h with rfl | ⟨hsin, _⟩
  · exact absurd rfl hz
  · exact hsin

/-- Boundary evaluation `tanc π = 0`. -/
@[simp, grind =]
theorem tanc_pi : tanc π = 0 := by
  rw [tanc_eq_sinc_div_cos, sinc_pi, zero_div]

/-- `Real.tanc` vanishes at every nonzero integer multiple of `π`. -/
theorem tanc_int_mul_pi {n : ℤ} (hn : n ≠ 0) : tanc (n * π) = 0 := by
  have hne : (n : ℝ) * π ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) pi_ne_zero
  rw [tanc_of_ne_zero hne, tan_int_mul_pi, zero_div]

/-! ### Branch intervals, regularity, and derivatives -/

/-- The `n`-th open branch interval `(n * π - π / 2, n * π + π / 2)` between consecutive poles of
`Real.tan`. -/
noncomputable def tancBranch (n : ℤ) : Set ℝ :=
  Set.Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2)

/-- Definitional unfolding of `Real.tancBranch`. -/
theorem tancBranch_def (n : ℤ) :
    tancBranch n = Set.Ioo ((n : ℝ) * π - π / 2) ((n : ℝ) * π + π / 2) := rfl

@[simp, grind =]
theorem mem_tancBranch_iff {n : ℤ} {z : ℝ} :
    z ∈ tancBranch n ↔ (n : ℝ) * π - π / 2 < z ∧ z < (n : ℝ) * π + π / 2 := Iff.rfl

/-- Every integer multiple `n * π` lies at the center of `tancBranch n`. -/
theorem mul_pi_mem_tancBranch (n : ℤ) : (n : ℝ) * π ∈ tancBranch n := by
  rw [mem_tancBranch_iff]
  constructor <;> linarith [pi_pos]

/-- Negation maps `tancBranch n` bijectively onto `tancBranch (-n)`. -/
theorem neg_mem_tancBranch_neg_iff {n : ℤ} {z : ℝ} :
    -z ∈ tancBranch (-n) ↔ z ∈ tancBranch n := by
  simp only [mem_tancBranch_iff, Int.cast_neg]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every point of `tancBranch n` avoids the zeros of `Real.cos`. -/
theorem cos_ne_zero_of_mem_tancBranch {n : ℤ} {z : ℝ} (hz : z ∈ tancBranch n) : cos z ≠ 0 := by
  rw [mem_tancBranch_iff] at hz
  intro hcos
  rcases cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  have h1 : (2 * (n : ℝ) - 1) * (π / 2) < (2 * (k : ℝ) + 1) * (π / 2) := by
    have : (n : ℝ) * π - π / 2 < (2 * (k : ℝ) + 1) * π / 2 := by
      rw [← hk]; exact hz.1
    linarith
  have h2 : (2 * (k : ℝ) + 1) * (π / 2) < (2 * (n : ℝ) + 1) * (π / 2) := by
    have : (2 * (k : ℝ) + 1) * π / 2 < (n : ℝ) * π + π / 2 := by
      rw [← hk]; exact hz.2
    linarith
  have h1' : 2 * (n : ℝ) - 1 < 2 * (k : ℝ) + 1 := lt_of_mul_lt_mul_right h1 pi_div_two_pos.le
  have h2' : 2 * (k : ℝ) + 1 < 2 * (n : ℝ) + 1 := lt_of_mul_lt_mul_right h2 pi_div_two_pos.le
  have hn1 : (n : ℤ) - 1 < k := by exact_mod_cast (by linarith : (n : ℝ) - 1 < (k : ℝ))
  have hn2 : k < n := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ))
  omega

/-- Away from `0` and zeros of `cos`, `Real.tanc` is differentiable with derivative
`(z / cos z ^ 2 - tan z) / z ^ 2`. -/
theorem hasDerivAt_tanc_of_ne_zero {z : ℝ} (hz : z ≠ 0) (hcos : cos z ≠ 0) :
    HasDerivAt tanc ((z / cos z ^ 2 - tan z) / z ^ 2) z := by
  have heq : tanc =ᶠ[𝓝 z] fun t ↦ tan t / t := by
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact tanc_of_ne_zero ht
  have hd : HasDerivAt (fun t ↦ tan t / t) ((z / cos z ^ 2 - tan z) / z ^ 2) z := by
    convert (hasDerivAt_tan hcos).div (hasDerivAt_id' z) hz using 1
    ring
  exact hd.congr_of_eventuallyEq heq

/-- `Real.tanc` is continuous at every point where `cos z ≠ 0` (including at `z = 0`). -/
theorem continuousAt_tanc {z : ℝ} (hcos : cos z ≠ 0) : ContinuousAt tanc z := by
  have hfun : tanc = fun t ↦ sinc t / cos t := funext tanc_eq_sinc_div_cos
  rw [hfun]
  exact continuous_sinc.continuousAt.div continuous_cos.continuousAt hcos

/-- As `z → 0`, `tanc z → 1`. -/
theorem tendsto_tanc_zero : Filter.Tendsto tanc (𝓝 0) (𝓝 1) := by
  simpa using (continuousAt_tanc (by simp : cos 0 ≠ 0)).tendsto

/-- `Real.tanc` is continuous on every branch interval `tancBranch n`. -/
theorem continuousOn_tanc_branch (n : ℤ) : ContinuousOn tanc (tancBranch n) :=
  fun _ hz ↦ (continuousAt_tanc (cos_ne_zero_of_mem_tancBranch hz)).continuousWithinAt

private lemma deriv_tanc_eq_two_mul_sub_sin {z : ℝ} (hz : z ≠ 0) (hcos : cos z ≠ 0) :
    deriv tanc z = (2 * z - sin (2 * z)) / (2 * cos z ^ 2 * z ^ 2) := by
  rw [(hasDerivAt_tanc_of_ne_zero hz hcos).deriv, tan_eq_sin_div_cos, sin_two_mul]
  field_simp [hcos, hz]

/-- For every `z > 0` with `cos z ≠ 0`, `deriv tanc z > 0`. -/
theorem deriv_tanc_pos_of_pos {z : ℝ} (hz : 0 < z) (hcos : cos z ≠ 0) : 0 < deriv tanc z := by
  rw [deriv_tanc_eq_two_mul_sub_sin hz.ne' hcos]
  have hnum : 0 < 2 * z - sin (2 * z) := sub_pos.mpr (sin_lt (by linarith))
  have hden : 0 < 2 * cos z ^ 2 * z ^ 2 := by positivity
  exact div_pos hnum hden

/-- For every `z < 0` with `cos z ≠ 0`, `deriv tanc z < 0`. -/
theorem deriv_tanc_neg_of_neg {z : ℝ} (hz : z < 0) (hcos : cos z ≠ 0) : deriv tanc z < 0 := by
  rw [deriv_tanc_eq_two_mul_sub_sin hz.ne hcos]
  have hnum : 2 * z - sin (2 * z) < 0 := sub_neg.mpr (lt_sin (by linarith))
  have hz_ne : z ≠ 0 := hz.ne
  have hden : 0 < 2 * cos z ^ 2 * z ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-! ### Small-argument positivity and quadratic Taylor bounds -/

/-- On `(-π / 2, π / 2)`, `Real.tanc` is bounded below by `1`. -/
theorem one_le_tanc_of_abs_lt_pi_div_two {z : ℝ} (hz : |z| < π / 2) : 1 ≤ tanc z := by
  rw [tanc_eq_sinc_div_cos]
  have hcos : 0 < cos z := cos_pos_of_mem_Ioo (abs_lt.mp hz)
  exact (one_le_div hcos).mpr (cos_le_sinc hz)

/-- On `(-π / 2, π / 2)`, `Real.tanc` is strictly positive. -/
theorem tanc_pos_of_abs_lt_pi_div_two {z : ℝ} (hz : |z| < π / 2) : 0 < tanc z :=
  zero_lt_one.trans_le (one_le_tanc_of_abs_lt_pi_div_two hz)

/-- Quantitative quadratic deviation bound `|tanc z - 1| ≤ z ^ 2 / (2 * cos r)` for
`|z| ≤ r < π / 2`. -/
theorem abs_tanc_sub_one_le_of_abs_le {r z : ℝ} (hr : r < π / 2) (hz : |z| ≤ r) :
    |tanc z - 1| ≤ z ^ 2 / (2 * cos r) := by
  have hr0 : 0 ≤ r := (abs_nonneg z).trans hz
  have hz_lt : |z| < π / 2 := hz.trans_lt hr
  have hcos_r : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hr⟩
  have hcos_z : 0 < cos z := cos_pos_of_mem_Ioo (abs_lt.mp hz_lt)
  have hcos_le : cos r ≤ cos z := by
    have hcos_abs : cos |z| = cos z := by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, cos_neg]
    rw [← hcos_abs]
    exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg z, by linarith [pi_pos]⟩
      ⟨hr0, by linarith [pi_pos]⟩ hz
  have htanc_ge : 1 ≤ tanc z := one_le_tanc_of_abs_lt_pi_div_two hz_lt
  rw [abs_of_nonneg (sub_nonneg.mpr htanc_ge), tanc_eq_sinc_div_cos]
  have hsub : sinc z / cos z - 1 = (sinc z - cos z) / cos z := by
    field_simp [hcos_z.ne']
  rw [hsub]
  have hnum_nonneg : 0 ≤ sinc z - cos z := sub_nonneg.mpr (cos_le_sinc hz_lt)
  have hnum_le : sinc z - cos z ≤ z ^ 2 / 2 := by
    have h1 : sinc z ≤ 1 := sinc_le_one z
    have h2 : 1 - z ^ 2 / 2 ≤ cos z := one_sub_sq_div_two_le_cos
    linarith
  calc
    (sinc z - cos z) / cos z ≤ (sinc z - cos z) / cos r :=
      div_le_div_of_nonneg_left hnum_nonneg hcos_r hcos_le
    _ ≤ (z ^ 2 / 2) / cos r := div_le_div_of_nonneg_right hnum_le hcos_r.le
    _ = z ^ 2 / (2 * cos r) := div_div _ _ _

/-- For `|z| ≤ 1`, `|tanc z - 1| ≤ z ^ 2`. -/
theorem abs_tanc_sub_one_le {z : ℝ} (hz : |z| ≤ 1) : |tanc z - 1| ≤ z ^ 2 := by
  have h1_lt : (1 : ℝ) < π / 2 := by linarith [pi_gt_three]
  have hcos1 : (1 : ℝ) / 2 ≤ cos 1 := by
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [pi_gt_three]⟩
      ⟨by positivity [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_gt_three])
  have h2cos : 1 ≤ 2 * cos 1 := by linarith
  calc
    |tanc z - 1| ≤ z ^ 2 / (2 * cos 1) := abs_tanc_sub_one_le_of_abs_le h1_lt hz
    _ ≤ z ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg z) zero_lt_one h2cos
    _ = z ^ 2 := div_one _

/-- For `|z| ≤ 1`, `|(tanc z)⁻¹ - 1| ≤ z ^ 2`. -/
theorem abs_inv_tanc_sub_one_le {z : ℝ} (hz : |z| ≤ 1) : |(tanc z)⁻¹ - 1| ≤ z ^ 2 := by
  have hz_lt : |z| < π / 2 := hz.trans_lt (by linarith [pi_gt_three])
  have htanc_ge : 1 ≤ tanc z := one_le_tanc_of_abs_lt_pi_div_two hz_lt
  have htanc_pos : 0 < tanc z := zero_lt_one.trans_le htanc_ge
  have hrew : (tanc z)⁻¹ - 1 = -(tanc z - 1) / tanc z := by
    field_simp [htanc_pos.ne']
    ring
  rw [hrew, abs_div, abs_neg, abs_of_pos htanc_pos]
  calc
    |tanc z - 1| / tanc z ≤ |tanc z - 1| / 1 :=
      div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one htanc_ge
    _ = |tanc z - 1| := div_one _
    _ ≤ z ^ 2 := abs_tanc_sub_one_le hz

/-! ### Branch monotonicity, bijectivity, and continuous branch inverses -/

private lemma pos_of_mem_tancBranch_of_pos {n : ℤ} (hn : 0 < n) {z : ℝ} (hz : z ∈ tancBranch n) :
    0 < z := by
  rw [mem_tancBranch_iff] at hz
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [pi_pos]

private lemma neg_of_mem_tancBranch_of_neg {n : ℤ} (hn : n < 0) {z : ℝ} (hz : z ∈ tancBranch n) :
    z < 0 := by
  rw [mem_tancBranch_iff] at hz
  have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
  nlinarith [pi_pos]

/-- On every positive branch `tancBranch n` (`n > 0`), `Real.tanc` is strictly increasing. -/
theorem strictMonoOn_tanc_branch_of_pos {n : ℤ} (hn : 0 < n) :
    StrictMonoOn tanc (tancBranch n) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_tanc_branch n) fun z hz ↦ ?_
  rw [interior_Ioo] at hz
  exact deriv_tanc_pos_of_pos (pos_of_mem_tancBranch_of_pos hn hz)
    (cos_ne_zero_of_mem_tancBranch hz)

/-- On every negative branch `tancBranch n` (`n < 0`), `Real.tanc` is strictly decreasing. -/
theorem strictAntiOn_tanc_branch_of_neg {n : ℤ} (hn : n < 0) :
    StrictAntiOn tanc (tancBranch n) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_tanc_branch n) fun z hz ↦ ?_
  rw [interior_Ioo] at hz
  exact deriv_tanc_neg_of_neg (neg_of_mem_tancBranch_of_neg hn hz)
    (cos_ne_zero_of_mem_tancBranch hz)

private lemma exists_tanc_eq_on_branch_of_pos {n : ℤ} (hn : 0 < n) (y : ℝ) :
    ∃ z ∈ tancBranch n, tanc z = y := by
  set b : ℝ := (n : ℝ) * π + π / 2
  have hb : 0 < b := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [b]
    nlinarith [pi_pos]
  set z₁ : ℝ := (n : ℝ) * π + arctan (min y 0 * b)
  set z₂ : ℝ := (n : ℝ) * π + arctan (max y 0 * b)
  have hz₁_mem : z₁ ∈ tancBranch n := by
    rw [mem_tancBranch_iff]
    constructor <;> linarith [neg_pi_div_two_lt_arctan (min y 0 * b),
      arctan_lt_pi_div_two (min y 0 * b)]
  have hz₂_mem : z₂ ∈ tancBranch n := by
    rw [mem_tancBranch_iff]
    constructor <;> linarith [neg_pi_div_two_lt_arctan (max y 0 * b),
      arctan_lt_pi_div_two (max y 0 * b)]
  have hz₁_pos : 0 < z₁ := pos_of_mem_tancBranch_of_pos hn hz₁_mem
  have hz₂_pos : 0 < z₂ := pos_of_mem_tancBranch_of_pos hn hz₂_mem
  have hz₁_le_z₂ : z₁ ≤ z₂ := by
    have hmul : min y 0 * b ≤ max y 0 * b :=
      mul_le_mul_of_nonneg_right ((min_le_left y 0).trans (le_max_left y 0)) hb.le
    linarith [arctan_mono hmul]
  have htanc₁ : tanc z₁ ≤ y := by
    have htan₁ : tan z₁ = min y 0 * b := by
      rw [show z₁ = arctan (min y 0 * b) + (n : ℝ) * π by dsimp only [z₁]; ring,
        tan_add_int_mul_pi, tan_arctan]
    rw [tanc_of_ne_zero hz₁_pos.ne', htan₁]
    have hle : min y 0 * b ≤ min y 0 * z₁ := by
      have hz₁_lt_b : z₁ < b := hz₁_mem.2
      exact mul_le_mul_of_nonpos_left hz₁_lt_b.le (min_le_right y 0)
    have hdiv : min y 0 * b / z₁ ≤ min y 0 := (div_le_iff₀ hz₁_pos).mpr hle
    exact hdiv.trans (min_le_left y 0)
  have htanc₂ : y ≤ tanc z₂ := by
    have htan₂ : tan z₂ = max y 0 * b := by
      rw [show z₂ = arctan (max y 0 * b) + (n : ℝ) * π by dsimp only [z₂]; ring,
        tan_add_int_mul_pi, tan_arctan]
    rw [tanc_of_ne_zero hz₂_pos.ne', htan₂]
    have hle : max y 0 * z₂ ≤ max y 0 * b := by
      have hz₂_lt_b : z₂ < b := hz₂_mem.2
      exact mul_le_mul_of_nonneg_left hz₂_lt_b.le (le_max_right y 0)
    have hdiv : max y 0 ≤ max y 0 * b / z₂ := (le_div_iff₀ hz₂_pos).mpr hle
    exact (le_max_left y 0).trans hdiv
  have hsub : Set.Icc z₁ z₂ ⊆ tancBranch n :=
    Set.Icc_subset_Ioo hz₁_mem.1 hz₂_mem.2
  have hcont : ContinuousOn tanc (Set.Icc z₁ z₂) :=
    (continuousOn_tanc_branch n).mono hsub
  rcases intermediate_value_Icc hz₁_le_z₂ hcont ⟨htanc₁, htanc₂⟩ with ⟨z, hz_icc, hzy⟩
  exact ⟨z, hsub hz_icc, hzy⟩

/-- On every nonzero branch `tancBranch n` (`n ≠ 0`), `Real.tanc` takes every real value `y`
uniquely. -/
theorem existsUnique_tanc_eq_on_branch {n : ℤ} (hn : n ≠ 0) (y : ℝ) :
    ∃! z ∈ tancBranch n, tanc z = y := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · rcases exists_tanc_eq_on_branch_of_pos (neg_pos.mpr hn_neg) y with ⟨z, hz_mem, hzy⟩
    refine ⟨-z, ⟨?_, ?_⟩, ?_⟩
    · simpa using neg_mem_tancBranch_neg_iff.mpr hz_mem
    · rw [tanc_neg, hzy]
    · intro w ⟨hw_mem, hwy⟩
      have hanti := strictAntiOn_tanc_branch_of_neg hn_neg
      have hneg_mem : -z ∈ tancBranch n := by
        simpa using neg_mem_tancBranch_neg_iff.mpr hz_mem
      exact hanti.injOn hw_mem hneg_mem (by rw [hwy, tanc_neg, hzy])
  · rcases exists_tanc_eq_on_branch_of_pos hn_pos y with ⟨z, hz_mem, hzy⟩
    refine ⟨z, ⟨hz_mem, hzy⟩, ?_⟩
    intro w ⟨hw_mem, hwy⟩
    exact (strictMonoOn_tanc_branch_of_pos hn_pos).injOn hw_mem hz_mem (hwy.trans hzy.symm)

/-- The inverse of `Real.tanc` on the `n`-th branch `tancBranch n` for `n ≠ 0` (totalized to `0`
when `n = 0`). -/
noncomputable def tancBranchInv (n : ℤ) (y : ℝ) : ℝ :=
  if hn : n = 0 then 0 else (existsUnique_tanc_eq_on_branch hn y).choose

/-- For `n ≠ 0`, `tancBranchInv n y` lies in `tancBranch n`. -/
theorem tancBranchInv_mem_branch {n : ℤ} (hn : n ≠ 0) (y : ℝ) :
    tancBranchInv n y ∈ tancBranch n := by
  rw [tancBranchInv, dite_eq_right hn]
  exact (existsUnique_tanc_eq_on_branch hn y).choose_spec.1.1

/-- Right-inverse identity: `tanc (tancBranchInv n y) = y` for `n ≠ 0`. -/
@[simp, grind =]
theorem tanc_tancBranchInv {n : ℤ} (hn : n ≠ 0) (y : ℝ) :
    tanc (tancBranchInv n y) = y := by
  rw [tancBranchInv, dite_eq_right hn]
  exact (existsUnique_tanc_eq_on_branch hn y).choose_spec.1.2

/-- Left-inverse identity: `tancBranchInv n (tanc z) = z` for `n ≠ 0` and `z ∈ tancBranch n`. -/
theorem tancBranchInv_tanc {n : ℤ} (hn : n ≠ 0) {z : ℝ} (hz : z ∈ tancBranch n) :
    tancBranchInv n (tanc z) = z :=
  (existsUnique_tanc_eq_on_branch hn (tanc z)).unique
    ⟨tancBranchInv_mem_branch hn (tanc z), tanc_tancBranchInv hn (tanc z)⟩ ⟨hz, rfl⟩

/-- At `0`, the `n`-th branch inverse evaluates to `n * π` for every `n ≠ 0`. -/
@[simp, grind =]
theorem tancBranchInv_zero {n : ℤ} (hn : n ≠ 0) :
    tancBranchInv n 0 = (n : ℝ) * π := by
  rw [← tanc_int_mul_pi hn]
  exact tancBranchInv_tanc hn (mul_pi_mem_tancBranch n)

/-- Sign symmetry of branch inverses: `tancBranchInv (-n) y = -tancBranchInv n y` for `n ≠ 0`. -/
theorem tancBranchInv_neg {n : ℤ} (hn : n ≠ 0) (y : ℝ) :
    tancBranchInv (-n) y = -tancBranchInv n y := by
  have hmem : -tancBranchInv n y ∈ tancBranch (-n) :=
    neg_mem_tancBranch_neg_iff.mpr (tancBranchInv_mem_branch hn y)
  have hval : tanc (-tancBranchInv n y) = y := by
    rw [tanc_neg, tanc_tancBranchInv hn y]
  calc
    tancBranchInv (-n) y = tancBranchInv (-n) (tanc (-tancBranchInv n y)) := by rw [hval]
    _ = -tancBranchInv n y := tancBranchInv_tanc (neg_ne_zero.mpr hn) hmem

/-- For `n > 0`, `tancBranchInv n` is strictly increasing on `ℝ`. -/
theorem strictMono_tancBranchInv_of_pos {n : ℤ} (hn : 0 < n) :
    StrictMono (tancBranchInv n) := by
  intro y₁ y₂ hlt
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_tanc_branch_of_pos hn
  have h1 := tancBranchInv_mem_branch hn.ne' y₁
  have h2 := tancBranchInv_mem_branch hn.ne' y₂
  have hge : y₂ ≤ y₁ := by
    rw [← tanc_tancBranchInv hn.ne' y₁, ← tanc_tancBranchInv hn.ne' y₂]
    exact hmono.monotoneOn h2 h1 hle
  exact not_lt_of_ge hge hlt

/-- For `n < 0`, `tancBranchInv n` is strictly decreasing on `ℝ`. -/
theorem strictAnti_tancBranchInv_of_neg {n : ℤ} (hn : n < 0) :
    StrictAnti (tancBranchInv n) := by
  intro y₁ y₂ hlt
  have hpos : 0 < -n := neg_pos.mpr hn
  have heq : ∀ y, tancBranchInv n y = -tancBranchInv (-n) y := fun y ↦ by
    have := tancBranchInv_neg hpos.ne' y
    simpa using this
  rw [heq y₁, heq y₂]
  exact neg_lt_neg (strictMono_tancBranchInv_of_pos hpos hlt)

private lemma continuous_tancBranchInv_of_pos {n : ℤ} (hn : 0 < n) :
    Continuous (tancBranchInv n) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  set z₀ : ℝ := tancBranchInv n y₀
  have hz₀ : z₀ ∈ tancBranch n := tancBranchInv_mem_branch hn.ne' y₀
  have hleft_pos : 0 < z₀ - ((n : ℝ) * π - π / 2) := sub_pos.mpr hz₀.1
  have hright_pos : 0 < (n : ℝ) * π + π / 2 - z₀ := sub_pos.mpr hz₀.2
  set η : ℝ := min (ε / 2) (min (z₀ - ((n : ℝ) * π - π / 2)) ((n : ℝ) * π + π / 2 - z₀) / 2)
  have hη : 0 < η := by positivity
  have hη_le_eps : η < ε := by
    have : η ≤ ε / 2 := min_le_left _ _
    linarith
  have hη_lt_left : η < z₀ - ((n : ℝ) * π - π / 2) := by
    have h1 : η ≤ min (z₀ - ((n : ℝ) * π - π / 2)) ((n : ℝ) * π + π / 2 - z₀) / 2 :=
      min_le_right _ _
    have h2 : min (z₀ - ((n : ℝ) * π - π / 2)) ((n : ℝ) * π + π / 2 - z₀) ≤
        z₀ - ((n : ℝ) * π - π / 2) := min_le_left _ _
    linarith
  have hη_lt_right : η < (n : ℝ) * π + π / 2 - z₀ := by
    have h1 : η ≤ min (z₀ - ((n : ℝ) * π - π / 2)) ((n : ℝ) * π + π / 2 - z₀) / 2 :=
      min_le_right _ _
    have h2 : min (z₀ - ((n : ℝ) * π - π / 2)) ((n : ℝ) * π + π / 2 - z₀) ≤
        (n : ℝ) * π + π / 2 - z₀ := min_le_right _ _
    linarith
  have hzm : z₀ - η ∈ tancBranch n := by
    rw [mem_tancBranch_iff]
    constructor <;> linarith [hz₀.1, hz₀.2]
  have hzp : z₀ + η ∈ tancBranch n := by
    rw [mem_tancBranch_iff]
    constructor <;> linarith [hz₀.1, hz₀.2]
  have hmono := strictMonoOn_tanc_branch_of_pos hn
  have hlt1 : tanc (z₀ - η) < y₀ := by
    rw [← tanc_tancBranchInv hn.ne' y₀]
    exact hmono hzm hz₀ (by linarith)
  have hlt2 : y₀ < tanc (z₀ + η) := by
    rw [← tanc_tancBranchInv hn.ne' y₀]
    exact hmono hz₀ hzp (by linarith)
  refine ⟨min (y₀ - tanc (z₀ - η)) (tanc (z₀ + η) - y₀),
    lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : tanc (z₀ - η) < y := by
    have : y₀ - y < y₀ - tanc (z₀ - η) := by
      have h1 := (abs_lt.mp hy).1
      have h2 : min (y₀ - tanc (z₀ - η)) (tanc (z₀ + η) - y₀) ≤ y₀ - tanc (z₀ - η) :=
        min_le_left _ _
      linarith
    linarith
  have hy2 : y < tanc (z₀ + η) := by
    have : y - y₀ < tanc (z₀ + η) - y₀ := by
      have h1 := (abs_lt.mp hy).2
      have h2 : min (y₀ - tanc (z₀ - η)) (tanc (z₀ + η) - y₀) ≤ tanc (z₀ + η) - y₀ :=
        min_le_right _ _
      linarith
    linarith
  have hinv_mono := strictMono_tancBranchInv_of_pos hn
  have hlow : z₀ - η < tancBranchInv n y := by
    rw [← tancBranchInv_tanc hn.ne' hzm]
    exact hinv_mono hy1
  have hhigh : tancBranchInv n y < z₀ + η := by
    rw [← tancBranchInv_tanc hn.ne' hzp]
    exact hinv_mono hy2
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hη_le_eps

/-- For every nonzero integer `n`, the branch inverse `tancBranchInv n` is continuous on `ℝ`. -/
theorem continuous_tancBranchInv {n : ℤ} (hn : n ≠ 0) : Continuous (tancBranchInv n) := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have hpos : 0 < -n := neg_pos.mpr hn_neg
    have hfun : tancBranchInv n = fun y ↦ -tancBranchInv (-n) y := by
      funext y
      have := tancBranchInv_neg hpos.ne' y
      simpa using this
    rw [hfun]
    exact (continuous_tancBranchInv_of_pos hpos).neg
  · exact continuous_tancBranchInv_of_pos hn_pos

/-- As `y → 0`, the `n`-th branch inverse `tancBranchInv n y` converges to `n * π` for `n ≠ 0`. -/
theorem tendsto_tancBranchInv_zero {n : ℤ} (hn : n ≠ 0) :
    Filter.Tendsto (tancBranchInv n) (𝓝 0) (𝓝 ((n : ℝ) * π)) := by
  have h : ContinuousAt (tancBranchInv n) 0 := (continuous_tancBranchInv hn).continuousAt
  rwa [ContinuousAt, tancBranchInv_zero hn] at h

/-! ### Nontriviality and branch-boundary witnesses -/

/-- Nontriviality witness: `1 < tanc (π / 4)` (specifically, `tanc (π / 4) = 4 / π`). -/
theorem one_lt_tanc_pi_div_four : 1 < tanc (π / 4) := by
  have hne : π / 4 ≠ 0 := by positivity [pi_pos]
  rw [tanc_of_ne_zero hne, tan_pi_div_four, one_div_div]
  exact (one_lt_div pi_pos).mpr pi_lt_four

/-- Negative membership witness for the central branch: `π ∉ tancBranch 0`. -/
theorem pi_notMem_tancBranch_zero : π ∉ tancBranch 0 := by
  rw [mem_tancBranch_iff]
  intro h
  linarith [pi_pos, h.2]

end Real
