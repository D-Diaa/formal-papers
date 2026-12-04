module

public import PaperLib.Statistics.Estimation.ProperScore.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Power Scoring Rules ($\alpha$-Power Score), Strict Propriety, and Brier Bridge

Foundational theory of Selten's $\alpha$-power scoring rule ($\alpha > 1$) over finite outcome
spaces `𝒴`:

1. **Power score and power loss (`PaperLib.Statistics.powerScore`,
   `PaperLib.Statistics.powerLoss`)**:
   $S_\alpha(p, y) = \alpha p(y)^{\alpha - 1} - (\alpha - 1)\sum_{j \in \mathcal{Y}} p(j)^\alpha$
   and its negated loss $\ell_\alpha(p, y) = -S_\alpha(p, y)$, together with closed-form expected
   score, generalized entropy, and Bregman score divergence formulas on affine-normalized functions
   $\sum_{y \in \mathcal{Y}} q(y) = 1$.
2. **Strict propriety via weighted AM-GM / Young's inequality**:
   Strict propriety `PaperLib.Statistics.isStrictlyProperLoss_powerLoss` of
   `PaperLib.Statistics.powerLoss α` on the probability simplex
   `{p : 𝒴 → ℝ // ProbabilityTheory.IsProbDist p}` for all $\alpha > 1$, derived from
   `Real.geom_mean_le_arith_mean2_weighted` and the equality characterization
   `Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos`.
3. **Specialization to $\alpha = 2$ (Brier score) and $\alpha = 1$ sharpness witness**:
   Exact affine reduction of `PaperLib.Statistics.powerScore 2` and
   `PaperLib.Statistics.powerLoss 2` to `PaperLib.Statistics.multiclassBrierLoss`
   (`PaperLib.Statistics.powerScore_two_eq`, `PaperLib.Statistics.scoreDivergence_powerLoss_two`),
   boundary failure of strict propriety at $\alpha = 1$
   (`PaperLib.Statistics.isProperLoss_powerLoss_one`,
   `PaperLib.Statistics.not_isStrictlyProperLoss_powerLoss_one`), and a nontrivial separation
   witness on `Fin 2`.

## Main declarations

- `PaperLib.Statistics.powerScore`, `PaperLib.Statistics.powerScore_def`,
  `PaperLib.Statistics.powerLoss`, `PaperLib.Statistics.powerLoss_def`,
  `PaperLib.Statistics.powerLoss_eq_neg_powerScore`, `PaperLib.Statistics.powerLoss_eq_sub`.
- `PaperLib.Statistics.expectedScore_powerScore`, `PaperLib.Statistics.expectedScore_powerLoss`,
  `PaperLib.Statistics.generalizedEntropy_powerLoss`,
  `PaperLib.Statistics.scoreDivergence_powerLoss`.
- `PaperLib.Statistics.scoreDivergence_powerLoss_nonneg`,
  `PaperLib.Statistics.scoreDivergence_powerLoss_eq_zero_iff`,
  `PaperLib.Statistics.isStrictlyProperLoss_powerLoss`.
- `PaperLib.Statistics.powerScore_two_eq`, `PaperLib.Statistics.powerLoss_two_eq_sub`,
  `PaperLib.Statistics.expectedScore_powerLoss_two`,
  `PaperLib.Statistics.scoreDivergence_powerLoss_two`.
- `PaperLib.Statistics.powerLoss_one_eq_neg_one`,
  `PaperLib.Statistics.isProperLoss_powerLoss_one`,
  `PaperLib.Statistics.not_isStrictlyProperLoss_powerLoss_one`,
  `PaperLib.Statistics.exists_nontrivial_powerLoss_strict_min`.

## References

- G. W. Brier, *Verification of forecasts expressed in terms of probability*,
  Monthly Weather Review 78 (1950), no. 1, 1–3.
- T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
  J. Amer. Statist. Assoc. 102 (2007), no. 477, 359–378, doi:10.1198/016214506000001437.
- M. J. Schervish, *Theory of Statistics*, Springer, 1995, doi:10.1007/978-1-4612-4250-5.
- R. Selten, *Axiomatic characterization of the quadratic scoring rule*,
  Experimental Economics, 1998, doi:10.1023/A:1009957816843.
-/

public section

open scoped BigOperators
open ProbabilityTheory

namespace PaperLib.Statistics

section PowerScoring

variable {𝒴 : Type*}

/-- The $\alpha$-power scoring rule (utility / reward)
$S_\alpha(p, y) = \alpha p(y)^{\alpha - 1} - (\alpha - 1)\sum_{j \in \mathcal{Y}} p(j)^\alpha$ on a
finite outcome space `𝒴`. -/
noncomputable def powerScore [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  α * p y ^ (α - 1) - (α - 1) * ∑ j : 𝒴, p j ^ α

/-- Definitional unfolding of `PaperLib.Statistics.powerScore`. -/
lemma powerScore_def [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) :
    powerScore α p y = α * p y ^ (α - 1) - (α - 1) * ∑ j : 𝒴, p j ^ α := by
  rfl

/-- Negated $\alpha$-power loss $\ell_\alpha(p, y) = -S_\alpha(p, y)$ on a finite outcome space
`𝒴`. -/
noncomputable def powerLoss [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  -powerScore α p y

/-- Definitional unfolding of `PaperLib.Statistics.powerLoss`. -/
lemma powerLoss_def [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) :
    powerLoss α p y = -powerScore α p y := by
  rfl

/-- `PaperLib.Statistics.powerLoss α p y` equals `-powerScore α p y`. -/
lemma powerLoss_eq_neg_powerScore [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) :
    powerLoss α p y = -powerScore α p y := by
  rfl

/-- Expanded subtraction form of `PaperLib.Statistics.powerLoss`. -/
lemma powerLoss_eq_sub [Fintype 𝒴] (α : ℝ) (p : 𝒴 → ℝ) (y : 𝒴) :
    powerLoss α p y = (α - 1) * ∑ j : 𝒴, p j ^ α - α * p y ^ (α - 1) := by
  rw [powerLoss_def, powerScore_def]
  ring

/-- Global continuity of `p ↦ powerScore α p y` on `𝒴 → ℝ` whenever `1 < α`. -/
lemma continuous_powerScore [Fintype 𝒴] {α : ℝ} (hα : 1 < α) (y : 𝒴) :
    Continuous (fun p : 𝒴 → ℝ ↦ powerScore α p y) := by
  simp only [powerScore_def]
  have h1 : 0 ≤ α - 1 := by linarith
  have h0 : 0 ≤ α := by linarith
  refine Continuous.sub ?_ ?_
  · exact continuous_const.mul ((continuous_apply y).rpow_const fun _ ↦ Or.inr h1)
  · exact continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).rpow_const fun _ ↦ Or.inr h0)

/-- Global continuity of `p ↦ powerLoss α p y` on `𝒴 → ℝ` whenever `1 < α`. -/
lemma continuous_powerLoss [Fintype 𝒴] {α : ℝ} (hα : 1 < α) (y : 𝒴) :
    Continuous (fun p : 𝒴 → ℝ ↦ powerLoss α p y) :=
  (continuous_powerScore hα y).neg

/-- Measurability of `p ↦ powerLoss α p y` with respect to the Borel σ-algebra on `𝒴 → ℝ` whenever
`1 < α`. -/
lemma measurable_powerLoss [Fintype 𝒴] {α : ℝ} (hα : 1 < α) (y : 𝒴) :
    Measurable (fun p : 𝒴 → ℝ ↦ powerLoss α p y) :=
  (continuous_powerLoss hα y).measurable

/-- Expected $\alpha$-power reward `expectedScore (powerScore α) p q` whenever
`∑ y, q y = 1`. -/
theorem expectedScore_powerScore [Fintype 𝒴] {q : 𝒴 → ℝ} (hq : ∑ y : 𝒴, q y = 1)
    (α : ℝ) (p : 𝒴 → ℝ) :
    expectedScore (powerScore α) p q =
      α * ∑ y : 𝒴, q y * p y ^ (α - 1) - (α - 1) * ∑ j : 𝒴, p j ^ α := by
  simp only [expectedScore_def, powerScore_def, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hq, one_mul]
  congr 1
  simp_rw [mul_left_comm (q _), ← Finset.mul_sum]

/-- Expected $\alpha$-power loss `expectedScore (powerLoss α) p q` whenever `∑ y, q y = 1`. -/
theorem expectedScore_powerLoss [Fintype 𝒴] {q : 𝒴 → ℝ} (hq : ∑ y : 𝒴, q y = 1)
    (α : ℝ) (p : 𝒴 → ℝ) :
    expectedScore (powerLoss α) p q =
      (α - 1) * ∑ j : 𝒴, p j ^ α - α * ∑ y : 𝒴, q y * p y ^ (α - 1) := by
  have heq : expectedScore (powerLoss α) p q = -expectedScore (powerScore α) p q := by
    simp only [expectedScore_def, powerLoss_eq_neg_powerScore, mul_neg, Finset.sum_neg_distrib]
  rw [heq, expectedScore_powerScore hq α p]
  ring

private lemma mul_rpow_sub_one_of_nonneg {x α : ℝ} (hx : 0 ≤ x) (hα : 1 < α) :
    x * x ^ (α - 1) = x ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hα0 : α ≠ 0 := by linarith
    rw [zero_mul, Real.zero_rpow hα0]
  · calc
      x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx_pos 1 (α - 1)).symm
      _ = x ^ α := by ring_nf

/-- Generalized entropy (Bayes risk) of `PaperLib.Statistics.powerLoss α` on nonnegative normalized
vectors: `generalizedEntropy (powerLoss α) q = - ∑ y, q y ^ α` for `1 < α`. -/
theorem generalizedEntropy_powerLoss [Fintype 𝒴] {α : ℝ} (hα : 1 < α) {q : 𝒴 → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : 𝒴, q y = 1) :
    generalizedEntropy (powerLoss α) q = -∑ y : 𝒴, q y ^ α := by
  rw [generalizedEntropy_def, expectedScore_powerLoss hq_sum α q]
  have hsum : ∑ y : 𝒴, q y * q y ^ (α - 1) = ∑ y : 𝒴, q y ^ α :=
    Finset.sum_congr rfl fun y _ ↦ mul_rpow_sub_one_of_nonneg (hq_nonneg y) hα
  rw [hsum]
  ring

/-- Closed-form Bregman score divergence of `PaperLib.Statistics.powerLoss α` for `1 < α`:
`∑ y, (q y ^ α + (α - 1) * p y ^ α - α * q y * p y ^ (α - 1))`. -/
theorem scoreDivergence_powerLoss [Fintype 𝒴] {α : ℝ} (hα : 1 < α) {q : 𝒴 → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y : 𝒴, q y = 1) (p : 𝒴 → ℝ) :
    scoreDivergence (powerLoss α) p q =
      ∑ y : 𝒴, (q y ^ α + (α - 1) * p y ^ α - α * q y * p y ^ (α - 1)) := by
  rw [scoreDivergence_def, expectedScore_powerLoss hq_sum α p,
    generalizedEntropy_powerLoss hα hq_nonneg hq_sum]
  have hsplit :
      ∑ y : 𝒴, (q y ^ α + (α - 1) * p y ^ α - α * q y * p y ^ (α - 1)) =
        ∑ y : 𝒴, q y ^ α + (α - 1) * ∑ y : 𝒴, p y ^ α -
          α * ∑ y : 𝒴, q y * p y ^ (α - 1) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsplit]
  ring

private lemma powerLoss_pointwise_le {α x y : ℝ} (hα : 1 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * y * x ^ (α - 1) ≤ y ^ α + (α - 1) * x ^ α := by
  have hα_pos : 0 < α := by linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hw1 : 0 < 1 / α := one_div_pos.mpr hα_pos
  have hw2 : 0 < (α - 1) / α := div_pos (by linarith) hα_pos
  have hw : 1 / α + (α - 1) / α = 1 := by field_simp; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
    (Real.rpow_nonneg hy α) (Real.rpow_nonneg hx α) hw
  have hy_pow : (y ^ α) ^ (1 / α) = y := by
    rw [← Real.rpow_mul hy, mul_one_div_cancel hα_ne, Real.rpow_one]
  have hx_pow : (x ^ α) ^ ((α - 1) / α) = x ^ (α - 1) := by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  rw [hy_pow, hx_pow] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hα_pos.le
  calc
    α * y * x ^ (α - 1) = α * (y * x ^ (α - 1)) := mul_assoc _ _ _
    _ ≤ α * (1 / α * y ^ α + (α - 1) / α * x ^ α) := hmul
    _ = y ^ α + (α - 1) * x ^ α := by field_simp

private lemma powerLoss_pointwise_eq_iff {α x y : ℝ} (hα : 1 < α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ α + (α - 1) * x ^ α - α * y * x ^ (α - 1) = 0 ↔ x = y := by
  have hα_pos : 0 < α := by linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hw1 : 0 < 1 / α := one_div_pos.mpr hα_pos
  have hw2 : 0 < (α - 1) / α := div_pos (by linarith) hα_pos
  have hw : 1 / α + (α - 1) / α = 1 := by field_simp; ring
  have hhy : (y ^ α) ^ (1 / α) = y := by
    rw [← Real.rpow_mul hy, mul_one_div_cancel hα_ne, Real.rpow_one]
  have hhx : (x ^ α) ^ ((α - 1) / α) = x ^ (α - 1) := by
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  have heq_iff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (Real.rpow_nonneg hy α) (Real.rpow_nonneg hx α) hw
  rw [hhy, hhx] at heq_iff
  have hsub :
      y ^ α + (α - 1) * x ^ α - α * y * x ^ (α - 1) = 0 ↔
        y * x ^ (α - 1) = 1 / α * y ^ α + (α - 1) / α * x ^ α := by
    constructor <;> intro h
    · field_simp
      linarith
    · have hmul := congrArg (α * ·) h
      field_simp at hmul
      linarith
  rw [hsub, heq_iff]
  constructor
  · intro hpow
    exact (Real.rpow_left_inj hx hy hα_ne).mp hpow.symm
  · intro hxy
    rw [hxy]

/-- Nonnegativity of `scoreDivergence (powerLoss α) p q` for `1 < α` on the probability simplex.
-/
theorem scoreDivergence_powerLoss_nonneg [Fintype 𝒴] {α : ℝ} (hα : 1 < α) {p q : 𝒴 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    0 ≤ scoreDivergence (powerLoss α) p q := by
  rw [scoreDivergence_powerLoss hα hq.nonneg hq.sum_eq_one p]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  exact sub_nonneg.mpr (powerLoss_pointwise_le hα (hp.nonneg y) (hq.nonneg y))

/-- For `1 < α`, the score divergence of `powerLoss α` on the probability simplex vanishes if and
only if `p = q`. -/
theorem scoreDivergence_powerLoss_eq_zero_iff [Fintype 𝒴] {α : ℝ} (hα : 1 < α) {p q : 𝒴 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    scoreDivergence (powerLoss α) p q = 0 ↔ p = q := by
  rw [scoreDivergence_powerLoss hα hq.nonneg hq.sum_eq_one p, Finset.sum_eq_zero_iff_of_nonneg]
  · simp_rw [Finset.mem_univ, true_implies,
      powerLoss_pointwise_eq_iff hα (hp.nonneg _) (hq.nonneg _)]
    exact ⟨fun h ↦ funext h, fun h y ↦ congrFun h y⟩
  · intro y _
    exact sub_nonneg.mpr (powerLoss_pointwise_le hα (hp.nonneg y) (hq.nonneg y))

/-- Selten's $\alpha$-power loss `PaperLib.Statistics.powerLoss α` is strictly proper on the
probability simplex of any finite outcome type `𝒴` for every $\alpha > 1$. -/
theorem isStrictlyProperLoss_powerLoss [Fintype 𝒴] {α : ℝ} (hα : 1 < α) :
    IsStrictlyProperLoss (powerLoss (𝒴 := 𝒴) α) := by
  rw [isStrictlyProperLoss_iff, isProperLoss_iff_scoreDivergence_nonneg]
  refine ⟨fun p q hp hq ↦ scoreDivergence_powerLoss_nonneg hα hp hq, fun p q hp hq heq ↦ ?_⟩
  have hdiv : scoreDivergence (powerLoss α) p q = 0 := by
    rw [scoreDivergence_def, sub_eq_zero]
    exact heq
  exact (scoreDivergence_powerLoss_eq_zero_iff hα hp hq).mp hdiv

end PowerScoring

section BrierBridgeAndSharpness

variable {𝒴 : Type*}

/-- Exact identification of the $\alpha = 2$ power score with the multiclass Brier loss:
`powerScore 2 p y = 1 - 2 * multiclassBrierLoss p y` for every `p : 𝒴 → ℝ` and `y : 𝒴`. -/
theorem powerScore_two_eq [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) :
    powerScore 2 p y = 1 - 2 * multiclassBrierLoss p y := by
  classical
  have hsq :
      ∑ j : 𝒴, (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
        ∑ j : 𝒴, p j ^ 2 - 2 * p y + 1 := by
    have hpt :
        ∀ j : 𝒴,
          (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
            p j ^ 2 - 2 * p j * PaperLib.ProbabilityTheory.onehot y j +
              PaperLib.ProbabilityTheory.onehot y j ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ j : 𝒴, 2 * p j * PaperLib.ProbabilityTheory.onehot y j = 2 * p y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne hj, mul_zero]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    have honesq : ∑ j : 𝒴, PaperLib.ProbabilityTheory.onehot y j ^ 2 = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne hj, zero_pow two_ne_zero]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    rw [hcross, honesq]
  rw [powerScore_def, multiclassBrierLoss_def]
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.rpow_one]
  simp_rw [Real.rpow_two]
  rw [hsq]
  ring

/-- Exact identification of the $\alpha = 2$ power loss with the multiclass Brier loss:
`powerLoss 2 p y = 2 * multiclassBrierLoss p y - 1`. -/
theorem powerLoss_two_eq_sub [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) :
    powerLoss 2 p y = 2 * multiclassBrierLoss p y - 1 := by
  rw [powerLoss_def, powerScore_two_eq]
  ring

/-- Expected $\alpha = 2$ power loss equals `2 * expectedScore multiclassBrierLoss p q - 1` whenever
`∑ y, q y = 1`. -/
theorem expectedScore_powerLoss_two [Fintype 𝒴] {q : 𝒴 → ℝ} (hq : ∑ y : 𝒴, q y = 1)
    (p : 𝒴 → ℝ) :
    expectedScore (powerLoss 2) p q = 2 * expectedScore multiclassBrierLoss p q - 1 := by
  simp only [expectedScore_def, powerLoss_two_eq_sub, mul_sub, mul_one, Finset.sum_sub_distrib,
    hq]
  simp_rw [← mul_assoc, mul_comm (q _) (2 : ℝ), mul_assoc, ← Finset.mul_sum]

/-- Bregman score divergence of `powerLoss 2` equals `2 * scoreDivergence multiclassBrierLoss p q`
(the squared Euclidean distance `∑ j, (p j - q j) ^ 2`) whenever `∑ y, q y = 1`. -/
theorem scoreDivergence_powerLoss_two [Fintype 𝒴] {q : 𝒴 → ℝ} (hq : ∑ y : 𝒴, q y = 1)
    (p : 𝒴 → ℝ) :
    scoreDivergence (powerLoss 2) p q = 2 * scoreDivergence multiclassBrierLoss p q := by
  rw [scoreDivergence_def, generalizedEntropy_def, expectedScore_powerLoss_two hq p,
    expectedScore_powerLoss_two hq q, scoreDivergence_def, generalizedEntropy_def]
  ring

/-- At the boundary exponent $\alpha = 1$, `PaperLib.Statistics.powerLoss 1 p y` degenerates to the
constant `-1` (`1 * p y ^ 0 - 0 * ...`). -/
theorem powerLoss_one_eq_neg_one [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) :
    powerLoss 1 p y = -1 := by
  rw [powerLoss_eq_sub]
  simp

/-- At $\alpha = 1$, `PaperLib.Statistics.powerLoss 1` is trivially proper on the probability
simplex. -/
theorem isProperLoss_powerLoss_one [Fintype 𝒴] : IsProperLoss (powerLoss (𝒴 := 𝒴) 1) := by
  rw [isProperLoss_iff]
  intro p q _ hq
  simp only [generalizedEntropy_def, expectedScore_def, powerLoss_one_eq_neg_one, mul_neg,
    mul_one, Finset.sum_neg_distrib, hq.sum_eq_one, le_refl]

/-- Sharpness witness for $\alpha > 1$: at $\alpha = 1$, `PaperLib.Statistics.powerLoss 1` is not
strictly proper on `Fin 2`. -/
theorem not_isStrictlyProperLoss_powerLoss_one :
    ¬ IsStrictlyProperLoss (powerLoss (𝒴 := Fin 2) 1) := by
  intro hstrict
  let p : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 4)
  let q : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 2)
  have hp : IsProbDist p :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have hq : IsProbDist q :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have heq :
      expectedScore (powerLoss (𝒴 := Fin 2) 1) p q =
        generalizedEntropy (powerLoss (𝒴 := Fin 2) 1) q := by
    simp only [generalizedEntropy_def, expectedScore_def, powerLoss_one_eq_neg_one]
  have hpq := ((isStrictlyProperLoss_iff _).mp hstrict).2 p q hp hq heq
  have h1 := congrFun hpq 1
  norm_num [p, q] at h1

/-- Nontrivial separation witness on `Fin 2`: for every `α > 1`, there exist distinct probability
distributions `p, q : Fin 2 → ℝ` with positive Bregman score divergence and strictly greater
expected `powerLoss α` than generalized entropy. -/
theorem exists_nontrivial_powerLoss_strict_min {α : ℝ} (hα : 1 < α) :
    ∃ (p q : Fin 2 → ℝ),
      IsProbDist p ∧ IsProbDist q ∧
      p ≠ q ∧ 0 < scoreDivergence (powerLoss α) p q ∧
      generalizedEntropy (powerLoss α) q < expectedScore (powerLoss α) p q := by
  let p : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 4)
  let q : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 2)
  have hp : IsProbDist p :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have hq : IsProbDist q :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have hne : p ≠ q := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [p, q] at h1
  have hstrict := isStrictlyProperLoss_powerLoss (𝒴 := Fin 2) hα
  exact ⟨p, q, hp, hq, hne, hstrict.scoreDivergence_pos_of_ne hp hq hne,
    hstrict.lt_expectedScore_of_ne hp hq hne⟩

end BrierBridgeAndSharpness

end PaperLib.Statistics
