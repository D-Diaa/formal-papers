module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Secant Interior Penalty Barriers and Multiplier Asymptotics

Domain-independent real-analytic foundations for the secant interior penalty barrier
`secantPenalty p = (Real.cos (Real.pi / 2 * p))⁻¹` on `(-1, 1)` and the associated a posteriori
multiplier estimate `approxSopicMultiplier ρ S P = -ρ * secantPenalty P / S` used in smooth
homotopy continuation for state-only path inequality constraints (SOPICs):

1. **Secant penalty, derivatives, and symmetry**: `PaperLib.Optimization.secantPenalty`,
   `PaperLib.Optimization.secantPenaltyDeriv`, and
   `PaperLib.Optimization.secantPenaltySecondDeriv`, together with even/odd reflection symmetries,
   explicit values at `0`, interior cosine positivity, and the sharp lower bound
   `1 ≤ secantPenalty p` on `(-1, 1)` with equality iff `p = 0`.
2. **Smoothness, strict monotonicity, strict convexity, and blow-up**: analytic `HasDerivAt`
   identities on `(-1, 1)`, `ContDiffOn ℝ n` regularity for every smoothness order `n`, strict
   positivity of `secantPenaltySecondDeriv` on `(-1, 1)`, strict monotonicity on `[0, 1)`, strict
   antitonicity on `(-1, 0]`, strict convexity on `(-1, 1)`, boundary blow-up to `+∞` as
   `p → 1⁻` and `p → (-1)⁺`, and vanishing scaled penalty `ρ * secantPenalty p → 0` as `ρ → 0`.
3. **A posteriori SOPIC multiplier and active-boundary asymptotic equivalence**: positivity of
   `PaperLib.Optimization.approxSopicMultiplier ρ S P` on `0 < ρ`, `S < 0`, `P ∈ (-1, 1)`,
   vanishing limit as `ρ → 0`, and the active-boundary asymptotic equivalence
   `approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S) → 1` as `S → 0⁻`,
   established from one-sided slope limits, left-hand differentiability at `0`, and Lagrange's Mean
   Value Theorem, and instantiated on both linear (`P S = 1 + S / c`) and fractional-linear
   (`P S = c / (c - S)`) constraint normalizations.
4. **Concrete and sharpness witnesses**: exact evaluations at `p = 1 / 2` (`secantPenalty (1 / 2)`,
   `secantPenaltyDeriv (1 / 2)`, and `secantPenaltySecondDeriv (1 / 2)`), together with sharpness
   counterexamples at `p = 2` (outside `(-1, 1)`), `(S, P) = (1, 1 / 2)` (`S > 0`), and
   `p = -1 / 2` (outside `[0, 1)`).

## Main definitions

* `PaperLib.Optimization.secantPenalty`, `PaperLib.Optimization.secantPenaltyDeriv`,
  `PaperLib.Optimization.secantPenaltySecondDeriv`.
* `PaperLib.Optimization.approxSopicMultiplier`.

## Main results

* `PaperLib.Optimization.secantPenalty_def`, `PaperLib.Optimization.secantPenalty_zero`,
  `PaperLib.Optimization.secantPenalty_neg`, `PaperLib.Optimization.cos_pi_div_two_mul_pos`,
  `PaperLib.Optimization.one_le_secantPenalty`, `PaperLib.Optimization.secantPenalty_pos`,
  `PaperLib.Optimization.secantPenalty_eq_one_iff`.
* `PaperLib.Optimization.hasDerivAt_secantPenalty`,
  `PaperLib.Optimization.contDiffOn_secantPenalty`,
  `PaperLib.Optimization.hasDerivAt_secantPenaltyDeriv`,
  `PaperLib.Optimization.secantPenaltyDeriv_pos`,
  `PaperLib.Optimization.secantPenaltySecondDeriv_pos`,
  `PaperLib.Optimization.strictMonoOn_secantPenalty`,
  `PaperLib.Optimization.strictAntiOn_secantPenalty`,
  `PaperLib.Optimization.strictConvexOn_secantPenalty`,
  `PaperLib.Optimization.tendsto_secantPenalty_nhdsLT_one`,
  `PaperLib.Optimization.tendsto_secantPenalty_nhdsGT_neg_one`,
  `PaperLib.Optimization.tendsto_mul_secantPenalty_zero`.
* `PaperLib.Optimization.approxSopicMultiplier_def`,
  `PaperLib.Optimization.approxSopicMultiplier_pos`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_zero_of_ne_zero`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_zero`.
* `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_of_slope`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_of_tendsto_slope`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_of_hasDerivWithinAt`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_nhdsLT_zero`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_of_hasDerivAt`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_of_hasDerivAt_nhdsLT_zero`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_linear`,
  `PaperLib.Optimization.tendsto_approxSopicMultiplier_div_deriv_inv`.
* `PaperLib.Optimization.secantPenalty_half`, `PaperLib.Optimization.secantPenaltyDeriv_half`,
  `PaperLib.Optimization.secantPenaltySecondDeriv_half`, `PaperLib.Optimization.secantPenalty_two`,
  `PaperLib.Optimization.approxSopicMultiplier_nonneg_residual_neg`,
  `PaperLib.Optimization.secantPenalty_zero_lt_neg_half`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer Series in Operations Research
  and Financial Engineering, Springer, 2006. `doi:10.1007/978-0-387-40065-5`
* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer,
  2000. `doi:10.1007/978-1-4612-1394-9`
* O. L. Mangasarian and S. Fromovitz, "The Fritz John necessary optimality conditions in the
  presence of equality and inequality constraints", *J. Math. Anal. Appl.* (1967).
  `doi:10.1016/0022-247x(67)90163-1`
* D. Ralph and S. Dempe, "Directional derivatives of the solution of a parametric nonlinear
  program", *Math. Program.* (1995). `doi:10.1007/bf01585934`
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Secant penalty, derivatives, and elementary symmetries -/

section SecantPenalty

/-- Secant interior penalty barrier `Φ_sec(p) = (cos ((π / 2) * p))⁻¹`. -/
noncomputable def secantPenalty (p : ℝ) : ℝ :=
  (Real.cos (Real.pi / 2 * p))⁻¹

/-- Definitional unfolding of `PaperLib.Optimization.secantPenalty`. -/
theorem secantPenalty_def (p : ℝ) :
    secantPenalty p = (Real.cos (Real.pi / 2 * p))⁻¹ := by rfl

/-- At `p = 0`, `PaperLib.Optimization.secantPenalty 0 = 1`. -/
@[simp, grind =]
theorem secantPenalty_zero : secantPenalty 0 = 1 := by
  simp [secantPenalty_def]

/-- Even symmetry
`PaperLib.Optimization.secantPenalty (-p) = PaperLib.Optimization.secantPenalty p`. -/
@[simp, grind =]
theorem secantPenalty_neg (p : ℝ) : secantPenalty (-p) = secantPenalty p := by
  simp [secantPenalty_def, mul_neg]

/-- Analytic first derivative `(π / 2) * (tan ((π / 2) * p) / cos ((π / 2) * p))` of
`PaperLib.Optimization.secantPenalty`. -/
noncomputable def secantPenaltyDeriv (p : ℝ) : ℝ :=
  (Real.pi / 2) * (Real.tan (Real.pi / 2 * p) / Real.cos (Real.pi / 2 * p))

/-- Definitional unfolding of `PaperLib.Optimization.secantPenaltyDeriv`. -/
theorem secantPenaltyDeriv_def (p : ℝ) :
    secantPenaltyDeriv p =
      (Real.pi / 2) * (Real.tan (Real.pi / 2 * p) / Real.cos (Real.pi / 2 * p)) := by rfl

/-- Sine-cosine form `(π / 2) * (sin ((π / 2) * p) / cos ((π / 2) * p) ^ 2)` of
`PaperLib.Optimization.secantPenaltyDeriv`, valid for all `p : ℝ`. -/
theorem secantPenaltyDeriv_eq_sin_div_cos_sq (p : ℝ) :
    secantPenaltyDeriv p =
      (Real.pi / 2) * (Real.sin (Real.pi / 2 * p) / Real.cos (Real.pi / 2 * p) ^ 2) := by
  rw [secantPenaltyDeriv_def, Real.tan_eq_sin_div_cos, div_div, sq]

/-- At `p = 0`, `PaperLib.Optimization.secantPenaltyDeriv 0 = 0`. -/
@[simp, grind =]
theorem secantPenaltyDeriv_zero : secantPenaltyDeriv 0 = 0 := by
  simp [secantPenaltyDeriv_def]

/-- Odd symmetry
`PaperLib.Optimization.secantPenaltyDeriv (-p) = -PaperLib.Optimization.secantPenaltyDeriv p`. -/
@[simp, grind =]
theorem secantPenaltyDeriv_neg (p : ℝ) :
    secantPenaltyDeriv (-p) = -secantPenaltyDeriv p := by
  simp [secantPenaltyDeriv_def, mul_neg, neg_div]

/-- Analytic second derivative `(π / 2) ^ 2 * secantPenalty p * (2 * secantPenalty p ^ 2 - 1)` of
`PaperLib.Optimization.secantPenalty`. -/
noncomputable def secantPenaltySecondDeriv (p : ℝ) : ℝ :=
  (Real.pi / 2) ^ 2 * secantPenalty p * (2 * secantPenalty p ^ 2 - 1)

/-- Definitional unfolding of `PaperLib.Optimization.secantPenaltySecondDeriv`. -/
theorem secantPenaltySecondDeriv_def (p : ℝ) :
    secantPenaltySecondDeriv p =
      (Real.pi / 2) ^ 2 * secantPenalty p * (2 * secantPenalty p ^ 2 - 1) := by rfl

/-- At `p = 0`, `PaperLib.Optimization.secantPenaltySecondDeriv 0 = (Real.pi / 2) ^ 2`. -/
@[simp, grind =]
theorem secantPenaltySecondDeriv_zero :
    secantPenaltySecondDeriv 0 = (Real.pi / 2) ^ 2 := by
  simp [secantPenaltySecondDeriv_def]
  norm_num

/-- Even symmetry of `PaperLib.Optimization.secantPenaltySecondDeriv`. -/
@[simp, grind =]
theorem secantPenaltySecondDeriv_neg (p : ℝ) :
    secantPenaltySecondDeriv (-p) = secantPenaltySecondDeriv p := by
  simp [secantPenaltySecondDeriv_def]

private lemma pi_div_two_mul_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.pi / 2 * p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by nlinarith [Real.pi_pos, hp.1], by nlinarith [Real.pi_pos, hp.2]⟩

/-- For `p ∈ (-1, 1)`, `Real.cos (Real.pi / 2 * p)` is strictly positive. -/
theorem cos_pi_div_two_mul_pos {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < Real.cos (Real.pi / 2 * p) :=
  Real.cos_pos_of_mem_Ioo (pi_div_two_mul_mem_Ioo hp)

/-- For `p ∈ (-1, 1)`, `Real.cos (Real.pi / 2 * p) ∈ (0, 1]`. -/
theorem cos_pi_div_two_mul_mem_Ioc {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.cos (Real.pi / 2 * p) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨cos_pi_div_two_mul_pos hp, Real.cos_le_one _⟩

/-- For `p ∈ (-1, 1)`, `Real.cos (Real.pi / 2 * p) ≠ 0`. -/
theorem cos_pi_div_two_mul_ne_zero {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.cos (Real.pi / 2 * p) ≠ 0 :=
  (cos_pi_div_two_mul_pos hp).ne'

/-- Lower bound `1 ≤ PaperLib.Optimization.secantPenalty p` for `p ∈ (-1, 1)`. -/
theorem one_le_secantPenalty {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    1 ≤ secantPenalty p := by
  rw [secantPenalty_def]
  exact (one_le_inv₀ (cos_pi_div_two_mul_pos hp)).mpr (Real.cos_le_one _)

/-- Strict positivity `0 < PaperLib.Optimization.secantPenalty p` for `p ∈ (-1, 1)`. -/
theorem secantPenalty_pos {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < secantPenalty p :=
  lt_of_lt_of_le zero_lt_one (one_le_secantPenalty hp)

end SecantPenalty

/-! ### Derivatives, smoothness, monotonicity, strict convexity, and limits -/

section SecantPenaltyCalculus

private lemma hasDerivAt_pi_div_two_mul (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) p := by
  simpa using (hasDerivAt_id p).const_mul (Real.pi / 2)

/-- First derivative of `PaperLib.Optimization.secantPenalty` at any `p ∈ (-1, 1)`. -/
theorem hasDerivAt_secantPenalty {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt secantPenalty (secantPenaltyDeriv p) p := by
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t))
      (-Real.sin (Real.pi / 2 * p) * (Real.pi / 2)) p :=
    (Real.hasDerivAt_cos (Real.pi / 2 * p)).comp p (hasDerivAt_pi_div_two_mul p)
  have hinv : HasDerivAt secantPenalty
      (-(-Real.sin (Real.pi / 2 * p) * (Real.pi / 2)) / Real.cos (Real.pi / 2 * p) ^ 2) p :=
    hcos.inv (cos_pi_div_two_mul_ne_zero hp)
  refine hinv.congr_deriv ?_
  rw [secantPenaltyDeriv_eq_sin_div_cos_sq]
  ring

/-- Continuity of `PaperLib.Optimization.secantPenalty` on `(-1, 1)`. -/
@[fun_prop]
theorem continuousOn_secantPenalty : ContinuousOn secantPenalty (Set.Ioo (-1 : ℝ) 1) :=
  fun _ hp ↦ (hasDerivAt_secantPenalty hp).continuousAt.continuousWithinAt

/-- Infinite smoothness (`ContDiffOn ℝ n`) of `PaperLib.Optimization.secantPenalty` on
`(-1, 1)`. -/
@[fun_prop]
theorem contDiffOn_secantPenalty {n : WithTop ℕ∞} :
    ContDiffOn ℝ n secantPenalty (Set.Ioo (-1 : ℝ) 1) := by
  have hcos : ContDiff ℝ n (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact hcos.contDiffOn.inv (fun p hp ↦ cos_pi_div_two_mul_ne_zero hp)

private lemma hasDerivAt_secantPenaltyDeriv_aux {c s : ℝ} (hc : c ≠ 0) (hs : s ^ 2 + c ^ 2 = 1) :
    Real.pi / 2 * ((1 / c ^ 2 * (Real.pi / 2) * c - s / c * (-s * (Real.pi / 2))) / c ^ 2) =
      (Real.pi / 2) ^ 2 * c⁻¹ * (2 * c⁻¹ ^ 2 - 1) := by
  field_simp [hc]
  linear_combination hs

/-- Second derivative of `PaperLib.Optimization.secantPenalty` (derivative of
`PaperLib.Optimization.secantPenaltyDeriv`) at any `p ∈ (-1, 1)`. -/
theorem hasDerivAt_secantPenaltyDeriv {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt secantPenaltyDeriv (secantPenaltySecondDeriv p) p := by
  have hcne : Real.cos (Real.pi / 2 * p) ≠ 0 := cos_pi_div_two_mul_ne_zero hp
  have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (Real.pi / 2 * t))
      (1 / Real.cos (Real.pi / 2 * p) ^ 2 * (Real.pi / 2)) p :=
    (Real.hasDerivAt_tan hcne).comp p (hasDerivAt_pi_div_two_mul p)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t))
      (-Real.sin (Real.pi / 2 * p) * (Real.pi / 2)) p :=
    (Real.hasDerivAt_cos (Real.pi / 2 * p)).comp p (hasDerivAt_pi_div_two_mul p)
  have hdiv : HasDerivAt secantPenaltyDeriv
      (Real.pi / 2 *
        ((1 / Real.cos (Real.pi / 2 * p) ^ 2 * (Real.pi / 2) * Real.cos (Real.pi / 2 * p) -
            Real.tan (Real.pi / 2 * p) * (-Real.sin (Real.pi / 2 * p) * (Real.pi / 2))) /
          Real.cos (Real.pi / 2 * p) ^ 2)) p :=
    (htan.div hcos hcne).const_mul (Real.pi / 2)
  refine hdiv.congr_deriv ?_
  rw [secantPenaltySecondDeriv_def, secantPenalty_def, Real.tan_eq_sin_div_cos]
  exact hasDerivAt_secantPenaltyDeriv_aux hcne (Real.sin_sq_add_cos_sq _)

/-- Strict positivity of `PaperLib.Optimization.secantPenaltyDeriv` on `(0, 1)`. -/
theorem secantPenaltyDeriv_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < secantPenaltyDeriv p := by
  have hpIoo : p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hcos : 0 < Real.cos (Real.pi / 2 * p) := cos_pi_div_two_mul_pos hpIoo
  have hsin : 0 < Real.sin (Real.pi / 2 * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [hp.1])
      (by nlinarith [Real.pi_pos, hp.2])
  rw [secantPenaltyDeriv_eq_sin_div_cos_sq]
  exact mul_pos (by positivity) (div_pos hsin (sq_pos_of_pos hcos))

/-- Strict negativity of `PaperLib.Optimization.secantPenaltyDeriv` on `(-1, 0)`. -/
theorem secantPenaltyDeriv_neg_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 0) :
    secantPenaltyDeriv p < 0 := by
  have hneg : -p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hpos := secantPenaltyDeriv_pos hneg
  rw [secantPenaltyDeriv_neg] at hpos
  linarith

/-- Strict positivity of `PaperLib.Optimization.secantPenaltySecondDeriv` on `(-1, 1)`. -/
theorem secantPenaltySecondDeriv_pos {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < secantPenaltySecondDeriv p := by
  have h1 : 1 ≤ secantPenalty p := one_le_secantPenalty hp
  have h2 : 1 ≤ secantPenalty p ^ 2 := by nlinarith
  have hpos : 0 < secantPenalty p := secantPenalty_pos hp
  rw [secantPenaltySecondDeriv_def]
  exact mul_pos (mul_pos (sq_pos_of_pos (by positivity)) hpos) (by linarith)

/-- Strict monotonicity of `PaperLib.Optimization.secantPenalty` on `[0, 1)`. -/
theorem strictMonoOn_secantPenalty : StrictMonoOn secantPenalty (Set.Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := secantPenaltyDeriv)
    (convex_Ico (0 : ℝ) 1) ?_ ?_ ?_
  · exact continuousOn_secantPenalty.mono fun p hp ↦ ⟨by linarith [hp.1], hp.2⟩
  · intro p hp
    rw [interior_Ico] at hp
    exact (hasDerivAt_secantPenalty ⟨by linarith [hp.1], hp.2⟩).hasDerivWithinAt
  · intro p hp
    rw [interior_Ico] at hp
    exact secantPenaltyDeriv_pos hp

/-- Strict antitonicity of `PaperLib.Optimization.secantPenalty` on `(-1, 0]`. -/
theorem strictAntiOn_secantPenalty : StrictAntiOn secantPenalty (Set.Ioc (-1 : ℝ) 0) := by
  intro a ha b hb hab
  have ha' : -a ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : -b ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [← secantPenalty_neg a, ← secantPenalty_neg b]
  exact strictMonoOn_secantPenalty hb' ha' (neg_lt_neg hab)

/-- Strict lower bound `1 < PaperLib.Optimization.secantPenalty p` for nonzero
`p ∈ (-1, 1)`. -/
theorem one_lt_secantPenalty {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) (hp0 : p ≠ 0) :
    1 < secantPenalty p := by
  rcases lt_or_gt_of_ne hp0 with hlt | hgt
  · have hmem : p ∈ Set.Ioc (-1 : ℝ) 0 := ⟨hp.1, hlt.le⟩
    simpa only [secantPenalty_zero] using
      strictAntiOn_secantPenalty hmem (right_mem_Ioc.mpr (by norm_num)) hlt
  · have hmem : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hgt.le, hp.2⟩
    simpa only [secantPenalty_zero] using
      strictMonoOn_secantPenalty (left_mem_Ico.mpr zero_lt_one) hmem hgt

/-- Exact equality characterization: for `p ∈ (-1, 1)`, `secantPenalty p = 1 ↔ p = 0`. -/
theorem secantPenalty_eq_one_iff {p : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1) :
    secantPenalty p = 1 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ secantPenalty_zero⟩
  by_contra hp0
  exact (one_lt_secantPenalty hp hp0).ne' h

/-- Strict convexity of `PaperLib.Optimization.secantPenalty` on `(-1, 1)`. -/
theorem strictConvexOn_secantPenalty :
    StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) secantPenalty := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo (-1 : ℝ) 1) continuousOn_secantPenalty ?_
  intro p hp
  have heq : deriv secantPenalty =ᶠ[𝓝 p] secantPenaltyDeriv :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp) fun q hq ↦
      (hasDerivAt_secantPenalty hq).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, heq.deriv_eq,
    (hasDerivAt_secantPenaltyDeriv hp).deriv]
  exact secantPenaltySecondDeriv_pos hp

/-- Boundary blow-up `PaperLib.Optimization.secantPenalty p → +∞` as `p → 1⁻`. -/
theorem tendsto_secantPenalty_nhdsLT_one :
    Filter.Tendsto secantPenalty (𝓝[<] (1 : ℝ)) Filter.atTop := by
  have hmul : Filter.Tendsto (fun p : ℝ ↦ Real.pi / 2 * p) (𝓝[<] 1) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun p : ℝ ↦ Real.pi / 2 * p) := continuous_const.mul continuous_id
      simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      change p < 1 at hp
      change Real.pi / 2 * p < Real.pi / 2
      nlinarith [Real.pi_pos]
  exact (Real.tendsto_cos_pi_div_two.comp hmul).inv_tendsto_nhdsGT_zero

/-- Boundary blow-up `PaperLib.Optimization.secantPenalty p → +∞` as `p → (-1)⁺`. -/
theorem tendsto_secantPenalty_nhdsGT_neg_one :
    Filter.Tendsto secantPenalty (𝓝[>] (-1 : ℝ)) Filter.atTop := by
  have hneg : Filter.Tendsto (fun p : ℝ ↦ -p) (𝓝[>] (-1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      change (-1 : ℝ) < p at hp
      change -p < 1
      linarith
  have h := tendsto_secantPenalty_nhdsLT_one.comp hneg
  simpa only [Function.comp_def, secantPenalty_neg] using h

/-- For every fixed `p : ℝ`, `ρ * PaperLib.Optimization.secantPenalty p → 0` as `ρ → 0`. -/
theorem tendsto_mul_secantPenalty_zero (p : ℝ) :
    Filter.Tendsto (fun ρ : ℝ ↦ ρ * secantPenalty p) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * secantPenalty p) := continuous_id.mul continuous_const
  simpa using hcont.tendsto (0 : ℝ)

end SecantPenaltyCalculus

/-! ### A posteriori SOPIC multiplier estimate -/

section ApproxSopicMultiplier

/-- A posteriori multiplier estimate `~η(ρ, S, P) = -ρ * Φ_sec(P) / S` associated with a secant
interior penalty weight `ρ`, constraint residual `S`, and normalized constraint level `P`. -/
noncomputable def approxSopicMultiplier (ρ S P : ℝ) : ℝ :=
  -ρ * secantPenalty P / S

/-- Definitional unfolding of `PaperLib.Optimization.approxSopicMultiplier`. -/
theorem approxSopicMultiplier_def (ρ S P : ℝ) :
    approxSopicMultiplier ρ S P = -ρ * secantPenalty P / S := by rfl

/-- Zero penalty weight yields zero multiplier estimate. -/
@[simp, grind =]
theorem approxSopicMultiplier_zero_left (S P : ℝ) :
    approxSopicMultiplier 0 S P = 0 := by
  simp [approxSopicMultiplier_def]

/-- Even symmetry in the normalized level `P`. -/
@[simp, grind =]
theorem approxSopicMultiplier_neg_right (ρ S P : ℝ) :
    approxSopicMultiplier ρ S (-P) = approxSopicMultiplier ρ S P := by
  simp [approxSopicMultiplier_def]

/-- Strict positivity of `PaperLib.Optimization.approxSopicMultiplier` for `0 < ρ`, `S < 0`, and
`P ∈ (-1, 1)`. -/
theorem approxSopicMultiplier_pos {ρ S P : ℝ} (hρ : 0 < ρ) (hS : S < 0)
    (hP : P ∈ Set.Ioo (-1 : ℝ) 1) : 0 < approxSopicMultiplier ρ S P := by
  rw [approxSopicMultiplier_def]
  have hnum : 0 < ρ * secantPenalty P := mul_pos hρ (secantPenalty_pos hP)
  have hden : 0 < -S := neg_pos.mpr hS
  have heq : -ρ * secantPenalty P / S = ρ * secantPenalty P / (-S) := by
    rw [neg_mul, neg_div, ← div_neg]
  rw [heq]
  exact div_pos hnum hden

/-- For any fixed nonzero residual `S ≠ 0` and level `P : ℝ`,
`PaperLib.Optimization.approxSopicMultiplier ρ S P → 0` as `ρ → 0`. -/
theorem tendsto_approxSopicMultiplier_zero_of_ne_zero {S : ℝ} (hS : S ≠ 0) (P : ℝ) :
    Filter.Tendsto (fun ρ : ℝ ↦ approxSopicMultiplier ρ S P) (𝓝 0) (𝓝 0) := by
  have hnum : Filter.Tendsto (fun ρ : ℝ ↦ -ρ * secantPenalty P) (𝓝 0) (𝓝 0) := by
    simpa [neg_mul] using (tendsto_mul_secantPenalty_zero P).neg
  have hdiv : Filter.Tendsto (fun ρ : ℝ ↦ -ρ * secantPenalty P / S) (𝓝 0) (𝓝 (0 / S)) :=
    hnum.div tendsto_const_nhds hS
  simpa [approxSopicMultiplier_def] using hdiv

/-- For any fixed strict interior residual `S < 0` and level `P : ℝ`,
`PaperLib.Optimization.approxSopicMultiplier ρ S P → 0` as `ρ → 0`. -/
theorem tendsto_approxSopicMultiplier_zero {S : ℝ} (hS : S < 0) (P : ℝ) :
    Filter.Tendsto (fun ρ : ℝ ↦ approxSopicMultiplier ρ S P) (𝓝 0) (𝓝 0) :=
  tendsto_approxSopicMultiplier_zero_of_ne_zero hS.ne P

end ApproxSopicMultiplier

/-! ### Active-boundary multiplier asymptotic equivalence -/

section MultiplierAsymptotics

private lemma approxSopicMultiplier_div_deriv_factor {ρ S p p' : ℝ}
    (hρ : ρ ≠ 0) (hS : S ≠ 0) (hp : p ∈ Set.Ioo (-1 : ℝ) 1) (hp' : p' ≠ 0) :
    approxSopicMultiplier ρ S p / (ρ * secantPenaltyDeriv p * p') =
      (Real.sin (Real.pi / 2 * (1 - p)) / (Real.pi / 2 * (1 - p))) *
        ((1 - p) / (-S * p')) * (Real.sin (Real.pi / 2 * p))⁻¹ := by
  have hcos : Real.cos (Real.pi / 2 * p) ≠ 0 := cos_pi_div_two_mul_ne_zero hp
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have htrig : Real.cos (Real.pi / 2 * p) = Real.sin (Real.pi / 2 * (1 - p)) := by
    rw [mul_sub, mul_one, Real.sin_pi_div_two_sub]
  rw [approxSopicMultiplier_def, secantPenalty_def, secantPenaltyDeriv_eq_sin_div_cos_sq]
  rw [← htrig]
  field_simp [hρ, hS, hp', hcos, h1p, Real.pi_ne_zero]

/-- **Active-boundary asymptotic equivalence (slope-limit form).** If `0 < c`, `0 < ρ`,
`P S ∈ (-1, 1)` eventually as `S → 0⁻`, `(1 - P S) / (-S) → c⁻¹`, and `P' S → c⁻¹`, then
`approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S) → 1` as `S → 0⁻`. -/
theorem tendsto_approxSopicMultiplier_div_deriv_of_tendsto_slope
    {P P' : ℝ → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hP_mem : ∀ᶠ S in 𝓝[<] 0, P S ∈ Set.Ioo (-1 : ℝ) 1)
    (hslope : Filter.Tendsto (fun S ↦ (1 - P S) / (-S)) (𝓝[<] 0) (𝓝 c⁻¹))
    (hP' : Filter.Tendsto P' (𝓝[<] 0) (𝓝 c⁻¹)) :
    Filter.Tendsto
      (fun S ↦ approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S))
      (𝓝[<] 0) (𝓝 1) := by
  have hnegS : Filter.Tendsto (fun S : ℝ ↦ -S) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1subP_zero : Filter.Tendsto (fun S ↦ 1 - P S) (𝓝[<] 0) (𝓝 0) := by
    have hmul : Filter.Tendsto (fun S ↦ ((1 - P S) / (-S)) * (-S)) (𝓝[<] 0) (𝓝 (c⁻¹ * 0)) :=
      hslope.mul hnegS
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with S hS
    change S < 0 at hS
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr hS.ne)
  have hP_one : Filter.Tendsto P (𝓝[<] 0) (𝓝 1) := by
    have hsub : Filter.Tendsto (fun S ↦ 1 - (1 - P S)) (𝓝[<] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1subP_zero
    simpa only [sub_zero, sub_sub_cancel] using hsub
  have harg_nhdsNE :
      Filter.Tendsto (fun S ↦ Real.pi / 2 * (1 - P S)) (𝓝[<] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds.mul h1subP_zero)
    · filter_upwards [hP_mem] with S hS
      change Real.pi / 2 * (1 - P S) ≠ 0
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hS.2.ne')
  have hfac1 :
      Filter.Tendsto
        (fun S ↦ Real.sin (Real.pi / 2 * (1 - P S)) / (Real.pi / 2 * (1 - P S)))
        (𝓝[<] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp harg_nhdsNE
  have hfac2 :
      Filter.Tendsto (fun S ↦ (1 - P S) / (-S * P' S)) (𝓝[<] 0) (𝓝 1) := by
    have hc_inv_ne : c⁻¹ ≠ 0 := (inv_pos.mpr hc).ne'
    have hdiv := hslope.div hP' hc_inv_ne
    rw [div_self hc_inv_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with S
    rw [Pi.div_apply, div_div]
  have hsin_one :
      Filter.Tendsto (fun S ↦ Real.sin (Real.pi / 2 * P S)) (𝓝[<] 0) (𝓝 1) := by
    have hsin_arg : Filter.Tendsto (fun S ↦ Real.pi / 2 * P S) (𝓝[<] 0) (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds.mul hP_one)
    simpa [Function.comp_def, Real.sin_pi_div_two] using
      (Real.continuous_sin.tendsto (Real.pi / 2)).comp hsin_arg
  have hfac3 :
      Filter.Tendsto (fun S ↦ (Real.sin (Real.pi / 2 * P S))⁻¹) (𝓝[<] 0) (𝓝 1) := by
    simpa using hsin_one.inv₀ one_ne_zero
  have hprod :
      Filter.Tendsto
        (fun S ↦
          (Real.sin (Real.pi / 2 * (1 - P S)) / (Real.pi / 2 * (1 - P S))) *
            ((1 - P S) / (-S * P' S)) * (Real.sin (Real.pi / 2 * P S))⁻¹)
        (𝓝[<] 0) (𝓝 1) := by
    simpa only [mul_one] using (hfac1.mul hfac2).mul hfac3
  refine hprod.congr' ?_
  have hevP' : ∀ᶠ S in 𝓝[<] 0, P' S ≠ 0 := hP'.eventually_ne (inv_pos.mpr hc).ne'
  filter_upwards [self_mem_nhdsWithin, hP_mem, hevP'] with S hS hPS hP'S
  change S < 0 at hS
  exact (approxSopicMultiplier_div_deriv_factor hρ.ne' hS.ne hPS hP'S).symm

/-- **Active-boundary asymptotic equivalence.** If `0 < c`, `0 < ρ`, `P 0 = 1`,
`P S ∈ (-1, 1)` eventually as `S → 0⁻`, `HasDerivWithinAt P c⁻¹ (Set.Iic 0) 0`, and
`P' S → c⁻¹` as `S → 0⁻`, then
`approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S) → 1` as `S → 0⁻`. -/
theorem tendsto_approxSopicMultiplier_div_deriv_nhdsLT_zero
    {P P' : ℝ → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hP0 : P 0 = 1)
    (hP_mem : ∀ᶠ S in 𝓝[<] 0, P S ∈ Set.Ioo (-1 : ℝ) 1)
    (hP_deriv0 : HasDerivWithinAt P c⁻¹ (Set.Iic 0) 0)
    (hP' : Filter.Tendsto P' (𝓝[<] 0) (𝓝 c⁻¹)) :
    Filter.Tendsto
      (fun S ↦ approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S))
      (𝓝[<] 0) (𝓝 1) := by
  have hslope0 : Filter.Tendsto (slope P 0) (𝓝[Set.Iic (0 : ℝ) \ {0}] 0) (𝓝 c⁻¹) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hP_deriv0
  have hIic : Set.Iic (0 : ℝ) \ {0} = Set.Iio 0 := by
    ext S
    simp [lt_iff_le_and_ne]
  rw [hIic] at hslope0
  have hslope : Filter.Tendsto (fun S ↦ (1 - P S) / (-S)) (𝓝[<] 0) (𝓝 c⁻¹) := by
    refine hslope0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with S hS
    change S < 0 at hS
    rw [slope_def_field, hP0, sub_zero]
    ring
  exact tendsto_approxSopicMultiplier_div_deriv_of_tendsto_slope hc hρ hP_mem hslope hP'

/-- **Active-boundary asymptotic equivalence (Mean Value Theorem form).** If `P` is
left-continuous at `0` with `P 0 = 1`, `P S ∈ (-1, 1)` and `HasDerivAt P (P' S) S` eventually
as `S → 0⁻`, and `P' S → c⁻¹` with `0 < c`, then the boundary ratio tends to `1` as `S → 0⁻`. -/
theorem tendsto_approxSopicMultiplier_div_deriv_of_hasDerivAt_nhdsLT_zero
    {P P' : ℝ → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hP0 : P 0 = 1)
    (hP_cont0 : ContinuousWithinAt P (Set.Iic 0) 0)
    (hP_deriv : ∀ᶠ S in 𝓝[<] 0, P S ∈ Set.Ioo (-1 : ℝ) 1 ∧ HasDerivAt P (P' S) S)
    (hP' : Filter.Tendsto P' (𝓝[<] 0) (𝓝 c⁻¹)) :
    Filter.Tendsto
      (fun S ↦ approxSopicMultiplier ρ S (P S) / (ρ * secantPenaltyDeriv (P S) * P' S))
      (𝓝[<] 0) (𝓝 1) := by
  have hP_mem : ∀ᶠ S in 𝓝[<] 0, P S ∈ Set.Ioo (-1 : ℝ) 1 := hP_deriv.mono fun _ h ↦ h.1
  have hP_hasDeriv : ∀ᶠ S in 𝓝[<] 0, HasDerivAt P (P' S) S := hP_deriv.mono fun _ h ↦ h.2
  obtain ⟨δ, hδ_pos, hδ_deriv⟩ :=
    (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mp hP_hasDeriv
  have hslope : Filter.Tendsto (fun S ↦ (1 - P S) / (-S)) (𝓝[<] 0) (𝓝 c⁻¹) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη_pos, hη_bound⟩ :=
      (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mp
        (Metric.tendsto_nhds.mp hP' ε hε)
    have hmin_pos : 0 < min δ η := lt_min hδ_pos hη_pos
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hmin_pos)] with S hS
    have hS_lt : S < 0 := hS.2
    have hIoo_deriv : ∀ x ∈ Set.Ioo S 0, HasDerivAt P (P' x) x := by
      intro x hx
      have hx_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hx.2]
        linarith [hS.1, hx.1, min_le_left δ η]
      exact hδ_deriv hx_dist hx.2
    have hIcc_cont : ContinuousOn P (Set.Icc S 0) := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact hP_cont0.mono fun y hy ↦ hy.2
      · have hx_dist : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hx_lt]
          linarith [hS.1, hx.1, min_le_left δ η]
        exact (hδ_deriv hx_dist hx_lt).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope P P' hS_lt hIcc_cont hIoo_deriv
    have hslope_eq : (1 - P S) / (-S) = P' ξ := by
      rw [hξ_eq, hP0, zero_sub]
    rw [hslope_eq]
    have hξ_dist : dist ξ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hξ_mem.2]
      linarith [hS.1, hξ_mem.1, min_le_right δ η]
    exact hη_bound hξ_dist hξ_mem.2
  exact tendsto_approxSopicMultiplier_div_deriv_of_tendsto_slope hc hρ hP_mem hslope hP'

/-- Active-boundary asymptotic equivalence for linear normalized SOPIC constraints
`P S = 1 + S / c` (`0 < c`, covering box/symmetric angular-rate and pitch-angle bounds). -/
theorem tendsto_approxSopicMultiplier_div_deriv_linear {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    Filter.Tendsto
      (fun S : ℝ ↦
        approxSopicMultiplier ρ S (1 + S / c) / (ρ * secantPenaltyDeriv (1 + S / c) * c⁻¹))
      (𝓝[<] 0) (𝓝 1) := by
  have hP0 : (1 : ℝ) + 0 / c = 1 := by simp
  have hP_mem : ∀ᶠ S in 𝓝[<] 0, 1 + S / c ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (-2 * c : ℝ) < 0 by linarith)] with S hS
    refine ⟨?_, ?_⟩
    · have : -2 < S / c := (lt_div_iff₀ hc).mpr (by linarith [hS.1])
      linarith
    · have : S / c < 0 := div_neg_of_neg_of_pos hS.2 hc
      linarith
  have hP_deriv0 : HasDerivWithinAt (fun S : ℝ ↦ 1 + S / c) c⁻¹ (Set.Iic 0) 0 := by
    have hd : HasDerivAt (fun S : ℝ ↦ 1 + S / c) (1 / c) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const c).const_add 1
    rw [one_div] at hd
    exact hd.hasDerivWithinAt
  exact tendsto_approxSopicMultiplier_div_deriv_nhdsLT_zero hc hρ hP0 hP_mem hP_deriv0
    tendsto_const_nhds

/-- On `S < 0` with `0 < c`, the rational glideslope normalization `c / (c - S)` lies in
`(-1, 1)`. -/
theorem c_div_sub_mem_Ioo {c S : ℝ} (hc : 0 < c) (hS : S < 0) :
    c / (c - S) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < c - S := by linarith
  have hpos : 0 < c / (c - S) := div_pos hc hden
  have hlt1 : c / (c - S) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨by linarith, hlt1⟩

/-- Active-boundary asymptotic equivalence for rational glideslope SOPIC constraints
`P S = c / (c - S)` (`0 < c`, where `c = γ_min` and `S = γ_min - γ < 0`), with derivative
`P' S = c / (c - S) ^ 2`. -/
theorem tendsto_approxSopicMultiplier_div_deriv_inv {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    Filter.Tendsto
      (fun S : ℝ ↦
        approxSopicMultiplier ρ S (c / (c - S)) /
          (ρ * secantPenaltyDeriv (c / (c - S)) * (c / (c - S) ^ 2)))
      (𝓝[<] 0) (𝓝 1) := by
  have hP0 : c / (c - 0) = 1 := by simp [hc.ne']
  have hP_mem : ∀ᶠ S in 𝓝[<] 0, c / (c - S) ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with S hS
    exact c_div_sub_mem_Ioo hc hS
  have hP_deriv0 : HasDerivWithinAt (fun S : ℝ ↦ c / (c - S)) c⁻¹ (Set.Iic 0) 0 := by
    have hsub : HasDerivAt (fun S : ℝ ↦ c - S) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub c
    have hinv : HasDerivAt (fun S : ℝ ↦ (c - S)⁻¹) (-(-1) / (c - 0) ^ 2) 0 :=
      hsub.inv (by simp [hc.ne'])
    have hmul : HasDerivAt (fun S : ℝ ↦ c / (c - S)) (c * (-(-1) / (c - 0) ^ 2)) 0 := by
      simpa only [div_eq_mul_inv] using hinv.const_mul c
    refine (hmul.congr_deriv ?_).hasDerivWithinAt
    rw [sub_zero]
    field_simp [hc.ne']
  have hP' : Filter.Tendsto (fun S : ℝ ↦ c / (c - S) ^ 2) (𝓝[<] 0) (𝓝 c⁻¹) := by
    have hcont : ContinuousAt (fun S : ℝ ↦ c / (c - S) ^ 2) 0 := by
      refine continuousAt_const.div ?_ (by simp [hc.ne'])
      exact ((continuous_const.sub continuous_id).pow 2).continuousAt
    have h0 : c / (c - (0 : ℝ)) ^ 2 = c⁻¹ := by
      rw [sub_zero]
      field_simp [hc.ne']
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_approxSopicMultiplier_div_deriv_nhdsLT_zero hc hρ hP0 hP_mem hP_deriv0 hP'

end MultiplierAsymptotics

/-! ### Concrete and sharpness witnesses -/

section Witnesses

/-- Concrete value `PaperLib.Optimization.secantPenalty (1 / 2) = √2`. -/
theorem secantPenalty_half : secantPenalty (1 / 2) = √2 := by
  rw [secantPenalty_def]
  have harg : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four]
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hne : √2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

/-- Concrete first derivative value
`PaperLib.Optimization.secantPenaltyDeriv (1 / 2) = π / 2 * √2`. -/
theorem secantPenaltyDeriv_half : secantPenaltyDeriv (1 / 2) = Real.pi / 2 * √2 := by
  rw [secantPenaltyDeriv_def]
  have harg : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
  rw [harg, Real.tan_pi_div_four, Real.cos_pi_div_four]
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hne : √2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

/-- Concrete second derivative value
`PaperLib.Optimization.secantPenaltySecondDeriv (1 / 2) = (π / 2) ^ 2 * (3 * √2)`. -/
theorem secantPenaltySecondDeriv_half :
    secantPenaltySecondDeriv (1 / 2) = (Real.pi / 2) ^ 2 * (3 * √2) := by
  rw [secantPenaltySecondDeriv_def, secantPenalty_half]
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hsq]
  ring

/-- Concrete multiplier witness at `(S, P) = (-1 / 2, 1 / 2)`:
`approxSopicMultiplier ρ (-1 / 2) (1 / 2) = 2 * √2 * ρ > 0` for `0 < ρ`. -/
private theorem approxSopicMultiplier_half_witness {ρ : ℝ} (hρ : 0 < ρ) :
    approxSopicMultiplier ρ (-1 / 2) (1 / 2) = 2 * √2 * ρ ∧
      0 < approxSopicMultiplier ρ (-1 / 2) (1 / 2) := by
  have heq : approxSopicMultiplier ρ (-1 / 2) (1 / 2) = 2 * √2 * ρ := by
    rw [approxSopicMultiplier_def, secantPenalty_half]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

/-- Outside `[-1, 1]`, `PaperLib.Optimization.secantPenalty 2 = -1 < 0`. -/
theorem secantPenalty_two : secantPenalty 2 = -1 := by
  rw [secantPenalty_def]
  have harg : Real.pi / 2 * (2 : ℝ) = Real.pi := by ring
  rw [harg, Real.cos_pi]
  norm_num

/-- Sharpness of `S < 0` in `approxSopicMultiplier_pos`: at `S = 1 > 0`,
`approxSopicMultiplier 1 1 (1 / 2) = -√2 < 0`. -/
theorem approxSopicMultiplier_nonneg_residual_neg :
    approxSopicMultiplier 1 1 (1 / 2) = -√2 ∧
      approxSopicMultiplier 1 1 (1 / 2) < 0 := by
  have heq : approxSopicMultiplier 1 1 (1 / 2) = -√2 := by
    rw [approxSopicMultiplier_def, secantPenalty_half]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Sharpness of `[0, 1)` for `strictMonoOn_secantPenalty`:
`secantPenalty 0 < secantPenalty (-1 / 2)` despite `-1 / 2 < 0`. -/
theorem secantPenalty_zero_lt_neg_half : secantPenalty 0 < secantPenalty (-1 / 2) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, secantPenalty_zero, secantPenalty_neg,
    secantPenalty_half]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg 2]

end Witnesses

end PaperLib.Optimization
