module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Radial Smooth Cutoff Functions

Reusable smooth compactly supported radial cutoff functions on `EuclideanSpace ℝ (Fin d)` built
from `Real.smoothTransition` via a squared transition profile evaluated at the regularized
logarithmic radius `(1 / 2) * Real.log (1 + ‖x‖ ^ 2)`.

These cutoffs satisfy the sharp quadratic-gradient bound
`|∇φ_n(x)|^2 ≤ φ_n(x) / (‖x‖^2 + 1)` and a uniform `n`-independent Hessian decay bound
`|D^2 φ_n(x)| ≤ C / (‖x‖^2 + 1)`, together with uniform product-rule gradient and Hessian bounds
for cut-off initial data `v₀ * φ_n`.

## Main declarations

- `PorousMedium.logRadialWidth`: transition width `L = 4 * sup |H'| + 1` built from
  `Real.smoothTransition`.
- `PorousMedium.logRadialProfile`: 1D squared transition profile `ψ_R(u) = H((R + L - u) / L)^2`,
  with smoothness, support regions, `(ψ_R')^2 ≤ ψ_R`, and `R`-independent `C^1`/`C^2` bounds.
- `PorousMedium.logRadialCutoff`, `PorousMedium.logRadialOuterRadius`,
  `PorousMedium.logRadialAnnulusWidth`: `d`-dimensional logarithmic radial cutoff `φ_n` on
  `EuclideanSpace ℝ (Fin d)` with exact first and second Fréchet derivatives, gradient bounds
  `PorousMedium.sum_fderiv_logRadialCutoff_sq_le` and
  `PorousMedium.norm_fderiv_logRadialCutoff_sq_le`, uniform Hessian bounds
  `PorousMedium.exists_hessian_logRadialCutoff_bound` and
  `PorousMedium.exists_abs_hessian_logRadialCutoff_bound`, and the packaged sequence theorem
  `PorousMedium.exists_logRadialCutoff_seq`.
- `PorousMedium.exists_grad_sq_mul_logRadialCutoff_le`,
  `PorousMedium.exists_hessian_sq_mul_logRadialCutoff_le`: uniform product-rule gradient and
  Hessian bounds for `v₀ * logRadialCutoff d n`.
- `PorousMedium.logRadialCutoff_finTwo_witness`,
  `PorousMedium.quadratic_satisfies_cutoff_bounds`: nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PorousMedium

/-! ### 1. Smooth Transition Derivative Bounds and 1D Squared Profile -/

section SmoothTransitionProfile

private lemma deriv_smoothTransition_eq_zero_of_lt_zero {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have hEq : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hs] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  rw [hEq.deriv_eq, deriv_const]

private lemma deriv_smoothTransition_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have hEq : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  rw [hEq.deriv_eq, deriv_const]

private lemma deriv_deriv_smoothTransition_eq_zero_of_lt_zero {s : ℝ} (hs : s < 0) :
    deriv (deriv Real.smoothTransition) s = 0 := by
  have hEq : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hs] with t ht
    exact deriv_smoothTransition_eq_zero_of_lt_zero ht
  rw [hEq.deriv_eq, deriv_const]

private lemma deriv_deriv_smoothTransition_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv (deriv Real.smoothTransition) s = 0 := by
  have hEq : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact deriv_smoothTransition_eq_zero_of_one_lt ht
  rw [hEq.deriv_eq, deriv_const]

private lemma contDiff_deriv_smoothTransition :
    ContDiff ℝ ∞ (deriv Real.smoothTransition) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_infty.mpr fun n ↦
    (contDiff_succ_iff_deriv.mp (contDiff_infty.mp h (n + 1))).2.2

private lemma continuous_deriv_smoothTransition :
    Continuous (deriv Real.smoothTransition) :=
  contDiff_deriv_smoothTransition.continuous

private lemma continuous_deriv_deriv_smoothTransition :
    Continuous (deriv (deriv Real.smoothTransition)) := by
  have h1 : ContDiff ℝ (((0 : ℕ) : WithTop ℕ∞) + 1) (deriv Real.smoothTransition) :=
    contDiff_infty.mp contDiff_deriv_smoothTransition 1
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous

private lemma bddAbove_range_abs_of_zero_outside_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hlo : ∀ s < 0, f s = 0) (hhi : ∀ s, 1 < s → f s = 0) :
    BddAbove (Set.range fun s ↦ |f s|) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hf.abs.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases hs0 : s < 0
  · simp [hlo s hs0]
  · by_cases hs1 : 1 < s
    · simp [hhi s hs1]
    · have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hs0, not_lt.mp hs1⟩
      exact le_trans (hM ⟨s, hs, rfl⟩) (le_max_left M 0)

private theorem bddAbove_range_abs_deriv_smoothTransition :
    BddAbove (Set.range fun s ↦ |deriv Real.smoothTransition s|) :=
  bddAbove_range_abs_of_zero_outside_Icc continuous_deriv_smoothTransition
    (fun _ hs ↦ deriv_smoothTransition_eq_zero_of_lt_zero hs)
    (fun _ hs ↦ deriv_smoothTransition_eq_zero_of_one_lt hs)

private theorem bddAbove_range_abs_deriv_deriv_smoothTransition :
    BddAbove (Set.range fun s ↦ |deriv (deriv Real.smoothTransition) s|) :=
  bddAbove_range_abs_of_zero_outside_Icc continuous_deriv_deriv_smoothTransition
    (fun _ hs ↦ deriv_deriv_smoothTransition_eq_zero_of_lt_zero hs)
    (fun _ hs ↦ deriv_deriv_smoothTransition_eq_zero_of_one_lt hs)

/-- Transition width `L = 4 * sup_{s ∈ ℝ} |H'(s)| + 1` in logarithmic radial coordinates,
chosen so that the squared profile satisfies `(ψ_R')^2 ≤ ψ_R`. -/
def logRadialWidth : ℝ :=
  4 * sSup (Set.range fun s ↦ |deriv Real.smoothTransition s|) + 1

theorem logRadialWidth_def :
    logRadialWidth = 4 * sSup (Set.range fun s ↦ |deriv Real.smoothTransition s|) + 1 :=
  rfl

/-- The transition width `logRadialWidth` is at least `1`. -/
theorem one_le_logRadialWidth : 1 ≤ logRadialWidth := by
  have hnonneg : 0 ≤ sSup (Set.range fun s ↦ |deriv Real.smoothTransition s|) := by
    have hmem : |deriv Real.smoothTransition 0| ∈
        Set.range (fun s ↦ |deriv Real.smoothTransition s|) := ⟨0, rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup bddAbove_range_abs_deriv_smoothTransition hmem)
  rw [logRadialWidth_def]
  linarith

/-- The transition width `logRadialWidth` is strictly positive. -/
theorem logRadialWidth_pos : 0 < logRadialWidth :=
  lt_of_lt_of_le zero_lt_one one_le_logRadialWidth

/-- Pointwise derivative bound `|H'(s)| ≤ logRadialWidth / 4` for `Real.smoothTransition`. -/
theorem abs_deriv_smoothTransition_le (s : ℝ) :
    |deriv Real.smoothTransition s| ≤ logRadialWidth / 4 := by
  have hle : |deriv Real.smoothTransition s| ≤
      sSup (Set.range fun t ↦ |deriv Real.smoothTransition t|) :=
    le_csSup bddAbove_range_abs_deriv_smoothTransition ⟨s, rfl⟩
  rw [logRadialWidth_def]
  linarith

/-- One-dimensional squared transition profile
`ψ_R(u) = Real.smoothTransition ((R + L - u) / L) ^ 2` with transition interval `[R, R + L]`. -/
def logRadialProfile (R u : ℝ) : ℝ :=
  (Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth)) ^ 2

theorem logRadialProfile_def (R u : ℝ) :
    logRadialProfile R u =
      (Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth)) ^ 2 :=
  rfl

/-- For every threshold `R : ℝ`, `logRadialProfile R` is infinitely smooth. -/
theorem contDiff_logRadialProfile (R : ℝ) : ContDiff ℝ ∞ (logRadialProfile R) := by
  have hH : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have haff : ContDiff ℝ ∞ (fun u : ℝ ↦ (R + logRadialWidth - u) / logRadialWidth) :=
    (contDiff_const.sub contDiff_id).div_const logRadialWidth
  exact (hH.comp haff).pow 2

/-- `logRadialProfile R u = 1` for `u ≤ R`. -/
theorem logRadialProfile_eq_one_of_le {R u : ℝ} (h : u ≤ R) : logRadialProfile R u = 1 := by
  rw [logRadialProfile_def]
  have hge : 1 ≤ (R + logRadialWidth - u) / logRadialWidth := by
    rw [one_le_div logRadialWidth_pos]
    linarith
  rw [Real.smoothTransition.one_of_one_le hge, one_pow]

/-- `0 < logRadialProfile R u < 1` on the open transition interval `(R, R + logRadialWidth)`. -/
theorem logRadialProfile_mem_Ioo {R u : ℝ} (h1 : R < u) (h2 : u < R + logRadialWidth) :
    0 < logRadialProfile R u ∧ logRadialProfile R u < 1 := by
  rw [logRadialProfile_def]
  have hpos : 0 < (R + logRadialWidth - u) / logRadialWidth :=
    div_pos (by linarith) logRadialWidth_pos
  have hlt1 : (R + logRadialWidth - u) / logRadialWidth < 1 := by
    rw [div_lt_one logRadialWidth_pos]
    linarith
  have hHpos : 0 < Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) :=
    Real.smoothTransition.pos_of_pos hpos
  have hHlt1 : Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one hlt1
  refine ⟨sq_pos_of_pos hHpos, ?_⟩
  nlinarith

/-- `logRadialProfile R u = 0` for `R + logRadialWidth ≤ u`. -/
theorem logRadialProfile_eq_zero_of_le {R u : ℝ} (h : R + logRadialWidth ≤ u) :
    logRadialProfile R u = 0 := by
  rw [logRadialProfile_def]
  have hle : (R + logRadialWidth - u) / logRadialWidth ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) logRadialWidth_pos.le
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_pow two_ne_zero]

@[simp]
theorem logRadialProfile_self (R : ℝ) : logRadialProfile R R = 1 :=
  logRadialProfile_eq_one_of_le le_rfl

@[simp]
theorem logRadialProfile_add_width (R : ℝ) : logRadialProfile R (R + logRadialWidth) = 0 :=
  logRadialProfile_eq_zero_of_le le_rfl

/-- `logRadialProfile R u` is nonnegative everywhere. -/
theorem logRadialProfile_nonneg (R u : ℝ) : 0 ≤ logRadialProfile R u := by
  rw [logRadialProfile_def]
  exact sq_nonneg _

/-- `logRadialProfile R u` is bounded above by `1` everywhere. -/
theorem logRadialProfile_le_one (R u : ℝ) : logRadialProfile R u ≤ 1 := by
  rw [logRadialProfile_def]
  have h0 := Real.smoothTransition.nonneg ((R + logRadialWidth - u) / logRadialWidth)
  have h1 := Real.smoothTransition.le_one ((R + logRadialWidth - u) / logRadialWidth)
  nlinarith

private lemma hasDerivAt_logRadialArg (R u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (R + logRadialWidth - t) / logRadialWidth)
      (-(1 / logRadialWidth)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ R + logRadialWidth - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (R + logRadialWidth)
  simpa [neg_div] using h1.div_const logRadialWidth

/-- Exact first derivative of `logRadialProfile R` at `u`. -/
theorem hasDerivAt_logRadialProfile (R u : ℝ) :
    HasDerivAt (logRadialProfile R)
      (-(2 / logRadialWidth) *
        Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) *
        deriv Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth)) u := by
  set s := (R + logRadialWidth - u) / logRadialWidth
  have hHdiff : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have hcomp := HasDerivAt.comp u hHdiff (hasDerivAt_logRadialArg R u)
  have hsq := hcomp.pow 2
  convert hsq using 1
  · ext t
    rfl
  · simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [s]
    ring

/-- Formula for `deriv (logRadialProfile R) u`. -/
theorem deriv_logRadialProfile (R u : ℝ) :
    deriv (logRadialProfile R) u =
      -(2 / logRadialWidth) *
        Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) *
        deriv Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) :=
  (hasDerivAt_logRadialProfile R u).deriv

/-- Exact second derivative of `logRadialProfile R` at `u`. -/
theorem hasDerivAt_deriv_logRadialProfile (R u : ℝ) :
    HasDerivAt (deriv (logRadialProfile R))
      ((2 / logRadialWidth ^ 2) *
        ((deriv Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth)) ^ 2 +
          Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) *
            deriv (deriv Real.smoothTransition)
              ((R + logRadialWidth - u) / logRadialWidth))) u := by
  set s := (R + logRadialWidth - u) / logRadialWidth
  have harg := hasDerivAt_logRadialArg R u
  have hHdiff : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have hH'diff : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) s) s :=
    (contDiff_deriv_smoothTransition.differentiable (by simp) s).hasDerivAt
  have hH := HasDerivAt.comp u hHdiff harg
  have hH' := HasDerivAt.comp u hH'diff harg
  have hmul := (hH.const_mul (-(2 / logRadialWidth))).mul hH'
  have hfun : deriv (logRadialProfile R) =
      fun t : ℝ ↦ -(2 / logRadialWidth) *
        Real.smoothTransition ((R + logRadialWidth - t) / logRadialWidth) *
        deriv Real.smoothTransition ((R + logRadialWidth - t) / logRadialWidth) := by
    ext t
    exact deriv_logRadialProfile R t
  rw [hfun]
  convert hmul using 1
  · ext t
    simp only [Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    dsimp only [s]
    ring

/-- Formula for `deriv (deriv (logRadialProfile R)) u`. -/
theorem deriv_deriv_logRadialProfile (R u : ℝ) :
    deriv (deriv (logRadialProfile R)) u =
      (2 / logRadialWidth ^ 2) *
        ((deriv Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth)) ^ 2 +
          Real.smoothTransition ((R + logRadialWidth - u) / logRadialWidth) *
            deriv (deriv Real.smoothTransition) ((R + logRadialWidth - u) / logRadialWidth)) :=
  (hasDerivAt_deriv_logRadialProfile R u).deriv

/-- Sharp quadratic derivative bound `(ψ_R'(u))^2 ≤ ψ_R(u)` holding uniformly for all `R, u : ℝ`. -/
theorem deriv_logRadialProfile_sq_le (R u : ℝ) :
    (deriv (logRadialProfile R) u) ^ 2 ≤ logRadialProfile R u := by
  set s := (R + logRadialWidth - u) / logRadialWidth
  rw [deriv_logRadialProfile, logRadialProfile_def]
  have hL : 0 < logRadialWidth := logRadialWidth_pos
  have hH' : |deriv Real.smoothTransition s| ≤ logRadialWidth / 4 :=
    abs_deriv_smoothTransition_le s
  have hsq : (deriv Real.smoothTransition s) ^ 2 ≤ (logRadialWidth / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hH' 2
  have hcoeff : (2 / logRadialWidth) ^ 2 * (deriv Real.smoothTransition s) ^ 2 ≤ 1 := by
    have h1 : (2 / logRadialWidth) ^ 2 * (deriv Real.smoothTransition s) ^ 2 ≤
        (2 / logRadialWidth) ^ 2 * (logRadialWidth / 4) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have h2 : (2 / logRadialWidth) ^ 2 * (logRadialWidth / 4) ^ 2 = 1 / 4 := by
      field_simp [hL.ne']
      ring
    linarith
  have heq : (-(2 / logRadialWidth) * Real.smoothTransition s * deriv Real.smoothTransition s) ^ 2 =
      ((2 / logRadialWidth) ^ 2 * (deriv Real.smoothTransition s) ^ 2) *
        (Real.smoothTransition s) ^ 2 := by
    ring
  rw [heq]
  calc ((2 / logRadialWidth) ^ 2 * (deriv Real.smoothTransition s) ^ 2) *
        (Real.smoothTransition s) ^ 2
      ≤ 1 * (Real.smoothTransition s) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = (Real.smoothTransition s) ^ 2 := one_mul _

/-- Uniform `R`-independent bound `|ψ_R'(u)| ≤ 1 / 2`. -/
theorem abs_deriv_logRadialProfile_le (R u : ℝ) :
    |deriv (logRadialProfile R) u| ≤ 1 / 2 := by
  set s := (R + logRadialWidth - u) / logRadialWidth
  rw [deriv_logRadialProfile]
  have hL : 0 < logRadialWidth := logRadialWidth_pos
  have hH0 : 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg s
  have hH1 : Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one s
  have hH' : |deriv Real.smoothTransition s| ≤ logRadialWidth / 4 :=
    abs_deriv_smoothTransition_le s
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hL), abs_of_nonneg hH0]
  calc (2 / logRadialWidth) * Real.smoothTransition s * |deriv Real.smoothTransition s|
      ≤ (2 / logRadialWidth) * 1 * (logRadialWidth / 4) := by
        have h1 : (2 / logRadialWidth) * Real.smoothTransition s ≤ (2 / logRadialWidth) * 1 :=
          mul_le_mul_of_nonneg_left hH1 (div_nonneg (by norm_num) hL.le)
        exact mul_le_mul h1 hH' (abs_nonneg _) (by positivity)
    _ = 1 / 2 := by
        field_simp [hL.ne']
        ring

/-- Existence of a uniform `R`-independent bound on `|deriv (logRadialProfile R) u|`. -/
theorem exists_abs_deriv_logRadialProfile_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R u : ℝ, |deriv (logRadialProfile R) u| ≤ C :=
  ⟨1 / 2, by norm_num, abs_deriv_logRadialProfile_le⟩

/-- Existence of a uniform `R`-independent bound on `|deriv (deriv (logRadialProfile R)) u|`. -/
theorem exists_abs_deriv_deriv_logRadialProfile_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R u : ℝ, |deriv (deriv (logRadialProfile R)) u| ≤ C := by
  obtain ⟨M₂, hM₂⟩ := bddAbove_range_abs_deriv_deriv_smoothTransition
  set M₂' := max M₂ 0
  have hM₂'_nonneg : 0 ≤ M₂' := le_max_right M₂ 0
  have hL : 0 < logRadialWidth := logRadialWidth_pos
  refine ⟨(2 / logRadialWidth ^ 2) * ((logRadialWidth / 4) ^ 2 + M₂'), by positivity, fun R u ↦ ?_⟩
  set s := (R + logRadialWidth - u) / logRadialWidth
  rw [deriv_deriv_logRadialProfile, abs_mul, abs_of_pos (div_pos two_pos (sq_pos_of_pos hL))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hH' : (deriv Real.smoothTransition s) ^ 2 ≤ (logRadialWidth / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le s) 2
  have hH0 : 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg s
  have hH1 : Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one s
  have hH'' : |deriv (deriv Real.smoothTransition) s| ≤ M₂' :=
    le_trans (hM₂ ⟨s, rfl⟩) (le_max_left M₂ 0)
  calc |(deriv Real.smoothTransition s) ^ 2 +
          Real.smoothTransition s * deriv (deriv Real.smoothTransition) s|
      ≤ |(deriv Real.smoothTransition s) ^ 2| +
          |Real.smoothTransition s * deriv (deriv Real.smoothTransition) s| := abs_add_le _ _
    _ = (deriv Real.smoothTransition s) ^ 2 +
          Real.smoothTransition s * |deriv (deriv Real.smoothTransition) s| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg hH0]
    _ ≤ (logRadialWidth / 4) ^ 2 + 1 * M₂' := by
        gcongr
    _ = (logRadialWidth / 4) ^ 2 + M₂' := by ring

end SmoothTransitionProfile

/-! ### 2. `d`-Dimensional Logarithmic Radial Cutoff on `EuclideanSpace ℝ (Fin d)` -/

section LogRadialCutoff

/-- Logarithmic radial smooth cutoff `φ_n(x) = ψ_{R_n}((1/2) log(1 + ‖x‖^2))` on
`EuclideanSpace ℝ (Fin d)`, where `R_n = (1/2) log(1 + n^2)`. -/
def logRadialCutoff (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2))
    ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2))

theorem logRadialCutoff_def (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    logRadialCutoff d n x =
      logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2))
        ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) :=
  rfl

/-- Outer cutoff radius `√(exp(2 L) (1 + n^2) - 1)` beyond which `logRadialCutoff d n` vanishes. -/
def logRadialOuterRadius (n : ℕ) : ℝ :=
  Real.sqrt (Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2) - 1)

theorem logRadialOuterRadius_def (n : ℕ) :
    logRadialOuterRadius n =
      Real.sqrt (Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2) - 1) :=
  rfl

/-- Transition annulus width `R(n) = logRadialOuterRadius n - n` for `logRadialCutoff d n`. -/
def logRadialAnnulusWidth (n : ℕ) : ℝ :=
  logRadialOuterRadius n - (n : ℝ)

theorem logRadialAnnulusWidth_def (n : ℕ) :
    logRadialAnnulusWidth n = logRadialOuterRadius n - (n : ℝ) :=
  rfl

private lemma sq_lt_exp_two_width_mul_sub_one (n : ℕ) :
    (n : ℝ) ^ 2 < Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2) - 1 := by
  have hexp : 1 < Real.exp (2 * logRadialWidth) := by
    rw [Real.one_lt_exp_iff]
    linarith [logRadialWidth_pos]
  have h1 : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  nlinarith

/-- Square of the outer cutoff radius. -/
theorem logRadialOuterRadius_sq (n : ℕ) :
    (logRadialOuterRadius n) ^ 2 = Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2) - 1 := by
  rw [logRadialOuterRadius_def]
  exact Real.sq_sqrt (by linarith [sq_lt_exp_two_width_mul_sub_one n, sq_nonneg (n : ℝ)])

/-- The outer cutoff radius is strictly greater than `n`. -/
theorem natCast_lt_logRadialOuterRadius (n : ℕ) : (n : ℝ) < logRadialOuterRadius n := by
  have hsq : (n : ℝ) ^ 2 < (logRadialOuterRadius n) ^ 2 := by
    rw [logRadialOuterRadius_sq]
    exact sq_lt_exp_two_width_mul_sub_one n
  have hpos : 0 ≤ logRadialOuterRadius n := Real.sqrt_nonneg _
  nlinarith

/-- The outer cutoff radius is strictly positive. -/
theorem logRadialOuterRadius_pos (n : ℕ) : 0 < logRadialOuterRadius n :=
  lt_of_le_of_lt (Nat.cast_nonneg n) (natCast_lt_logRadialOuterRadius n)

/-- `n + logRadialAnnulusWidth n = logRadialOuterRadius n`. -/
@[simp]
theorem add_logRadialAnnulusWidth (n : ℕ) :
    (n : ℝ) + logRadialAnnulusWidth n = logRadialOuterRadius n := by
  rw [logRadialAnnulusWidth_def]
  ring

/-- The transition annulus width `logRadialAnnulusWidth n` is strictly positive. -/
theorem logRadialAnnulusWidth_pos (n : ℕ) : 0 < logRadialAnnulusWidth n := by
  rw [logRadialAnnulusWidth_def]
  linarith [natCast_lt_logRadialOuterRadius n]

private lemma one_add_norm_sq_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 < 1 + ‖x‖ ^ 2 := by
  positivity

private lemma contDiff_half_log_one_add_norm_sq (d : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) := by
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hlog : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + ‖x‖ ^ 2)) :=
    h1.log fun x ↦ (one_add_norm_sq_pos x).ne'
  exact contDiff_const.mul hlog

/-- For every `d n : ℕ`, `logRadialCutoff d n` is infinitely smooth on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_logRadialCutoff (d n : ℕ) : ContDiff ℝ ∞ (logRadialCutoff d n) :=
  (contDiff_logRadialProfile _).comp (contDiff_half_log_one_add_norm_sq d)

/-- `logRadialCutoff d n x = 1` whenever `‖x‖ ≤ n`. -/
theorem logRadialCutoff_eq_one_of_norm_le {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (n : ℝ)) : logRadialCutoff d n x = 1 := by
  rw [logRadialCutoff_def]
  apply logRadialProfile_eq_one_of_le
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hlog : Real.log (1 + ‖x‖ ^ 2) ≤ Real.log (1 + (n : ℝ) ^ 2) :=
    Real.log_le_log (one_add_norm_sq_pos x) (by linarith)
  linarith

@[simp]
theorem logRadialCutoff_zero (d n : ℕ) : logRadialCutoff d n 0 = 1 :=
  logRadialCutoff_eq_one_of_norm_le (by simp)

private lemma half_log_lt_add_width_iff {d n : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2) <
        (1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2) + logRadialWidth ↔
      ‖x‖ < (n : ℝ) + logRadialAnnulusWidth n := by
  rw [add_logRadialAnnulusWidth]
  have hpos_x : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hpos_n : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hpos_e : 0 < Real.exp (2 * logRadialWidth) := Real.exp_pos _
  have h1 : (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2) <
        (1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2) + logRadialWidth ↔
      Real.log (1 + ‖x‖ ^ 2) < Real.log (Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2)) := by
    rw [Real.log_mul hpos_e.ne' hpos_n.ne', Real.log_exp]
    constructor <;> intro h <;> linarith
  rw [h1, Real.log_lt_log_iff hpos_x (mul_pos hpos_e hpos_n)]
  have h2 : 1 + ‖x‖ ^ 2 < Real.exp (2 * logRadialWidth) * (1 + (n : ℝ) ^ 2) ↔
      ‖x‖ ^ 2 < (logRadialOuterRadius n) ^ 2 := by
    rw [logRadialOuterRadius_sq]
    constructor <;> intro h <;> linarith
  rw [h2, sq_lt_sq₀ (norm_nonneg x) (logRadialOuterRadius_pos n).le]

/-- `0 < logRadialCutoff d n x < 1` on the open transition annulus
`n < ‖x‖ < n + logRadialAnnulusWidth n`. -/
theorem logRadialCutoff_mem_Ioo {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (h1 : (n : ℝ) < ‖x‖) (h2 : ‖x‖ < (n : ℝ) + logRadialAnnulusWidth n) :
    0 < logRadialCutoff d n x ∧ logRadialCutoff d n x < 1 := by
  rw [logRadialCutoff_def]
  apply logRadialProfile_mem_Ioo
  · have hsq : (n : ℝ) ^ 2 < ‖x‖ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg x]
    have hlog : Real.log (1 + (n : ℝ) ^ 2) < Real.log (1 + ‖x‖ ^ 2) :=
      Real.log_lt_log (by positivity) (by linarith)
    linarith
  · exact (half_log_lt_add_width_iff x).mpr h2

/-- `logRadialCutoff d n x = 0` whenever `n + logRadialAnnulusWidth n ≤ ‖x‖`. -/
theorem logRadialCutoff_eq_zero_of_le_norm {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : (n : ℝ) + logRadialAnnulusWidth n ≤ ‖x‖) : logRadialCutoff d n x = 0 := by
  rw [logRadialCutoff_def]
  apply logRadialProfile_eq_zero_of_le
  exact not_lt.mp fun hlt ↦ not_lt_of_ge hx ((half_log_lt_add_width_iff x).mp hlt)

/-- `logRadialCutoff d n x` is nonnegative everywhere. -/
theorem logRadialCutoff_nonneg (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ logRadialCutoff d n x :=
  logRadialProfile_nonneg _ _

/-- `logRadialCutoff d n x` is bounded above by `1` everywhere. -/
theorem logRadialCutoff_le_one (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    logRadialCutoff d n x ≤ 1 :=
  logRadialProfile_le_one _ _

/-- `logRadialCutoff d n` has compact support in `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCompactSupport_logRadialCutoff (d n : ℕ) :
    HasCompactSupport (logRadialCutoff d n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (logRadialOuterRadius n)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  apply hx
  exact logRadialCutoff_eq_zero_of_le_norm (by rw [add_logRadialAnnulusWidth]; exact hgt.le)

private lemma hasFDerivAt_one_add_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
  convert h using 1
  ext v
  simp [innerSL_apply_apply]

private lemma hasFDerivAt_half_log_one_add_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2))
      ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + ‖y‖ ^ 2))
      ((1 + ‖x‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_log (one_add_norm_sq_pos x).ne')
      (hasFDerivAt_one_add_norm_sq x)
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  convert hmul using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Exact Fréchet derivative of `logRadialCutoff d n` at `x`. -/
theorem hasFDerivAt_logRadialCutoff (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (logRadialCutoff d n)
      ((deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  set R := (1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)
  set ρ := (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)
  have hψ : HasDerivAt (logRadialProfile R) (deriv (logRadialProfile R) ρ) ρ :=
    ((contDiff_logRadialProfile R).differentiable (by simp) ρ).hasDerivAt
  have hcomp : HasFDerivAt (logRadialCutoff d n)
      (deriv (logRadialProfile R) ρ • ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt x hψ (hasFDerivAt_half_log_one_add_norm_sq x)
  have heq : (deriv (logRadialProfile R) ρ / (1 + ‖x‖ ^ 2)) • innerSL ℝ x =
      deriv (logRadialProfile R) ρ • ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) := by
    rw [div_eq_mul_inv, mul_smul]
  rw [heq]
  exact hcomp

/-- Explicit formula for `fderiv ℝ (logRadialCutoff d n) x`. -/
theorem fderiv_logRadialCutoff (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logRadialCutoff d n) x =
      (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2)) • innerSL ℝ x :=
  (hasFDerivAt_logRadialCutoff d n x).fderiv

/-- Directional derivative formula for `logRadialCutoff d n`. -/
theorem fderiv_logRadialCutoff_apply (d n : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logRadialCutoff d n) x v =
      (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2)) * inner ℝ x v := by
  rw [fderiv_logRadialCutoff]
  simp [innerSL_apply_apply]

/-- Squared Euclidean gradient norm of `logRadialCutoff d n` in standard basis coordinates. -/
theorem sum_fderiv_logRadialCutoff_sq_eq (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 =
      (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2))) ^ 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by
  set c := deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
      ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2)
  have hcoord : ∀ i : Fin d,
      (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 =
        c ^ 2 * (x i) ^ 2 := by
    intro i
    rw [fderiv_logRadialCutoff_apply, EuclideanSpace.inner_single_right]
    simp [c, mul_pow]
  simp_rw [hcoord, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  dsimp only [c]
  rw [div_pow, div_mul_eq_mul_div]

/-- Sharp gradient bound `|∇φ_n(x)|^2 ≤ φ_n(x) / (‖x‖^2 + 1)` in standard basis coordinates. -/
theorem sum_fderiv_logRadialCutoff_sq_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 ≤
      logRadialCutoff d n x / (‖x‖ ^ 2 + 1) := by
  rw [sum_fderiv_logRadialCutoff_sq_eq]
  have hψ : (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
      ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2))) ^ 2 ≤ logRadialCutoff d n x := by
    rw [logRadialCutoff_def]
    exact deriv_logRadialProfile_sq_le _ _
  have hpos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hnonneg : 0 ≤ logRadialCutoff d n x := logRadialCutoff_nonneg d n x
  calc (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2))) ^ 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2
      ≤ logRadialCutoff d n x * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by
        gcongr
    _ ≤ logRadialCutoff d n x * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 := by
        gcongr
        linarith
    _ = logRadialCutoff d n x / (‖x‖ ^ 2 + 1) := by
        field_simp [hpos.ne']
        ring

/-- Operator-norm gradient bound `‖fderiv ℝ (logRadialCutoff d n) x‖^2 ≤ φ_n(x) / (‖x‖^2 + 1)`. -/
theorem norm_fderiv_logRadialCutoff_sq_le (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (logRadialCutoff d n) x‖ ^ 2 ≤ logRadialCutoff d n x / (‖x‖ ^ 2 + 1) := by
  rw [fderiv_logRadialCutoff, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
  have hsq : (|deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
        ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2)| * ‖x‖) ^ 2 =
      ∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [sum_fderiv_logRadialCutoff_sq_eq, mul_pow, sq_abs, div_pow, div_mul_eq_mul_div]
  rw [hsq]
  exact sum_fderiv_logRadialCutoff_sq_le d n x

/-- Exact second Fréchet derivative of `logRadialCutoff d n` applied to arbitrary vectors `u, v`. -/
theorem fderiv_fderiv_logRadialCutoff_apply_pair (d n : ℕ) (x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x u v =
      deriv (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2))))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) * (inner ℝ x u * inner ℝ x v) /
          (1 + ‖x‖ ^ 2) ^ 2 +
        deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) *
          (inner ℝ u v / (1 + ‖x‖ ^ 2) - 2 * (inner ℝ x u * inner ℝ x v) / (1 + ‖x‖ ^ 2) ^ 2) := by
  set R := (1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2)
  have hρ : HasFDerivAt ρ ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x :=
    hasFDerivAt_half_log_one_add_norm_sq x
  have hψ'd : HasDerivAt (deriv (logRadialProfile R))
      (deriv (deriv (logRadialProfile R)) (ρ x)) (ρ x) := by
    rw [deriv_deriv_logRadialProfile]
    exact hasDerivAt_deriv_logRadialProfile R (ρ x)
  have hψ' : HasFDerivAt (fun y ↦ deriv (logRadialProfile R) (ρ y))
      (deriv (deriv (logRadialProfile R)) (ρ x) • ((1 + ‖x‖ ^ 2)⁻¹ • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt x hψ'd hρ
  have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2)⁻¹)
      ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • ((2 : ℝ) • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt x (hasDerivAt_inv (one_add_norm_sq_pos x).ne')
      (hasFDerivAt_one_add_norm_sq x)
  have hg := hψ'.mul hden
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ y) (innerSL ℝ) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt
  have hsmul := hg.smul hinner
  have hfun : fderiv ℝ (logRadialCutoff d n) =
      ((fun y ↦ deriv (logRadialProfile R) (ρ y)) * (fun y ↦ (1 + ‖y‖ ^ 2)⁻¹)) •
        (fun y ↦ innerSL ℝ y) := by
    ext y w
    rw [fderiv_logRadialCutoff_apply]
    simp [R, ρ, div_eq_mul_inv, innerSL_apply_apply]
  rw [hfun, hsmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, Pi.mul_apply]
  rw [innerSL_apply_apply]
  dsimp only [ρ]
  have hpos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := (one_add_norm_sq_pos x).ne'
  field_simp [hpos]
  ring

/-- Exact coordinate Hessian entry `(φ_n)_{ij}(x)` of `logRadialCutoff d n`. -/
theorem fderiv_fderiv_logRadialCutoff_apply (d n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      deriv (deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2))))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2 +
        deriv (logRadialProfile ((1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)))
          ((1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)) *
          ((if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
            2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2) := by
  rw [fderiv_fderiv_logRadialCutoff_apply_pair]
  have hi : inner ℝ x (EuclideanSpace.single i 1) = x i := by
    simp [EuclideanSpace.inner_single_right]
  have hj : inner ℝ x (EuclideanSpace.single j 1) = x j := by
    simp [EuclideanSpace.inner_single_right]
  have hij : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]
  rw [hi, hj, hij]

/-- Uniform `n`-independent entrywise Hessian bound `|(φ_n)_{ij}(x)| ≤ C / (‖x‖^2 + 1)`. -/
theorem exists_abs_hessian_logRadialCutoff_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C / (‖x‖ ^ 2 + 1) := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := exists_abs_deriv_logRadialProfile_le
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := exists_abs_deriv_deriv_logRadialProfile_le
  refine ⟨C₂ + 3 * C₁, by linarith, fun n x i j ↦ ?_⟩
  rw [fderiv_fderiv_logRadialCutoff_apply]
  set R := (1 / 2 : ℝ) * Real.log (1 + (n : ℝ) ^ 2)
  set ρ := (1 / 2 : ℝ) * Real.log (1 + ‖x‖ ^ 2)
  have hpos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hxi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hxj : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
  have hxixj : |x i * x j| ≤ 1 + ‖x‖ ^ 2 := by
    rw [abs_mul]
    have hmul : |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
      mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg x)
    linarith [sq ‖x‖]
  have hratio : |x i * x j| / (1 + ‖x‖ ^ 2) ^ 2 ≤ 1 / (1 + ‖x‖ ^ 2) := by
    calc |x i * x j| / (1 + ‖x‖ ^ 2) ^ 2
        ≤ (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 := by gcongr
      _ = 1 / (1 + ‖x‖ ^ 2) := by field_simp [hpos.ne']
  have hδ : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hterm1 : |deriv (deriv (logRadialProfile R)) ρ * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2| ≤
      C₂ / (1 + ‖x‖ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hpos), mul_div_assoc]
    calc |deriv (deriv (logRadialProfile R)) ρ| * (|x i * x j| / (1 + ‖x‖ ^ 2) ^ 2)
        ≤ C₂ * (1 / (1 + ‖x‖ ^ 2)) :=
          mul_le_mul (hC₂ R ρ) hratio (by positivity) hC₂_nonneg
      _ = C₂ / (1 + ‖x‖ ^ 2) := by ring
  have hbracket :
      |(if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) - 2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2| ≤
        3 / (1 + ‖x‖ ^ 2) := by
    have h1 : |(if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2)| =
        |(if i = j then (1 : ℝ) else 0)| / (1 + ‖x‖ ^ 2) := by
      rw [abs_div, abs_of_pos hpos]
    have h2 : |2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2| =
        2 * (|x i * x j| / (1 + ‖x‖ ^ 2) ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (two_pos (α := ℝ)),
        abs_of_pos (sq_pos_of_pos hpos), mul_div_assoc]
    calc |(if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
            2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2|
        ≤ |(if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2)| +
            |2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2| := abs_sub _ _
      _ = |(if i = j then (1 : ℝ) else 0)| / (1 + ‖x‖ ^ 2) +
            2 * (|x i * x j| / (1 + ‖x‖ ^ 2) ^ 2) := by rw [h1, h2]
      _ ≤ 1 / (1 + ‖x‖ ^ 2) + 2 * (1 / (1 + ‖x‖ ^ 2)) := by gcongr
      _ = 3 / (1 + ‖x‖ ^ 2) := by ring
  have hterm2 :
      |deriv (logRadialProfile R) ρ *
          ((if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
            2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2)| ≤
        3 * C₁ / (1 + ‖x‖ ^ 2) := by
    rw [abs_mul]
    calc |deriv (logRadialProfile R) ρ| *
            |(if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
              2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2|
        ≤ C₁ * (3 / (1 + ‖x‖ ^ 2)) :=
          mul_le_mul (hC₁ R ρ) hbracket (abs_nonneg _) hC₁_nonneg
      _ = 3 * C₁ / (1 + ‖x‖ ^ 2) := by ring
  calc |deriv (deriv (logRadialProfile R)) ρ * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2 +
          deriv (logRadialProfile R) ρ *
            ((if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
              2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2)|
      ≤ |deriv (deriv (logRadialProfile R)) ρ * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2| +
          |deriv (logRadialProfile R) ρ *
            ((if i = j then (1 : ℝ) else 0) / (1 + ‖x‖ ^ 2) -
              2 * (x i * x j) / (1 + ‖x‖ ^ 2) ^ 2)| := abs_add_le _ _
    _ ≤ C₂ / (1 + ‖x‖ ^ 2) + 3 * C₁ / (1 + ‖x‖ ^ 2) := add_le_add hterm1 hterm2
    _ = (C₂ + 3 * C₁) / (‖x‖ ^ 2 + 1) := by ring

/-- Uniform `n`-independent Frobenius Hessian bound
`∑ i, ∑ j, ((φ_n)_{ij}(x))^2 ≤ C^2 / (‖x‖^2 + 1)^2`. -/
theorem exists_hessian_logRadialCutoff_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
        C ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_abs_hessian_logRadialCutoff_bound d
  refine ⟨(d : ℝ) * C₀, by positivity, fun n x ↦ ?_⟩
  have hterm : ∀ i j : Fin d,
      (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
        (C₀ / (‖x‖ ^ 2 + 1)) ^ 2 := by
    intro i j
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ n x i j) 2
  calc ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, (C₀ / (‖x‖ ^ 2 + 1)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ((d : ℝ) * C₀) ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
        ring

/-- Existence of a sequence of smooth compactly supported radial cutoff functions on
`EuclideanSpace ℝ (Fin d)` satisfying:
1. `φ n = 1` on `‖x‖ ≤ n`;
2. `0 < φ n x < 1` on `n < ‖x‖ < n + R n` for some `R n > 0`;
3. `φ n = 0` on `n + R n ≤ ‖x‖`;
4. `|∇φ n(x)|^2 ≤ φ n x / (‖x‖^2 + 1)`;
5. `|D^2 φ n(x)|_F^2 ≤ C^2 / (‖x‖^2 + 1)^2` and entrywise `|(φ n)_{ij}(x)| ≤ C / (‖x‖^2 + 1)`
   for a constant `C ≥ 0` independent of `n`. -/
theorem exists_logRadialCutoff_seq (d : ℕ) :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (R : ℕ → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ n : ℕ, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n : ℕ, HasCompactSupport (φ n)) ∧
      (∀ n : ℕ, 0 < R n) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), ‖x‖ ≤ (n : ℝ) → φ n x = 1) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        (n : ℝ) < ‖x‖ → ‖x‖ < (n : ℝ) + R n → 0 < φ n x ∧ φ n x < 1) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), (n : ℝ) + R n ≤ ‖x‖ → φ n x = 0) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin d, (fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) ^ 2 ≤
          φ n x / (‖x‖ ^ 2 + 1)) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fderiv ℝ (φ n)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
          C ^ 2 / (‖x‖ ^ 2 + 1) ^ 2) ∧
      (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
        |fderiv ℝ (fderiv ℝ (φ n)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C / (‖x‖ ^ 2 + 1)) := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := exists_hessian_logRadialCutoff_bound d
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := exists_abs_hessian_logRadialCutoff_bound d
  refine ⟨logRadialCutoff d, logRadialAnnulusWidth, max C₁ C₂,
    le_trans hC₁_nonneg (le_max_left _ _),
    contDiff_logRadialCutoff d, hasCompactSupport_logRadialCutoff d, logRadialAnnulusWidth_pos,
    fun _ _ hx ↦ logRadialCutoff_eq_one_of_norm_le hx,
    fun _ _ h1 h2 ↦ logRadialCutoff_mem_Ioo h1 h2,
    fun _ _ hx ↦ logRadialCutoff_eq_zero_of_le_norm hx,
    sum_fderiv_logRadialCutoff_sq_le d,
    fun n x ↦ le_trans (hC₁ n x) (by gcongr; exact le_max_left C₁ C₂),
    fun n x i j ↦ le_trans (hC₂ n x i j) (by gcongr; exact le_max_right C₁ C₂)⟩

end LogRadialCutoff

/-! ### 3. Product-Rule Uniform Cutoff Bounds -/

section ProductCutoffBounds

private lemma fderiv_mul_apply_of_contDiff {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ f y * g y) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by norm_num) x
  have hmul : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hfd.hasFDerivAt.mul hgd.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_fderiv_mul_apply_of_contDiff {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x u v =
      g x * fderiv ℝ (fderiv ℝ f) x u v +
        fderiv ℝ g x u * fderiv ℝ f x v +
        fderiv ℝ f x u * fderiv ℝ g x v +
        f x * fderiv ℝ (fderiv ℝ g) x u v := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf'd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hg'd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hfun : fderiv ℝ (fun y ↦ f y * g y) = f • fderiv ℝ g + g • fderiv ℝ f := by
    ext y w
    rw [fderiv_mul_apply_of_contDiff hf hg y w]
    simp only [Pi.add_apply, Pi.smul_apply', add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 := (hfd x).hasFDerivAt.smul hg'd.hasFDerivAt
  have h2 := (hgd x).hasFDerivAt.smul hf'd.hasFDerivAt
  rw [hfun, (h1.add h2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

/-- Uniform `n`-independent gradient-to-value ratio bound for cut-off initial data
`v₀ * logRadialCutoff d n`: if `v₀` is `C^2`, strictly positive, has at most quadratic growth
`v₀ x ≤ M₀ * (1 + ‖x‖^2)`, and satisfies `|∇v₀|^2 ≤ M₁ * v₀`, then there exists `A₀ > 0`
independent of `n` such that `|∇(v₀ φ_n)|^2 ≤ A₀ * (v₀ φ_n)` everywhere. -/
theorem exists_grad_sq_mul_logRadialCutoff_le {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ M₁ : ℝ} (hv₀ : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_growth : ∀ x, v₀ x ≤ M₀ * (1 + ‖x‖ ^ 2))
    (hv₀_grad : ∀ x, ∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 ≤ M₁ * v₀ x) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin d,
        (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y) x (EuclideanSpace.single i 1)) ^ 2 ≤
        A₀ * (v₀ x * logRadialCutoff d n x) := by
  have hM₀_pos : 0 < M₀ := by
    have h0 := hv₀_pos 0
    have hg0 := hv₀_growth 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at hg0
    linarith
  have hM₁_nonneg : 0 ≤ M₁ := by
    have hsum : 0 ≤ ∑ i : Fin d, (fderiv ℝ v₀ 0 (EuclideanSpace.single i 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0 := hv₀_pos 0
    nlinarith [hv₀_grad 0]
  refine ⟨2 * M₁ + 2 * M₀ + 1, by linarith, fun n x ↦ ?_⟩
  have hφ : ContDiff ℝ 2 (logRadialCutoff d n) :=
    (contDiff_logRadialCutoff d n).of_le (by simp)
  have hφ0 : 0 ≤ logRadialCutoff d n x := logRadialCutoff_nonneg d n x
  have hφ1 : logRadialCutoff d n x ≤ 1 := logRadialCutoff_le_one d n x
  have hpos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hvpos : 0 < v₀ x := hv₀_pos x
  have hpt : ∀ i : Fin d,
      (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y) x (EuclideanSpace.single i 1)) ^ 2 ≤
        2 * (logRadialCutoff d n x) ^ 2 * (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 +
        2 * (v₀ x) ^ 2 *
          (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 := by
    intro i
    rw [fderiv_mul_apply_of_contDiff hv₀ hφ x (EuclideanSpace.single i 1)]
    nlinarith [sq_nonneg (fderiv ℝ v₀ x (EuclideanSpace.single i 1) * logRadialCutoff d n x -
      v₀ x * fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1))]
  have hsum_le :
      ∑ i : Fin d,
        (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y) x (EuclideanSpace.single i 1)) ^ 2 ≤
        2 * (logRadialCutoff d n x) ^ 2 *
          (∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2) +
        2 * (v₀ x) ^ 2 *
          (∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2) := by
    calc ∑ i : Fin d,
          (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y) x (EuclideanSpace.single i 1)) ^ 2
        ≤ ∑ i : Fin d,
            (2 * (logRadialCutoff d n x) ^ 2 * (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 +
              2 * (v₀ x) ^ 2 *
                (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * (logRadialCutoff d n x) ^ 2 *
            (∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2) +
          2 * (v₀ x) ^ 2 *
            (∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm1 :
      2 * (logRadialCutoff d n x) ^ 2 *
          (∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2) ≤
        2 * M₁ * (v₀ x * logRadialCutoff d n x) := by
    have hsq_le : (logRadialCutoff d n x) ^ 2 ≤ logRadialCutoff d n x := by nlinarith
    calc 2 * (logRadialCutoff d n x) ^ 2 *
            (∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2)
        ≤ 2 * (logRadialCutoff d n x) ^ 2 * (M₁ * v₀ x) :=
          mul_le_mul_of_nonneg_left (hv₀_grad x) (by positivity)
      _ ≤ 2 * logRadialCutoff d n x * (M₁ * v₀ x) := by
          gcongr
      _ = 2 * M₁ * (v₀ x * logRadialCutoff d n x) := by ring
  have hterm2 :
      2 * (v₀ x) ^ 2 *
          (∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2) ≤
        2 * M₀ * (v₀ x * logRadialCutoff d n x) := by
    have hdiv : v₀ x / (‖x‖ ^ 2 + 1) ≤ M₀ := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hv₀_growth x]
    calc 2 * (v₀ x) ^ 2 *
            (∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2)
        ≤ 2 * (v₀ x) ^ 2 * (logRadialCutoff d n x / (‖x‖ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (sum_fderiv_logRadialCutoff_sq_le d n x) (by positivity)
      _ = 2 * (v₀ x / (‖x‖ ^ 2 + 1)) * (v₀ x * logRadialCutoff d n x) := by ring
      _ ≤ 2 * M₀ * (v₀ x * logRadialCutoff d n x) := by
          gcongr
  have hprod_nonneg : 0 ≤ v₀ x * logRadialCutoff d n x := mul_nonneg hvpos.le hφ0
  linarith

/-- Uniform `n`-independent Frobenius Hessian bound for cut-off initial data
`v₀ * logRadialCutoff d n`: if in addition `|D^2 v₀|_F^2 ≤ M₂`, then there exists `B₀ > 0`
independent of `n` such that `|D^2 (v₀ φ_n)|_F^2 ≤ B₀` everywhere. -/
theorem exists_hessian_sq_mul_logRadialCutoff_le {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ M₁ M₂ : ℝ} (hv₀ : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_growth : ∀ x, v₀ x ≤ M₀ * (1 + ‖x‖ ^ 2))
    (hv₀_grad : ∀ x, ∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 ≤ M₁ * v₀ x)
    (hv₀_hess : ∀ x, ∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
      M₂) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤ B₀ := by
  have hM₀_pos : 0 < M₀ := by
    have h0 := hv₀_pos 0
    have hg0 := hv₀_growth 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at hg0
    linarith
  have hM₁_nonneg : 0 ≤ M₁ := by
    have hsum : 0 ≤ ∑ i : Fin d, (fderiv ℝ v₀ 0 (EuclideanSpace.single i 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0 := hv₀_pos 0
    nlinarith [hv₀_grad 0]
  have hM₂_nonneg : 0 ≤ M₂ := by
    have hsum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ v₀) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hv₀_hess 0]
  obtain ⟨C, hC_nonneg, hC⟩ := exists_hessian_logRadialCutoff_bound d
  refine ⟨4 * (M₂ + 2 * M₁ * M₀ + M₀ ^ 2 * C ^ 2) + 1, by positivity, fun n x ↦ ?_⟩
  have hφ : ContDiff ℝ 2 (logRadialCutoff d n) :=
    (contDiff_logRadialCutoff d n).of_le (by simp)
  have hφ0 : 0 ≤ logRadialCutoff d n x := logRadialCutoff_nonneg d n x
  have hφ1 : logRadialCutoff d n x ≤ 1 := logRadialCutoff_le_one d n x
  have hpos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hvpos : 0 < v₀ x := hv₀_pos x
  have h4sq : ∀ a b c e : ℝ, (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
    intro a b c e
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e),
      sq_nonneg (b - c), sq_nonneg (b - e), sq_nonneg (c - e)]
  have hpt : ∀ i j : Fin d,
      (fderiv ℝ (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
        4 * ((logRadialCutoff d n x) ^ 2 *
              (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) ^ 2 +
            (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 *
              (fderiv ℝ v₀ x (EuclideanSpace.single j 1)) ^ 2 +
            (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 *
              (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single j 1)) ^ 2 +
            (v₀ x) ^ 2 *
              (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) ^ 2) := by
    intro i j
    rw [fderiv_fderiv_mul_apply_of_contDiff hv₀ hφ x]
    have h4 := h4sq
      (logRadialCutoff d n x *
        fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1) *
        fderiv ℝ v₀ x (EuclideanSpace.single j 1))
      (fderiv ℝ v₀ x (EuclideanSpace.single i 1) *
        fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single j 1))
      (v₀ x *
        fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    simpa only [mul_pow] using h4
  set S_v2 := ∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
  set S_v1 := ∑ i : Fin d, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2
  set S_φ1 := ∑ i : Fin d, (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2
  set S_φ2 := ∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
  have hsum_le :
      ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
        4 * ((logRadialCutoff d n x) ^ 2 * S_v2 + S_φ1 * S_v1 + S_v1 * S_φ1 +
          (v₀ x) ^ 2 * S_φ2) := by
    calc ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fderiv ℝ (fun y ↦ v₀ y * logRadialCutoff d n y)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            4 * ((logRadialCutoff d n x) ^ 2 *
                  (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)) ^ 2 +
                (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single i 1)) ^ 2 *
                  (fderiv ℝ v₀ x (EuclideanSpace.single j 1)) ^ 2 +
                (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 *
                  (fderiv ℝ (logRadialCutoff d n) x (EuclideanSpace.single j 1)) ^ 2 +
                (v₀ x) ^ 2 *
                  (fderiv ℝ (fderiv ℝ (logRadialCutoff d n)) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = 4 * ((logRadialCutoff d n x) ^ 2 * S_v2 + S_φ1 * S_v1 + S_v1 * S_φ1 +
            (v₀ x) ^ 2 * S_φ2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, S_v2, S_v1, S_φ1, S_φ2]
  have ht1 : (logRadialCutoff d n x) ^ 2 * S_v2 ≤ M₂ := by
    have hsq1 : (logRadialCutoff d n x) ^ 2 ≤ 1 := by nlinarith
    calc (logRadialCutoff d n x) ^ 2 * S_v2
        ≤ 1 * M₂ := mul_le_mul hsq1 (hv₀_hess x)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = M₂ := one_mul _
  have hS_v1_nonneg : 0 ≤ S_v1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_φ1_nonneg : 0 ≤ S_φ1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht2 : S_v1 * S_φ1 ≤ M₁ * M₀ := by
    have hφ_grad : S_φ1 ≤ 1 / (‖x‖ ^ 2 + 1) :=
      le_trans (sum_fderiv_logRadialCutoff_sq_le d n x) (by gcongr)
    calc S_v1 * S_φ1
        ≤ (M₁ * v₀ x) * (1 / (‖x‖ ^ 2 + 1)) :=
          mul_le_mul (hv₀_grad x) hφ_grad hS_φ1_nonneg (mul_nonneg hM₁_nonneg hvpos.le)
      _ = M₁ * (v₀ x / (‖x‖ ^ 2 + 1)) := by ring
      _ ≤ M₁ * M₀ := by
          refine mul_le_mul_of_nonneg_left ?_ hM₁_nonneg
          rw [div_le_iff₀ (by linarith)]
          linarith [hv₀_growth x]
  have ht4 : (v₀ x) ^ 2 * S_φ2 ≤ M₀ ^ 2 * C ^ 2 := by
    have hv_sq : (v₀ x) ^ 2 ≤ (M₀ * (1 + ‖x‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hvpos.le (hv₀_growth x) 2
    calc (v₀ x) ^ 2 * S_φ2
        ≤ (M₀ * (1 + ‖x‖ ^ 2)) ^ 2 * (C ^ 2 / (‖x‖ ^ 2 + 1) ^ 2) :=
          mul_le_mul hv_sq (hC n x)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = M₀ ^ 2 * C ^ 2 := by
          field_simp [hpos.ne']
          ring
  linarith

end ProductCutoffBounds

/-! ### 4. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` exhibiting the three regimes of
`logRadialCutoff 2 1`: constant `1` at the origin, strictly in `(0, 1)` on the transition annulus,
and `0` at the outer cutoff radius. -/
theorem logRadialCutoff_finTwo_witness :
    logRadialCutoff 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 ∧
      (0 < logRadialCutoff 2 1
          (EuclideanSpace.single 0 (1 + logRadialAnnulusWidth 1 / 2)) ∧
        logRadialCutoff 2 1
          (EuclideanSpace.single 0 (1 + logRadialAnnulusWidth 1 / 2)) < 1) ∧
      logRadialCutoff 2 1
        (EuclideanSpace.single 0 (1 + logRadialAnnulusWidth 1)) = 0 := by
  have hw : 0 < logRadialAnnulusWidth 1 := logRadialAnnulusWidth_pos 1
  refine ⟨logRadialCutoff_eq_one_of_norm_le (by simp), ?_, ?_⟩
  · apply logRadialCutoff_mem_Ioo
    · rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      norm_num
      linarith
    · rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      norm_num
      linarith
  · apply logRadialCutoff_eq_zero_of_le_norm
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    norm_num

/-- Active `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic profile
`v₀(x) = 1 + ‖x‖^2` satisfies all hypotheses of `exists_grad_sq_mul_logRadialCutoff_le` and
`exists_hessian_sq_mul_logRadialCutoff_le`. -/
theorem quadratic_satisfies_cutoff_bounds :
    let v₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
    ContDiff ℝ 2 v₀ ∧
      (∀ x, 0 < v₀ x) ∧
      (∀ x, v₀ x ≤ 1 * (1 + ‖x‖ ^ 2)) ∧
      (∀ x, ∑ i : Fin 2, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 ≤ 4 * v₀ x) ∧
      (∀ x, ∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 ≤
        8) := by
  intro v₀
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ v₀ x = (2 : ℝ) • innerSL ℝ x := fun x ↦
    (hasFDerivAt_one_add_norm_sq x).fderiv
  have hfd2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ v₀) x = (2 : ℝ) • innerSL ℝ := fun x ↦ by
    have hfun : fderiv ℝ v₀ = ⇑((2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))) := by
      ext y w
      rw [hfd y]
      simp
    rw [hfun]
    exact ((2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt.fderiv
  refine ⟨contDiff_const.add (contDiff_norm_sq ℝ),
    fun x ↦ by dsimp only [v₀]; positivity,
    fun x ↦ by dsimp only [v₀]; linarith,
    fun x ↦ ?_,
    fun x ↦ ?_⟩
  · have hcoord : ∀ i : Fin 2, (fderiv ℝ v₀ x (EuclideanSpace.single i 1)) ^ 2 = 4 * (x i) ^ 2 := by
      intro i
      rw [hfd x]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, conj_trivial]
      ring
    simp_rw [hcoord, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    dsimp only [v₀]
    linarith
  · have hcoord : ∀ i j : Fin 2,
        (fderiv ℝ (fderiv ℝ v₀) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 =
          if i = j then 4 else 0 := by
      intro i j
      rw [hfd2 x]
      have h1 : (((2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 2)))
          (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
          2 * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
        simp [innerSL_apply_apply]
      rw [h1, EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul, PiLp.single_apply]
      split_ifs <;> norm_num
    simp_rw [hcoord]
    norm_num [Fin.sum_univ_two]

end Witnesses

end PorousMedium
