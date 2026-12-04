module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PaperLib.Analysis.SpecialFunctions.Sinc

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Extrema and First Positive Critical Point of the Real Sinc Function

This module characterizes the nonzero critical points of the real unnormalized sinc function
`Real.sinc` via the transcendental equation $\tan x = x$, establishes the non-existence of
critical points on $(0, \pi]$ and $[3\pi/2, 2\pi]$, constructs the unique first positive
critical point `Real.sincFirstMinPoint` in $(\pi, 3\pi/2)$, proves that it is the strict
global minimizer of `Real.sinc` on $[0, 2\pi]$ with negative minimum value, and certifies its
decimal enclosure $4.493409 < x_1 < 4.493410$ via alternating Taylor bounds on $\sin$ and $\cos$.

## Main declarations

* `Real.deriv_sinc_of_ne_zero`, `Real.deriv_sinc_eq_zero_iff`, `Real.deriv_sinc_neg_iff`,
  `Real.deriv_sinc_pos_iff`, `Real.tan_eq_self_iff_deriv_sinc_eq_zero`: critical-point and
  derivative-sign characterizations away from the origin.
* `Real.mul_cos_sub_sin_neg_of_mem_Ioc`, `Real.mul_cos_sub_sin_pos_of_mem_Icc`,
  `Real.not_exists_deriv_sinc_eq_zero_Ioc_pi`,
  `Real.not_exists_deriv_sinc_eq_zero_Icc_three_pi_div_two_two_pi`,
  `Real.tan_gt_self_Ioo_zero_pi_div_two`: sign separation and boundary non-existence witnesses on
  $(0, \pi/2)$, $(0, \pi]$, and $[3\pi/2, 2\pi]$.
* `Real.existsUnique_tan_eq_self_Ioo_pi_three_pi_div_two`, `Real.sincFirstMinPoint`,
  `Real.sincFirstMinPoint_spec`, `Real.sincFirstMinPoint_mem_Ioo`,
  `Real.pi_lt_sincFirstMinPoint`, `Real.sincFirstMinPoint_lt_three_pi_div_two`,
  `Real.tan_sincFirstMinPoint`, `Real.deriv_sinc_sincFirstMinPoint`,
  `Real.sinc_sincFirstMinPoint_eq_cos`, `Real.sincFirstMinPoint_eq_iff`: construction and
  characterization of the unique solution $x_1 \in (\pi, 3\pi/2)$ of $\tan x = x$.
* `Real.strictAntiOn_sinc_Icc_sincFirstMinPoint`,
  `Real.strictMonoOn_sinc_Icc_sincFirstMinPoint_two_pi`, `Real.isMinOn_sinc_sincFirstMinPoint`,
  `Real.sinc_sincFirstMinPoint_lt_of_ne`, `Real.sinc_sincFirstMinPoint_neg`: piecewise strict
  monotonicity on $[0, 2\pi]$ and strict global minimality with $\mathrm{sinc}(x_1) < 0$.
* `Real.cos_le_taylor4`, `Real.sin_le_taylor5`, `Real.taylor6_le_cos`, `Real.taylor7_le_sin`,
  `Real.sincFirstMinPoint_gt`, `Real.sincFirstMinPoint_lt`, `Real.sincFirstMinPoint_bounds`,
  `Real.abs_sincFirstMinPoint_div_four_pi_sub_lt`: alternating Taylor polynomial bounds on
  $[0, \infty)$ and certified numerical bounds on `Real.sincFirstMinPoint`.
-/

public section

open Set

namespace Real

/-! ### Critical-point characterizations of `Real.sinc` -/

/-- Exact formula for `deriv sinc x` at any nonzero `x : ℝ`. -/
theorem deriv_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv sinc x = (x * cos x - sin x) / x ^ 2 :=
  (hasDerivAt_sinc_of_ne_zero hx).deriv

/-- Away from `0`, `deriv sinc x = 0` holds iff `x * cos x - sin x = 0`. -/
theorem deriv_sinc_eq_zero_iff {x : ℝ} (hx : x ≠ 0) :
    deriv sinc x = 0 ↔ x * cos x - sin x = 0 := by
  rw [deriv_sinc_of_ne_zero hx, div_eq_zero_iff, sq_eq_zero_iff]
  simp [hx]

/-- Away from `0`, `deriv sinc x < 0` holds iff `x * cos x - sin x < 0`. -/
theorem deriv_sinc_neg_iff {x : ℝ} (hx : x ≠ 0) :
    deriv sinc x < 0 ↔ x * cos x - sin x < 0 := by
  rw [deriv_sinc_of_ne_zero hx, div_lt_iff₀ (sq_pos_of_ne_zero hx), zero_mul]

/-- Away from `0`, `0 < deriv sinc x` holds iff `0 < x * cos x - sin x`. -/
theorem deriv_sinc_pos_iff {x : ℝ} (hx : x ≠ 0) :
    0 < deriv sinc x ↔ 0 < x * cos x - sin x := by
  rw [deriv_sinc_of_ne_zero hx, div_pos_iff_of_pos_right (sq_pos_of_ne_zero hx)]

/-- Away from `0` and poles of `tan`, `tan x = x` holds iff `deriv sinc x = 0`. -/
theorem tan_eq_self_iff_deriv_sinc_eq_zero {x : ℝ} (hx : x ≠ 0) (hcos : cos x ≠ 0) :
    tan x = x ↔ deriv sinc x = 0 := by
  rw [deriv_sinc_eq_zero_iff hx, tan_eq_sin_div_cos, div_eq_iff hcos, mul_comm, sub_eq_zero,
    eq_comm]

/-! ### Monotonicity of `t * cos t - sin t` and non-existence zones -/

private lemma sin_neg_of_mem_Ioo_pi_two_pi {t : ℝ} (ht : t ∈ Set.Ioo π (2 * π)) :
    sin t < 0 := by
  have hsub : t - π ∈ Set.Ioo 0 π := ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
  have hpos : 0 < sin (t - π) := sin_pos_of_mem_Ioo hsub
  have hsin : sin t = -sin (t - π) := by
    rw [← sin_add_pi (t - π), sub_add_cancel]
  linarith

private lemma strictMonoOn_mul_cos_sub_sin_Icc :
    StrictMonoOn (fun t : ℝ ↦ t * cos t - sin t) (Set.Icc π (2 * π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc π (2 * π)) (by fun_prop)
  intro t ht
  rw [interior_Icc] at ht
  have hdt : HasDerivAt (fun s : ℝ ↦ s * cos s - sin s) (-t * sin t) t := by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t) using 1
    ring
  rw [hdt.deriv]
  have htpos : 0 < t := lt_trans pi_pos ht.1
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr htpos) (sin_neg_of_mem_Ioo_pi_two_pi ht)

private lemma mul_cos_sub_sin_three_pi_div_two :
    (3 * π / 2) * cos (3 * π / 2) - sin (3 * π / 2) = 1 := by
  have hc : cos (3 * π / 2) = 0 := by
    rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have hs : sin (3 * π / 2) = -1 := by
    rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [hc, hs]
  ring

private lemma mul_cos_sub_sin_pi : π * cos π - sin π = -π := by
  rw [cos_pi, sin_pi]
  ring

/-- On `(0, π]`, the numerator `x * cos x - sin x` is strictly negative. -/
theorem mul_cos_sub_sin_neg_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 π) :
    x * cos x - sin x < 0 := by
  rcases hx.2.eq_or_lt with rfl | hxlt
  · rw [mul_cos_sub_sin_pi]
    exact neg_lt_zero.mpr pi_pos
  · exact (deriv_sinc_neg_iff hx.1.ne').mp (deriv_sinc_neg_of_mem_Ioo ⟨hx.1, hxlt⟩)

/-- On `[3 * π / 2, 2 * π]`, the numerator `x * cos x - sin x` is strictly positive. -/
theorem mul_cos_sub_sin_pos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (3 * π / 2) (2 * π)) :
    0 < x * cos x - sin x := by
  have hmem_left : (3 * π / 2 : ℝ) ∈ Set.Icc π (2 * π) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hmem_x : x ∈ Set.Icc π (2 * π) := ⟨by linarith [pi_pos, hx.1], hx.2⟩
  have hle : (1 : ℝ) ≤ x * cos x - sin x := by
    rw [← mul_cos_sub_sin_three_pi_div_two]
    exact strictMonoOn_mul_cos_sub_sin_Icc.monotoneOn hmem_left hmem_x hx.1
  linarith

/-- No point in `(0, π]` is a critical point of `Real.sinc`. -/
theorem not_exists_deriv_sinc_eq_zero_Ioc_pi :
    ¬∃ x ∈ Set.Ioc 0 π, deriv sinc x = 0 := by
  rintro ⟨x, hx, hderiv⟩
  have hneg := mul_cos_sub_sin_neg_of_mem_Ioc hx
  rw [deriv_sinc_eq_zero_iff hx.1.ne'] at hderiv
  linarith

/-- No point in `[3 * π / 2, 2 * π]` is a critical point of `Real.sinc`. -/
theorem not_exists_deriv_sinc_eq_zero_Icc_three_pi_div_two_two_pi :
    ¬∃ x ∈ Set.Icc (3 * π / 2) (2 * π), deriv sinc x = 0 := by
  rintro ⟨x, hx, hderiv⟩
  have hxne : x ≠ 0 := by linarith [pi_pos, hx.1]
  have hpos := mul_cos_sub_sin_pos_of_mem_Icc hx
  rw [deriv_sinc_eq_zero_iff hxne] at hderiv
  linarith

/-- On `(0, π / 2)`, `x < tan x`, excluding nonzero fixed points of `tan` there.
Convenience wrapper around `Real.lt_tan` for `Set.Ioo`. -/
theorem tan_gt_self_Ioo_zero_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    x < tan x :=
  lt_tan hx.1 hx.2

/-! ### Existence, uniqueness, and minimality of `Real.sincFirstMinPoint` -/

private lemma cos_neg_of_mem_Ioo_pi_three_pi_div_two {x : ℝ}
    (hx : x ∈ Set.Ioo π (3 * π / 2)) : cos x < 0 := by
  have hsub : x - π ∈ Set.Ioo 0 (π / 2) := ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
  have hpos : 0 < cos (x - π) := cos_pos_of_mem_Ioo ⟨by linarith [hsub.1, pi_pos], hsub.2⟩
  have hcos : cos x = -cos (x - π) := by
    rw [← cos_add_pi (x - π), sub_add_cancel]
  linarith

/-- There exists a unique solution to `tan x = x` in `(π, 3 * π / 2)`. -/
theorem existsUnique_tan_eq_self_Ioo_pi_three_pi_div_two :
    ∃! x ∈ Set.Ioo π (3 * π / 2), tan x = x := by
  let g : ℝ → ℝ := fun t ↦ t * cos t - sin t
  have hpi_le : π ≤ 3 * π / 2 := by linarith [pi_pos]
  have hcont : ContinuousOn g (Set.Icc π (3 * π / 2)) := by fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g π) (g (3 * π / 2)) := by
    refine ⟨?_, ?_⟩
    · dsimp [g]
      rw [mul_cos_sub_sin_pi]
      linarith [pi_pos]
    · dsimp [g]
      rw [mul_cos_sub_sin_three_pi_div_two]
      norm_num
  obtain ⟨x, hx_Icc, hxg⟩ := intermediate_value_Icc hpi_le hcont h0_mem
  have hx_ne_pi : x ≠ π := by
    rintro rfl
    dsimp [g] at hxg
    rw [mul_cos_sub_sin_pi] at hxg
    linarith [pi_pos]
  have hx_ne_top : x ≠ 3 * π / 2 := by
    rintro rfl
    dsimp [g] at hxg
    rw [mul_cos_sub_sin_three_pi_div_two] at hxg
    norm_num at hxg
  have hx_Ioo : x ∈ Set.Ioo π (3 * π / 2) :=
    ⟨lt_of_le_of_ne hx_Icc.1 hx_ne_pi.symm, lt_of_le_of_ne hx_Icc.2 hx_ne_top⟩
  have hx_ne_zero : x ≠ 0 := (lt_trans pi_pos hx_Ioo.1).ne'
  have hx_cos : cos x ≠ 0 := (cos_neg_of_mem_Ioo_pi_three_pi_div_two hx_Ioo).ne
  have hxtan : tan x = x := by
    rw [tan_eq_self_iff_deriv_sinc_eq_zero hx_ne_zero hx_cos, deriv_sinc_eq_zero_iff hx_ne_zero]
    exact hxg
  refine ⟨x, ⟨hx_Ioo, hxtan⟩, ?_⟩
  rintro y ⟨hy_Ioo, hytan⟩
  have hy_ne_zero : y ≠ 0 := (lt_trans pi_pos hy_Ioo.1).ne'
  have hy_cos : cos y ≠ 0 := (cos_neg_of_mem_Ioo_pi_three_pi_div_two hy_Ioo).ne
  have hyg : g y = 0 := by
    rw [← deriv_sinc_eq_zero_iff hy_ne_zero,
      ← tan_eq_self_iff_deriv_sinc_eq_zero hy_ne_zero hy_cos]
    exact hytan
  have hy_mem : y ∈ Set.Icc π (2 * π) := ⟨hy_Ioo.1.le, by linarith [hy_Ioo.2, pi_pos]⟩
  have hx_mem : x ∈ Set.Icc π (2 * π) := ⟨hx_Ioo.1.le, by linarith [hx_Ioo.2, pi_pos]⟩
  exact strictMonoOn_mul_cos_sub_sin_Icc.injOn hy_mem hx_mem (hyg.trans hxg.symm)

/-- The unique critical point of `Real.sinc` in `(π, 3 * π / 2)`, solving `tan x = x`. -/
noncomputable def sincFirstMinPoint : ℝ :=
  Classical.choose existsUnique_tan_eq_self_Ioo_pi_three_pi_div_two.exists

/-- Defining specification of `Real.sincFirstMinPoint`. -/
theorem sincFirstMinPoint_spec :
    sincFirstMinPoint ∈ Set.Ioo π (3 * π / 2) ∧ tan sincFirstMinPoint = sincFirstMinPoint :=
  Classical.choose_spec existsUnique_tan_eq_self_Ioo_pi_three_pi_div_two.exists

/-- `Real.sincFirstMinPoint` lies in `(π, 3 * π / 2)`. -/
theorem sincFirstMinPoint_mem_Ioo : sincFirstMinPoint ∈ Set.Ioo π (3 * π / 2) :=
  sincFirstMinPoint_spec.1

/-- `π < Real.sincFirstMinPoint`. -/
theorem pi_lt_sincFirstMinPoint : π < sincFirstMinPoint :=
  sincFirstMinPoint_mem_Ioo.1

/-- `Real.sincFirstMinPoint < 3 * π / 2`. -/
theorem sincFirstMinPoint_lt_three_pi_div_two : sincFirstMinPoint < 3 * π / 2 :=
  sincFirstMinPoint_mem_Ioo.2

private lemma sincFirstMinPoint_pos : 0 < sincFirstMinPoint :=
  lt_trans pi_pos pi_lt_sincFirstMinPoint

private lemma sincFirstMinPoint_ne_zero : sincFirstMinPoint ≠ 0 :=
  sincFirstMinPoint_pos.ne'

private lemma cos_sincFirstMinPoint_neg : cos sincFirstMinPoint < 0 :=
  cos_neg_of_mem_Ioo_pi_three_pi_div_two sincFirstMinPoint_mem_Ioo

/-- Fixed-point identity `tan sincFirstMinPoint = sincFirstMinPoint`. -/
@[simp]
theorem tan_sincFirstMinPoint : tan sincFirstMinPoint = sincFirstMinPoint :=
  sincFirstMinPoint_spec.2

/-- `Real.sincFirstMinPoint` is a critical point of `Real.sinc`. -/
@[simp]
theorem deriv_sinc_sincFirstMinPoint : deriv sinc sincFirstMinPoint = 0 :=
  (tan_eq_self_iff_deriv_sinc_eq_zero sincFirstMinPoint_ne_zero
    cos_sincFirstMinPoint_neg.ne).mp tan_sincFirstMinPoint

private lemma mul_cos_sub_sin_sincFirstMinPoint :
    sincFirstMinPoint * cos sincFirstMinPoint - sin sincFirstMinPoint = 0 :=
  (deriv_sinc_eq_zero_iff sincFirstMinPoint_ne_zero).mp deriv_sinc_sincFirstMinPoint

/-- At `Real.sincFirstMinPoint`, `sinc x₁ = cos x₁`. -/
theorem sinc_sincFirstMinPoint_eq_cos :
    sinc sincFirstMinPoint = cos sincFirstMinPoint := by
  have hzero := mul_cos_sub_sin_sincFirstMinPoint
  have hsin : sin sincFirstMinPoint = sincFirstMinPoint * cos sincFirstMinPoint := by linarith
  rw [sinc_of_ne_zero sincFirstMinPoint_ne_zero, hsin,
    mul_div_cancel_left₀ _ sincFirstMinPoint_ne_zero]

/-- Uniqueness characterization of `Real.sincFirstMinPoint` on `(π, 3 * π / 2)`. -/
theorem sincFirstMinPoint_eq_iff {x : ℝ} (hx : x ∈ Set.Ioo π (3 * π / 2)) :
    sincFirstMinPoint = x ↔ tan x = x := by
  constructor
  · rintro rfl
    exact tan_sincFirstMinPoint
  · intro htan
    exact existsUnique_tan_eq_self_Ioo_pi_three_pi_div_two.unique
      sincFirstMinPoint_spec ⟨hx, htan⟩

private lemma sincFirstMinPoint_mem_Icc_pi_two_pi :
    sincFirstMinPoint ∈ Set.Icc π (2 * π) :=
  ⟨pi_lt_sincFirstMinPoint.le, by linarith [sincFirstMinPoint_lt_three_pi_div_two, pi_pos]⟩

/-- `Real.sinc` is strictly decreasing on `[0, sincFirstMinPoint]`. -/
theorem strictAntiOn_sinc_Icc_sincFirstMinPoint :
    StrictAntiOn sinc (Set.Icc 0 sincFirstMinPoint) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 sincFirstMinPoint) continuous_sinc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_sinc_neg_iff hx.1.ne']
  by_cases hxpi : x ≤ π
  · exact mul_cos_sub_sin_neg_of_mem_Ioc ⟨hx.1, hxpi⟩
  · push Not at hxpi
    have hx_mem : x ∈ Set.Icc π (2 * π) :=
      ⟨hxpi.le, le_trans hx.2.le sincFirstMinPoint_mem_Icc_pi_two_pi.2⟩
    have hlt := strictMonoOn_mul_cos_sub_sin_Icc hx_mem sincFirstMinPoint_mem_Icc_pi_two_pi hx.2
    dsimp only at hlt
    rwa [mul_cos_sub_sin_sincFirstMinPoint] at hlt

/-- `Real.sinc` is strictly increasing on `[sincFirstMinPoint, 2 * π]`. -/
theorem strictMonoOn_sinc_Icc_sincFirstMinPoint_two_pi :
    StrictMonoOn sinc (Set.Icc sincFirstMinPoint (2 * π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc sincFirstMinPoint (2 * π))
    continuous_sinc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hxpos : 0 < x := lt_trans sincFirstMinPoint_pos hx.1
  rw [deriv_sinc_pos_iff hxpos.ne']
  have hx_mem : x ∈ Set.Icc π (2 * π) :=
    ⟨le_trans sincFirstMinPoint_mem_Icc_pi_two_pi.1 hx.1.le, hx.2.le⟩
  have hlt := strictMonoOn_mul_cos_sub_sin_Icc sincFirstMinPoint_mem_Icc_pi_two_pi hx_mem hx.1
  dsimp only at hlt
  rwa [mul_cos_sub_sin_sincFirstMinPoint] at hlt

/-- `Real.sincFirstMinPoint` is a global minimizer of `Real.sinc` on `[0, 2 * π]`. -/
theorem isMinOn_sinc_sincFirstMinPoint :
    IsMinOn sinc (Set.Icc 0 (2 * π)) sincFirstMinPoint := by
  intro x hx
  rcases le_total x sincFirstMinPoint with hle | hle
  · exact strictAntiOn_sinc_Icc_sincFirstMinPoint.antitoneOn
      ⟨hx.1, hle⟩ ⟨sincFirstMinPoint_pos.le, le_rfl⟩ hle
  · exact strictMonoOn_sinc_Icc_sincFirstMinPoint_two_pi.monotoneOn
      ⟨le_rfl, sincFirstMinPoint_mem_Icc_pi_two_pi.2⟩ ⟨hle, hx.2⟩ hle

/-- `Real.sincFirstMinPoint` is the strict unique minimizer of `Real.sinc` on `[0, 2 * π]`. -/
theorem sinc_sincFirstMinPoint_lt_of_ne {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * π))
    (hne : x ≠ sincFirstMinPoint) : sinc sincFirstMinPoint < sinc x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_sinc_Icc_sincFirstMinPoint ⟨hx.1, hlt.le⟩
      ⟨sincFirstMinPoint_pos.le, le_rfl⟩ hlt
  · exact strictMonoOn_sinc_Icc_sincFirstMinPoint_two_pi
      ⟨le_rfl, sincFirstMinPoint_mem_Icc_pi_two_pi.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- The minimum value `sinc sincFirstMinPoint` is strictly negative. -/
theorem sinc_sincFirstMinPoint_neg : sinc sincFirstMinPoint < 0 := by
  rw [sinc_sincFirstMinPoint_eq_cos]
  exact cos_sincFirstMinPoint_neg

/-! ### Alternating Taylor bounds and certified enclosure for `Real.sincFirstMinPoint` -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hcont : Continuous f) (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ f v := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact hf' t ht.le
  simpa [hf0] using hmono (mem_Ici.mpr le_rfl) hv hv

/-- Degree-4 Taylor upper bound `cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24` for `0 ≤ v`. -/
theorem cos_le_taylor4 {v : ℝ} (hv : 0 ≤ v) :
    cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
      (sin t - (t - t ^ 3 / 6)) t := by
    intro t
    convert ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)) using 1
    norm_num
    ring
  have hnn := nonneg_of_hasDerivAt_nonneg (by fun_prop) hd (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (sin_ge_sub_cube ht)) hv
  linarith

/-- Degree-5 Taylor upper bound `sin v ≤ v - v ^ 3 / 6 + v ^ 5 / 120` for `0 ≤ v`. -/
theorem sin_le_taylor5 {v : ℝ} (hv : 0 ≤ v) :
    sin v ≤ v - v ^ 3 / 6 + v ^ 5 / 120 := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t := by
    intro t
    convert ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)) using 1
    norm_num
    ring
  have hnn := nonneg_of_hasDerivAt_nonneg (by fun_prop) hd (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (cos_le_taylor4 ht)) hv
  linarith

/-- Degree-6 Taylor lower bound `1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 ≤ cos v`
for `0 ≤ v`. -/
theorem taylor6_le_cos {v : ℝ} (hv : 0 ≤ v) :
    1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 ≤ cos v := by
  have hd : ∀ t, HasDerivAt
      (fun t : ℝ ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) t := by
    intro t
    convert ((hasDerivAt_cos t).sub
      ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))) using 1
    norm_num
    ring
  have hnn := nonneg_of_hasDerivAt_nonneg (by fun_prop) hd (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (sin_le_taylor5 ht)) hv
  linarith

/-- Degree-7 Taylor lower bound `v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 ≤ sin v`
for `0 ≤ v`. -/
theorem taylor7_le_sin {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 ≤ sin v := by
  have hd : ∀ t, HasDerivAt
      (fun t : ℝ ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
    intro t
    convert ((hasDerivAt_sin t).sub
      ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))) using 1
    norm_num
    ring
  have hnn := nonneg_of_hasDerivAt_nonneg (by fun_prop) hd (by norm_num)
    (fun t ht ↦ sub_nonneg.mpr (taylor6_le_cos ht)) hv
  linarith

private lemma mul_cos_sub_sin_eq_shift (x : ℝ) :
    x * cos x - sin x = cos (3 * π / 2 - x) - x * sin (3 * π / 2 - x) := by
  have hc : cos x = -sin (3 * π / 2 - x) := by
    rw [← cos_pi_div_two_sub (3 * π / 2 - x), ← cos_add_pi (π / 2 - (3 * π / 2 - x)),
      show π / 2 - (3 * π / 2 - x) + π = x by ring]
  have hs : sin x = -cos (3 * π / 2 - x) := by
    rw [← sin_pi_div_two_sub (3 * π / 2 - x), ← sin_add_pi (π / 2 - (3 * π / 2 - x)),
      show π / 2 - (3 * π / 2 - x) + π = x by ring]
  rw [hc, hs]
  ring

/-- Certified lower bound `4.493409 < Real.sincFirstMinPoint`. -/
theorem sincFirstMinPoint_gt : (4.493409 : ℝ) < sincFirstMinPoint := by
  have hpi_lo : (3.14159265 : ℝ) < π := by linarith [pi_gt_d20]
  have hpi_hi : π < 3.14159266 := by linarith [pi_lt_d20]
  let x₁ : ℝ := 4.493409
  let v₁ : ℝ := 0.218979975
  have hv₁_nonneg : 0 ≤ v₁ := by norm_num [v₁]
  have hv₁_le_v : v₁ ≤ 3 * π / 2 - x₁ := by
    dsimp [v₁, x₁]
    linarith [hpi_lo]
  have hv_le_half_pi : 3 * π / 2 - x₁ ≤ π / 2 := by
    dsimp [x₁]
    linarith [hpi_hi]
  have hcos_le : cos (3 * π / 2 - x₁) ≤ cos v₁ :=
    strictAntiOn_cos.antitoneOn
      ⟨hv₁_nonneg, le_trans hv₁_le_v (le_trans hv_le_half_pi (by linarith [pi_pos]))⟩
      ⟨le_trans hv₁_nonneg hv₁_le_v, le_trans hv_le_half_pi (by linarith [pi_pos])⟩ hv₁_le_v
  have hsin_ge : sin v₁ ≤ sin (3 * π / 2 - x₁) :=
    strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos, hv₁_nonneg], le_trans hv₁_le_v hv_le_half_pi⟩
      ⟨by linarith [pi_pos, hv₁_nonneg, hv₁_le_v], hv_le_half_pi⟩ hv₁_le_v
  have hgx₁ : x₁ * cos x₁ - sin x₁ < 0 := by
    rw [mul_cos_sub_sin_eq_shift]
    have hx₁_nonneg : (0 : ℝ) ≤ x₁ := by norm_num [x₁]
    have h1 : cos (3 * π / 2 - x₁) - x₁ * sin (3 * π / 2 - x₁) ≤ cos v₁ - x₁ * sin v₁ := by
      nlinarith
    have h2 : cos v₁ ≤ 1 - v₁ ^ 2 / 2 + v₁ ^ 4 / 24 := cos_le_taylor4 hv₁_nonneg
    have h3 : v₁ - v₁ ^ 3 / 6 + v₁ ^ 5 / 120 - v₁ ^ 7 / 5040 ≤ sin v₁ :=
      taylor7_le_sin hv₁_nonneg
    have h4 : (1 - v₁ ^ 2 / 2 + v₁ ^ 4 / 24) -
        x₁ * (v₁ - v₁ ^ 3 / 6 + v₁ ^ 5 / 120 - v₁ ^ 7 / 5040) < 0 := by
      norm_num [v₁, x₁]
    nlinarith
  have hx₁_mem : x₁ ∈ Set.Icc π (2 * π) :=
    ⟨by dsimp [x₁]; linarith [hpi_hi], by dsimp [x₁]; linarith [hpi_lo]⟩
  by_contra hnot
  push Not at hnot
  have hle := strictMonoOn_mul_cos_sub_sin_Icc.monotoneOn
    sincFirstMinPoint_mem_Icc_pi_two_pi hx₁_mem hnot
  rw [mul_cos_sub_sin_sincFirstMinPoint] at hle
  linarith

/-- Certified upper bound `Real.sincFirstMinPoint < 4.493410`. -/
theorem sincFirstMinPoint_lt : sincFirstMinPoint < (4.493410 : ℝ) := by
  have hpi_lo : (3.14159265 : ℝ) < π := by linarith [pi_gt_d20]
  have hpi_hi : π < 3.14159266 := by linarith [pi_lt_d20]
  let x₂ : ℝ := 4.493410
  let v₂ : ℝ := 0.21897899
  have hv_nonneg : 0 ≤ 3 * π / 2 - x₂ := by
    dsimp [x₂]
    linarith [hpi_lo]
  have hv_le_v₂ : 3 * π / 2 - x₂ ≤ v₂ := by
    dsimp [v₂, x₂]
    linarith [hpi_hi]
  have hv₂_nonneg : 0 ≤ v₂ := le_trans hv_nonneg hv_le_v₂
  have hv₂_le_half_pi : v₂ ≤ π / 2 := by
    dsimp [v₂]
    linarith [hpi_lo]
  have hcos_ge : cos v₂ ≤ cos (3 * π / 2 - x₂) :=
    strictAntiOn_cos.antitoneOn
      ⟨hv_nonneg, le_trans hv_le_v₂ (le_trans hv₂_le_half_pi (by linarith [pi_pos]))⟩
      ⟨hv₂_nonneg, le_trans hv₂_le_half_pi (by linarith [pi_pos])⟩ hv_le_v₂
  have hsin_le : sin (3 * π / 2 - x₂) ≤ sin v₂ :=
    strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos, hv_nonneg], le_trans hv_le_v₂ hv₂_le_half_pi⟩
      ⟨by linarith [pi_pos, hv₂_nonneg], hv₂_le_half_pi⟩ hv_le_v₂
  have hgx₂ : 0 < x₂ * cos x₂ - sin x₂ := by
    rw [mul_cos_sub_sin_eq_shift]
    have hx₂_nonneg : (0 : ℝ) ≤ x₂ := by norm_num [x₂]
    have h1 : cos v₂ - x₂ * sin v₂ ≤ cos (3 * π / 2 - x₂) - x₂ * sin (3 * π / 2 - x₂) := by
      nlinarith
    have h2 : 1 - v₂ ^ 2 / 2 + v₂ ^ 4 / 24 - v₂ ^ 6 / 720 ≤ cos v₂ :=
      taylor6_le_cos hv₂_nonneg
    have h3 : sin v₂ ≤ v₂ - v₂ ^ 3 / 6 + v₂ ^ 5 / 120 := sin_le_taylor5 hv₂_nonneg
    have h4 : 0 < (1 - v₂ ^ 2 / 2 + v₂ ^ 4 / 24 - v₂ ^ 6 / 720) -
        x₂ * (v₂ - v₂ ^ 3 / 6 + v₂ ^ 5 / 120) := by
      norm_num [v₂, x₂]
    nlinarith
  have hx₂_mem : x₂ ∈ Set.Icc π (2 * π) :=
    ⟨by dsimp [x₂]; linarith [hpi_hi], by dsimp [x₂]; linarith [hpi_lo]⟩
  by_contra hnot
  push Not at hnot
  have hle := strictMonoOn_mul_cos_sub_sin_Icc.monotoneOn
    hx₂_mem sincFirstMinPoint_mem_Icc_pi_two_pi hnot
  rw [mul_cos_sub_sin_sincFirstMinPoint] at hle
  linarith

/-- Two-sided decimal enclosure `4.493409 < Real.sincFirstMinPoint < 4.493410`. -/
theorem sincFirstMinPoint_bounds :
    (4.493409 : ℝ) < sincFirstMinPoint ∧ sincFirstMinPoint < (4.493410 : ℝ) :=
  ⟨sincFirstMinPoint_gt, sincFirstMinPoint_lt⟩

/-- Certified rational approximation of `Real.sincFirstMinPoint / (4 * π)` to within `1e-6`. -/
theorem abs_sincFirstMinPoint_div_four_pi_sub_lt :
    |sincFirstMinPoint / (4 * π) - 0.3575741632810507| < 1e-6 := by
  have hlo : (4.493409 : ℝ) < sincFirstMinPoint := sincFirstMinPoint_gt
  have hhi : sincFirstMinPoint < 4.493410 := sincFirstMinPoint_lt
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < 3.141593 := pi_lt_d6
  have hq_lo : (4.493409 : ℝ) / (4 * 3.141593) < sincFirstMinPoint / (4 * π) := by
    have h1 : (4.493409 : ℝ) / (4 * 3.141593) < (4.493409 : ℝ) / (4 * π) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h2 : (4.493409 : ℝ) / (4 * π) < sincFirstMinPoint / (4 * π) :=
      div_lt_div_of_pos_right hlo (by positivity)
    exact lt_trans h1 h2
  have hq_hi : sincFirstMinPoint / (4 * π) < (4.493410 : ℝ) / (4 * 3.141592) := by
    have h1 : sincFirstMinPoint / (4 * π) < (4.493410 : ℝ) / (4 * π) :=
      div_lt_div_of_pos_right hhi (by positivity)
    have h2 : (4.493410 : ℝ) / (4 * π) < (4.493410 : ℝ) / (4 * 3.141592) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    exact lt_trans h1 h2
  rw [abs_sub_lt_iff]
  constructor <;> norm_num at * <;> linarith

end Real
