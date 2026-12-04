module

public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Principal Real Branch of the Lambert W Function

This module constructs the principal real branch `W_0 : [-e⁻¹, ∞) → [-1, ∞)` of the Lambert `W`
function as the inverse of the strictly increasing function `w ↦ w * exp w` on `[-1, ∞)`, proves
its defining identities, strict monotonicity, order characterizations, and continuity, establishes
six-decimal bounds on the omega constant `Ω = W_0(1) ∈ (0.567143, 0.567144)`, and solves the
transcendental equation `1 - exp (-ξ) = a * (1 - ξ)` in closed form via `W_0`, all under standard
Lean axioms.

## Main definitions

* `PaperLib.Real.lambertW0`: the principal real branch `W_0(x) ∈ [-1, ∞)` for `x ≥ -exp (-1)`
  (defaulting to `0` outside `[-exp (-1), ∞)`).

## Main results

* `PaperLib.Real.strictMonoOn_mul_exp`: `w ↦ w * exp w` is strictly increasing on `[-1, ∞)`.
* `PaperLib.Real.lambertW0_mul_exp`: `lambertW0 x * exp (lambertW0 x) = x` for `-exp (-1) ≤ x`.
* `PaperLib.Real.lambertW0_self_mul_exp`: `lambertW0 (w * exp w) = w` for `-1 ≤ w`.
* `PaperLib.Real.eq_lambertW0_iff`: `w = lambertW0 x ↔ -1 ≤ w ∧ w * exp w = x`.
* `PaperLib.Real.strictMonoOn_lambertW0` and `PaperLib.Real.continuousOn_lambertW0`: strict
  monotonicity and continuity on `[-exp (-1), ∞)`.
* `PaperLib.Real.lambertW0_one_bounds`: `567143 / 1000000 < lambertW0 1 < 567144 / 1000000`.
* `PaperLib.Real.one_sub_exp_neg_eq_mul_one_sub_iff`: exact solution of
  `1 - exp (-ξ) = a * (1 - ξ)` for `0 < a`.

## References

* R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey, and D. E. Knuth, "On the Lambert `W`
  function", *Advances in Computational Mathematics* **5** (1996), no. 1, 329–359,
  doi:10.1007/BF02124750.
-/

public section

namespace PaperLib.Real

open Set _root_.Real

/-- The function `w ↦ w * exp w` is strictly increasing on `[-1, ∞)`. -/
theorem strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ ↦ w * exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ fun w hw ↦ ?_
  · exact (continuous_id.mul continuous_exp).continuousOn
  · rw [interior_Ici] at hw
    have hd : HasDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
      (hasDerivAt_id w).mul (hasDerivAt_exp w)
    rw [hd.deriv, show 1 * exp w + w * exp w = (w + 1) * exp w by ring]
    exact mul_pos (by linarith [mem_Ioi.mp hw]) (exp_pos w)

/-- For every `w ≥ -1`, `w * exp w ≥ -exp (-1)`. -/
theorem neg_exp_neg_one_le_mul_exp {w : ℝ} (hw : -1 ≤ w) : -exp (-1) ≤ w * exp w := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · linarith
  · have h1 : (-1 : ℝ) ∈ Ici (-1 : ℝ) := le_rfl
    have hlt' : (-1 : ℝ) * exp (-1) < w * exp w := strictMonoOn_mul_exp h1 hw hlt
    linarith

private lemma exists_mul_exp_eq {x : ℝ} (hx : -exp (-1) ≤ x) :
    ∃ w : ℝ, -1 ≤ w ∧ w * exp w = x := by
  set b : ℝ := max x 0
  have hb_ge : -1 ≤ b := le_trans (by norm_num) (le_max_right x 0)
  have hcont : ContinuousOn (fun w : ℝ ↦ w * exp w) (Icc (-1) b) :=
    (continuous_id.mul continuous_exp).continuousOn
  have hleft : (-1 : ℝ) * exp (-1) ≤ x := by linarith
  have hright : x ≤ b * exp b := by
    have hb0 : 0 ≤ b := le_max_right x 0
    have hxb : x ≤ b := le_max_left x 0
    have hexp : 1 ≤ exp b := one_le_exp hb0
    nlinarith
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc hb_ge hcont ⟨hleft, hright⟩
  exact ⟨w, hw.1, hwx⟩

/-- The principal real branch `W_0(x)` of the Lambert `W` function: for `x ≥ -exp (-1)`, the
unique `w ≥ -1` such that `w * exp w = x` (returning `0` when `x < -exp (-1)`). -/
noncomputable def lambertW0 (x : ℝ) : ℝ :=
  if h : -exp (-1) ≤ x then (exists_mul_exp_eq h).choose else 0

/-- On its domain `[-exp (-1), ∞)`, `lambertW0 x ≥ -1`. -/
theorem neg_one_le_lambertW0 {x : ℝ} (hx : -exp (-1) ≤ x) : -1 ≤ lambertW0 x := by
  simp only [lambertW0, dite_eq_left hx]
  exact (exists_mul_exp_eq hx).choose_spec.1

/-- Defining functional equation of the principal Lambert `W` branch:
`lambertW0 x * exp (lambertW0 x) = x` for `-exp (-1) ≤ x`. -/
theorem lambertW0_mul_exp {x : ℝ} (hx : -exp (-1) ≤ x) :
    lambertW0 x * exp (lambertW0 x) = x := by
  simp only [lambertW0, dite_eq_left hx]
  exact (exists_mul_exp_eq hx).choose_spec.2

/-- Left-inverse identity on `[-1, ∞)`: `lambertW0 (w * exp w) = w`. -/
@[simp]
theorem lambertW0_self_mul_exp {w : ℝ} (hw : -1 ≤ w) :
    lambertW0 (w * exp w) = w := by
  have hx : -exp (-1) ≤ w * exp w := neg_exp_neg_one_le_mul_exp hw
  exact strictMonoOn_mul_exp.injOn (neg_one_le_lambertW0 hx) hw (lambertW0_mul_exp hx)

/-- Characterization of `lambertW0 x` for `x ≥ -exp (-1)`. -/
theorem eq_lambertW0_iff {x w : ℝ} (hx : -exp (-1) ≤ x) :
    w = lambertW0 x ↔ -1 ≤ w ∧ w * exp w = x := by
  refine ⟨?_, fun ⟨hw, hwx⟩ ↦ by rw [← hwx, lambertW0_self_mul_exp hw]⟩
  rintro rfl
  exact ⟨neg_one_le_lambertW0 hx, lambertW0_mul_exp hx⟩

@[simp]
theorem lambertW0_zero : lambertW0 0 = 0 := by
  simpa using lambertW0_self_mul_exp (w := 0) (by norm_num)

@[simp]
theorem lambertW0_neg_exp_neg_one : lambertW0 (-exp (-1)) = -1 := by
  simpa using lambertW0_self_mul_exp (w := -1) le_rfl

@[simp]
theorem lambertW0_exp_one : lambertW0 (exp 1) = 1 := by
  simpa using lambertW0_self_mul_exp (w := 1) (by norm_num)

/-- Order characterization `lambertW0 x ≤ w ↔ x ≤ w * exp w` on the principal branch. -/
theorem lambertW0_le_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x ≤ w ↔ x ≤ w * exp w := by
  rw [← strictMonoOn_mul_exp.le_iff_le (neg_one_le_lambertW0 hx) hw, lambertW0_mul_exp hx]

/-- Strict upper-bound characterization `lambertW0 x < w ↔ x < w * exp w`. -/
theorem lambertW0_lt_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x < w ↔ x < w * exp w := by
  rw [← strictMonoOn_mul_exp.lt_iff_lt (neg_one_le_lambertW0 hx) hw, lambertW0_mul_exp hx]

/-- Strict lower-bound characterization `w < lambertW0 x ↔ w * exp w < x`. -/
theorem lt_lambertW0_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hw : -1 ≤ w) :
    w < lambertW0 x ↔ w * exp w < x := by
  rw [← strictMonoOn_mul_exp.lt_iff_lt hw (neg_one_le_lambertW0 hx), lambertW0_mul_exp hx]

/-- The principal branch `lambertW0` is strictly increasing on `[-exp (-1), ∞)`. -/
@[gcongr]
theorem strictMonoOn_lambertW0 : StrictMonoOn lambertW0 (Ici (-exp (-1))) := by
  intro x hx y hy hxy
  rw [lt_lambertW0_iff hy (neg_one_le_lambertW0 hx), lambertW0_mul_exp hx]
  exact hxy

/-- For `x > 0`, `lambertW0 x > 0`. -/
theorem lambertW0_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW0 x := by
  have hx' : -exp (-1) ≤ x := by linarith [exp_pos (-1)]
  rwa [lt_lambertW0_iff hx' (by norm_num), zero_mul]

/-- The principal branch `lambertW0` is continuous on `[-exp (-1), ∞)`. -/
theorem continuousOn_lambertW0 : ContinuousOn lambertW0 (Ici (-exp (-1))) := by
  rw [continuousOn_iff]
  intro x hx U hU hxU
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU (lambertW0 x) hxU
  set w := lambertW0 x
  have hw : -1 ≤ w := neg_one_le_lambertW0 hx
  have hhi_lt : x < (w + ε / 2) * exp (w + ε / 2) :=
    (lambertW0_lt_iff hx (by linarith)).mp (by linarith)
  by_cases hw_eq : w = -1
  · refine ⟨Iio ((w + ε / 2) * exp (w + ε / 2)), isOpen_Iio, hhi_lt, fun y ⟨hy_lt, hy_ci⟩ ↦ ?_⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : -1 ≤ lambertW0 y := neg_one_le_lambertW0 hy_ci
    have h2 : lambertW0 y < w + ε / 2 :=
      (lambertW0_lt_iff hy_ci (by linarith)).mpr hy_lt
    exact ⟨by linarith, by linarith⟩
  · set wlo := max (-1) (w - ε / 2)
    have hwlo_ge : -1 ≤ wlo := le_max_left _ _
    have hwlo_lt : wlo < w := max_lt (lt_of_le_of_ne hw (Ne.symm hw_eq)) (by linarith)
    have hlo_lt : wlo * exp wlo < x := (lt_lambertW0_iff hx hwlo_ge).mp hwlo_lt
    refine ⟨Ioo (wlo * exp wlo) ((w + ε / 2) * exp (w + ε / 2)), isOpen_Ioo, ⟨hlo_lt, hhi_lt⟩,
      fun y ⟨⟨hy_lo, hy_hi⟩, hy_ci⟩ ↦ ?_⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : wlo < lambertW0 y := (lt_lambertW0_iff hy_ci hwlo_ge).mpr hy_lo
    have h2 : lambertW0 y < w + ε / 2 := (lambertW0_lt_iff hy_ci (by linarith)).mpr hy_hi
    have h3 : w - ε / 2 ≤ wlo := le_max_right _ _
    exact ⟨by linarith, by linarith⟩

/-- Exponential identity `exp (-lambertW0 1) = lambertW0 1` for the omega constant `Ω = W_0(1)`. -/
theorem exp_neg_lambertW0_one : exp (-lambertW0 1) = lambertW0 1 := by
  have h1 : -exp (-1) ≤ (1 : ℝ) := by linarith [exp_pos (-1)]
  have hmul := lambertW0_mul_exp h1
  rw [exp_neg]
  have hne : exp (lambertW0 1) ≠ 0 := (exp_pos _).ne'
  field_simp
  linarith

/-- Six-decimal enclosure of the omega constant:
`567143 / 1000000 < lambertW0 1 < 567144 / 1000000`. -/
theorem lambertW0_one_bounds :
    (567143 / 1000000 : ℝ) < lambertW0 1 ∧ lambertW0 1 < (567144 / 1000000 : ℝ) := by
  have hdom : -exp (-1) ≤ (1 : ℝ) := by linarith [exp_pos (-1)]
  constructor
  · rw [lt_lambertW0_iff hdom (by norm_num)]
    set u : ℝ := 567143 / 1000000
    have hsum := Real.exp_bound (x := u) (by norm_num [u]) (n := 8) (by norm_num)
    rw [abs_le] at hsum
    have hhi : exp u < (17632224 / 10000000 : ℝ) := by
      have h2 := hsum.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, _root_.Nat.factorial] at h2
      norm_num [u] at h2
      linarith
    have hu_pos : 0 < u := by norm_num [u]
    calc u * exp u < u * (17632224 / 10000000) := mul_lt_mul_of_pos_left hhi hu_pos
      _ < 1 := by norm_num [u]
  · rw [lambertW0_lt_iff hdom (by norm_num)]
    set v : ℝ := 567144 / 1000000
    have hsum := Real.exp_bound (x := v) (by norm_num [v]) (n := 8) (by norm_num)
    rw [abs_le] at hsum
    have hlo : (1763223 / 1000000 : ℝ) < exp v := by
      have h1 := hsum.1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, _root_.Nat.factorial] at h1
      norm_num [v] at h1
      have hv_eq : (70893 / 125000 : ℝ) = v := by norm_num [v]
      rw [hv_eq] at h1
      linarith
    have hv_pos : 0 < v := by norm_num [v]
    calc (1 : ℝ) < v * (1763223 / 1000000) := by norm_num [v]
      _ < v * exp v := mul_lt_mul_of_pos_left hlo hv_pos

/-- Exact solution of `1 - exp (-ξ) = a * (1 - ξ)` for `a > 0`: the unique real root is
`ξ = lambertW0 (a⁻¹ * exp (a⁻¹ - 1)) - a⁻¹ + 1`. -/
theorem one_sub_exp_neg_eq_mul_one_sub_iff {a ξ : ℝ} (ha : 0 < a) :
    1 - exp (-ξ) = a * (1 - ξ) ↔
      ξ = lambertW0 (a⁻¹ * exp (a⁻¹ - 1)) - a⁻¹ + 1 := by
  set z : ℝ := a⁻¹ * exp (a⁻¹ - 1)
  have hz_pos : 0 < z := mul_pos (inv_pos.mpr ha) (exp_pos _)
  have hz_dom : -exp (-1) ≤ z := by linarith [exp_pos (-1)]
  have hne_a : a ≠ 0 := ha.ne'
  constructor
  · intro h
    have hexp_eq : exp (-ξ) = a * (ξ + a⁻¹ - 1) := by
      have : a * (ξ + a⁻¹ - 1) = 1 - a * (1 - ξ) := by field_simp; ring
      linarith
    set w : ℝ := ξ + a⁻¹ - 1
    have hw_pos : 0 < w := by
      have : 0 < a * w := hexp_eq ▸ exp_pos (-ξ)
      exact pos_of_mul_pos_right this ha.le
    have hwe : w * exp w = z := by
      have hξ : -ξ = (a⁻¹ - 1) - w := by simp only [w]; ring
      rw [hξ, exp_sub, div_eq_iff (exp_pos w).ne'] at hexp_eq
      simp only [z]
      rw [hexp_eq]
      field_simp
    have hw_eq : w = lambertW0 z := (eq_lambertW0_iff hz_dom).mpr ⟨by linarith, hwe⟩
    linarith
  · rintro rfl
    set w := lambertW0 z
    have hwe : w * exp w = z := lambertW0_mul_exp hz_dom
    have hneg : -(w - a⁻¹ + 1) = (a⁻¹ - 1) - w := by ring
    have hexp_val : exp (-(w - a⁻¹ + 1)) = a * w := by
      rw [hneg, exp_sub, div_eq_iff (exp_pos w).ne']
      have : exp (a⁻¹ - 1) = a * z := by simp only [z]; field_simp
      rw [this, ← hwe]
      ring
    rw [hexp_val]
    have : a * (1 - (w - a⁻¹ + 1)) = 1 - a * w := by field_simp; ring
    linarith

/-- Special case `a = 1`: `1 - exp (-ξ) = 1 - ξ ↔ ξ = lambertW0 1`. -/
theorem one_sub_exp_neg_eq_one_sub_iff {ξ : ℝ} :
    1 - exp (-ξ) = 1 - ξ ↔ ξ = lambertW0 1 := by
  simpa using one_sub_exp_neg_eq_mul_one_sub_iff (a := 1) (ξ := ξ) zero_lt_one

example : (432856 / 1000000 : ℝ) < 1 - lambertW0 1 ∧
    1 - lambertW0 1 < (432857 / 1000000 : ℝ) := by
  have h := lambertW0_one_bounds
  exact ⟨by linarith, by linarith⟩

end PaperLib.Real
