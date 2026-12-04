module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Asymptotic Limits of Exponential Shift Integral Equations

Formalization of Chen–Guo (2003, Lemma 3.4) for bounded continuous solutions of the exponential
shift integral equation
`c * θ x = d * exp (∫ s in x..(x + 1), θ s) + d * exp (∫ s in x..(x - 1), θ s) + B + r x`
with `c ≠ 0`, `d > 0`, and `r x → 0`, showing convergence at `+∞` and `-∞` to roots of the
characteristic function `expShiftChar c d B ω = d * (exp ω + exp (-ω)) + B - c * ω`.

## Main declarations

* `PaperLib.Lattice.expShiftChar`, `PaperLib.Lattice.expShiftChar_def`,
  `PaperLib.Lattice.expShiftChar_zero`, `PaperLib.Lattice.expShiftChar_neg_neg`,
  `PaperLib.Lattice.continuous_expShiftChar`, `PaperLib.Lattice.hasDerivAt_expShiftChar`,
  `PaperLib.Lattice.strictConvexOn_expShiftChar`,
  `PaperLib.Lattice.expShiftChar_lt_zero_of_mem_Ioo`,
  `PaperLib.Lattice.expShiftChar_nonpos_of_mem_Icc`:
  the characteristic function `d * (exp ω + exp (-ω)) + B - c * ω`, derivatives, and strict
  convexity.
* `PaperLib.Lattice.hasDerivAt_of_autonomous_exp_shift`,
  `PaperLib.Lattice.eq_const_of_autonomous_exp_shift_eq_upper`,
  `PaperLib.Lattice.eq_const_of_autonomous_exp_shift_eq_lower`:
  differentiability and strong maximum and minimum principles for bounded autonomous solutions.
* `PaperLib.Lattice.exists_subseq_autonomous_exp_shift`:
  Arzelà–Ascoli compactness of translates yielding locally uniformly convergent autonomous limits.
* `PaperLib.Lattice.tendsto_atTop_of_exp_shift_integral`,
  `PaperLib.Lattice.tendsto_atBot_of_exp_shift_integral`,
  `PaperLib.Lattice.tendsto_atTop_of_autonomous_exp_shift_integral`,
  `PaperLib.Lattice.tendsto_atBot_of_autonomous_exp_shift_integral`:
  convergence at `+∞` and `-∞` to a root of `expShiftChar c d B` for asymptotically autonomous
  and autonomous bounded continuous solutions.
* `PaperLib.Lattice.exists_autonomous_exp_shift_const`,
  `PaperLib.Lattice.exists_nonconst_exp_shift_tendsto_atTop`,
  `PaperLib.Lattice.exists_autonomous_exp_shift_zero_speed_not_tendsto`,
  `PaperLib.Lattice.exists_exp_shift_bounded_remainder_not_tendsto`:
  constant and non-constant converging witnesses together with sharpness counterexamples for
  `c ≠ 0` and `Tendsto r atTop (𝓝 0)`.

## References

* X. Chen and J.-S. Guo, *Uniqueness and existence of traveling waves for discrete quasilinear
  monostable dynamics*, Mathematische Annalen (2003), DOI `10.1007/s00208-003-0414-0`.
* X. Chen, S.-C. Fu, and J.-S. Guo, *Uniqueness and Asymptotics of Traveling Waves of Monostable
  Dynamics on Lattices*, SIAM Journal on Mathematical Analysis (2006),
  DOI `10.1137/050627824`.
* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical
  Surveys and Monographs, American Mathematical Society (1999), DOI `10.1090/surv/072`.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge University Press (2000),
  DOI `10.1017/cbo9780511470967`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped NNReal
namespace PaperLib.Lattice

/-! ### Characteristic Function and Strict Convexity -/

section Characteristic

/-- Characteristic function `d * (exp ω + exp (-ω)) + B - c * ω` associated with the
exponential shift integral equation. -/
def expShiftChar (c d B ω : ℝ) : ℝ :=
  d * (Real.exp ω + Real.exp (-ω)) + B - c * ω

/-- Unfolds `PaperLib.Lattice.expShiftChar`. -/
theorem expShiftChar_def (c d B ω : ℝ) :
    expShiftChar c d B ω = d * (Real.exp ω + Real.exp (-ω)) + B - c * ω := by rfl

@[simp, grind =]
theorem expShiftChar_zero (c d B : ℝ) : expShiftChar c d B 0 = 2 * d + B := by
  simp [expShiftChar_def]; ring

@[simp, grind =]
theorem expShiftChar_neg_neg (c d B ω : ℝ) :
    expShiftChar (-c) d B (-ω) = expShiftChar c d B ω := by
  simp only [expShiftChar_def, neg_neg, neg_mul, mul_neg]; ring

/-- Continuity of `ω ↦ expShiftChar c d B ω`. -/
theorem continuous_expShiftChar (c d B : ℝ) : Continuous (expShiftChar c d B) := by
  unfold expShiftChar
  fun_prop

/-- First derivative of `ω ↦ expShiftChar c d B ω`. -/
theorem hasDerivAt_expShiftChar (c d B ω : ℝ) :
    HasDerivAt (expShiftChar c d B) (d * (Real.exp ω - Real.exp (-ω)) - c) ω := by
  have h1 : HasDerivAt Real.exp (Real.exp ω) ω := Real.hasDerivAt_exp ω
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-ω) * (-1)) ω :=
    (Real.hasDerivAt_exp (-ω)).comp ω (hasDerivAt_neg ω)
  have h3 := (((h1.fun_add h2).const_mul d).add_const B).fun_sub ((hasDerivAt_id' ω).const_mul c)
  exact h3.congr_deriv (by ring)

/-- When `d > 0`, `expShiftChar c d B` is strictly convex on `ℝ`. -/
theorem strictConvexOn_expShiftChar {d : ℝ} (hd : 0 < d) (c B : ℝ) :
    StrictConvexOn ℝ Set.univ (expShiftChar c d B) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_expShiftChar c d B) ?_
  have hderiv : deriv (expShiftChar c d B) = fun ω ↦ d * (Real.exp ω - Real.exp (-ω)) - c :=
    funext fun ω ↦ (hasDerivAt_expShiftChar c d B ω).deriv
  rw [hderiv]
  intro x y hxy
  have h1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have h2 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  nlinarith

/-- On an open interval `(m, M)` between two nonpositive values of `expShiftChar c d B`,
`expShiftChar c d B` is strictly negative whenever `d > 0`. -/
theorem expShiftChar_lt_zero_of_mem_Ioo {c d B m M ω : ℝ} (hd : 0 < d)
    (hm : expShiftChar c d B m ≤ 0) (hM : expShiftChar c d B M ≤ 0) (hω : ω ∈ Set.Ioo m M) :
    expShiftChar c d B ω < 0 := by
  have hmM : m < M := hω.1.trans hω.2
  let t : ℝ := (ω - m) / (M - m)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hω.1) (sub_pos.mpr hmM)
  have ht1 : 0 < 1 - t := by
    rw [sub_pos, div_lt_one (sub_pos.mpr hmM)]; exact sub_lt_sub_right hω.2 m
  have hcomb : (1 - t) • m + t • M = ω := by
    simp only [smul_eq_mul, t]; field_simp [(sub_ne_zero.mpr hmM.ne')]; ring
  have hsc := (strictConvexOn_expShiftChar hd c B).2 (mem_univ m) (mem_univ M) hmM.ne ht1 ht0
    (sub_add_cancel 1 t)
  rw [hcomb] at hsc
  have hrhs : (1 - t) • expShiftChar c d B m + t • expShiftChar c d B M ≤ 0 := by
    simp only [smul_eq_mul]; nlinarith
  exact hsc.trans_le hrhs

/-- On `[m, M]` between two nonpositive values of `expShiftChar c d B`, `expShiftChar c d B` is
nonpositive whenever `d > 0`. -/
theorem expShiftChar_nonpos_of_mem_Icc {c d B m M ω : ℝ} (hd : 0 < d)
    (hm : expShiftChar c d B m ≤ 0) (hM : expShiftChar c d B M ≤ 0) (hω : ω ∈ Set.Icc m M) :
    expShiftChar c d B ω ≤ 0 := by
  rcases eq_or_lt_of_le hω.1 with rfl | hmω
  · exact hm
  · rcases eq_or_lt_of_le hω.2 with rfl | hωM
    · exact hM
    · exact (expShiftChar_lt_zero_of_mem_Ioo hd hm hM ⟨hmω, hωM⟩).le

end Characteristic

/-! ### Differentiability and Strong Maximum/Minimum Principles -/

section MaximumPrinciple

private lemma hasDerivAt_intervalIntegral_shift {u : ℝ → ℝ} (hu : Continuous u) (δ y : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in x..(x + δ), u s) (u (y + δ) - u y) y := by
  have h0 : ∀ x : ℝ, HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (u x) x :=
    fun x ↦ (hu.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..(x + δ), u s) (u (y + δ)) y := by
    simpa only [Function.comp_def, mul_one] using
      (h0 (y + δ)).comp y ((hasDerivAt_id' y).add_const δ)
  refine (h1.fun_sub (h0 y)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  exact (intervalIntegral.integral_interval_sub_left
    (hu.intervalIntegrable 0 (x + δ)) (hu.intervalIntegrable 0 x)).symm

private lemma intervalIntegral_unit_le {u : ℝ → ℝ} {K : ℝ} (hu : ∀ s, |u s| ≤ K) (a b : ℝ)
    (hab : |b - a| = 1) : ∫ s in a..b, u s ≤ K := by
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := u) (C := K) (fun s _ ↦ by simpa [Real.norm_eq_abs] using hu s)
  rw [Real.norm_eq_abs, hab, mul_one] at hn
  exact (le_abs_self _).trans hn

/-- Every continuous solution of the autonomous exponential shift integral equation with `c ≠ 0`
is everywhere differentiable with the stated derivative formula. -/
theorem hasDerivAt_of_autonomous_exp_shift {c d B : ℝ} {u : ℝ → ℝ} (hc : c ≠ 0)
    (hu_cont : Continuous u)
    (heq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B) (y : ℝ) :
    HasDerivAt u
      ((d * Real.exp (∫ s in y..(y + 1), u s) * (u (y + 1) - u y) +
        d * Real.exp (∫ s in y..(y - 1), u s) * (u (y - 1) - u y)) / c) y := by
  have hplus := (Real.hasDerivAt_exp (∫ s in y..(y + 1), u s)).comp y
    (hasDerivAt_intervalIntegral_shift hu_cont 1 y)
  have hminus : HasDerivAt (fun x ↦ Real.exp (∫ s in x..(x - 1), u s))
      (Real.exp (∫ s in y..(y - 1), u s) * (u (y - 1) - u y)) y := by
    have hm := (Real.hasDerivAt_exp (∫ s in y..(y + (-1)), u s)).comp y
      (hasDerivAt_intervalIntegral_shift hu_cont (-1) y)
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hm
  have hrhs := ((hplus.const_mul d).fun_add (hminus.const_mul d)).add_const B
  have hu_eq : ∀ x, (d * Real.exp (∫ s in x..(x + 1), u s) +
      d * Real.exp (∫ s in x..(x - 1), u s) + B) / c = u x := fun x ↦ by
    rw [← heq x, mul_div_cancel_left₀ (u x) hc]
  exact ((hrhs.div_const c).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (hu_eq x).symm)).congr_deriv (by ring)

private lemma eq_zero_of_nonneg_of_hasDerivAt_shift {c K₁ : ℝ} (hc : c ≠ 0)
    (w a b : ℝ → ℝ) (hw_nn : ∀ y, 0 ≤ w y) (hw0 : w 0 = 0)
    (ha_pos : ∀ y, 0 < a y) (hb_pos : ∀ y, 0 < b y) (hab_le : ∀ y, a y + b y ≤ K₁)
    (hderiv : ∀ y, HasDerivAt w
      ((a y * (w (y + 1) - w y) + b y * (w (y - 1) - w y)) / c) y) :
    ∀ y, w y = 0 := by
  have hw_int : ∀ k : ℤ, w (k : ℝ) = 0 := by
    have hstep : ∀ y : ℝ, w y = 0 → w (y + 1) = 0 ∧ w (y - 1) = 0 := fun y hy ↦ by
      have hmin : IsLocalMin w y := Filter.Eventually.of_forall fun z ↦ by
        rw [hy]; exact hw_nn z
      have hdz := hmin.hasDerivAt_eq_zero (hderiv y)
      have hnum : a y * w (y + 1) + b y * w (y - 1) = 0 := by
        simpa [hy] using (div_eq_zero_iff.mp hdz).resolve_right hc
      have ha_nn := mul_nonneg (ha_pos y).le (hw_nn (y + 1))
      have hb_nn := mul_nonneg (hb_pos y).le (hw_nn (y - 1))
      exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left (ha_pos y).ne',
        (mul_eq_zero.mp (by linarith)).resolve_left (hb_pos y).ne'⟩
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hw0
    | succ n ih => rw [Int.cast_add, Int.cast_one]; exact (hstep (n : ℝ) ih).1
    | pred n ih =>
      simpa [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using
        (hstep (-(n : ℝ)) (by simpa using ih)).2
  let φ : ℝ → ℝ := fun y ↦ Real.exp ((K₁ / c) * y) * w y
  have hφ_deriv : ∀ y, HasDerivAt φ
      (Real.exp ((K₁ / c) * y) * ((K₁ / c) * w y +
        (a y * (w (y + 1) - w y) + b y * (w (y - 1) - w y)) / c)) y := fun y ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp ((K₁ / c) * x))
        (Real.exp ((K₁ / c) * y) * (K₁ / c)) y := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp ((K₁ / c) * y)).comp y ((hasDerivAt_id' y).const_mul (K₁ / c))
    exact (hexp.fun_mul (hderiv y)).congr_deriv (by ring)
  have hnum_nn : ∀ y, 0 ≤ K₁ * w y + (a y * (w (y + 1) - w y) + b y * (w (y - 1) - w y)) :=
    fun y ↦ by
      have ha_nn := mul_nonneg (ha_pos y).le (hw_nn (y + 1))
      have hb_nn := mul_nonneg (hb_pos y).le (hw_nn (y - 1))
      have hK_ge := mul_le_mul_of_nonneg_right (hab_le y) (hw_nn y)
      linarith
  have hφ_int : ∀ k : ℤ, φ (k : ℝ) = 0 := fun k ↦ by simp [φ, hw_int k]
  have hφ_zero : ∀ y : ℝ, φ y = 0 := fun y ↦ by
    let k : ℤ := ⌊y⌋
    have hky : (k : ℝ) ≤ y := Int.floor_le y
    have hyk : y ≤ ((k + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_one]; exact (Int.lt_floor_add_one y).le
    have hrew : ∀ z, (K₁ / c) * w z +
        (a z * (w (z + 1) - w z) + b z * (w (z - 1) - w z)) / c =
        (K₁ * w z + (a z * (w (z + 1) - w z) + b z * (w (z - 1) - w z))) / c := fun _ ↦ by ring
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hanti : Antitone φ := antitone_of_hasDerivAt_nonpos hφ_deriv fun z ↦
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (hrew z ▸ div_nonpos_of_nonneg_of_nonpos (hnum_nn z) hc_neg.le)
      linarith [hanti hyk, hanti hky, hφ_int (k + 1), hφ_int k]
    · have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hφ_deriv fun z ↦
        mul_nonneg (Real.exp_pos _).le (hrew z ▸ div_nonneg (hnum_nn z) hc_pos.le)
      linarith [hmono hky, hmono hyk, hφ_int k, hφ_int (k + 1)]
  intro y
  exact (mul_eq_zero.mp (hφ_zero y)).resolve_left (Real.exp_pos _).ne'

private lemma shift_exp_sum_le {d K : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hK : ∀ y, |u y| ≤ K)
    (y : ℝ) :
    d * Real.exp (∫ s in y..(y + 1), u s) + d * Real.exp (∫ s in y..(y - 1), u s) ≤
      2 * d * Real.exp K := by
  have h1 := intervalIntegral_unit_le hK y (y + 1) (by norm_num)
  have h2 := intervalIntegral_unit_le hK y (y - 1) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hd.le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hd.le]

/-- **Strong maximum principle for autonomous solutions**: any bounded continuous solution
`u : ℝ → ℝ` bounded above by `M` that attains `M` at some point is identically `M`. -/
theorem eq_const_of_autonomous_exp_shift_eq_upper {c d B M : ℝ} {u : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hu_cont : Continuous u) (hu_bdd : ∃ K, ∀ y, |u y| ≤ K)
    (hM : ∀ y, u y ≤ M)
    (heq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B)
    {y₀ : ℝ} (hy₀ : u y₀ = M) : ∀ y, u y = M := by
  obtain ⟨K, hK⟩ := hu_bdd
  let w : ℝ → ℝ := fun y ↦ M - u (y₀ + y)
  let a : ℝ → ℝ := fun y ↦ d * Real.exp (∫ s in (y₀ + y)..(y₀ + y + 1), u s)
  let b : ℝ → ℝ := fun y ↦ d * Real.exp (∫ s in (y₀ + y)..(y₀ + y - 1), u s)
  have hw_zero := eq_zero_of_nonneg_of_hasDerivAt_shift hc (K₁ := 2 * d * Real.exp K)
    w a b (fun y ↦ sub_nonneg.mpr (hM (y₀ + y))) (by simp [w, hy₀])
    (fun _ ↦ mul_pos hd (Real.exp_pos _)) (fun _ ↦ mul_pos hd (Real.exp_pos _))
    (fun y ↦ shift_exp_sum_le hd hK (y₀ + y)) fun y ↦ by
      have hu' := (hasDerivAt_of_autonomous_exp_shift hc hu_cont heq (y₀ + y)).comp y
        ((hasDerivAt_id' y).const_add y₀)
      exact ((hasDerivAt_const y M).fun_sub hu').congr_deriv
        (by simp only [w, a, b, add_assoc, add_sub_assoc]; ring)
  intro y
  have hwy := hw_zero (y - y₀); simp only [w, add_sub_cancel, sub_eq_zero] at hwy; exact hwy.symm

/-- **Strong minimum principle for autonomous solutions**: any bounded continuous solution
`u : ℝ → ℝ` bounded below by `m` that attains `m` at some point is identically `m`. -/
theorem eq_const_of_autonomous_exp_shift_eq_lower {c d B m : ℝ} {u : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hu_cont : Continuous u) (hu_bdd : ∃ K, ∀ y, |u y| ≤ K)
    (hm : ∀ y, m ≤ u y)
    (heq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B)
    {y₀ : ℝ} (hy₀ : u y₀ = m) : ∀ y, u y = m := by
  obtain ⟨K, hK⟩ := hu_bdd
  let w : ℝ → ℝ := fun y ↦ u (y₀ + y) - m
  let a : ℝ → ℝ := fun y ↦ d * Real.exp (∫ s in (y₀ + y)..(y₀ + y + 1), u s)
  let b : ℝ → ℝ := fun y ↦ d * Real.exp (∫ s in (y₀ + y)..(y₀ + y - 1), u s)
  have hw_zero := eq_zero_of_nonneg_of_hasDerivAt_shift hc (K₁ := 2 * d * Real.exp K)
    w a b (fun y ↦ sub_nonneg.mpr (hm (y₀ + y))) (by simp [w, hy₀])
    (fun _ ↦ mul_pos hd (Real.exp_pos _)) (fun _ ↦ mul_pos hd (Real.exp_pos _))
    (fun y ↦ shift_exp_sum_le hd hK (y₀ + y)) fun y ↦ by
      have hu' := (hasDerivAt_of_autonomous_exp_shift hc hu_cont heq (y₀ + y)).comp y
        ((hasDerivAt_id' y).const_add y₀)
      exact (hu'.sub_const m).congr_deriv
        (by simp only [w, a, b, add_assoc, add_sub_assoc]; ring)
  intro y
  have hwy := hw_zero (y - y₀); simp only [w, add_sub_cancel, sub_eq_zero] at hwy; exact hwy

end MaximumPrinciple

/-! ### Compactness of Translates -/

section Compactness

private lemma bounded_under_of_abs_le {θ : ℝ → ℝ} {x₀ K : ℝ}
    (hθ_bdd : ∀ x ≥ x₀, |θ x| ≤ K) :
    IsBoundedUnder (· ≤ ·) atTop θ ∧ IsBoundedUnder (· ≥ ·) atTop θ :=
  ⟨⟨K, eventually_atTop.2 ⟨x₀, fun x hx ↦ (abs_le.1 (hθ_bdd x hx)).2⟩⟩,
   ⟨-K, eventually_atTop.2 ⟨x₀, fun x hx ↦ (abs_le.1 (hθ_bdd x hx)).1⟩⟩⟩

private lemma abs_le_max_abs_of_mem_Icc {m M x : ℝ} (hx : x ∈ Set.Icc m M) :
    |x| ≤ max |m| |M| :=
  abs_le.2 ⟨by linarith [hx.1, le_max_left |m| |M|, neg_abs_le m],
    hx.2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩

private lemma tendsto_intervalIntegral_translate {θ θext u : ℝ → ℝ} {x₀ : ℝ}
    (hθ_cont : ContinuousOn θ (Set.Ici (x₀ - 1))) (hθext_eq : ∀ s ≥ x₀ - 1, θext s = θ s)
    (hu_cont : Continuous u) {z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (hunif : TendstoLocallyUniformly (fun k y ↦ θ (z k + y)) u atTop)
    (y δ : ℝ) (hδ : |δ| ≤ 1) :
    Tendsto (fun k ↦ ∫ s in y..(y + δ), θext (z k + s)) atTop (𝓝 (∫ s in y..(y + δ), u s)) := by
  have hunif_Icc := (tendstoLocallyUniformly_iff_forall_isCompact.1 hunif)
    (uIcc y (y + δ)) isCompact_uIcc
  have hu_ge : ∀ {k} (_ : x₀ - y ≤ z k), ∀ s ∈ uIcc y (y + δ), x₀ - 1 ≤ z k + s :=
    fun hk s hs ↦ by
      rcases le_or_gt y (y + δ) with hle | hlt
      · rw [uIcc_of_le hle] at hs; linarith [hs.1, abs_le.1 hδ]
      · rw [uIcc_of_ge hlt.le] at hs; linarith [hs.1, abs_le.1 hδ]
  have hpt : Tendsto (fun k ↦ ∫ s in y..(y + δ), θ (z k + s)) atTop
      (𝓝 (∫ s in y..(y + δ), u s)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif_Icc)
      (ε / 2) (half_pos hε))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hz.eventually_ge_atTop (x₀ - y))
    refine ⟨max N1 N2, fun k hk ↦ ?_⟩
    have hint_k : IntervalIntegrable (fun s ↦ θ (z k + s)) volume y (y + δ) :=
      (hθ_cont.comp (continuous_const.add continuous_id).continuousOn
        (hu_ge (hN2 k ((le_max_right N1 N2).trans hk)))).intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_k (hu_cont.intervalIntegrable y (y + δ))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + δ)
      (f := fun s ↦ θ (z k + s) - u s) (C := ε / 2) fun s hs ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN1 k ((le_max_left N1 N2).trans hk) s (Ioc_subset_Icc_self hs)).le
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hnorm
    have hmul : (ε / 2) * |δ| ≤ ε / 2 := by nlinarith [abs_nonneg δ]
    linarith
  refine hpt.congr' ?_
  filter_upwards [hz.eventually_ge_atTop (x₀ - y)] with k hk
  exact intervalIntegral.integral_congr fun s hs ↦ (hθext_eq _ (hu_ge hk s hs)).symm

/-- **Compactness of translates**: for any sequence `xSeq n → +∞`, the translated family
`y ↦ θ (xSeq n + y)` admits a subsequence converging locally uniformly on `ℝ` to a continuous
autonomous solution `u` taking values in `[liminf θ atTop, limsup θ atTop]`. -/
theorem exists_subseq_autonomous_exp_shift {c d B x₀ : ℝ} {θ r : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : ContinuousOn θ (Set.Ici (x₀ - 1)))
    (hθ_bdd : ∃ K, ∀ x ≥ x₀ - 1, |θ x| ≤ K) (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x ≥ x₀, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B + r x)
    {xSeq : ℕ → ℝ} (hx : Tendsto xSeq atTop atTop) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ),
      StrictMono φ ∧
      Continuous u ∧
      TendstoLocallyUniformly (fun k y ↦ θ (xSeq (φ k) + y)) u atTop ∧
      (∀ y, u y ∈ Set.Icc (liminf θ atTop) (limsup θ atTop)) ∧
      (∀ y, c * u y =
        d * Real.exp (∫ s in y..(y + 1), u s) +
          d * Real.exp (∫ s in y..(y - 1), u s) + B) := by
  obtain ⟨K, hK⟩ := hθ_bdd
  have hK_nn : 0 ≤ K := (abs_nonneg (θ (x₀ - 1))).trans (hK (x₀ - 1) le_rfl)
  let θext : ℝ → ℝ := fun s ↦ θ (max s (x₀ - 1))
  have hθext_cont : Continuous θext :=
    hθ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s (x₀ - 1)
  have hθext_bdd : ∀ s : ℝ, |θext s| ≤ K := fun s ↦ hK _ (le_max_right s (x₀ - 1))
  have hθext_eq : ∀ s ≥ x₀ - 1, θext s = θ s := fun s hs ↦ by simp [θext, max_eq_left hs]
  let gext : ℝ → ℝ := fun x ↦
    d * Real.exp (∫ s in x..(x + 1), θext s) +
      d * Real.exp (∫ s in x..(x - 1), θext s) + B
  have hgext_deriv : ∀ x : ℝ, HasDerivAt gext
      (d * Real.exp (∫ s in x..(x + 1), θext s) * (θext (x + 1) - θext x) +
        d * Real.exp (∫ s in x..(x - 1), θext s) * (θext (x - 1) - θext x)) x := fun x ↦ by
    have h1 := (Real.hasDerivAt_exp (∫ s in x..(x + 1), θext s)).comp x
      (hasDerivAt_intervalIntegral_shift hθext_cont 1 x)
    have h2 : HasDerivAt (fun t ↦ Real.exp (∫ s in t..(t - 1), θext s))
        (Real.exp (∫ s in x..(x - 1), θext s) * (θext (x - 1) - θext x)) x := by
      have hm := (Real.hasDerivAt_exp (∫ s in x..(x + (-1)), θext s)).comp x
        (hasDerivAt_intervalIntegral_shift hθext_cont (-1) x)
      simpa only [Function.comp_def, ← sub_eq_add_neg] using hm
    exact (((h1.const_mul d).fun_add (h2.const_mul d)).add_const B).congr_deriv (by ring)
  let L : ℝ := 4 * d * K * Real.exp K
  have hL_nn : 0 ≤ L := by positivity
  let Lnn : ℝ≥0 := ⟨L, hL_nn⟩
  have hI_ext : ∀ x : ℝ,
      ∫ s in x..(x + 1), θext s ≤ K ∧ ∫ s in x..(x - 1), θext s ≤ K := fun x ↦
    ⟨intervalIntegral_unit_le hθext_bdd x (x + 1) (by norm_num),
     intervalIntegral_unit_le hθext_bdd x (x - 1) (by norm_num)⟩
  have hgext_lip : LipschitzWith Lnn gext := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hgext_deriv x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hgext_deriv x).deriv]
    obtain ⟨hI1, hI2⟩ := hI_ext x
    have hd1 : |θext (x + 1) - θext x| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hθext_bdd (x + 1), hθext_bdd x])
    have hd2 : |θext (x - 1) - θext x| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hθext_bdd (x - 1), hθext_bdd x])
    calc |d * Real.exp (∫ s in x..(x + 1), θext s) * (θext (x + 1) - θext x) +
          d * Real.exp (∫ s in x..(x - 1), θext s) * (θext (x - 1) - θext x)|
        ≤ d * Real.exp (∫ s in x..(x + 1), θext s) * |θext (x + 1) - θext x| +
            d * Real.exp (∫ s in x..(x - 1), θext s) * |θext (x - 1) - θext x| := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_of_pos hd, abs_of_pos (Real.exp_pos _)]; rfl
      _ ≤ d * Real.exp K * (2 * K) + d * Real.exp K * (2 * K) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI1) hd.le)
            hd1 (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI2) hd.le)
              hd2 (abs_nonneg _) (by positivity))
      _ = L := by simp only [L]; ring
  let Cg : ℝ := 2 * d * Real.exp K + |B|
  have hgext_bdd : ∀ x : ℝ, gext x ∈ Set.Icc (-Cg) Cg := fun x ↦ by
    apply abs_le.1
    obtain ⟨hI1, hI2⟩ := hI_ext x
    calc |gext x|
        ≤ |d * Real.exp (∫ s in x..(x + 1), θext s)| +
            |d * Real.exp (∫ s in x..(x - 1), θext s)| + |B| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = d * Real.exp (∫ s in x..(x + 1), θext s) +
            d * Real.exp (∫ s in x..(x - 1), θext s) + |B| := by
          simp only [abs_mul, abs_of_pos hd, abs_of_pos (Real.exp_pos _)]
      _ ≤ d * Real.exp K + d * Real.exp K + |B| := by gcongr
      _ = Cg := by simp only [Cg]; ring
  let G : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun y ↦ gext (xSeq n + y), hgext_lip.continuous.comp (continuous_const.add continuous_id)⟩
  have hG_lip : ∀ n, LipschitzWith Lnn (fun y ↦ G n y) := fun n ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [G, Real.dist_eq, add_sub_add_left_eq_sub] using hgext_lip.dist_le_mul (xSeq n + x)
        (xSeq n + y)
  have hG_equi : Equicontinuous (fun n ↦ ⇑(G n)) :=
    (LipschitzWith.uniformEquicontinuous (fun n y ↦ G n y) Lnn hG_lip).equicontinuous
  have hG_cpt : ∀ y : ℝ, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n, G n y ∈ Q :=
    fun y ↦ ⟨Set.Icc (-Cg) Cg, isCompact_Icc, fun n ↦ hgext_bdd (xSeq n + y)⟩
  obtain ⟨gLim, _, φ, hφ, hG_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_equi hG_cpt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hg_unif : TendstoLocallyUniformly (fun k y ↦ gext (xSeq (φ k) + y)) gLim atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hG_lim
  let u : ℝ → ℝ := fun y ↦ gLim y / c
  have hu_cont : Continuous u := gLim.continuous.div_const c
  have hgext_eq : ∀ x ≥ x₀, gext x = c * θ x - r x := fun x hx0 ↦ by
    have h1 : ∫ s in x..(x + 1), θext s = ∫ s in x..(x + 1), θ s :=
      intervalIntegral.integral_congr fun s hs ↦ hθext_eq s (by
        rw [uIcc_of_le (by linarith)] at hs; linarith [hs.1])
    have h2 : ∫ s in x..(x - 1), θext s = ∫ s in x..(x - 1), θ s :=
      intervalIntegral.integral_congr fun s hs ↦ hθext_eq s (by
        rw [uIcc_of_ge (by linarith)] at hs; linarith [hs.1])
    simp only [gext, h1, h2]; linarith [heq x hx0]
  have hu_unif : TendstoLocallyUniformly (fun k y ↦ θ (xSeq (φ k) + y)) u atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hg_unif ⊢
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | _
    · simp [TendstoUniformlyOn]
    obtain ⟨mC, hmC⟩ := hC.bddBelow
    have hxφ : Tendsto (fun k ↦ xSeq (φ k)) atTop atTop := hx.comp hφ.tendsto_atTop
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; rw [eventually_atTop]
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hεc : 0 < ε * |c| / 2 := by positivity
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 (hg_unif C hC))
      (ε * |c| / 2) hεc)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hr (Metric.ball_mem_nhds 0 hεc))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hxφ.eventually_ge_atTop (max x₀ R - mC))
    refine ⟨max N1 N2, fun k hk y hy ↦ ?_⟩
    have hk2 := hN2 k ((le_max_right N1 N2).trans hk)
    have hxy0 : x₀ ≤ xSeq (φ k) + y := by linarith [hmC hy, le_max_left x₀ R]
    have hxyR : R ≤ xSeq (φ k) + y := by linarith [hmC hy, le_max_right x₀ R]
    have hθ_eq : θ (xSeq (φ k) + y) = (gext (xSeq (φ k) + y) + r (xSeq (φ k) + y)) / c := by
      rw [hgext_eq _ hxy0]; field_simp [hc]; ring
    have hg_dist : |gLim y - gext (xSeq (φ k) + y)| < ε * |c| / 2 := by
      simpa [Real.dist_eq] using hN1 k ((le_max_left N1 N2).trans hk) y hy
    have hr_dist : |r (xSeq (φ k) + y)| < ε * |c| / 2 := by
      simpa [Real.dist_eq] using hR _ hxyR
    rw [Real.dist_eq, hθ_eq, show u y - (gext (xSeq (φ k) + y) + r (xSeq (φ k) + y)) / c =
        (gLim y - gext (xSeq (φ k) + y) - r (xSeq (φ k) + y)) / c by simp only [u]; ring, abs_div]
    calc |gLim y - gext (xSeq (φ k) + y) - r (xSeq (φ k) + y)| / |c|
        ≤ (|gLim y - gext (xSeq (φ k) + y)| + |r (xSeq (φ k) + y)|) / |c| := by
          gcongr; exact abs_sub _ _
      _ < (ε * |c| / 2 + ε * |c| / 2) / |c| :=
          div_lt_div_of_pos_right (add_lt_add hg_dist hr_dist) hc_pos
      _ = ε := by field_simp [hc_pos.ne']; ring
  have hb := bounded_under_of_abs_le hK
  have hxφ : Tendsto (fun k ↦ xSeq (φ k)) atTop atTop := hx.comp hφ.tendsto_atTop
  have hu_range : ∀ y, u y ∈ Set.Icc (liminf θ atTop) (limsup θ atTop) := fun y ↦ by
    have hpt := hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)
    have hxy_top := hxφ.atTop_add (tendsto_const_nhds (x := y))
    refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    · have hk := hxy_top.eventually (eventually_lt_of_lt_liminf (sub_lt_self _ hε) hb.2)
      linarith [ge_of_tendsto hpt (hk.mono fun _ h ↦ h.le)]
    · have hk := hxy_top.eventually (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hb.1)
      exact le_of_tendsto hpt (hk.mono fun _ h ↦ h.le)
  have hu_eq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B := fun y ↦ by
    have h1 := tendsto_intervalIntegral_translate hθ_cont hθext_eq hu_cont hxφ hu_unif y 1
      (by norm_num)
    have h2 : Tendsto (fun k ↦ ∫ s in y..(y - 1), θext (xSeq (φ k) + s)) atTop
        (𝓝 (∫ s in y..(y - 1), u s)) := by
      simpa [sub_eq_add_neg] using
        tendsto_intervalIntegral_translate hθ_cont hθext_eq hu_cont hxφ hu_unif y (-1) (by norm_num)
    have hlhs := (hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)).const_mul c
    have hrhs_k : ∀ᶠ k in atTop,
        c * θ (xSeq (φ k) + y) =
          d * Real.exp (∫ s in y..(y + 1), θext (xSeq (φ k) + s)) +
            d * Real.exp (∫ s in y..(y - 1), θext (xSeq (φ k) + s)) + B + r (xSeq (φ k) + y) := by
      filter_upwards [hxφ.eventually_ge_atTop (x₀ - y)] with k hk
      have hi1 : ∫ s in y..(y + 1), θext (xSeq (φ k) + s) =
          ∫ s in (xSeq (φ k) + y)..(xSeq (φ k) + y + 1), θ s := by
        rw [add_assoc (xSeq (φ k)) y 1, ← intervalIntegral.integral_comp_add_left θ (xSeq (φ k))]
        refine intervalIntegral.integral_congr fun s hs ↦ hθext_eq _ ?_
        rw [uIcc_of_le (by linarith)] at hs; linarith [hs.1]
      have hi2 : ∫ s in y..(y - 1), θext (xSeq (φ k) + s) =
          ∫ s in (xSeq (φ k) + y)..(xSeq (φ k) + y - 1), θ s := by
        rw [show xSeq (φ k) + y - 1 = xSeq (φ k) + (y - 1) by ring,
          ← intervalIntegral.integral_comp_add_left θ (xSeq (φ k))]
        refine intervalIntegral.integral_congr fun s hs ↦ hθext_eq _ ?_
        rw [uIcc_of_ge (by linarith)] at hs; linarith [hs.1]
      rw [hi1, hi2]; exact heq (xSeq (φ k) + y) (by linarith)
    have hrhs_lim : Tendsto (fun k ↦
        d * Real.exp (∫ s in y..(y + 1), θext (xSeq (φ k) + s)) +
          d * Real.exp (∫ s in y..(y - 1), θext (xSeq (φ k) + s)) + B + r (xSeq (φ k) + y))
        atTop (𝓝 (d * Real.exp (∫ s in y..(y + 1), u s) +
          d * Real.exp (∫ s in y..(y - 1), u s) + B)) := by
      have he1 := (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul d
      have he2 := (Real.continuous_exp.continuousAt.tendsto.comp h2).const_mul d
      simpa only [Function.comp_def, add_zero] using
        ((he1.add he2).add_const B).add (hr.comp (hxφ.atTop_add tendsto_const_nhds))
    exact tendsto_nhds_unique hlhs (hrhs_lim.congr' (hrhs_k.mono fun _ h ↦ h.symm))
  exact ⟨φ, u, hφ, hu_cont, hu_unif, hu_range, hu_eq⟩

private lemma expShiftChar_liminf_and_limsup_eq_zero {c d B x₀ : ℝ} {θ r : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : ContinuousOn θ (Set.Ici (x₀ - 1)))
    (hθ_bdd : ∃ K, ∀ x ≥ x₀ - 1, |θ x| ≤ K) (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x ≥ x₀, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B + r x) :
    expShiftChar c d B (liminf θ atTop) = 0 ∧ expShiftChar c d B (limsup θ atTop) = 0 := by
  obtain ⟨K, hK⟩ := hθ_bdd; have hb := bounded_under_of_abs_le hK
  have eval_const : ∀ u : ℝ → ℝ, ∀ L : ℝ, (∀ y, u y = L) →
      (c * u 0 = d * Real.exp (∫ s in (0 : ℝ)..1, u s) +
        d * Real.exp (∫ s in (0 : ℝ)..(-1 : ℝ), u s) + B) → expShiftChar c d B L = 0 := by
    intro u L hu h0
    have hi1 : ∫ s in (0 : ℝ)..1, u s = L := by simp [hu]
    have hi2 : ∫ s in (0 : ℝ)..(-1 : ℝ), u s = -L := by simp [hu]
    rw [hu 0, hi1, hi2] at h0; rw [expShiftChar_def]; linarith
  have hM : expShiftChar c d B (limsup θ atTop) = 0 := by
    obtain ⟨xSeq, hx_lim, hx_top⟩ := exists_seq_tendsto_limsup (hb.2.isCobounded_le) hb.1
    obtain ⟨φ, u, hφ, hu_cont, hu_unif, hu_range, hu_eq⟩ :=
      exists_subseq_autonomous_exp_shift hc hd hθ_cont ⟨K, hK⟩ hr heq hx_top
    have hu0 : u 0 = limsup θ atTop := tendsto_nhds_unique
      (by simpa only [add_zero] using hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0))
      (by simpa only [Function.comp_def] using hx_lim.comp hφ.tendsto_atTop)
    exact eval_const u _ (eq_const_of_autonomous_exp_shift_eq_upper hc hd hu_cont
      ⟨_, fun y ↦ abs_le_max_abs_of_mem_Icc (hu_range y)⟩ (fun y ↦ (hu_range y).2) hu_eq hu0)
      (by simpa using hu_eq 0)
  have hm : expShiftChar c d B (liminf θ atTop) = 0 := by
    obtain ⟨ySeq, hy_lim, hy_top⟩ := exists_seq_tendsto_liminf (hb.1.isCobounded_ge) hb.2
    obtain ⟨φ, u, hφ, hu_cont, hu_unif, hu_range, hu_eq⟩ :=
      exists_subseq_autonomous_exp_shift hc hd hθ_cont ⟨K, hK⟩ hr heq hy_top
    have hu0 : u 0 = liminf θ atTop := tendsto_nhds_unique
      (by simpa only [add_zero] using hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0))
      (by simpa only [Function.comp_def] using hy_lim.comp hφ.tendsto_atTop)
    exact eval_const u _ (eq_const_of_autonomous_exp_shift_eq_lower hc hd hu_cont
      ⟨_, fun y ↦ abs_le_max_abs_of_mem_Icc (hu_range y)⟩ (fun y ↦ (hu_range y).1) hu_eq hu0)
      (by simpa using hu_eq 0)
  exact ⟨hm, hM⟩

end Compactness

/-! ### Jensen Inequality, Boundary Flux, and Asymptotic Limits of Autonomous Solutions -/

section BoundaryFlux

private lemma exp_intervalIntegral_le_intervalIntegral_exp {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : b - a = 1) :
    Real.exp (∫ s in a..b, f s) ≤ ∫ s in a..b, Real.exp (f s) := by
  let μ : ℝ := ∫ s in a..b, f s
  have hmono : ∫ s in a..b, Real.exp μ * (f s - μ + 1) ≤ ∫ s in a..b, Real.exp (f s) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous (fun s ↦ Real.exp μ * (f s - μ + 1))).intervalIntegrable a b)
      ((Real.continuous_exp.comp hf).intervalIntegrable a b) fun s _ ↦ ?_
    calc Real.exp μ * (f s - μ + 1)
        ≤ Real.exp μ * Real.exp (f s - μ) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f s - μ)) (Real.exp_pos μ).le
      _ = Real.exp (μ + (f s - μ)) := (Real.exp_add μ (f s - μ)).symm
      _ = Real.exp (f s) := by ring_nf
  have hlhs : ∫ s in a..b, Real.exp μ * (f s - μ + 1) = Real.exp μ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hf.intervalIntegrable a b).sub intervalIntegrable_const)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hf.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      hab, one_mul, one_mul]
    simp only [μ]; ring
  linarith

private lemma integral_forward_shift_sub {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∫ x in a..b, ((∫ s in x..(x + 1), f s) - f x) =
      ∫ t in (0 : ℝ)..1, ((∫ s in b..(b + t), f s) - (∫ s in a..(a + t), f s)) := by
  let G : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hf.intervalIntegrable _ _) 0
  have hshift_eq : ∀ x, ∫ s in x..(x + 1), f s = G (x + 1) - G x := fun x ↦
    (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (x + 1)) (hf.intervalIntegrable 0 x)).symm
  have h1 : ∫ x in a..b, (G (x + 1) - G x) =
      (∫ x in b..(b + 1), G x) - (∫ x in a..(a + 1), G x) := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x ↦ G (x + 1))).intervalIntegrable a b)
      (hG_cont.intervalIntegrable a b), intervalIntegral.integral_comp_add_right G 1]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := volume) a (a + 1))
      (hG_cont.intervalIntegrable (μ := volume) (a + 1) (b + 1))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := volume) a b)
      (hG_cont.intervalIntegrable (μ := volume) b (b + 1))
    linarith
  have h2 : ∫ x in a..b, f x = G b - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hf.integral_hasStrictDerivAt 0 x).hasDerivAt) (hf.intervalIntegrable a b)
  have h3 : ∀ c : ℝ, (∫ x in c..(c + 1), G x) - G c =
      ∫ t in (0 : ℝ)..1, (∫ s in c..(c + t), f s) := fun c ↦ by
    have hshift : ∫ x in c..(c + 1), G x = ∫ t in (0 : ℝ)..1, G (c + t) := by
      have hc := intervalIntegral.integral_comp_add_left G c (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at hc; exact hc.symm
    have hGc : G c = ∫ _ in (0 : ℝ)..1, G c := by simp
    rw [hshift, hGc, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t ↦ G (c + t))).intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume))]
    exact intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_interval_sub_left
        (hf.intervalIntegrable 0 (c + t)) (hf.intervalIntegrable 0 c)
  have hc_cont : ∀ c : ℝ, Continuous (fun t ↦ ∫ s in c..(c + t), f s) := fun c ↦
    (by fun_prop : Continuous (fun t ↦ G (c + t) - G c)).congr fun t ↦
      intervalIntegral.integral_interval_sub_left
        (hf.intervalIntegrable 0 (c + t)) (hf.intervalIntegrable 0 c)
  calc ∫ x in a..b, ((∫ s in x..(x + 1), f s) - f x)
      = ∫ x in a..b, ((G (x + 1) - G x) - f x) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hshift_eq x]
    _ = (∫ x in a..b, (G (x + 1) - G x)) - ∫ x in a..b, f x :=
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous (fun x ↦ G (x + 1) - G x)).intervalIntegrable a b)
          (hf.intervalIntegrable a b)
    _ = ((∫ x in b..(b + 1), G x) - G b) - ((∫ x in a..(a + 1), G x) - G a) := by rw [h1, h2]; ring
    _ = (∫ t in (0 : ℝ)..1, (∫ s in b..(b + t), f s)) -
          (∫ t in (0 : ℝ)..1, (∫ s in a..(a + t), f s)) := by rw [h3 b, h3 a]
    _ = ∫ t in (0 : ℝ)..1, ((∫ s in b..(b + t), f s) - (∫ s in a..(a + t), f s)) :=
        (intervalIntegral.integral_sub
          ((hc_cont b).intervalIntegrable 0 1) ((hc_cont a).intervalIntegrable 0 1)).symm

private lemma integral_backward_shift_sub {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∫ x in a..b, ((∫ s in (x - 1)..x, f s) - f x) =
      ∫ t in (0 : ℝ)..1, ((∫ s in (a - t)..a, f s) - (∫ s in (b - t)..b, f s)) := by
  have hfneg := integral_forward_shift_sub (hf.comp continuous_neg) (-b) (-a)
  dsimp only [Function.comp_def] at hfneg
  let g : ℝ → ℝ := fun x ↦ (∫ s in (x - 1)..x, f s) - f x
  have hlhs : ∫ y in (-b)..(-a), ((∫ s in y..(y + 1), f (-s)) - f (-y)) = ∫ x in a..b, g x := by
    have h1 : ∀ y : ℝ, (∫ s in y..(y + 1), f (-s)) - f (-y) = g (-y) := fun y ↦ by
      simp only [g]
      rw [intervalIntegral.integral_comp_neg]
      congr 2; ring
    simp_rw [h1]
    have hc := intervalIntegral.integral_comp_neg (f := g) (a := -b) (b := -a)
    simpa only [neg_neg] using hc
  have hrhs : ∫ t in (0 : ℝ)..1,
      ((∫ s in (-a)..(-a + t), f (-s)) - (∫ s in (-b)..(-b + t), f (-s))) =
      ∫ t in (0 : ℝ)..1, ((∫ s in (a - t)..a, f s) - (∫ s in (b - t)..b, f s)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_neg]
    congr 2 <;> ring_nf
  linarith [hfneg]

private lemma tendsto_zero_atTop_of_nonneg_of_lipschitzWith_of_integral_le
    {h : ℝ → ℝ} {L : ℝ≥0} {C₀ : ℝ}
    (hh_nn : ∀ x, 0 ≤ h x) (hh_lip : LipschitzWith L h)
    (hh_int : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, h x ≤ C₀) :
    Tendsto h atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra! hnot
  have hfreq : ∀ R : ℝ, ∃ x ≥ R, ε ≤ h x := fun R ↦ by
    obtain ⟨x, hxR, hxd⟩ := hnot R
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nn x)] at hxd; exact ⟨x, hxR, hxd⟩
  let L1 : ℝ := (L : ℝ) + 1; have hL1 : 0 < L1 := by positivity
  let δ : ℝ := ε / (2 * L1); have hδ : 0 < δ := by positivity
  have hstep : ∀ x : ℝ, ε ≤ h x → δ * (ε / 2) ≤ ∫ y in x..(x + δ), h y := fun x hx ↦ by
    have hlow : ∀ y ∈ Set.Icc x (x + δ), ε / 2 ≤ h y := fun y hy ↦ by
      have hd : |h y - h x| ≤ (L : ℝ) * |y - x| := by
        simpa [Real.dist_eq] using hh_lip.dist_le_mul y x
      have hyx : |y - x| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
      have hsub : h x - h y ≤ (L : ℝ) * δ := calc
        h x - h y ≤ |h x - h y| := le_abs_self _
        _ = |h y - h x| := abs_sub_comm _ _
        _ ≤ (L : ℝ) * δ := hd.trans (mul_le_mul_of_nonneg_left hyx L.2)
      have hLδ : (L : ℝ) * δ ≤ ε / 2 := calc
        (L : ℝ) * δ ≤ L1 * δ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
        _ = ε / 2 := by simp only [δ]; field_simp [hL1.ne']
      linarith
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (μ := volume)) (hh_lip.continuous.intervalIntegrable x (x + δ)) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hle; exact hle
  let p : ℕ → ℝ := Nat.rec (Classical.choose (hfreq 0))
    (fun _ prev ↦ Classical.choose (hfreq (prev + δ)))
  have hp_ge : ∀ k, ε ≤ h (p k) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ k => exact (Classical.choose_spec (hfreq (p k + δ))).2
  have hp_sep : ∀ k, p k + δ ≤ p (k + 1) := fun k ↦ (Classical.choose_spec (hfreq (p k + δ))).1
  have hp_mono : ∀ k, p 0 ≤ p k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (by linarith [hp_sep k])
  have hint_sum : ∀ n : ℕ, (n : ℝ) * (δ * (ε / 2)) ≤ ∫ x in (p 0)..(p n), h x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hh_lip.continuous.intervalIntegrable (μ := volume) (p 0) (p n))
        (hh_lip.continuous.intervalIntegrable (μ := volume) (p n) (p n + δ))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hh_lip.continuous.intervalIntegrable (μ := volume) (p 0) (p n + δ))
        (hh_lip.continuous.intervalIntegrable (μ := volume) (p n + δ) (p (n + 1)))
      have htail : 0 ≤ ∫ x in (p n + δ)..(p (n + 1)), h x :=
        intervalIntegral.integral_nonneg (hp_sep n) fun x _ ↦ hh_nn x
      have hmid := hstep (p n) (hp_ge n)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C₀ / (δ * (ε / 2)))
  have hcontr : C₀ < (n : ℝ) * (δ * (ε / 2)) :=
    (div_lt_iff₀ (mul_pos hδ (half_pos hε))).mp hn
  linarith [hint_sum n, hh_int (p 0) (p n) (hp_mono n)]

private lemma tendsto_zero_atBot_of_nonneg_of_lipschitzWith_of_integral_le
    {h : ℝ → ℝ} {L : ℝ≥0} {C₀ : ℝ}
    (hh_nn : ∀ x, 0 ≤ h x) (hh_lip : LipschitzWith L h)
    (hh_int : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, h x ≤ C₀) :
    Tendsto h atBot (𝓝 0) := by
  let hrev : ℝ → ℝ := fun x ↦ h (-x)
  have hrev_lip : LipschitzWith L hrev := by
    change LipschitzWith L (h ∘ Neg.neg)
    simpa only [mul_one] using hh_lip.comp isometry_neg.lipschitzWith
  have hrev_int : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, hrev x ≤ C₀ := fun a b hab ↦ by
    rw [show ∫ x in a..b, hrev x = ∫ x in (-b)..(-a), h x from
      intervalIntegral.integral_comp_neg (f := h)]
    exact hh_int (-b) (-a) (neg_le_neg hab)
  have hlim := tendsto_zero_atTop_of_nonneg_of_lipschitzWith_of_integral_le
    (fun x ↦ hh_nn (-x)) hrev_lip hrev_int
  simpa [hrev, Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop

private lemma tendsto_end_of_expShiftChar_tendsto_zero {c d B m M : ℝ}
    (hd : 0 < d) (hmM : m < M)
    (hm_root : expShiftChar c d B m = 0) (hM_root : expShiftChar c d B M = 0)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_range : ∀ y, v y ∈ Set.Icc m M)
    (hv_lim : Tendsto (fun y ↦ -expShiftChar c d B (v y)) atTop (𝓝 0)) :
    ∃ L : ℝ, (L = m ∨ L = M) ∧ Tendsto v atTop (𝓝 L) := by
  set mid : ℝ := (m + M) / 2 with hmid_def
  have hmid : mid ∈ Set.Ioo m M := ⟨by rw [hmid_def]; linarith, by rw [hmid_def]; linarith⟩
  have hpos_val : 0 < -expShiftChar c d B mid :=
    neg_pos.mpr (expShiftChar_lt_zero_of_mem_Ioo hd hm_root.le hM_root.le hmid)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hv_lim (Iio_mem_nhds hpos_val))
  have hne : ∀ y ≥ R, v y ≠ mid := fun y hy heq ↦ by
    have hlt := hR y hy; dsimp only at hlt; rw [mem_Iio, heq] at hlt; exact lt_irrefl _ hlt
  have hside : (∀ y ≥ R, v y < mid) ∨ (∀ y ≥ R, mid < v y) := by
    by_cases hR0 : v R < mid
    · left; intro y hy; by_contra! hy_ge
      rcases eq_or_lt_of_le hy_ge with heq | hy_gt
      · exact hne y hy heq.symm
      · obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc (by linarith : R ≤ y)
          hv_cont.continuousOn (⟨hR0.le, hy_gt.le⟩ : mid ∈ Set.Icc (v R) (v y))
        exact hne z hz.1 hzv
    · right
      have hRgt : mid < v R := lt_of_le_of_ne (le_of_not_gt hR0) (hne R le_rfl).symm
      intro y hy; by_contra! hy_le
      rcases eq_or_lt_of_le hy_le with heq | hy_lt
      · exact hne y hy heq
      · obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc' (by linarith : R ≤ y)
          hv_cont.continuousOn (⟨hy_lt.le, hRgt.le⟩ : mid ∈ Set.Icc (v y) (v R))
        exact hne z hz.1 hzv
  rcases hside with h_left | h_right
  · refine ⟨m, Or.inl rfl, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let ε' : ℝ := min ε ((mid - m) / 2); have hε' : 0 < ε' := lt_min hε (by linarith [hmid.1])
    have hm_le : m + ε' ≤ mid := by linarith [min_le_right ε ((mid - m) / 2), hmid.1]
    obtain ⟨w, hw_mem, hw_min⟩ := isCompact_Icc.exists_isMinOn ⟨mid, hm_le, le_rfl⟩
      (continuous_expShiftChar c d B).neg.continuousOn
    set η : ℝ := -expShiftChar c d B w
    have hη : 0 < η := neg_pos.mpr (expShiftChar_lt_zero_of_mem_Ioo hd hm_root.le hM_root.le
      ⟨by linarith [hw_mem.1], hw_mem.2.trans_lt hmid.2⟩)
    obtain ⟨R1, hR1⟩ := eventually_atTop.1 (hv_lim (Iio_mem_nhds hη))
    refine ⟨max R R1, fun y hy ↦ ?_⟩
    have hlt_η : -expShiftChar c d B (v y) < η := hR1 y ((le_max_right _ _).trans hy)
    have hv_lt : v y < m + ε' := by
      by_contra! hge
      have hmin : η ≤ -expShiftChar c d B (v y) :=
        hw_min ⟨hge, (h_left y ((le_max_left _ _).trans hy)).le⟩
      linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv_range y).1)]
    linarith [min_le_left ε ((mid - m) / 2)]
  · refine ⟨M, Or.inr rfl, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let ε' : ℝ := min ε ((M - mid) / 2); have hε' : 0 < ε' := lt_min hε (by linarith [hmid.2])
    have hM_ge : mid ≤ M - ε' := by linarith [min_le_right ε ((M - mid) / 2), hmid.2]
    obtain ⟨w, hw_mem, hw_min⟩ := isCompact_Icc.exists_isMinOn ⟨mid, le_rfl, hM_ge⟩
      (continuous_expShiftChar c d B).neg.continuousOn
    set η : ℝ := -expShiftChar c d B w
    have hη : 0 < η := neg_pos.mpr (expShiftChar_lt_zero_of_mem_Ioo hd hm_root.le hM_root.le
      ⟨hmid.1.trans_le hw_mem.1, by linarith [hw_mem.2]⟩)
    obtain ⟨R1, hR1⟩ := eventually_atTop.1 (hv_lim (Iio_mem_nhds hη))
    refine ⟨max R R1, fun y hy ↦ ?_⟩
    have hlt_η : -expShiftChar c d B (v y) < η := hR1 y ((le_max_right _ _).trans hy)
    have hv_gt : M - ε' < v y := by
      by_contra! hle
      have hmin : η ≤ -expShiftChar c d B (v y) :=
        hw_min ⟨(h_right y ((le_max_left _ _).trans hy)).le, hle⟩
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv_range y).2)]
    linarith [min_le_left ε ((M - mid) / 2)]

private lemma dist_le_of_autonomous_exp_shift {c d B m M : ℝ} {u : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hmM : m < M) (hu_cont : Continuous u)
    (hu_range : ∀ y, u y ∈ Set.Icc m M)
    (hu_eq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B) :
    ∀ x y : ℝ, dist (u x) (u y) ≤
      ((2 * d * Real.exp (max |m| |M|) * (M - m)) / |c|) * dist x y := by
  let K₀ : ℝ := max |m| |M|
  have hu_abs : ∀ y, |u y| ≤ K₀ := fun y ↦ abs_le_max_abs_of_mem_Icc (hu_range y)
  let Lu : ℝ := (2 * d * Real.exp K₀ * (M - m)) / |c|
  have hLu_nn : 0 ≤ Lu := by have : 0 ≤ M - m := sub_nonneg.mpr hmM.le; positivity
  have hlip : LipschitzWith (Real.toNNReal Lu) u := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun y ↦ (hasDerivAt_of_autonomous_exp_shift hc
      hu_cont hu_eq y).differentiableAt) fun y ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (hasDerivAt_of_autonomous_exp_shift hc hu_cont hu_eq y).deriv, abs_div,
      Real.coe_toNNReal Lu hLu_nn]
    have hI1 := intervalIntegral_unit_le hu_abs y (y + 1) (by norm_num)
    have hI2 := intervalIntegral_unit_le hu_abs y (y - 1) (by norm_num)
    have hd1 : |u (y + 1) - u y| ≤ M - m := abs_sub_le_iff.2
      ⟨by linarith [(hu_range (y + 1)).2, (hu_range y).1],
       by linarith [(hu_range y).2, (hu_range (y + 1)).1]⟩
    have hd2 : |u (y - 1) - u y| ≤ M - m := abs_sub_le_iff.2
      ⟨by linarith [(hu_range (y - 1)).2, (hu_range y).1],
       by linarith [(hu_range y).2, (hu_range (y - 1)).1]⟩
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg c)
    calc |d * Real.exp (∫ s in y..(y + 1), u s) * (u (y + 1) - u y) +
          d * Real.exp (∫ s in y..(y - 1), u s) * (u (y - 1) - u y)|
        ≤ d * Real.exp (∫ s in y..(y + 1), u s) * |u (y + 1) - u y| +
            d * Real.exp (∫ s in y..(y - 1), u s) * |u (y - 1) - u y| := by
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul, abs_of_pos hd, abs_of_pos (Real.exp_pos _)]; rfl
      _ ≤ d * Real.exp K₀ * (M - m) + d * Real.exp K₀ * (M - m) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI1) hd.le)
            hd1 (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI2) hd.le)
              hd2 (abs_nonneg _) (by positivity))
      _ = 2 * d * Real.exp K₀ * (M - m) := by ring
  intro x y
  simpa [Real.coe_toNNReal Lu hLu_nn] using hlip.dist_le_mul x y

private lemma tendsto_atTop_and_atBot_of_autonomous_mid {c d B m M : ℝ} {u : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hmM : m < M)
    (hm_root : expShiftChar c d B m = 0) (hM_root : expShiftChar c d B M = 0)
    (hu_cont : Continuous u) (hu_range : ∀ y, u y ∈ Set.Icc m M)
    (hu_eq : ∀ y, c * u y =
      d * Real.exp (∫ s in y..(y + 1), u s) +
        d * Real.exp (∫ s in y..(y - 1), u s) + B)
    (hu0 : u 0 = (m + M) / 2) :
    Tendsto u atTop (𝓝 M) ∧ Tendsto u atBot (𝓝 m) := by
  let h : ℝ → ℝ := fun x ↦ -expShiftChar c d B (u x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    neg_nonneg.mpr (expShiftChar_nonpos_of_mem_Icc hd hm_root.le hM_root.le (hu_range x))
  have hh_cont : Continuous h := ((continuous_expShiftChar c d B).comp hu_cont).neg
  have hu_dist := dist_le_of_autonomous_exp_shift hc hd hmM hu_cont hu_range hu_eq
  let LF : ℝ := d * (Real.exp M + Real.exp (-m)) + |c|
  have hLF_nn : 0 ≤ LF := by positivity
  have hF_lip : LipschitzOnWith ⟨LF, hLF_nn⟩ (expShiftChar c d B) (Set.Icc m M) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ (hasDerivAt_expShiftChar c d B x).differentiableAt) (fun x hx ↦ ?_)
      (convex_Icc m M)
    change ((‖deriv (expShiftChar c d B) x‖₊ : ℝ≥0) : ℝ) ≤ (⟨LF, hLF_nn⟩ : ℝ≥0)
    rw [coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_expShiftChar c d B x).deriv]
    calc |d * (Real.exp x - Real.exp (-x)) - c|
        ≤ d * (Real.exp x + Real.exp (-x)) + |c| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_of_pos hd]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            simp only [abs_of_pos (Real.exp_pos _)]; rfl)) hd.le
      _ ≤ d * (Real.exp M + Real.exp (-m)) + |c| := by gcongr; exacts [hx.2, hx.1]
  let Lu : ℝ := (2 * d * Real.exp (max |m| |M|) * (M - m)) / |c|
  have hLu_nn : 0 ≤ Lu := by have : 0 ≤ M - m := sub_nonneg.mpr hmM.le; positivity
  have hh_lip : LipschitzWith (Real.toNNReal (LF * Lu)) h := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hFx := hF_lip.dist_le_mul (u x) (hu_range x) (u y) (hu_range y)
    have hxy_abs : |h x - h y| = |expShiftChar c d B (u x) - expShiftChar c d B (u y)| := by
      simp only [h]; rw [← abs_neg]; congr 1; ring
    rw [Real.dist_eq, hxy_abs, ← Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hLF_nn hLu_nn)]
    calc dist (expShiftChar c d B (u x)) (expShiftChar c d B (u y))
        ≤ LF * dist (u x) (u y) := hFx
      _ ≤ LF * (Lu * dist x y) := mul_le_mul_of_nonneg_left (hu_dist x y) hLF_nn
      _ = (LF * Lu) * dist x y := by ring
  have hh_pointwise : ∀ x : ℝ, h x ≤
      d * ((∫ s in x..(x + 1), Real.exp (u s)) - Real.exp (u x)) +
        d * ((∫ s in (x - 1)..x, Real.exp (-u s)) - Real.exp (-u x)) := fun x ↦ by
    have hj1 := exp_intervalIntegral_le_intervalIntegral_exp hu_cont (a := x) (b := x + 1) (by ring)
    have hj2 : Real.exp (∫ s in x..(x - 1), u s) ≤ ∫ s in (x - 1)..x, Real.exp (-u s) := by
      have hj := exp_intervalIntegral_le_intervalIntegral_exp hu_cont.neg (a := x - 1) (b := x)
        (by ring)
      have hj_eq : ∫ s in (x - 1)..x, (-u) s = ∫ s in x..(x - 1), u s := by
        rw [intervalIntegral.integral_symm x (x - 1), ← intervalIntegral.integral_neg]; simp
      rwa [hj_eq] at hj
    have heqx_le : c * u x ≤ d * (∫ s in x..(x + 1), Real.exp (u s)) +
        d * (∫ s in (x - 1)..x, Real.exp (-u s)) + B := by rw [hu_eq x]; gcongr
    simp only [h, expShiftChar_def]; linarith
  have hexp_u_cont : Continuous (fun s ↦ Real.exp (u s)) := Real.continuous_exp.comp hu_cont
  have hexp_neg_u_cont : Continuous (fun s ↦ Real.exp (-u s)) :=
    Real.continuous_exp.comp hu_cont.neg
  have hint_pos_cont : ∀ c1 : ℝ, Continuous (fun t ↦ ∫ s in c1..(c1 + t), Real.exp (u s)) :=
    fun c1 ↦ (by fun_prop : Continuous (fun t ↦
      (∫ s in (0 : ℝ)..(c1 + t), Real.exp (u s)) - ∫ s in (0 : ℝ)..c1, Real.exp (u s))).congr
      fun t ↦ intervalIntegral.integral_interval_sub_left
        (hexp_u_cont.intervalIntegrable 0 (c1 + t)) (hexp_u_cont.intervalIntegrable 0 c1)
  have hint_neg_cont : ∀ c1 : ℝ, Continuous (fun t ↦ ∫ s in (c1 - t)..c1, Real.exp (-u s)) :=
    fun c1 ↦ (by fun_prop : Continuous (fun t ↦
      (∫ s in (0 : ℝ)..c1, Real.exp (-u s)) - ∫ s in (0 : ℝ)..(c1 - t), Real.exp (-u s))).congr
      fun t ↦ intervalIntegral.integral_interval_sub_left
        (hexp_neg_u_cont.intervalIntegrable 0 c1) (hexp_neg_u_cont.intervalIntegrable 0 (c1 - t))
  let flux_fn : ℝ → ℝ → ℝ → ℝ := fun a b t ↦
    (∫ s in b..(b + t), Real.exp (u s)) - (∫ s in a..(a + t), Real.exp (u s)) +
      ((∫ s in (a - t)..a, Real.exp (-u s)) - (∫ s in (b - t)..b, Real.exp (-u s)))
  let flux : ℝ → ℝ → ℝ := fun a b ↦ d * ∫ t in (0 : ℝ)..1, flux_fn a b t
  have hflux_cont_fn : ∀ a b : ℝ, Continuous (flux_fn a b) :=
    fun a b ↦ ((hint_pos_cont b).sub (hint_pos_cont a)).add
      ((hint_neg_cont a).sub (hint_neg_cont b))
  have hh_flux_le : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, h x ≤ flux a b := fun a b hab ↦ by
    have hsub1 : Continuous (fun x ↦ ∫ s in x..(x + 1), Real.exp (u s)) :=
      (by fun_prop : Continuous (fun x ↦
        (∫ s in (0 : ℝ)..(x + 1), Real.exp (u s)) - ∫ s in (0 : ℝ)..x, Real.exp (u s))).congr
        fun x ↦ intervalIntegral.integral_interval_sub_left
          (hexp_u_cont.intervalIntegrable 0 (x + 1)) (hexp_u_cont.intervalIntegrable 0 x)
    have hsub2 : Continuous (fun x ↦ ∫ s in (x - 1)..x, Real.exp (-u s)) :=
      (by fun_prop : Continuous (fun x ↦
        (∫ s in (0 : ℝ)..x, Real.exp (-u s)) - ∫ s in (0 : ℝ)..(x - 1), Real.exp (-u s))).congr
        fun x ↦ intervalIntegral.integral_interval_sub_left
          (hexp_neg_u_cont.intervalIntegrable 0 x) (hexp_neg_u_cont.intervalIntegrable 0 (x - 1))
    have hcont1 : Continuous (fun x ↦ d * ((∫ s in x..(x + 1), Real.exp (u s)) - Real.exp (u x))) :=
      by fun_prop
    have hcont2 : Continuous
        (fun x ↦ d * ((∫ s in (x - 1)..x, Real.exp (-u s)) - Real.exp (-u x))) := by fun_prop
    have hmono : (∫ x in a..b, h x) ≤
        ∫ x in a..b, (d * ((∫ s in x..(x + 1), Real.exp (u s)) - Real.exp (u x)) +
          d * ((∫ s in (x - 1)..x, Real.exp (-u s)) - Real.exp (-u x))) :=
      intervalIntegral.integral_mono_on hab (hh_cont.intervalIntegrable (μ := volume) a b)
        ((hcont1.add hcont2).intervalIntegrable (μ := volume) a b) fun x _ ↦ hh_pointwise x
    have hadd := intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) a b)
      (hcont2.intervalIntegrable (μ := volume) a b)
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_forward_shift_sub hexp_u_cont a b,
      integral_backward_shift_sub hexp_neg_u_cont a b] at hmono
    have hp_diff : Continuous (fun t ↦
        (∫ s in b..(b + t), Real.exp (u s)) - ∫ s in a..(a + t), Real.exp (u s)) :=
      (hint_pos_cont b).sub (hint_pos_cont a)
    have hn_diff : Continuous (fun t ↦
        (∫ s in (a - t)..a, Real.exp (-u s)) - ∫ s in (b - t)..b, Real.exp (-u s)) :=
      (hint_neg_cont a).sub (hint_neg_cont b)
    have hadd2 := intervalIntegral.integral_add
      (hp_diff.intervalIntegrable (μ := volume) 0 1)
      (hn_diff.intervalIntegrable (μ := volume) 0 1)
    rw [← mul_add, ← hadd2] at hmono
    dsimp only [flux, flux_fn]; exact hmono
  have hflux_bdd : ∀ a b : ℝ, flux a b ≤ 2 * d * (Real.exp M + Real.exp (-m)) := fun a b ↦ by
    dsimp only [flux]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, flux_fn a b t ≤ 2 * (Real.exp M + Real.exp (-m)) :=
      fun t ht ↦ by
        have h1 : 0 ≤ ∫ s in a..(a + t), Real.exp (u s) :=
          intervalIntegral.integral_nonneg (by linarith [ht.1]) fun s _ ↦ (Real.exp_pos (u s)).le
        have h2 : 0 ≤ ∫ s in (b - t)..b, Real.exp (-u s) :=
          intervalIntegral.integral_nonneg (by linarith [ht.1]) fun s _ ↦ (Real.exp_pos (-u s)).le
        have h3 : ∫ s in b..(b + t), Real.exp (u s) ≤ t * Real.exp M := by
          have hm : (∫ s in b..(b + t), Real.exp (u s)) ≤ ∫ _ in b..(b + t), Real.exp M :=
            intervalIntegral.integral_mono_on (by linarith [ht.1])
              (hexp_u_cont.intervalIntegrable (μ := volume) b (b + t))
              (intervalIntegrable_const (μ := volume)) fun s _ ↦ Real.exp_le_exp.mpr (hu_range s).2
          simpa [smul_eq_mul, add_sub_cancel_left] using hm
        have h4 : ∫ s in (a - t)..a, Real.exp (-u s) ≤ t * Real.exp (-m) := by
          have hm : (∫ s in (a - t)..a, Real.exp (-u s)) ≤ ∫ _ in (a - t)..a, Real.exp (-m) :=
            intervalIntegral.integral_mono_on (by linarith [ht.1])
              (hexp_neg_u_cont.intervalIntegrable (μ := volume) (a - t) a)
              (intervalIntegrable_const (μ := volume))
              fun s _ ↦ Real.exp_le_exp.mpr (neg_le_neg (hu_range s).1)
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hm; exact hm
        have h3' := mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos M).le
        have h4' := mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos (-m)).le
        rw [one_mul] at h3' h4'; dsimp only [flux_fn]
        linarith [(Real.exp_pos M).le, (Real.exp_pos (-m)).le]
    have hle : (∫ t in (0 : ℝ)..1, flux_fn a b t) ≤ ∫ _ in (0 : ℝ)..1,
        (2 * (Real.exp M + Real.exp (-m))) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hflux_cont_fn a b).intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle hd.le).trans_eq (by ring)
  have hh_int_C : ∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, h x ≤ 2 * d * (Real.exp M + Real.exp (-m)) :=
    fun a b hab ↦ (hh_flux_le a b hab).trans (hflux_bdd a b)
  obtain ⟨L_top, hL_top_mem, hL_top⟩ := tendsto_end_of_expShiftChar_tendsto_zero hd hmM
    hm_root hM_root hu_cont hu_range
    (tendsto_zero_atTop_of_nonneg_of_lipschitzWith_of_integral_le hh_nn hh_lip hh_int_C)
  have hbot_ex : ∃ L : ℝ, (L = m ∨ L = M) ∧ Tendsto u atBot (𝓝 L) := by
    have hh_bot :=
      tendsto_zero_atBot_of_nonneg_of_lipschitzWith_of_integral_le hh_nn hh_lip hh_int_C
    obtain ⟨L, hLmem, hL⟩ := tendsto_end_of_expShiftChar_tendsto_zero hd hmM hm_root hM_root
      (hu_cont.comp continuous_neg) (fun y ↦ hu_range (-y)) (hh_bot.comp tendsto_neg_atTop_atBot)
    exact ⟨L, hLmem, by simpa [Function.comp_def] using hL.comp tendsto_neg_atBot_atTop⟩
  obtain ⟨L_bot, hL_bot_mem, hL_bot⟩ := hbot_ex
  have h0_pos : 0 < h 0 := by
    rw [show h 0 = -expShiftChar c d B ((m + M) / 2) by simp [h, hu0]]
    exact neg_pos.mpr (expShiftChar_lt_zero_of_mem_Ioo hd hm_root.le hM_root.le
      ⟨by linarith, by linarith⟩)
  have hint_pos : 0 < ∫ x in (-1 : ℝ)..1, h x :=
    intervalIntegral.integral_pos (by norm_num) hh_cont.continuousOn
      (fun x _ ↦ hh_nn x) ⟨0, mem_Icc.mpr ⟨by norm_num, by norm_num⟩, h0_pos⟩
  have hint_le_flux : ∀ n : ℕ, ∫ x in (-1 : ℝ)..1, h x ≤ flux (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    intro n
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-(n : ℝ) - 1) (-1))
      (hh_cont.intervalIntegrable (μ := volume) (-1) 1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-(n : ℝ) - 1) 1)
      (hh_cont.intervalIntegrable (μ := volume) 1 ((n : ℝ) + 1))
    have hnn1 := intervalIntegral.integral_nonneg (μ := volume)
      (by linarith : -(n : ℝ) - 1 ≤ -1) fun x _ ↦ hh_nn x
    have hnn2 := intervalIntegral.integral_nonneg (μ := volume)
      (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) fun x _ ↦ hh_nn x
    linarith [hh_flux_le (-(n : ℝ) - 1) ((n : ℝ) + 1) (by linarith)]
  have hflux_tendsto : Tendsto (fun n : ℕ ↦ flux (-(n : ℝ) - 1) ((n : ℝ) + 1)) atTop
      (𝓝 ((d / 2) * ((Real.exp L_top - Real.exp (-L_top)) -
        (Real.exp L_bot - Real.exp (-L_bot))))) := by
    let target : ℝ := (Real.exp L_top - Real.exp (-L_top)) - (Real.exp L_bot - Real.exp (-L_bot))
    have h_inner_unif : TendstoUniformlyOn (fun n : ℕ ↦ flux_fn (-(n : ℝ) - 1) ((n : ℝ) + 1))
        (fun t ↦ t * target) atTop (Set.Icc (0 : ℝ) 1) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; rw [eventually_atTop]
      have hε8 : 0 < ε / 8 := by positivity
      obtain ⟨R1, hR1⟩ := eventually_atTop.1
        ((Real.continuous_exp.continuousAt.tendsto.comp hL_top) (Metric.ball_mem_nhds _ hε8))
      obtain ⟨R2, hR2⟩ := eventually_atBot.1
        ((Real.continuous_exp.continuousAt.tendsto.comp hL_bot) (Metric.ball_mem_nhds _ hε8))
      obtain ⟨R3, hR3⟩ := eventually_atBot.1
        ((Real.continuous_exp.continuousAt.tendsto.comp hL_bot.neg) (Metric.ball_mem_nhds _ hε8))
      obtain ⟨R4, hR4⟩ := eventually_atTop.1
        ((Real.continuous_exp.continuousAt.tendsto.comp hL_top.neg) (Metric.ball_mem_nhds _ hε8))
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max R1 R4) (max (-R2) (-R3)))
      have int_approx : ∀ (f : ℝ → ℝ), Continuous f → ∀ (L0 a b : ℝ),
          a ≤ b → (∀ s ∈ Set.Icc a b, |L0 - f s| < ε / 8) →
          |(b - a) * L0 - ∫ s in a..b, f s| ≤ (b - a) * (ε / 8) := fun f hf L0 a b hab hs ↦ by
        rw [show (b - a) * L0 = ∫ _ in a..b, L0 by simp [smul_eq_mul],
          ← intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
            (hf.intervalIntegrable a b)]
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (f := fun s ↦ L0 - f s) (C := ε / 8) fun s hs' ↦ by
            have hsu := Ioc_subset_Icc_self hs'
            rw [min_eq_left hab, max_eq_right hab] at hsu
            rw [Real.norm_eq_abs]; exact (hs s hsu).le
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hn
      refine ⟨N, fun n hn t ht ↦ ?_⟩
      have hn_gt := hN.trans_le (Nat.cast_le.mpr hn)
      have hn1 : R1 < (n : ℝ) + 1 - 1 := by
        linarith [le_max_left R1 R4, le_max_left (max R1 R4) (max (-R2) (-R3))]
      have hn4 : R4 < (n : ℝ) + 1 - 1 := by
        linarith [le_max_right R1 R4, le_max_left (max R1 R4) (max (-R2) (-R3))]
      have hn2 : -(n : ℝ) - 1 + 1 < R2 := by
        linarith [le_max_left (-R2) (-R3), le_max_right (max R1 R4) (max (-R2) (-R3))]
      have hn3 : -(n : ℝ) - 1 + 1 < R3 := by
        linarith [le_max_right (-R2) (-R3), le_max_right (max R1 R4) (max (-R2) (-R3))]
      have e1 := int_approx _ hexp_u_cont (Real.exp L_top) ((n : ℝ) + 1) ((n : ℝ) + 1 + t)
        (by linarith [ht.1]) fun s hs ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using hR1 s (by linarith [hs.1, hn1])
      have e2 := int_approx _ hexp_u_cont (Real.exp L_bot) (-(n : ℝ) - 1) (-(n : ℝ) - 1 + t)
        (by linarith [ht.1]) fun s hs ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using hR2 s (by linarith [hs.2, ht.2, hn2])
      have e3 := int_approx _ hexp_neg_u_cont (Real.exp (-L_bot)) (-(n : ℝ) - 1 - t) (-(n : ℝ) - 1)
        (by linarith [ht.1]) fun s hs ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using hR3 s (by linarith [hs.2, hn3])
      have e4 := int_approx _ hexp_neg_u_cont (Real.exp (-L_top)) ((n : ℝ) + 1 - t) ((n : ℝ) + 1)
        (by linarith [ht.1]) fun s hs ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using hR4 s (by linarith [hs.1, ht.2, hn4])
      rw [show (n : ℝ) + 1 + t - ((n : ℝ) + 1) = t by ring] at e1
      rw [show -(n : ℝ) - 1 + t - (-(n : ℝ) - 1) = t by ring] at e2
      rw [show -(n : ℝ) - 1 - (-(n : ℝ) - 1 - t) = t by ring] at e3
      rw [show (n : ℝ) + 1 - ((n : ℝ) + 1 - t) = t by ring] at e4
      have htle : t * (ε / 8) ≤ ε / 8 := by nlinarith [ht.2]
      have hdiff : t * target - flux_fn (-(n : ℝ) - 1) ((n : ℝ) + 1) t =
          ((t * Real.exp L_top - ∫ s in ((n : ℝ) + 1)..((n : ℝ) + 1 + t), Real.exp (u s)) -
          (t * Real.exp L_bot - ∫ s in (-(n : ℝ) - 1)..(-(n : ℝ) - 1 + t), Real.exp (u s))) +
          ((t * Real.exp (-L_bot) - ∫ s in (-(n : ℝ) - 1 - t)..(-(n : ℝ) - 1), Real.exp (-u s)) -
          (t * Real.exp (-L_top) - ∫ s in ((n : ℝ) + 1 - t)..((n : ℝ) + 1), Real.exp (-u s))) := by
        simp only [target, flux_fn]; ring
      rw [Real.dist_eq, hdiff]
      have h12 := (abs_sub _ _).trans (add_le_add e1 e2)
      have h34 := (abs_sub _ _).trans (add_le_add e3 e4)
      refine (abs_add_le _ _).trans_lt ?_
      linarith
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, flux_fn (-(n : ℝ) - 1) ((n : ℝ) + 1) t)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, t * target)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 h_inner_unif)
        (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        ((hflux_cont_fn (-(n : ℝ) - 1) ((n : ℝ) + 1)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t * target)).intervalIntegrable 0 1)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := ε / 2) fun t ht ↦ by
          have htu := Ioc_subset_Icc_self ht
          rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at htu
          rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]; exact (hN n hn t htu).le
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at hnorm; linarith
    have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ ↦ t * t / 2)
        (fun x _ ↦ (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).congr_deriv (by ring))
        ((continuous_id' : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 1)
      norm_num at h; exact h
    have hval : d * ∫ t in (0 : ℝ)..1, t * target = (d / 2) * target := by
      rw [intervalIntegral.integral_mul_const, hid]; ring
    simpa only [flux, hval] using hint_lim.const_mul d
  have hflux_lim_pos : 0 < (d / 2) * ((Real.exp L_top - Real.exp (-L_top)) -
      (Real.exp L_bot - Real.exp (-L_bot))) :=
    lt_of_lt_of_le hint_pos (ge_of_tendsto hflux_tendsto (Eventually.of_forall hint_le_flux))
  have hsinh_lt : Real.exp L_bot - Real.exp (-L_bot) < Real.exp L_top - Real.exp (-L_top) := by
    have hmul := pos_of_mul_pos_right hflux_lim_pos (by positivity)
    linarith
  have hsinh_mono : StrictMono (fun x : ℝ ↦ Real.exp x - Real.exp (-x)) := fun x y hxy ↦ by
    have h1 := Real.exp_lt_exp.mpr hxy
    have h2 := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
    linarith
  rcases hL_top_mem with rfl | rfl <;> rcases hL_bot_mem with rfl | rfl
  · exact absurd hsinh_lt (lt_irrefl _)
  · exact absurd (hsinh_mono hmM) (not_lt_of_gt hsinh_lt)
  · exact ⟨hL_top, hL_bot⟩
  · exact absurd hsinh_lt (lt_irrefl _)

end BoundaryFlux

/-! ### Main Convergence Theorems (Chen–Guo 2003, Lemma 3.4) -/

section MainTheorems

/-- **Chen–Guo (2003), Lemma 3.4** (limit at `+∞`):
Let `c ≠ 0`, `d > 0`, `B ∈ ℝ`, and `x₀ ∈ ℝ`. If `θ : ℝ → ℝ` is continuous and bounded on
`[x₀ - 1, ∞)`, `r x → 0` as `x → +∞`, and for all `x ≥ x₀`,
`c * θ x = d * exp (∫ s in x..(x + 1), θ s) + d * exp (∫ s in x..(x - 1), θ s) + B + r x`,
then `θ` converges as `x → +∞` to some `ω ∈ ℝ` satisfying `expShiftChar c d B ω = 0`. -/
theorem tendsto_atTop_of_exp_shift_integral {c d B x₀ : ℝ} {θ r : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : ContinuousOn θ (Set.Ici (x₀ - 1)))
    (hθ_bdd : ∃ K, ∀ x ≥ x₀ - 1, |θ x| ≤ K) (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x ≥ x₀, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B + r x) :
    ∃ ω : ℝ, Tendsto θ atTop (𝓝 ω) ∧ expShiftChar c d B ω = 0 := by
  obtain ⟨K, hK⟩ := hθ_bdd
  have hb := bounded_under_of_abs_le hK
  let m : ℝ := liminf θ atTop
  let M : ℝ := limsup θ atTop
  have hmM_le : m ≤ M := liminf_le_limsup hb.1 hb.2
  obtain ⟨hm_root, hM_root⟩ :=
    expShiftChar_liminf_and_limsup_eq_zero hc hd hθ_cont ⟨K, hK⟩ hr heq
  have hm_eq_M : m = M := by
    by_contra hne
    have hmM : m < M := lt_of_le_of_ne hmM_le hne
    set mid : ℝ := (m + M) / 2 with hmid_def
    have hm_lt_mid : m < mid := by rw [hmid_def]; linarith
    have hmid_lt_M : mid < M := by rw [hmid_def]; linarith
    have hex_pair : ∀ n : ℕ, ∃ a b : ℝ,
        max x₀ (n : ℝ) ≤ a ∧ a < b ∧ mid < θ a ∧ θ b < mid ∧
          θ b < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨a, ha_ge, ha_val⟩ := (frequently_atTop.1
        (frequently_lt_of_lt_limsup hb.2.isCobounded_le hmid_lt_M)) (max x₀ (n : ℝ))
      let δ : ℝ := min (mid - m) (1 / ((n : ℝ) + 1))
      have hδ : 0 < δ := lt_min (sub_pos.mpr hm_lt_mid) (by positivity)
      obtain ⟨b, hb_ge, hb_val⟩ := (frequently_atTop.1
        (frequently_lt_of_liminf_lt hb.1.isCobounded_ge (lt_add_of_pos_right m hδ))) (a + 1)
      exact ⟨a, b, ha_ge, by linarith, ha_val,
        hb_val.trans_le (by linarith [min_le_left (mid - m) (1 / ((n : ℝ) + 1))]),
        hb_val.trans_le (by linarith [min_le_right (mid - m) (1 / ((n : ℝ) + 1))])⟩
    choose a b ha_ge hab ha_val hb_val hb_m using hex_pair
    let S : ℕ → Set ℝ := fun n ↦ {x ∈ Set.Icc (a n) (b n) | mid ≤ θ x}
    let z : ℕ → ℝ := fun n ↦ sSup (S n)
    have ha_x0 : ∀ n, x₀ ≤ a n := fun n ↦ (le_max_left x₀ (n : ℝ)).trans (ha_ge n)
    have hS_closed : ∀ n, IsClosed (S n) := fun n ↦
      (hθ_cont.mono fun x hx ↦
        mem_Ici.2 (by linarith [ha_x0 n, hx.1])).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS_bdd : ∀ n, BddAbove (S n) := fun n ↦ ⟨b n, fun _ hx ↦ hx.1.2⟩
    have hz_mem : ∀ n, z n ∈ S n := fun n ↦
      (hS_closed n).csSup_mem ⟨a n, ⟨le_rfl, (hab n).le⟩, (ha_val n).le⟩ (hS_bdd n)
    have hz_lt_b : ∀ n, z n < b n := fun n ↦ lt_of_le_of_ne (hz_mem n).1.2 fun heq_b ↦ by
      have hle := (hz_mem n).2; rw [heq_b] at hle; linarith [hb_val n]
    have hz_above : ∀ n, ∀ x ∈ Set.Ioc (z n) (b n), θ x < mid := fun n x hx ↦ by
      by_contra! hle
      have hxS : x ∈ S n := ⟨⟨(hz_mem n).1.1.trans hx.1.le, hx.2⟩, hle⟩
      linarith [le_csSup (hS_bdd n) hxS, hx.1]
    have hz_eq : ∀ n, θ (z n) = mid := fun n ↦ by
      refine le_antisymm ?_ (hz_mem n).2
      have hcont_sub : ContinuousWithinAt θ (Set.Ioc (z n) (b n)) (z n) :=
        (hθ_cont (z n) (mem_Ici.2 (by linarith [ha_x0 n, (hz_mem n).1.1]))).mono
          fun x hx ↦ mem_Ici.2 (by linarith [ha_x0 n, (hz_mem n).1.1, hx.1])
      have hnebot : (𝓝[Set.Ioc (z n) (b n)] (z n)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT (hz_lt_b n)]; infer_instance
      exact le_of_tendsto hcont_sub
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hz_above n x hx).le)
    have hz_top : Tendsto z atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_max_right x₀ (n : ℝ)).trans
        ((ha_ge n).trans (hz_mem n).1.1)) tendsto_natCast_atTop_atTop
    obtain ⟨φ, u, hφ, hu_cont, hu_unif, hu_range, hu_eq⟩ :=
      exists_subseq_autonomous_exp_shift hc hd hθ_cont ⟨K, hK⟩ hr heq hz_top
    have hu0 : u 0 = mid := tendsto_nhds_unique
      (by simpa only [add_zero] using hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0))
      (by simp [hz_eq])
    have hu_top : Tendsto u atTop (𝓝 M) :=
      (tendsto_atTop_and_atBot_of_autonomous_mid hc hd hmM hm_root hM_root hu_cont hu_range hu_eq
        (hu0.trans hmid_def)).1
    have hgap_top : Tendsto (fun k ↦ b (φ k) - z (φ k)) atTop atTop := by
      by_contra hnot
      rw [tendsto_atTop] at hnot; push Not at hnot
      obtain ⟨B₀, hfreq⟩ := hnot
      obtain ⟨τ, -, ψ, hψ, hτ⟩ := isCompact_Icc.tendsto_subseq'
        (hfreq.mono fun k hk ↦ ⟨sub_nonneg.mpr (hz_lt_b (φ k)).le, hk.le⟩ :
          ∃ᶠ k in atTop, b (φ k) - z (φ k) ∈ Set.Icc 0 B₀)
      have hb_lim_m : Tendsto (fun j ↦ θ (b (φ (ψ j)))) atTop (𝓝 m) := by
        refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · exact (tendsto_atTop_mono (fun j ↦ (hz_lt_b (φ (ψ j))).le)
            (hz_top.comp (hφ.comp hψ).tendsto_atTop)).eventually
            (eventually_lt_of_lt_liminf ha hb.2)
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - m))
          filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually_ge_atTop N] with j hj
          have hpos : 0 < a - m := sub_pos.mpr ha
          have hlt1 : 1 / (a - m) < (φ (ψ j) : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hj)
          have h1 : 1 / ((φ (ψ j) : ℝ) + 1) < a - m :=
            (div_lt_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hpos).1 hlt1])
          linarith [hb_m (φ (ψ j))]
      have hb_lim_uτ : Tendsto (fun j ↦ θ (b (φ (ψ j)))) atTop (𝓝 (u τ)) := by
        have hcomp0 := (tendstoLocallyUniformly_iff_forall_isCompact.1 hu_unif)
          (Set.Icc (τ - 1) (τ + 1)) isCompact_Icc
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually
          ((Metric.tendstoUniformlyOn_iff.1 hcomp0) (ε / 2) (half_pos hε)))
        obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 hu_cont τ (ε / 2) (half_pos hε)
        obtain ⟨N2, hN2⟩ := eventually_atTop.1
          (hτ (Metric.ball_mem_nhds τ (lt_min hδ zero_lt_one)))
        refine ⟨max N1 N2, fun j hj ↦ ?_⟩
        set yj : ℝ := b (φ (ψ j)) - z (φ (ψ j))
        have hyj_def : yj = b (φ (ψ j)) - z (φ (ψ j)) := rfl
        have hd_ball := hN2 j ((le_max_right N1 N2).trans hj)
        dsimp only [Function.comp_def] at hd_ball
        rw [← hyj_def, Metric.mem_ball, Real.dist_eq, abs_lt] at hd_ball
        have hyj_mem : yj ∈ Set.Icc (τ - 1) (τ + 1) := by
          have hle1 : min δ 1 ≤ 1 := min_le_right δ 1
          exact ⟨by linarith [hd_ball.1], by linarith [hd_ball.2]⟩
        have hd1 := hN1 j ((le_max_left N1 N2).trans hj) yj hyj_mem
        have hd2 := hδc yj ((Real.dist_eq yj τ ▸ abs_lt.2 hd_ball).trans_le (min_le_left δ 1))
        rw [show b (φ (ψ j)) = z (φ (ψ j)) + yj by simp [yj]]
        calc dist (θ (z (φ (ψ j)) + yj)) (u τ)
            ≤ dist (u yj) (θ (z (φ (ψ j)) + yj)) + dist (u yj) (u τ) := by
              rw [dist_comm (u yj)]; exact dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
          _ = ε := add_halves ε
      have huτ : u τ = m := tendsto_nhds_unique hb_lim_uτ hb_lim_m
      have hu_const := eq_const_of_autonomous_exp_shift_eq_lower hc hd hu_cont
        ⟨_, fun y ↦ abs_le_max_abs_of_mem_Icc (hu_range y)⟩ (fun y ↦ (hu_range y).1) hu_eq huτ
      linarith [hu_const 0, hu0, hm_lt_mid]
    have hu_le_mid : ∀ y > 0, u y ≤ mid := fun y hy ↦ le_of_tendsto
      (hu_unif.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
      (by filter_upwards [hgap_top.eventually_ge_atTop y] with k hk
          exact (hz_above (φ k) (z (φ k) + y) ⟨by linarith, by linarith⟩).le)
    have hM_le_mid : M ≤ mid :=
      le_of_tendsto hu_top ((eventually_gt_atTop 0).mono fun y hy ↦ hu_le_mid y hy)
    linarith [hmid_lt_M]
  exact ⟨M, tendsto_of_liminf_eq_limsup hm_eq_M rfl hb.1 hb.2, hM_root⟩

/-- **Chen–Guo (2003), Lemma 3.4** (limit at `-∞`):
Let `c ≠ 0`, `d > 0`, `B ∈ ℝ`, and `x₀ ∈ ℝ`. If `θ : ℝ → ℝ` is continuous and bounded on
`(-∞, x₀ + 1]`, `r x → 0` as `x → -∞`, and for all `x ≤ x₀`,
`c * θ x = d * exp (∫ s in x..(x + 1), θ s) + d * exp (∫ s in x..(x - 1), θ s) + B + r x`,
then `θ` converges as `x → -∞` to some `ω ∈ ℝ` satisfying `expShiftChar c d B ω = 0`. -/
theorem tendsto_atBot_of_exp_shift_integral {c d B x₀ : ℝ} {θ r : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : ContinuousOn θ (Set.Iic (x₀ + 1)))
    (hθ_bdd : ∃ K, ∀ x ≤ x₀ + 1, |θ x| ≤ K) (hr : Tendsto r atBot (𝓝 0))
    (heq : ∀ x ≤ x₀, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B + r x) :
    ∃ ω : ℝ, Tendsto θ atBot (𝓝 ω) ∧ expShiftChar c d B ω = 0 := by
  let θhat : ℝ → ℝ := fun y ↦ -θ (-y)
  let rhat : ℝ → ℝ := fun y ↦ r (-y)
  have hcont : ContinuousOn θhat (Set.Ici (-x₀ - 1)) :=
    (hθ_cont.comp continuous_neg.continuousOn fun y hy ↦ by
      change -y ≤ x₀ + 1; linarith [mem_Ici.mp hy]).neg
  have hbdd : ∃ K, ∀ y ≥ -x₀ - 1, |θhat y| ≤ K := by
    obtain ⟨K, hK⟩ := hθ_bdd
    exact ⟨K, fun y hy ↦ by simpa only [θhat, abs_neg] using hK (-y) (by linarith)⟩
  have heq_hat : ∀ y ≥ -x₀, (-c) * θhat y =
      d * Real.exp (∫ s in y..(y + 1), θhat s) +
        d * Real.exp (∫ s in y..(y - 1), θhat s) + B + rhat y := fun y hy ↦ by
    have h1 : ∫ s in y..(y + 1), θhat s = ∫ s in (-y)..(-y - 1), θ s := by
      simp only [θhat]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
        ← intervalIntegral.integral_symm]; congr 1; ring
    have h2 : ∫ s in y..(y - 1), θhat s = ∫ s in (-y)..(-y + 1), θ s := by
      simp only [θhat]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
        ← intervalIntegral.integral_symm]; congr 1; ring
    rw [h1, h2]
    simpa only [θhat, rhat, neg_mul, mul_neg, neg_neg, add_comm] using heq (-y) (by linarith)
  obtain ⟨ωhat, hlim_hat, hchar_hat⟩ := tendsto_atTop_of_exp_shift_integral
    (neg_ne_zero.mpr hc) hd hcont hbdd (hr.comp tendsto_neg_atTop_atBot) heq_hat
  refine ⟨-ωhat, ?_, ?_⟩
  · simpa [θhat] using (hlim_hat.comp tendsto_neg_atBot_atTop).neg
  · rw [← neg_neg ωhat, expShiftChar_neg_neg] at hchar_hat; exact hchar_hat

/-- Autonomous specialization of Chen–Guo (2003, Lemma 3.4) at `+∞`. -/
theorem tendsto_atTop_of_autonomous_exp_shift_integral {c d B : ℝ} {θ : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : Continuous θ) (hθ_bdd : ∃ K, ∀ x, |θ x| ≤ K)
    (heq : ∀ x, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B) :
    ∃ ω : ℝ, Tendsto θ atTop (𝓝 ω) ∧ expShiftChar c d B ω = 0 := by
  obtain ⟨K, hK⟩ := hθ_bdd
  exact tendsto_atTop_of_exp_shift_integral (x₀ := 0) (r := 0) hc hd hθ_cont.continuousOn
    ⟨K, fun x _ ↦ hK x⟩ tendsto_const_nhds fun x _ ↦ by simpa using heq x

/-- Autonomous specialization of Chen–Guo (2003, Lemma 3.4) at `-∞`. -/
theorem tendsto_atBot_of_autonomous_exp_shift_integral {c d B : ℝ} {θ : ℝ → ℝ}
    (hc : c ≠ 0) (hd : 0 < d) (hθ_cont : Continuous θ) (hθ_bdd : ∃ K, ∀ x, |θ x| ≤ K)
    (heq : ∀ x, c * θ x =
      d * Real.exp (∫ s in x..(x + 1), θ s) +
        d * Real.exp (∫ s in x..(x - 1), θ s) + B) :
    ∃ ω : ℝ, Tendsto θ atBot (𝓝 ω) ∧ expShiftChar c d B ω = 0 := by
  obtain ⟨K, hK⟩ := hθ_bdd
  exact tendsto_atBot_of_exp_shift_integral (x₀ := 0) (r := 0) hc hd hθ_cont.continuousOn
    ⟨K, fun x _ ↦ hK x⟩ tendsto_const_nhds fun x _ ↦ by simpa using heq x

end MainTheorems

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Constant autonomous solution witness: for every `c, d, ω : ℝ`, the constant function
`θ ≡ ω` satisfies the autonomous exponential shift integral equation with
`B = c * ω - d * (exp ω + exp (-ω))` and `expShiftChar c d B ω = 0`. -/
theorem exists_autonomous_exp_shift_const (c d ω : ℝ) :
    ∃ B : ℝ, (∀ x : ℝ, c * ω =
      d * Real.exp (∫ _ in x..(x + 1), ω) +
        d * Real.exp (∫ _ in x..(x - 1), ω) + B) ∧
      expShiftChar c d B ω = 0 := by
  refine ⟨c * ω - d * (Real.exp ω + Real.exp (-ω)), fun x ↦ ?_, by simp [expShiftChar_def]⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  rw [show x - 1 - x = -1 by ring]; simp only [one_mul, neg_one_mul]; ring

/-- Non-constant converging witness with nontrivial decaying remainder: `θ x = (1 + x ^ 2)⁻¹`
satisfies the exponential shift integral equation with `c = 1`, `d = 1`, `B = -2`, and a
remainder `r x → 0` as `x → +∞`, converging to the characteristic root `0`. -/
theorem exists_nonconst_exp_shift_tendsto_atTop :
    ∃ θ r : ℝ → ℝ,
      Continuous θ ∧ (∀ x, |θ x| ≤ 1) ∧ θ 0 ≠ θ 1 ∧
      Tendsto r atTop (𝓝 0) ∧
      (∀ x, 1 * θ x =
        1 * Real.exp (∫ s in x..(x + 1), θ s) +
          1 * Real.exp (∫ s in x..(x - 1), θ s) + (-2) + r x) ∧
      Tendsto θ atTop (𝓝 0) ∧ expShiftChar 1 1 (-2) 0 = 0 := by
  let θ : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  let r : ℝ → ℝ := fun x ↦
    θ x - (Real.exp (∫ s in x..(x + 1), θ s) + Real.exp (∫ s in x..(x - 1), θ s) - 2)
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.2 fun x ↦ (continuousAt_const.add (continuousAt_id.pow 2)).inv₀
      (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  have hθ_bdd : ∀ x, |θ x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (by positivity : 0 < θ x)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hθ_lim : Tendsto θ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hI_lim : ∀ δ : ℝ, |δ| ≤ 1 → Tendsto (fun x ↦ ∫ s in x..(x + δ), θ s) atTop (𝓝 0) := by
    intro δ hδ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hθ_lim (Metric.ball_mem_nhds 0 (half_pos hε)))
    refine ⟨R + 1, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + δ)
      (f := θ) (C := ε / 2) fun s hs ↦ by
        have hsu := Ioc_subset_Icc_self hs
        have hR_le : R ≤ s := by
          rcases le_or_gt x (x + δ) with hle | hlt
          · rw [min_eq_left hle] at hsu; linarith [hsu.1]
          · rw [min_eq_right hlt.le] at hsu; linarith [hsu.1, abs_le.1 hδ]
        simpa [Real.norm_eq_abs, Real.dist_eq] using (Metric.mem_ball.1 (hR s hR_le)).le
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hnorm
    have hmul : ε / 2 * |δ| ≤ ε / 2 := by nlinarith [abs_nonneg δ]
    linarith
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have he1 := Real.continuous_exp.continuousAt.tendsto.comp (hI_lim 1 (by norm_num))
    have he2 := Real.continuous_exp.continuousAt.tendsto.comp
      (by simpa [sub_eq_add_neg] using hI_lim (-1) (by norm_num) :
        Tendsto (fun x ↦ ∫ s in x..(x - 1), θ s) atTop (𝓝 0))
    simpa only [r, Function.comp_def, Real.exp_zero, show (0 : ℝ) - (1 + 1 - 2) = 0 by norm_num]
      using hθ_lim.sub ((he1.add he2).sub (tendsto_const_nhds (x := (2 : ℝ))))
  refine ⟨θ, r, hθ_cont, hθ_bdd, by norm_num [θ], hr_lim,
    fun x ↦ by simp only [r]; ring, hθ_lim, by simp⟩

/-- Sharpness of `c ≠ 0`: when `c = 0`, `d = 1`, and `B = -2`, the bounded smooth periodic
function `θ x = sin (2 * π * x)` satisfies the autonomous equation everywhere on `ℝ` with
`r = 0`, yet fails to converge as `x → +∞`. -/
theorem exists_autonomous_exp_shift_zero_speed_not_tendsto :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ x, |θ x| ≤ 1) ∧
      (∀ x, 0 * θ x = 1 * Real.exp (∫ s in x..(x + 1), θ s) +
        1 * Real.exp (∫ s in x..(x - 1), θ s) + (-2)) ∧
      ¬ ∃ ω : ℝ, Tendsto θ atTop (𝓝 ω) := by
  let θ : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
  have hθ_cont : Continuous θ := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hper : Function.Periodic θ 1 := fun x ↦ by
    simp only [θ, mul_add, mul_one]; exact Real.sin_add_two_pi (2 * Real.pi * x)
  have hint0 : ∫ s in (0 : ℝ)..1, θ s = 0 := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ -Real.cos (2 * Real.pi * s) / (2 * Real.pi)) (θ s) s := fun s _ ↦ by
      have hc := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (2 * Real.pi))
      refine (hc.neg.div_const (2 * Real.pi)).congr_deriv ?_
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hpi]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hθ_cont.intervalIntegrable 0 1)]
    simp [Real.cos_two_pi, Real.cos_zero]
  have hint_add : ∀ x : ℝ, ∫ s in x..(x + 1), θ s = 0 := fun x ↦ by
    simpa [hint0] using hper.intervalIntegral_add_eq x 0
  have hint_sub : ∀ x : ℝ, ∫ s in x..(x - 1), θ s = 0 := fun x ↦ by
    have h := hint_add (x - 1); rw [sub_add_cancel] at h
    rw [intervalIntegral.integral_symm, h, neg_zero]
  refine ⟨θ, hθ_cont, fun x ↦ Real.abs_sin_le_one _,
    fun x ↦ by simp [hint_add x, hint_sub x]; norm_num, ?_⟩
  rintro ⟨ω, hω⟩
  have h0 : Tendsto (fun n : ℕ ↦ θ (n : ℝ)) atTop (𝓝 ω) := hω.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ θ ((n : ℝ) + 1 / 4)) atTop (𝓝 ω) :=
    hω.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 4 : ℝ))))
  have h0_eq : (fun n : ℕ ↦ θ (n : ℝ)) = fun _ ↦ 0 := funext fun n ↦ by
    simpa [θ] using hper.nat_mul_eq n
  have h1_eq : (fun n : ℕ ↦ θ ((n : ℝ) + 1 / 4)) = fun _ ↦ 1 := funext fun n ↦ by
    have hn := hper.nat_mul n (1 / 4); simp only [mul_one] at hn; rw [add_comm, hn]; simp only [θ]
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [h0_eq] at h0; rw [h1_eq] at h1
  exact zero_ne_one ((tendsto_nhds_unique h0 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h1 tendsto_const_nhds))

/-- Sharpness of `Tendsto r atTop (𝓝 0)`: when `c = 1`, `d = 1`, and `B = -2`, the bounded
smooth periodic function `θ x = sin (2 * π * x)` satisfies the equation everywhere on `ℝ` with
bounded remainder `r = θ`, yet fails to converge as `x → +∞`. -/
theorem exists_exp_shift_bounded_remainder_not_tendsto :
    ∃ θ r : ℝ → ℝ, Continuous θ ∧ (∀ x, |θ x| ≤ 1) ∧ (∀ x, |r x| ≤ 1) ∧
      (∀ x, 1 * θ x = 1 * Real.exp (∫ s in x..(x + 1), θ s) +
        1 * Real.exp (∫ s in x..(x - 1), θ s) + (-2) + r x) ∧
      ¬ ∃ ω : ℝ, Tendsto θ atTop (𝓝 ω) := by
  obtain ⟨θ, hθ_cont, hθ_bdd, heq0, hnot⟩ := exists_autonomous_exp_shift_zero_speed_not_tendsto
  refine ⟨θ, θ, hθ_cont, hθ_bdd, hθ_bdd, fun x ↦ by linarith [heq0 x], hnot⟩

end Witnesses
end PaperLib.Lattice
