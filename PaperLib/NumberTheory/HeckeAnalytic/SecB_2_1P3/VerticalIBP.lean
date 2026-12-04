module

public import PaperLib.Analysis.MellinTransform.Inversion

import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.MellinInversion

/-!
# Vertical Integration by Parts and Strip Quadratic-Decay Bounds for Inverse Mellin Transforms

This module develops vertical-strip Cauchy derivative estimates, finite-interval and global
vertical integration by parts for the inverse Mellin transform `mellinInv`, and the resulting
logarithmic-decay and absolute `(dt / t)`-integrability criteria on `(0, ∞)`:

1. **Cauchy vertical-strip quadratic-decay preservation**:
   `exists_bound_sq_mul_deriv_of_verticalStrip` and
   `exists_bound_sq_mul_iteratedDeriv_of_verticalStrip` show that if `f : ℂ → ℂ` is holomorphic on
   the open vertical strip `{z : ℂ | a < z.re ∧ z.re < b}` and `z ↦ z ^ 2 * f z` is bounded on
   every closed substrip `[c, d] ⊆ (a, b)`, then `z ↦ z ^ 2 * iteratedDeriv n f z` is bounded on
   every closed substrip for every `n : ℕ`. Together with `verticalIntegrable_of_sq_mul_bounded`,
   this yields vertical integrability of `f` and all of its derivatives on every line in `(a, b)`.
2. **Finite-interval vertical integration by parts**:
   `intervalIntegral_deriv_mul_cpow_neg` expresses the truncated vertical integral of
   `deriv f (σ + i τ) * t ^ (-(σ + i τ))` over `[-T, T]` in terms of `(log t) * ∫ f * t ^ (-s)`
   and the exact boundary difference of `f (σ + i τ) * t ^ (-(σ + i τ))` at `±T`.
3. **Global vertical integration by parts for `mellinInv`**:
   `mellinInv_deriv_eq_log_mul_mellinInv`,
   `mellinInv_iteratedDeriv_two_eq_log_sq_mul_mellinInv`, and
   `log_sq_mul_cpow_mul_mellinInv_eq` establish
   `mellinInv σ (deriv f) t = (log t : ℂ) * mellinInv σ f t` and
   `((log t : ℂ) ^ 2) * (t ^ σ * mellinInv σ f t) = (2 * π)⁻¹ * ∫ τ, t ^ (-i τ) * f''(σ + i τ)`
   purely from vertical integrability of `f`, `deriv f`, and `iteratedDeriv 2 f`.
4. **Logarithmic decay bounds for `t ^ σ * mellinInv σ f t`**:
   `norm_log_sq_mul_cpow_mul_mellinInv_le_integral` bounds
   `‖((log t : ℂ) ^ 2) * (t ^ σ * mellinInv σ f t)‖` directly by the vertical `L¹` norm of
   `iteratedDeriv 2 f`, and `norm_log_sq_mul_cpow_mul_mellinInv_le` separates the vertical
   integral over `[-1, 1]` from the quadratic-decay tail `{τ : ℝ | 1 < |τ|}`.
5. **Absolute `(dt / t)`-integrability and Mellin convergence**:
   `integrableOn_inv_log_sq_div_Ioi`, `integrableOn_inv_log_sq_div_Ioo`,
   `integrableOn_cpow_mul_mellinInv_div_of_verticalIntegrable_iteratedDeriv_two`,
   `mellinConvergent_mellinInv_of_verticalIntegrable_iteratedDeriv_two`,
   `mellinConvergent_mellinInv_of_sq_mul_bounded_strip`, and
   `hasMellin_mellinInv_of_sq_mul_bounded_strip` establish `MellinConvergent (mellinInv σ f) σ`
   and `HasMellin (mellinInv σ f) s (f s)` from strip quadratic decay.
6. **Gaussian example**:
   `exists_bound_sq_mul_exp_sq_on_strip`, `mellinConvergent_mellinInv_exp_sq_zero`, and
   `hasMellin_mellinInv_exp_sq_zero_ne_zero` instantiate the strip hypotheses on
   `f(z) = exp(z ^ 2)` over `(-1, 1)` at `σ = 0` with `mellin (mellinInv 0 f) 0 = 1 ≠ 0`.

## Main declarations

- `MeasureTheory.exists_bound_sq_mul_deriv_of_verticalStrip`
- `MeasureTheory.exists_bound_sq_mul_iteratedDeriv_of_verticalStrip`
- `MeasureTheory.verticalIntegrable_of_sq_mul_bounded`
- `MeasureTheory.intervalIntegral_deriv_mul_cpow_neg`
- `MeasureTheory.mellinInv_deriv_eq_log_mul_mellinInv`
- `MeasureTheory.mellinInv_iteratedDeriv_two_eq_log_sq_mul_mellinInv`
- `MeasureTheory.log_sq_mul_cpow_mul_mellinInv_eq`
- `MeasureTheory.norm_log_sq_mul_cpow_mul_mellinInv_le_integral`
- `MeasureTheory.norm_log_sq_mul_cpow_mul_mellinInv_le`
- `MeasureTheory.integrableOn_inv_log_sq_div_Ioi`
- `MeasureTheory.integrableOn_inv_log_sq_div_Ioo`
- `MeasureTheory.integrableOn_cpow_mul_mellinInv_div_of_verticalIntegrable_iteratedDeriv_two`
- `MeasureTheory.mellinConvergent_mellinInv_of_verticalIntegrable_iteratedDeriv_two`
- `MeasureTheory.mellinConvergent_mellinInv_of_sq_mul_bounded_strip`
- `MeasureTheory.hasMellin_mellinInv_of_sq_mul_bounded_strip`
- `MeasureTheory.exists_bound_sq_mul_exp_sq_on_strip`
- `MeasureTheory.mellinConvergent_mellinInv_exp_sq_zero`
- `MeasureTheory.hasMellin_mellinInv_exp_sq_zero_ne_zero`
-/

public section

open Filter Set Real Complex Metric
open scoped Topology Interval

namespace MeasureTheory

/-! ### Cauchy vertical-strip quadratic-decay preservation and vertical integrability -/

section VerticalStripBounds

private lemma isOpen_verticalStrip (a b : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma norm_sq_add_mul_I (σ τ : ℝ) :
    ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ 2‖ = σ ^ 2 + τ ^ 2 := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma differentiableOn_iteratedDeriv_verticalStrip {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b}) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) {z : ℂ | a < z.re ∧ z.re < b}
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_verticalStrip hf n).deriv (isOpen_verticalStrip a b)

/-- **Cauchy vertical-strip first-derivative bound**: if `f : ℂ → ℂ` is holomorphic on the open
vertical strip `{z : ℂ | a < z.re ∧ z.re < b}` and `‖z ^ 2 * f z‖ ≤ M` on the closed substrip
`[c', d'] ⊆ (a, b)`, then `‖z ^ 2 * deriv f z‖` is uniformly bounded on every strictly interior
closed substrip `[c, d]` with `c' < c ≤ d < d'`. -/
theorem exists_bound_sq_mul_deriv_of_verticalStrip
    {a b c' c d d' M : ℝ} {f : ℂ → ℂ}
    (hac' : a < c') (hc'c : c' < c) (hcd : c ≤ d) (hdd' : d < d') (hd'b : d' < b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hbd : ∀ z : ℂ, c' ≤ z.re → z.re ≤ d' → ‖z ^ 2 * f z‖ ≤ M) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * deriv f z‖ ≤ M' := by
  let U : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b}
  have hU : IsOpen U := isOpen_verticalStrip a b
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd (c' : ℂ) (by simp) (by simp; linarith))
  let g : ℂ → ℂ := fun z ↦ z ^ 2 * f z
  have hg_diff : DifferentiableOn ℂ g U := ((differentiable_id.pow 2).differentiableOn).mul hf
  let r : ℝ := min (c - c') (d' - d) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hc'c) (sub_pos.mpr hdd'))
  let K : Set ℂ := {z : ℂ | c ≤ z.re ∧ z.re ≤ d} ∩ closedBall (0 : ℂ) 1
  have hK_closed : IsClosed {z : ℂ | c ≤ z.re ∧ z.re ≤ d} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).inter_left hK_closed
  have hK_sub : K ⊆ U := fun z hz ↦ ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hsf_cont : ContinuousOn (fun z : ℂ ↦ z * f z) K :=
    (continuous_id.continuousOn.mul hf.continuousOn).mono hK_sub
  obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn hsf_cont
  let B : ℝ := max (max B₀ 0) M
  have hB_nn : 0 ≤ B := le_trans (le_max_right B₀ 0) (le_max_left _ _)
  refine ⟨M / r + 2 * B, by positivity, fun s hcs hsd ↦ ?_⟩
  have hsub_closed : closedBall s r ⊆ {z : ℂ | c' ≤ z.re ∧ z.re ≤ d'} := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - s.re| ≤ r := by
      have h1 : |z.re - s.re| = |(z - s).re| := by simp
      rw [h1]
      exact (Complex.abs_re_le_norm (z - s)).trans hz
    rw [abs_le] at hre
    have hr1 : r ≤ (c - c') / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hr2 : r ≤ (d' - d) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith, by linarith⟩
  have hsub_U : closedBall s r ⊆ U := fun z hz ↦
    ⟨hac'.trans_le (hsub_closed hz).1, (hsub_closed hz).2.trans_lt hd'b⟩
  have hg_cl : DiffContOnCl ℂ g (ball s r) :=
    ⟨hg_diff.mono (ball_subset_closedBall.trans hsub_U),
      hg_diff.continuousOn.mono ((closure_ball_subset_closedBall (x := s) (ε := r)).trans hsub_U)⟩
  have hderiv_g : ‖deriv g s‖ ≤ M / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hg_cl fun z hz ↦
      hbd z (hsub_closed (sphere_subset_closedBall hz)).1
        (hsub_closed (sphere_subset_closedBall hz)).2
  have hs_U : s ∈ U := ⟨by linarith, by linarith⟩
  have hf_at : DifferentiableAt ℂ f s := hf.differentiableAt (hU.mem_nhds hs_U)
  have hg_hasDeriv : HasDerivAt g (2 * s * f s + s ^ 2 * deriv f s) s := by
    have hp : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact hp.mul hf_at.hasDerivAt
  have hsq_deriv : s ^ 2 * deriv f s = deriv g s - 2 * (s * f s) := by
    rw [hg_hasDeriv.deriv]; ring
  have hsf_le : ‖s * f s‖ ≤ B := by
    rcases le_or_gt ‖s‖ 1 with hs1 | hs1
    · exact (hB₀ s ⟨⟨hcs, hsd⟩, by simpa [mem_closedBall] using hs1⟩).trans
        ((le_max_left B₀ 0).trans (le_max_left _ _))
    · have h1 : ‖s * f s‖ ≤ ‖s ^ 2 * f s‖ := by
        calc ‖s * f s‖ = 1 * ‖s * f s‖ := (one_mul _).symm
          _ ≤ ‖s‖ * ‖s * f s‖ := mul_le_mul_of_nonneg_right hs1.le (norm_nonneg _)
          _ = ‖s ^ 2 * f s‖ := by rw [← norm_mul, sq, mul_assoc]
      exact (h1.trans (hbd s (hc'c.le.trans hcs) (hsd.trans hdd'.le))).trans (le_max_right _ _)
  calc ‖s ^ 2 * deriv f s‖
      = ‖deriv g s - 2 * (s * f s)‖ := by rw [hsq_deriv]
    _ ≤ ‖deriv g s‖ + ‖2 * (s * f s)‖ := norm_sub_le _ _
    _ = ‖deriv g s‖ + 2 * ‖s * f s‖ := by rw [norm_mul, Complex.norm_ofNat]
    _ ≤ M / r + 2 * B := add_le_add hderiv_g (mul_le_mul_of_nonneg_left hsf_le zero_le_two)

/-- **Cauchy vertical-strip iterated-derivative bound**: if `f : ℂ → ℂ` is holomorphic on the open
vertical strip `{z : ℂ | a < z.re ∧ z.re < b}` and `z ↦ z ^ 2 * f z` is bounded on every closed
substrip `[c, d] ⊆ (a, b)`, then for every `n : ℕ` and every closed substrip `[c, d] ⊆ (a, b)`,
`z ↦ z ^ 2 * iteratedDeriv n f z` is uniformly bounded on `[c, d]`. -/
theorem exists_bound_sq_mul_iteratedDeriv_of_verticalStrip
    {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hbd : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ M : ℝ, ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * f z‖ ≤ M)
    (n : ℕ) :
    ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * iteratedDeriv n f z‖ ≤ M := by
  induction n with
  | zero =>
    intro c d hac hcd hdb
    obtain ⟨M, hM⟩ := hbd c d hac hcd hdb
    refine ⟨max M 0, le_max_right _ _, fun z hcz hzd ↦ ?_⟩
    simpa [iteratedDeriv_zero] using (hM z hcz hzd).trans (le_max_left _ _)
  | succ n ih =>
    intro c d hac hcd hdb
    let c' : ℝ := (a + c) / 2
    let d' : ℝ := (d + b) / 2
    have hac' : a < c' := by dsimp only [c']; linarith
    have hc'c : c' < c := by dsimp only [c']; linarith
    have hdd' : d < d' := by dsimp only [d']; linarith
    have hd'b : d' < b := by dsimp only [d']; linarith
    obtain ⟨M, _, hM⟩ := ih c' d' hac' (by linarith) hd'b
    rw [iteratedDeriv_succ]
    exact exists_bound_sq_mul_deriv_of_verticalStrip hac' hc'c hcd hdd' hd'b
      (differentiableOn_iteratedDeriv_verticalStrip hf n) hM

/-- Quadratic vertical decay `‖(σ + i τ) ^ 2 * g (σ + i τ)‖ ≤ M` for `|τ| > 1`, together with
continuity along `Re z = σ`, implies `Complex.VerticalIntegrable g σ`. -/
theorem verticalIntegrable_of_sq_mul_bounded {g : ℂ → ℂ} {σ : ℝ}
    (hcont : Continuous (fun τ : ℝ ↦ g ((σ : ℂ) + (τ : ℂ) * Complex.I)))
    (hbd : ∃ M : ℝ, ∀ τ : ℝ, 1 < |τ| →
      ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ 2 * g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M) :
    Complex.VerticalIntegrable g σ := by
  obtain ⟨M, hM⟩ := hbd
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hcont_w : ContinuousOn
      (fun τ : ℝ ↦ (1 + τ ^ 2) * ‖g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) (Icc (-1 : ℝ) 1) :=
    ((continuous_const.add (continuous_pow 2)).mul hcont.norm).continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_w
  let C : ℝ := max (max B₀ 0) (2 * M)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall fun τ ↦ ?_)
  have hden : 0 < 1 + τ ^ 2 := by positivity
  rcases le_or_gt |τ| 1 with hτ | hτ
  · have hτ_mem : τ ∈ Icc (-1 : ℝ) 1 := abs_le.mp hτ
    have h1 := hB₀ τ hτ_mem
    rw [Real.norm_of_nonneg (mul_nonneg hden.le (norm_nonneg _))] at h1
    have h2 : (1 + τ ^ 2) * ‖g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C :=
      h1.trans ((le_max_left B₀ 0).trans (le_max_left _ _))
    rw [mul_comm C, ← div_eq_inv_mul]
    exact (le_div_iff₀' hden).mpr h2
  · have hτ_sq : 1 < τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
    have hpos : 0 < σ ^ 2 + τ ^ 2 := by positivity
    have hle_den : 1 + τ ^ 2 ≤ 2 * (σ ^ 2 + τ ^ 2) := by nlinarith [sq_nonneg σ]
    have hmul : (σ ^ 2 + τ ^ 2) * ‖g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M := by
      rw [← norm_sq_add_mul_I σ τ, ← norm_mul]
      exact hM τ hτ
    have hbound : ‖g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ M / (σ ^ 2 + τ ^ 2) :=
      (le_div_iff₀' hpos).mpr hmul
    have hinv : M / (σ ^ 2 + τ ^ 2) ≤ (2 * M) * (1 + τ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hden]
      nlinarith
    exact hbound.trans (hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end VerticalStripBounds

/-! ### Finite-interval and global vertical integration by parts for `mellinInv` -/

section VerticalIntegrationByParts

private lemma hasDerivAt_vertical_eval {f : ℂ → ℂ} {σ τ : ℝ}
    (hf : DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I)) :
    HasDerivAt (fun x : ℝ ↦ f ((σ : ℂ) + (x : ℂ) * Complex.I))
      (Complex.I * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ := by
  have hline : HasDerivAt (fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * Complex.I) Complex.I τ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const Complex.I).const_add (σ : ℂ)
  have hcomp := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ hline
  change HasDerivAt (fun x : ℝ ↦ f ((σ : ℂ) + (x : ℂ) * Complex.I))
    (Complex.I • deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ at hcomp
  simpa only [smul_eq_mul] using hcomp

private lemma hasDerivAt_cpow_neg_vertical {σ t : ℝ} (ht : 0 < t) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (t : ℂ) ^ (-((σ : ℂ) + (x : ℂ) * Complex.I)))
      (-Complex.I * (Real.log t : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) τ := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfun : (fun x : ℝ ↦ (t : ℂ) ^ (-((σ : ℂ) + (x : ℂ) * Complex.I))) =
      fun x : ℝ ↦ Complex.exp (-((σ : ℂ) + (x : ℂ) * Complex.I) * (Real.log t : ℂ)) := by
    ext x
    rw [Complex.cpow_def_of_ne_zero ht0, Complex.ofReal_log ht.le, mul_comm]
  have hval : (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      Complex.exp (-((σ : ℂ) + (τ : ℂ) * Complex.I) * (Real.log t : ℂ)) := congrFun hfun τ
  rw [hfun, hval]
  have hlin : HasDerivAt (fun x : ℝ ↦ -((σ : ℂ) + (x : ℂ) * Complex.I) * (Real.log t : ℂ))
      (-Complex.I * (Real.log t : ℂ)) τ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * Complex.I) Complex.I τ := by
      simpa using (h1.mul_const Complex.I).const_add (σ : ℂ)
    exact h2.neg.mul_const (Real.log t : ℂ)
  have hexp := hlin.cexp
  simpa only [mul_comm (Complex.exp _)] using hexp

/-- **Finite-interval vertical integration by parts**: for `t > 0`, `f : ℂ → ℂ` holomorphic at
every point of the vertical segment `σ + i τ` (`τ ∈ [-T, T]`) with continuous derivative along
the segment,
`(1 / (2π)) ∫_{-T}^{T} f'(σ + iτ) t^{-(σ + iτ)} dτ` equals
`(log t) (1 / (2π)) ∫_{-T}^{T} f(σ + iτ) t^{-(σ + iτ)} dτ` plus the boundary difference
`(1 / (2πi)) [f(σ + iT) t^{-(σ + iT)} - f(σ - iT) t^{-(σ - iT)}]`. -/
theorem intervalIntegral_deriv_mul_cpow_neg {f : ℂ → ℂ} {σ T t : ℝ} (ht : 0 < t)
    (hdiff : ∀ τ ∈ Set.uIcc (-T) T, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hcont : ContinuousOn (fun τ : ℝ ↦ deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (Set.uIcc (-T) T)) :
    (1 / (2 * Real.pi : ℂ)) * ∫ τ in (-T)..T,
        deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I) * (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
      = (Real.log t : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ τ in (-T)..T,
            f ((σ : ℂ) + (τ : ℂ) * Complex.I) * (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)))
        + (1 / (2 * Real.pi * Complex.I)) *
          (f ((σ : ℂ) + (T : ℂ) * Complex.I) * (t : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * Complex.I))
           - f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
             (t : ℂ) ^ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) := by
  let u : ℝ → ℂ := fun τ ↦ f ((σ : ℂ) + (τ : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun τ ↦ Complex.I * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun τ ↦ (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
  let v' : ℝ → ℂ := fun τ ↦ -Complex.I * (Real.log t : ℂ) * v τ
  have hu : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt u (u' τ) τ := fun τ hτ ↦
    hasDerivAt_vertical_eval (hdiff τ hτ)
  have hv : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt v (v' τ) τ := fun τ _ ↦
    hasDerivAt_cpow_neg_vertical ht τ
  have hv_cont : Continuous v :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hu_cont : ContinuousOn u (Set.uIcc (-T) T) := fun τ hτ ↦
    (hu τ hτ).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Set.uIcc (-T) T) := continuousOn_const.mul hcont
  have hv'_cont : Continuous v' := continuous_const.mul hv_cont
  have hu'_int : IntervalIntegrable u' volume (-T) T := hu'_cont.intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume (-T) T := hv'_cont.continuousOn.intervalIntegrable
  have hftc := intervalIntegral.integral_deriv_mul_eq_sub hu hv hu'_int hv'_int
  have hadd := intervalIntegral.integral_add
    ((hu'_cont.mul hv_cont.continuousOn).intervalIntegrable (μ := volume))
    ((hu_cont.mul hv'_cont.continuousOn).intervalIntegrable (μ := volume))
  have hsplit : (∫ τ in (-T)..T, u' τ * v τ) + (∫ τ in (-T)..T, u τ * v' τ) =
      u T * v T - u (-T) * v (-T) := by
    simpa only [Pi.mul_apply] using hadd.symm.trans hftc
  have h1 : (∫ τ in (-T)..T, u' τ * v τ) =
      Complex.I * ∫ τ in (-T)..T,
        deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I) * v τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [u']; ring
  have h2 : (∫ τ in (-T)..T, u τ * v' τ) =
      (-Complex.I * (Real.log t : ℂ)) * ∫ τ in (-T)..T, u τ * v τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [v']; ring
  rw [h1, h2] at hsplit
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set J₁ : ℂ := ∫ τ in (-T)..T, deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I) * v τ
  set J₀ : ℂ := ∫ τ in (-T)..T, u τ * v τ
  set B : ℂ := u T * v T - u (-T) * v (-T)
  have hrel : Complex.I * J₁ = (Complex.I * (Real.log t : ℂ)) * J₀ + B := by
    linear_combination hsplit
  have hJ₁ : J₁ = (Real.log t : ℂ) * J₀ + B / Complex.I := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc Complex.I * J₁ = (Complex.I * (Real.log t : ℂ)) * J₀ + B := hrel
      _ = Complex.I * ((Real.log t : ℂ) * J₀ + B / Complex.I) := by
          field_simp [Complex.I_ne_zero]
  change (1 / (2 * Real.pi : ℂ)) * J₁ =
    (Real.log t : ℂ) * ((1 / (2 * Real.pi : ℂ)) * J₀) + (1 / (2 * Real.pi * Complex.I)) * B
  rw [hJ₁]
  field_simp [hpi, Complex.I_ne_zero]

/-- **Global vertical integration by parts for `mellinInv`**: if `f : ℂ → ℂ` is complex
differentiable along `Re z = σ` and both `f` and `deriv f` are vertically integrable at `σ`, then
for every `t > 0`, `mellinInv σ (deriv f) t = (Real.log t : ℂ) * mellinInv σ f t`. -/
theorem mellinInv_deriv_eq_log_mul_mellinInv {f : ℂ → ℂ} {σ t : ℝ} (ht : 0 < t)
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ) :
    mellinInv σ (deriv f) t = (Real.log t : ℂ) * mellinInv σ f t := by
  let u : ℝ → ℂ := fun τ ↦ f ((σ : ℂ) + (τ : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun τ ↦ Complex.I * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun τ ↦ (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
  let v' : ℝ → ℂ := fun τ ↦ -Complex.I * (Real.log t : ℂ) * v τ
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun x ↦ u x * v x) (u' τ * v τ + u τ * v' τ) τ := fun τ ↦
    (hasDerivAt_vertical_eval (hf_diff τ)).mul (hasDerivAt_cpow_neg_vertical ht τ)
  have huv_int : Integrable (fun τ : ℝ ↦ u τ * v τ) volume := by
    have h := hf_int.integrable_cpow_smul ht
    exact h.congr (.of_forall fun τ ↦ by dsimp only [u, v]; rw [smul_eq_mul, mul_comm])
  have hu'v_int : Integrable (fun τ : ℝ ↦ u' τ * v τ) volume := by
    have h := (hf'_int.integrable_cpow_smul ht).const_mul Complex.I
    exact h.congr (.of_forall fun τ ↦ by dsimp only [u', v]; rw [smul_eq_mul]; ring)
  have huv'_int : Integrable (fun τ : ℝ ↦ u τ * v' τ) volume := by
    have h := (hf_int.integrable_cpow_smul ht).const_mul (-Complex.I * (Real.log t : ℂ))
    exact h.congr (.of_forall fun τ ↦ by dsimp only [u, v, v']; rw [smul_eq_mul]; ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hu'v_int.add huv'_int) huv_int
  rw [integral_add hu'v_int huv'_int] at hzero
  have h1 : (∫ τ : ℝ, u' τ * v τ) =
      Complex.I * ∫ τ : ℝ, v τ * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun τ ↦ by dsimp only [u', v]; ring)
  have h2 : (∫ τ : ℝ, u τ * v' τ) =
      (-Complex.I * (Real.log t : ℂ)) * ∫ τ : ℝ, v τ * u τ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun τ ↦ by dsimp only [u, v, v']; ring)
  rw [h1, h2] at hzero
  have hint_eq : (∫ τ : ℝ, v τ * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      (Real.log t : ℂ) * ∫ τ : ℝ, v τ * u τ := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hzero
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, v τ * deriv f ((σ : ℂ) + (τ : ℂ) * Complex.I)) =
    (Real.log t : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ : ℝ, v τ * u τ)
  rw [hint_eq]
  ring

/-- **Second-order vertical integration by parts for `mellinInv`**: if `f` and `deriv f` are
complex differentiable along `Re z = σ` and `f`, `deriv f`, `iteratedDeriv 2 f` are vertically
integrable at `σ`, then for every `t > 0`,
`mellinInv σ (iteratedDeriv 2 f) t = ((Real.log t : ℂ) ^ 2) * mellinInv σ f t`. -/
theorem mellinInv_iteratedDeriv_two_eq_log_sq_mul_mellinInv {f : ℂ → ℂ} {σ t : ℝ} (ht : 0 < t)
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ)
    (hf''_int : Complex.VerticalIntegrable (iteratedDeriv 2 f) σ) :
    mellinInv σ (iteratedDeriv 2 f) t = ((Real.log t : ℂ) ^ 2) * mellinInv σ f t := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at hf''_int ⊢
  rw [mellinInv_deriv_eq_log_mul_mellinInv ht hf'_diff hf'_int hf''_int,
    mellinInv_deriv_eq_log_mul_mellinInv ht hf_diff hf_int hf'_int]
  ring

/-- Normalized second-order integration-by-parts identity: for `t > 0`,
`((log t : ℂ) ^ 2) * (t ^ σ * mellinInv σ f t)` equals
`(1 / (2 * π)) * ∫ τ : ℝ, t ^ (-i τ) * iteratedDeriv 2 f (σ + i τ)`. -/
theorem log_sq_mul_cpow_mul_mellinInv_eq {f : ℂ → ℂ} {σ t : ℝ} (ht : 0 < t)
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ)
    (hf''_int : Complex.VerticalIntegrable (iteratedDeriv 2 f) σ) :
    ((Real.log t : ℂ) ^ 2) * ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ τ : ℝ, (t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  calc ((Real.log t : ℂ) ^ 2) * ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t)
      = (t : ℂ) ^ (σ : ℂ) * (((Real.log t : ℂ) ^ 2) * mellinInv σ f t) := by ring
    _ = (t : ℂ) ^ (σ : ℂ) * mellinInv σ (iteratedDeriv 2 f) t := by
        rw [mellinInv_iteratedDeriv_two_eq_log_sq_mul_mellinInv ht hf_diff hf'_diff hf_int
          hf'_int hf''_int]
    _ = (1 / (2 * Real.pi : ℂ)) *
          ((t : ℂ) ^ (σ : ℂ) * ∫ τ : ℝ, (t : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) *
            iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
        simp only [mellinInv, smul_eq_mul, Complex.real_smul]
        push_cast
        ring
    _ = (1 / (2 * Real.pi : ℂ)) *
          ∫ τ : ℝ, (t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
            iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
        rw [← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only
        rw [← mul_assoc, ← Complex.cpow_add _ _ ht0]
        congr 2
        ring

end VerticalIntegrationByParts

/-! ### Split-integral logarithmic decay bound -/

section SplitIntegralBound

/-- **Split-integral `(log t)^2 * |t ^ σ * mellinInv σ f t|` upper bound**: splitting the vertical
line at `|τ| = 1`, if `iteratedDeriv 2 f` is continuous on `Re z = σ` and satisfies
`‖(σ + i τ) ^ 2 * iteratedDeriv 2 f (σ + i τ)‖ ≤ A` for `|τ| > 1`, then
`‖((log t : ℂ) ^ 2) * (t ^ σ * mellinInv σ f t)‖` is bounded by the compact-core integral over
`[-1, 1]` plus the quadratic tail integral of `A / (σ ^ 2 + τ ^ 2)` over `{τ : ℝ | 1 < |τ|}`. -/
theorem norm_log_sq_mul_cpow_mul_mellinInv_le {f : ℂ → ℂ} {σ t A : ℝ} (ht : 0 < t)
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ)
    (hcont : Continuous (fun τ : ℝ ↦ iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)))
    (hbd : ∀ τ : ℝ, 1 < |τ| →
      ‖((σ : ℂ) + (τ : ℂ) * Complex.I) ^ 2 *
        iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ A) :
    ‖((Real.log t : ℂ) ^ 2) * ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t)‖
      ≤ (1 / (2 * Real.pi)) *
          (∫ τ in Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
        + (1 / (2 * Real.pi)) * ∫ τ in {τ : ℝ | 1 < |τ|}, A / (σ ^ 2 + τ ^ 2) := by
  have hf''_int : Complex.VerticalIntegrable (iteratedDeriv 2 f) σ :=
    verticalIntegrable_of_sq_mul_bounded hcont ⟨A, hbd⟩
  have hA_nn : 0 ≤ A := (norm_nonneg _).trans (hbd 2 (by norm_num))
  rw [log_sq_mul_cpow_mul_mellinInv_eq ht hf_diff hf'_diff hf_int hf'_int hf''_int]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hcoef]
  have hnorm_eq : (∫ τ : ℝ, ‖(t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
        iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) =
      ∫ τ : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (-(τ : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.rpow_zero, one_mul]
  let S : Set ℝ := {τ : ℝ | 1 < |τ|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) S := by
    rw [Set.disjoint_left]
    intro τ hτ1 hτ2
    exact not_lt_of_ge (abs_le.mpr hτ1) hτ2
  have hunion : Set.Icc (-1 : ℝ) 1 ∪ S = Set.univ := by
    ext τ
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_univ, iff_true, S]
    rcases le_or_gt |τ| 1 with h | h
    · exact Or.inl (abs_le.mp h)
    · exact Or.inr h
  have hsplit_int : (∫ τ : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) =
      (∫ τ in Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) +
      (∫ τ in S, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS_meas hf''_int.norm.integrableOn hf''_int.norm.integrableOn]
  have htail_int : IntegrableOn (fun τ : ℝ ↦ A / (σ ^ 2 + τ ^ 2)) S := by
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ A / (σ ^ 2 + τ ^ 2)) (volume.restrict S) :=
      (measurable_const.div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
    refine (integrable_inv_one_add_sq.integrableOn (s := S).const_mul (2 * A)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hS_meas] with τ hτ
    change 1 < |τ| at hτ
    have hτ_sq : 1 < τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
    have hpos : 0 < σ ^ 2 + τ ^ 2 := by positivity
    have hden : 0 < 1 + τ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg hA_nn hpos.le), ← div_eq_mul_inv,
      div_le_div_iff₀ hpos hden]
    nlinarith [sq_nonneg σ]
  have htail_le : (∫ τ in S, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) ≤
      ∫ τ in S, A / (σ ^ 2 + τ ^ 2) := by
    refine setIntegral_mono_on hf''_int.norm.integrableOn htail_int hS_meas fun τ hτ ↦ ?_
    change 1 < |τ| at hτ
    have hτ_sq : 1 < τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
    have hpos : 0 < σ ^ 2 + τ ^ 2 := by positivity
    refine (le_div_iff₀' hpos).mpr ?_
    rw [← norm_sq_add_mul_I σ τ, ← norm_mul]
    exact hbd τ hτ
  calc (1 / (2 * Real.pi)) *
        ‖∫ τ : ℝ, (t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
      ≤ (1 / (2 * Real.pi)) *
          ∫ τ : ℝ, ‖(t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
            iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (1 / (2 * Real.pi)) *
          ((∫ τ in Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) +
           (∫ τ in S, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)) := by
        rw [hnorm_eq, hsplit_int]
    _ ≤ (1 / (2 * Real.pi)) *
          ((∫ τ in Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) +
           (∫ τ in S, A / (σ ^ 2 + τ ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_le) (by positivity)
    _ = (1 / (2 * Real.pi)) *
          (∫ τ in Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
        + (1 / (2 * Real.pi)) * ∫ τ in S, A / (σ ^ 2 + τ ^ 2) := mul_add _ _ _

end SplitIntegralBound

/-! ### Absolute `(dt / t)`-integrability and Mellin convergence of `mellinInv` -/

section AbsoluteIntegrability

/-- The logarithmic tail weight `(log t ^ 2)⁻¹ / t` is integrable on `(2, ∞)`. -/
theorem integrableOn_inv_log_sq_div_Ioi :
    IntegrableOn (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / t) (Set.Ioi (2 : ℝ)) := by
  have h := integrableOn_inv_div_log_sq_Ioi (c := (2 : ℝ)) one_lt_two
  exact h.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi

/-- The logarithmic singularity weight `(log t ^ 2)⁻¹ / t` is integrable on `(0, 1 / 2)`. -/
theorem integrableOn_inv_log_sq_div_Ioo :
    IntegrableOn (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / t) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := ((Real.log 2) ^ 2)⁻¹ + 1
  have hdom : IntegrableOn (fun t : ℝ ↦ (t * (1 + (1 * Real.log t) ^ 2))⁻¹)
      (Set.Ioo (0 : ℝ) (1 / 2)) :=
    (integrableOn_Ioi_zero_inv_mul_one_add_log_sq one_ne_zero).mono_set Ioo_subset_Ioi_self
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t ^ 2)⁻¹ / t)
      (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))) :=
    (((Real.measurable_log.pow_const 2).inv).div measurable_id).aestronglyMeasurable
  refine (hdom.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := ht.1
  have hlog_lt : Real.log t < -Real.log 2 := by
    have h1 : Real.log t < Real.log (1 / 2) := Real.log_lt_log ht_pos ht.2
    simpa [one_div, Real.log_inv] using h1
  have hlog_sq_gt : (Real.log 2) ^ 2 < (Real.log t) ^ 2 := by nlinarith
  have hlog_sq_pos : 0 < (Real.log t) ^ 2 := lt_trans (sq_pos_of_pos hlog2) hlog_sq_gt
  have h1_le : 1 ≤ ((Real.log 2) ^ 2)⁻¹ * (Real.log t) ^ 2 := by
    rw [inv_mul_eq_div, one_le_div (sq_pos_of_pos hlog2)]
    exact hlog_sq_gt.le
  have hnum_le : 1 + (Real.log t) ^ 2 ≤ C * (Real.log t) ^ 2 := by
    dsimp only [C]
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  have hden_pos : 0 < t * (1 + (Real.log t) ^ 2) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ ht_pos hden_pos]
  calc (Real.log t ^ 2)⁻¹ * (t * (1 + Real.log t ^ 2))
      = t * ((1 + Real.log t ^ 2) / (Real.log t) ^ 2) := by ring
    _ ≤ t * C := mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog_sq_pos).mpr hnum_le) ht_pos.le
    _ = C * t := mul_comm _ _

/-- **Absolute `(dt / t)`-integrability of `t ^ σ * mellinInv σ f t`**: if `f` and `deriv f` are
complex differentiable along `Re z = σ` and `f`, `deriv f`, and `iteratedDeriv 2 f` are vertically
integrable at `σ`, then `t ↦ ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t) / (t : ℂ)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_cpow_mul_mellinInv_div_of_verticalIntegrable_iteratedDeriv_two
    {f : ℂ → ℂ} {σ : ℝ}
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ)
    (hf''_int : Complex.VerticalIntegrable (iteratedDeriv 2 f) σ) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t) / (t : ℂ)) (Set.Ioi 0) := by
  let F : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t) / (t : ℂ)
  have hF_cont : ContinuousOn F (Set.Ioi 0) := by
    have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ)) (Set.Ioi 0) :=
      continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const t (σ : ℂ) (Or.inr ht.ne')
    exact (hpow.mul (continuousOn_mellinInv hf_int)).div Complex.continuous_ofReal.continuousOn
      fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.ne'
  let C : ℝ := (1 / (2 * Real.pi)) *
    ∫ τ : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hbound : ∀ t : ℝ, 0 < t → Real.log t ≠ 0 → ‖F t‖ ≤ C * ((Real.log t ^ 2)⁻¹ / t) := by
    intro t ht hlog
    have hlog_sq_pos : 0 < Real.log t ^ 2 := sq_pos_of_ne_zero hlog
    have hlog_bd : ‖((Real.log t : ℂ) ^ 2) * ((t : ℂ) ^ (σ : ℂ) * mellinInv σ f t)‖ ≤ C := by
      rw [log_sq_mul_cpow_mul_mellinInv_eq ht hf_diff hf'_diff hf_int hf'_int hf''_int, norm_mul]
      have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hcoef]
      have hnorm_eq : (∫ τ : ℝ, ‖(t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
            iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) =
          ∫ τ : ℝ, ‖iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
        have hre : (-(τ : ℂ) * Complex.I).re = 0 := by simp
        rw [hre, Real.rpow_zero, one_mul]
      calc (1 / (2 * Real.pi)) *
            ‖∫ τ : ℝ, (t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
              iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          ≤ (1 / (2 * Real.pi)) *
              ∫ τ : ℝ, ‖(t : ℂ) ^ (-(τ : ℂ) * Complex.I) *
                iteratedDeriv 2 f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = C := by rw [hnorm_eq]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hlog_bd
    have hphi : ‖(t : ℂ) ^ (σ : ℂ) * mellinInv σ f t‖ ≤ C * (Real.log t ^ 2)⁻¹ := by
      rw [mul_comm C, ← div_eq_inv_mul]
      exact (le_div_iff₀' hlog_sq_pos).mpr hlog_bd
    dsimp only [F]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hphi ht.le
  have hIoo : IntegrableOn F (Set.Ioo (0 : ℝ) (1 / 2)) := by
    refine (integrableOn_inv_log_sq_div_Ioo.const_mul C).mono'
      ((hF_cont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbound t ht.1 (ne_of_lt (Real.log_neg ht.1 (by linarith [ht.2])))
  have hIcc_sub : Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
    lt_of_lt_of_le (by norm_num) ht.1
  have hIcc : IntegrableOn F (Set.Icc (1 / 2 : ℝ) 2) :=
    (hF_cont.mono hIcc_sub).integrableOn_Icc
  have hIoi : IntegrableOn F (Set.Ioi (2 : ℝ)) := by
    have hIoi_sub : Set.Ioi (2 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_trans (by norm_num) ht
    refine (integrableOn_inv_log_sq_div_Ioi.const_mul C).mono'
      ((hF_cont.mono hIoi_sub).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t (lt_trans (by norm_num) ht) (ne_of_gt (Real.log_pos (lt_trans one_lt_two ht)))
  have hcover : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) 2 ∪ Set.Ioi 2 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · intro ht
      rcases lt_or_ge t (1 / 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨ht, h1⟩)
      · rcases le_or_gt t 2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨ht, _⟩ | ⟨h1, _⟩) | h2) <;> linarith
  rw [hcover]
  exact (hIoo.union hIcc).union hIoi

/-- **Mellin convergence of `mellinInv` via second-order vertical IBP**: if `f` and `deriv f` are
complex differentiable along `Re z = σ` and `f`, `deriv f`, and `iteratedDeriv 2 f` are vertically
integrable at `σ`, then `MellinConvergent (mellinInv σ f) σ`. -/
theorem mellinConvergent_mellinInv_of_verticalIntegrable_iteratedDeriv_two
    {f : ℂ → ℂ} {σ : ℝ}
    (hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I))
    (hf_int : Complex.VerticalIntegrable f σ)
    (hf'_int : Complex.VerticalIntegrable (deriv f) σ)
    (hf''_int : Complex.VerticalIntegrable (iteratedDeriv 2 f) σ) :
    MellinConvergent (mellinInv σ f) σ := by
  refine (integrableOn_cpow_mul_mellinInv_div_of_verticalIntegrable_iteratedDeriv_two
    hf_diff hf'_diff hf_int hf'_int hf''_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [smul_eq_mul, Complex.cpow_sub _ _ ht0, Complex.cpow_one, div_mul_eq_mul_div]

/-- **Mellin convergence from strip quadratic decay**: if `f : ℂ → ℂ` is holomorphic on the open
vertical strip `{z : ℂ | a < z.re ∧ z.re < b}` and `z ↦ z ^ 2 * f z` is bounded on every closed
substrip `[c, d] ⊆ (a, b)`, then `MellinConvergent (mellinInv σ f) σ` holds for every
`σ ∈ (a, b)`. -/
theorem mellinConvergent_mellinInv_of_sq_mul_bounded_strip
    {a b σ : ℝ} {f : ℂ → ℂ} (hσ : σ ∈ Set.Ioo a b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hbd : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ M : ℝ, ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * f z‖ ≤ M) :
    MellinConvergent (mellinInv σ f) σ := by
  have hU : IsOpen {z : ℂ | a < z.re ∧ z.re < b} := isOpen_verticalStrip a b
  have hmem : ∀ τ : ℝ, (σ : ℂ) + (τ : ℂ) * Complex.I ∈ {z : ℂ | a < z.re ∧ z.re < b} := by
    intro τ
    simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re] using hσ
  have hdiff_k : ∀ k : ℕ, ∀ τ : ℝ,
      DifferentiableAt ℂ (iteratedDeriv k f) ((σ : ℂ) + (τ : ℂ) * Complex.I) := fun k τ ↦
    (differentiableOn_iteratedDeriv_verticalStrip hf k).differentiableAt (hU.mem_nhds (hmem τ))
  have hvint_k : ∀ k : ℕ, Complex.VerticalIntegrable (iteratedDeriv k f) σ := by
    intro k
    obtain ⟨M, _, hM⟩ :=
      exists_bound_sq_mul_iteratedDeriv_of_verticalStrip hf hbd k σ σ hσ.1 le_rfl hσ.2
    have hcont : Continuous (fun τ : ℝ ↦ iteratedDeriv k f ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        ContinuousAt.comp (g := iteratedDeriv k f)
          (f := fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * Complex.I)
          (hdiff_k k τ).continuousAt (by fun_prop : Continuous fun x : ℝ ↦
            (σ : ℂ) + (x : ℂ) * Complex.I).continuousAt
    exact verticalIntegrable_of_sq_mul_bounded hcont ⟨M, fun τ _ ↦ hM _ (by simp) (by simp)⟩
  have hf_diff : ∀ τ : ℝ, DifferentiableAt ℂ f ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
    simpa [iteratedDeriv_zero] using hdiff_k 0
  have hf'_diff : ∀ τ : ℝ, DifferentiableAt ℂ (deriv f) ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
    simpa [iteratedDeriv_one] using hdiff_k 1
  have hf_int : Complex.VerticalIntegrable f σ := by simpa [iteratedDeriv_zero] using hvint_k 0
  have hf'_int : Complex.VerticalIntegrable (deriv f) σ := by
    simpa [iteratedDeriv_one] using hvint_k 1
  exact mellinConvergent_mellinInv_of_verticalIntegrable_iteratedDeriv_two
    hf_diff hf'_diff hf_int hf'_int (hvint_k 2)

/-- **Forward-of-inverse Mellin inversion from strip quadratic decay**: if `f : ℂ → ℂ` is
holomorphic on `{z : ℂ | a < z.re ∧ z.re < b}` and `z ↦ z ^ 2 * f z` is bounded on every closed
substrip `[c, d] ⊆ (a, b)`, then `HasMellin (mellinInv σ f) s (f s)` holds for all `σ ∈ (a, b)`
and `s : ℂ` with `a < s.re < b`. -/
theorem hasMellin_mellinInv_of_sq_mul_bounded_strip
    {a b σ : ℝ} {f : ℂ → ℂ} {s : ℂ}
    (hσ : σ ∈ Set.Ioo a b) (hs_lo : a < s.re) (hs_hi : s.re < b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hbd : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ M : ℝ, ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * f z‖ ≤ M) :
    HasMellin (mellinInv σ f) s (f s) := by
  have hU : IsOpen {z : ℂ | a < z.re ∧ z.re < b} := isOpen_verticalStrip a b
  refine hasMellin_mellinInv_of_strip hσ hs_lo hs_hi hf ?_ ?_
  · intro c hc
    obtain ⟨M, hM⟩ := hbd c c hc.1 le_rfl hc.2
    have hcont : Continuous (fun τ : ℝ ↦ f ((c : ℂ) + (τ : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        ContinuousAt.comp (g := f) (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * Complex.I)
          (hf.differentiableAt (hU.mem_nhds (by simpa using hc))).continuousAt
          (by fun_prop : Continuous fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * Complex.I).continuousAt
    exact verticalIntegrable_of_sq_mul_bounded hcont ⟨M, fun τ _ ↦ hM _ (by simp) (by simp)⟩
  · intro σ₁ σ₂ hσ₁ hσ₂ ε hε
    rcases le_or_gt σ₁ σ₂ with hle | hlt
    · obtain ⟨M, hM⟩ := hbd σ₁ σ₂ hσ₁ hle hσ₂
      let M₀ : ℝ := max M 0
      let T₀ : ℝ := Real.sqrt (M₀ / ε) + 1
      refine ⟨T₀, fun t ht c hc ↦ ?_⟩
      have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
      have ht_pos : 0 < |t| := hT₀_pos.trans_le ht
      have ht_sq_pos : 0 < t ^ 2 := by rw [← sq_abs t]; exact sq_pos_of_pos ht_pos
      have hsq_ge : M₀ / ε ≤ t ^ 2 := by
        have h1 : Real.sqrt (M₀ / ε) ≤ |t| := by dsimp only [T₀] at ht; linarith
        calc M₀ / ε = Real.sqrt (M₀ / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ |t| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          _ = t ^ 2 := sq_abs t
      have hden_pos : 0 < c ^ 2 + t ^ 2 := by positivity
      have hmul : (c ^ 2 + t ^ 2) * ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ := by
        rw [← norm_sq_add_mul_I c t, ← norm_mul]
        exact (hM ((c : ℂ) + (t : ℂ) * Complex.I) (by simpa using hc.1) (by simpa using hc.2)).trans
          (le_max_left _ _)
      have h1 : ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ / (c ^ 2 + t ^ 2) :=
        (le_div_iff₀' hden_pos).mpr hmul
      have h2 : M₀ / (c ^ 2 + t ^ 2) ≤ ε := by
        rw [div_le_iff₀ hden_pos]
        have hMε : M₀ ≤ ε * t ^ 2 := by
          have := (div_le_iff₀ hε).mp hsq_ge
          linarith
        nlinarith [sq_nonneg c]
      exact h1.trans h2
    · refine ⟨0, fun _ _ c hc ↦ ?_⟩
      exact absurd (hc.1.trans hc.2) (not_le.mpr hlt)

end AbsoluteIntegrability

/-! ### Concrete non-vacuity witness via `f(z) = exp(z ^ 2)` -/

section NonVacuityWitness

/-- The entire Gaussian kernel `f(z) = exp(z ^ 2)` satisfies the vertical-strip quadratic-decay
bound `‖z ^ 2 * exp(z ^ 2)‖ ≤ Real.exp 1` on every closed substrip `[c, d] ⊆ (-1, 1)`. -/
theorem exists_bound_sq_mul_exp_sq_on_strip :
    ∀ c d : ℝ, -1 < c → c ≤ d → d < 1 →
      ∃ M : ℝ, ∀ z : ℂ, c ≤ z.re → z.re ≤ d → ‖z ^ 2 * Complex.exp (z ^ 2)‖ ≤ M := by
  intro c d hc _ hd
  refine ⟨Real.exp 1, fun z hcz hzd ↦ ?_⟩
  have hre_sq : z.re ^ 2 ≤ 1 := by nlinarith
  have hnorm_sq : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hre_z2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    simp [sq, Complex.mul_re]
  have hexp_le : (1 + z.im ^ 2) * Real.exp (-z.im ^ 2) ≤ 1 := by
    calc (1 + z.im ^ 2) * Real.exp (-z.im ^ 2)
        ≤ Real.exp (z.im ^ 2) * Real.exp (-z.im ^ 2) := by
          have h1 : 1 + z.im ^ 2 ≤ Real.exp (z.im ^ 2) := by
            linarith [Real.add_one_le_exp (z.im ^ 2)]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [norm_mul, hnorm_sq, Complex.norm_exp, hre_z2]
  calc (z.re ^ 2 + z.im ^ 2) * Real.exp (z.re ^ 2 - z.im ^ 2)
      ≤ (1 + z.im ^ 2) * Real.exp (1 - z.im ^ 2) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp 1 * ((1 + z.im ^ 2) * Real.exp (-z.im ^ 2)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp 1 := mul_one _

/-- Non-vacuity witness for `mellinConvergent_mellinInv_of_sq_mul_bounded_strip`:
`f(z) = exp(z ^ 2)` on `(-1, 1)` at `σ = 0` yields `MellinConvergent (mellinInv 0 f) 0`. -/
theorem mellinConvergent_mellinInv_exp_sq_zero :
    MellinConvergent (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 :=
  mellinConvergent_mellinInv_of_sq_mul_bounded_strip (a := -1) (b := 1)
    ⟨by norm_num, by norm_num⟩
    (Complex.differentiable_exp.comp (differentiable_id.pow 2)).differentiableOn
    exists_bound_sq_mul_exp_sq_on_strip

/-- Concrete nonzero evaluation witness for `hasMellin_mellinInv_of_sq_mul_bounded_strip`:
`f(z) = exp(z ^ 2)` on `(-1, 1)` at `σ = 0, s = 0` satisfies
`HasMellin (mellinInv 0 f) 0 1` and `mellin (mellinInv 0 f) 0 ≠ 0`. -/
theorem hasMellin_mellinInv_exp_sq_zero_ne_zero :
    HasMellin (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 1 ∧
      mellin (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 ≠ 0 := by
  have h := hasMellin_mellinInv_of_sq_mul_bounded_strip (a := -1) (b := 1) (σ := 0) (s := 0)
    (f := fun z : ℂ ↦ Complex.exp (z ^ 2))
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (Complex.differentiable_exp.comp (differentiable_id.pow 2)).differentiableOn
    exists_bound_sq_mul_exp_sq_on_strip
  have h1 : HasMellin (mellinInv 0 (fun z : ℂ ↦ Complex.exp (z ^ 2))) 0 1 := by
    simpa only [sq, mul_zero, Complex.exp_zero] using h
  refine ⟨h1, ?_⟩
  rw [mellin_mellinInv_exp_sq_zero]
  exact one_ne_zero

end NonVacuityWitness

end MeasureTheory
