module

public import PaperLib.Analysis.ODE.ComplexLinear.Cauchy
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PaperLib.Analysis.ODE.ParametricLinear
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Global Disk Existence, Uniqueness, and Joint Parametric Holomorphicity for Complex Linear ODEs

This module extends the local holomorphic Cauchy theory of
`PaperLib.Analysis.ODE.ComplexLinear.Cauchy` from small disks to arbitrary extended open disks
`Metric.eball z₀ R` (covering both finite radii `0 < R < ⊤` and entire systems `R = ⊤`) and
establishes joint complex-analytic dependence on finite-dimensional complex parameters.

## Main results

- `PaperLib.ODE.eqOn_eball_of_complex_linear_system`: uniqueness on `Metric.eball z₀ R`
  (`0 < R ≤ ⊤`) for first-order complex linear differential systems with entrywise continuous
  coefficients.
- `PaperLib.ODE.exists_analyticOnNhd_eball_complex_linear_system`: global holomorphic Cauchy
  existence on `Metric.eball z₀ R` (`0 < R ≤ ⊤`) for systems with entrywise complex-analytic
  coefficients.
- `PaperLib.ODE.existsUnique_analyticOnNhd_eball_complex_linear_system`: combined existence and
  uniqueness on `Metric.eball z₀ R` (normalized by vanishing outside `Metric.eball z₀ R`).
- `PaperLib.ODE.exists_analyticOnNhd_eball_scalar_linear_ode`,
  `PaperLib.ODE.eqOn_eball_of_scalar_linear_ode`: global disk existence (`1 ≤ n`) and uniqueness
  for scalar `n`-th order holomorphic linear ODEs on `Metric.eball z₀ R`.
- `PaperLib.ODE.analyticOnNhd_parametric_eball_complex_linear_system`: joint complex analyticity on
  `U ×ˢ Metric.eball w₀ R` of solutions `y(p, w)` to parametric complex linear systems with
  jointly analytic coefficient matrices `A(p, w)` and analytic initial data `y₀(p)`.
- `PaperLib.ODE.analyticOnNhd_parametric_eball_scalar_linear_ode`: joint complex analyticity for
  parametric scalar `n`-th order linear differential equations (`1 ≤ n`).
- `PaperLib.ODE.parametric_exp_analyticOnNhd_complex_linear_system`: concrete entire parametric
  exponential example `y(p, w) = exp (p * w)` on `ℂ ×ˢ Metric.eball 0 ⊤`.

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics 86, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999.
  DOI: `10.1007/978-1-4612-1506-6`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Springer,
  1988. DOI: `10.1007/978-1-4612-1037-5`.
-/

public section

namespace PaperLib.ODE

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Uniqueness and Global Disk Continuation on `Metric.eball z₀ R` -/

section GlobalEball

/-- Any Euclidean ball `Metric.ball z₀ r` with `ENNReal.ofReal r < R` is contained in
`Metric.eball z₀ R`. -/
private lemma ball_subset_eball_of_ofReal_lt {z₀ : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hrR : ENNReal.ofReal r < R) :
    ball z₀ r ⊆ eball z₀ R := fun z hz ↦ by
  rw [mem_eball, edist_dist]
  exact ((ENNReal.ofReal_lt_ofReal_iff (pos_of_mem_ball hz)).mpr (mem_ball.mp hz)).trans hrR

/-- Any closed Euclidean ball `Metric.closedBall z₀ r` with `ENNReal.ofReal r < R` is contained in
`Metric.eball z₀ R`. -/
private lemma closedBall_subset_eball_of_ofReal_lt {z₀ : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hrR : ENNReal.ofReal r < R) :
    closedBall z₀ r ⊆ eball z₀ R := fun z hz ↦ by
  rw [mem_eball, edist_dist]
  exact (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)).trans_lt hrR

/-- Uniqueness on an arbitrary extended open disk `Metric.eball z₀ R` (`0 < R ≤ ⊤`) for `n × n`
complex linear differential systems `y'(z) = A(z) *ᵥ y(z)` with entrywise continuous coefficient
matrix `A`. -/
theorem eqOn_eball_of_complex_linear_system {n : ℕ} {z₀ : ℂ} {R : ℝ≥0∞} (_hR : 0 < R)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) (eball z₀ R))
    {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : IsComplexLinearSystemSolOn n A y₁ (eball z₀ R))
    (hy₂ : IsComplexLinearSystemSolOn n A y₂ (eball z₀ R))
    (h0 : y₁ z₀ = y₂ z₀) :
    EqOn y₁ y₂ (eball z₀ R) := by
  intro z hz
  obtain ⟨r_en, hr₁, hr₂⟩ := exists_between (mem_eball.mp hz)
  have hr_ne_top : r_en ≠ ⊤ := (hr₂.trans_le le_top).ne
  have hr_pos_en : 0 < r_en := zero_le.trans_lt hr₁
  let r : ℝ := r_en.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hr_pos_en.ne' hr_ne_top
  have hrR : ENNReal.ofReal r < R := by rwa [ENNReal.ofReal_toReal hr_ne_top]
  have hsub : ball z₀ r ⊆ eball z₀ R := ball_subset_eball_of_ofReal_lt hrR
  have hz_ball : z ∈ ball z₀ r := by
    rw [mem_ball, ← ENNReal.ofReal_lt_ofReal_iff hr_pos, ENNReal.ofReal_toReal hr_ne_top,
      ← edist_dist]
    exact hr₁
  have hA_ball : ∀ i j : Fin n, ContinuousOn (fun w ↦ A w i j) (ball z₀ r) := fun i j ↦
    (hA i j).mono hsub
  have hy₁_ball := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hy₁.mono hsub)
  have hy₂_ball := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hy₂.mono hsub)
  exact eqOn_ball_of_complex_linear_system hr_pos hA_ball hy₁_ball hy₂_ball h0 hz_ball

/-- Gluing lemma over a family of concentric balls `Metric.ball z₀ ρ` (`ρ ∈ S`): if `A` is
entrywise continuous on `⋃ ρ ∈ S, Metric.ball z₀ ρ` and each radius `ρ ∈ S` admits an
entrywise complex-analytic solution `y_ρ` with `y_ρ z₀ = y₀`, then there is a glued
entrywise complex-analytic solution on `⋃ ρ ∈ S, Metric.ball z₀ ρ`. -/
private lemma exists_glued_complex_linear_system_of_balls {n : ℕ} {z₀ : ℂ} {S : Set ℝ}
    (hSne : S.Nonempty) (hSpos : ∀ ρ ∈ S, 0 < ρ)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) (⋃ ρ ∈ S, ball z₀ ρ))
    (y₀ : Fin n → ℂ)
    (hsol : ∀ ρ ∈ S, ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ ρ)) ∧
      IsComplexLinearSystemSolOn n A y (ball z₀ ρ)) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (⋃ ρ ∈ S, ball z₀ ρ)) ∧
      IsComplexLinearSystemSolOn n A y (⋃ ρ ∈ S, ball z₀ ρ) := by
  classical
  let U : Set ℂ := ⋃ ρ ∈ S, ball z₀ ρ
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  choose ys hys_init hys_ana hys_sol using hsol
  let y : ℂ → Fin n → ℂ := fun z ↦
    if h : ∃ ρ ∈ S, z ∈ ball z₀ ρ then ys h.choose h.choose_spec.1 z else 0
  have hcompat : ∀ (ρ₁ : ℝ) (h₁ : ρ₁ ∈ S) (ρ₂ : ℝ) (h₂ : ρ₂ ∈ S),
      EqOn (ys ρ₁ h₁) (ys ρ₂ h₂) (ball z₀ ρ₁ ∩ ball z₀ ρ₂) := by
    intro ρ₁ h₁ ρ₂ h₂ z hz
    have hm_pos : 0 < min ρ₁ ρ₂ := lt_min (hSpos ρ₁ h₁) (hSpos ρ₂ h₂)
    have hsub₁ : ball z₀ (min ρ₁ ρ₂) ⊆ ball z₀ ρ₁ := ball_subset_ball (min_le_left _ _)
    have hsub₂ : ball z₀ (min ρ₁ ρ₂) ⊆ ball z₀ ρ₂ := ball_subset_ball (min_le_right _ _)
    have hsubU : ball z₀ (min ρ₁ ρ₂) ⊆ U :=
      hsub₁.trans (subset_biUnion_of_mem h₁)
    have hz_m : z ∈ ball z₀ (min ρ₁ ρ₂) := by
      rw [mem_ball, lt_min_iff]
      exact ⟨mem_ball.mp hz.1, mem_ball.mp hz.2⟩
    refine eqOn_ball_of_complex_linear_system hm_pos
      (fun i j ↦ (hA i j).mono hsubU)
      ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp ((hys_sol ρ₁ h₁).mono hsub₁))
      ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp ((hys_sol ρ₂ h₂).mono hsub₂))
      ((hys_init ρ₁ h₁).trans (hys_init ρ₂ h₂).symm) hz_m
  have heqOn : ∀ {ρ : ℝ} (hρ : ρ ∈ S), EqOn y (ys ρ hρ) (ball z₀ ρ) := by
    intro ρ hρ z hz
    have hex : ∃ ρ' ∈ S, z ∈ ball z₀ ρ' := ⟨ρ, hρ, hz⟩
    dsimp [y]
    rw [dite_eq_left hex]
    exact hcompat hex.choose hex.choose_spec.1 ρ hρ ⟨hex.choose_spec.2, hz⟩
  obtain ⟨ρ₀, hρ₀⟩ := hSne
  have hz₀_mem : z₀ ∈ ball z₀ ρ₀ := mem_ball_self (hSpos ρ₀ hρ₀)
  refine ⟨y, (heqOn hρ₀ hz₀_mem).trans (hys_init ρ₀ hρ₀), ?_, ?_⟩
  · intro i z hz
    obtain ⟨ρ, hρ, hz_ball⟩ := mem_iUnion₂.mp hz
    have hev : (fun w ↦ y w i) =ᶠ[𝓝 z] (fun w ↦ ys ρ hρ w i) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun w hw ↦
        congr_fun (heqOn hρ hw) i
    exact (hys_ana ρ hρ i z hz_ball).congr hev.symm
  · rw [isComplexLinearSystemSolOn_of_isOpen_iff hU_open]
    intro z hz i
    obtain ⟨ρ, hρ, hz_ball⟩ := mem_iUnion₂.mp hz
    have hev : (fun w ↦ y w i) =ᶠ[𝓝 z] (fun w ↦ ys ρ hρ w i) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun w hw ↦
        congr_fun (heqOn hρ hw) i
    have hd := ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hys_sol ρ hρ))
      z hz_ball i
    rw [← heqOn hρ hz_ball] at hd
    exact hd.congr_of_eventuallyEq hev

/-- Radial projection onto a sphere does not increase Euclidean distance to any point on that
sphere: if `‖ζ - z₀‖ = ρ` with `0 < ρ` and `ρ ≤ ‖w - z₀‖`, then
`u := z₀ + ((ρ / ‖w - z₀‖ : ℝ) : ℂ) * (w - z₀)` satisfies `‖u - ζ‖ ≤ ‖w - ζ‖` and
`‖u - z₀‖ = ρ`. -/
private lemma radial_proj_norm_sub_le {z₀ ζ w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hζ : ‖ζ - z₀‖ = ρ) (hw : ρ ≤ ‖w - z₀‖) :
    let u : ℂ := z₀ + ((ρ / ‖w - z₀‖ : ℝ) : ℂ) * (w - z₀)
    ‖u - ζ‖ ≤ ‖w - ζ‖ ∧ ‖u - z₀‖ = ρ := by
  intro u
  have hwx_pos : 0 < ‖w - z₀‖ := hρ.trans_le hw
  have hwx_ne : ‖w - z₀‖ ≠ 0 := hwx_pos.ne'
  set x : ℂ := w - z₀
  set y : ℂ := ζ - z₀
  set c : ℝ := ρ / ‖x‖
  have hc_pos : 0 < c := div_pos hρ hwx_pos
  have hc_le : c ≤ 1 := (div_le_one hwx_pos).mpr hw
  have hc_norm : c * ‖x‖ = ρ := div_mul_cancel₀ ρ hwx_ne
  have hu_sub : u - z₀ = (c : ℂ) * x := by simp [u, c, x]
  have hu_norm : ‖u - z₀‖ = ρ := by
    rw [hu_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hc_norm]
  refine ⟨?_, hu_norm⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hu_diff : u - ζ = (c : ℂ) * x - y := by simp [u, c, x, y]; ring
  have hw_diff : w - ζ = x - y := by simp [x, y]
  rw [hu_diff, hw_diff]
  have hx_sq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hy_sq : y.re ^ 2 + y.im ^ 2 = ρ ^ 2 := by
    rw [← hζ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc_sq : ‖(c : ℂ) * x - y‖ ^ 2 =
      c ^ 2 * ‖x‖ ^ 2 - 2 * c * (x.re * y.re + x.im * y.im) + ρ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination c ^ 2 * hx_sq + hy_sq
  have hw_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (x.re * y.re + x.im * y.im) + ρ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    linear_combination hx_sq + hy_sq
  have hcs : x.re * y.re + x.im * y.im ≤ ‖x‖ * ρ := by
    have hsq : (x.re * y.re + x.im * y.im) ^ 2 ≤ (‖x‖ * ρ) ^ 2 := by
      have hid : (‖x‖ * ρ) ^ 2 - (x.re * y.re + x.im * y.im) ^ 2 =
          (x.re * y.im - x.im * y.re) ^ 2 := by
        rw [mul_pow, ← hx_sq, ← hy_sq]; ring
      nlinarith [sq_nonneg (x.re * y.im - x.im * y.re)]
    nlinarith [hsq, mul_nonneg (norm_nonneg x) hρ.le]
  have hc2 : c ^ 2 * ‖x‖ ^ 2 = ρ ^ 2 := by
    calc c ^ 2 * ‖x‖ ^ 2 = (c * ‖x‖) ^ 2 := by ring
      _ = ρ ^ 2 := by rw [hc_norm]
  have hc1 : (1 - c) * (‖x‖ * ρ) = (‖x‖ - ρ) * ρ := by
    calc (1 - c) * (‖x‖ * ρ) = (‖x‖ - c * ‖x‖) * ρ := by ring
      _ = (‖x‖ - ρ) * ρ := by rw [hc_norm]
  have hdiff : ‖x - y‖ ^ 2 - ‖(c : ℂ) * x - y‖ ^ 2 ≥ (‖x‖ - ρ) ^ 2 := by
    have h1 : 0 ≤ 1 - c := sub_nonneg.mpr hc_le
    nlinarith [hcs, h1]
  linarith [sq_nonneg (‖x‖ - ρ)]

/-- If two open balls `Metric.ball ζ₁ ε₁` and `Metric.ball ζ₂ ε₂` centered on `Metric.sphere z₀ ρ`
(`0 < ρ`) intersect, then their intersection meets `Metric.ball z₀ ρ`. -/
private lemma exists_mem_ball_inter_ball_inter_ball {z₀ ζ₁ ζ₂ : ℂ} {ρ ε₁ ε₂ : ℝ} (hρ : 0 < ρ)
    (hζ₁ : ζ₁ ∈ sphere z₀ ρ) (hζ₂ : ζ₂ ∈ sphere z₀ ρ)
    (hne : (ball ζ₁ ε₁ ∩ ball ζ₂ ε₂).Nonempty) :
    (ball ζ₁ ε₁ ∩ ball ζ₂ ε₂ ∩ ball z₀ ρ).Nonempty := by
  obtain ⟨w, hw₁, hw₂⟩ := hne
  by_cases hw_in : w ∈ ball z₀ ρ
  · exact ⟨w, ⟨hw₁, hw₂⟩, hw_in⟩
  · have hw_ge : ρ ≤ ‖w - z₀‖ := by
      simpa [mem_ball, dist_eq_norm, not_lt] using hw_in
    let u : ℂ := z₀ + ((ρ / ‖w - z₀‖ : ℝ) : ℂ) * (w - z₀)
    have hζ₁_norm : ‖ζ₁ - z₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ₁
    have hζ₂_norm : ‖ζ₂ - z₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ₂
    obtain ⟨hu₁, hu_norm⟩ := radial_proj_norm_sub_le hρ hζ₁_norm hw_ge
    obtain ⟨hu₂, _⟩ := radial_proj_norm_sub_le hρ hζ₂_norm hw_ge
    have hu_mem : u ∈ ball ζ₁ ε₁ ∩ ball ζ₂ ε₂ := by
      rw [mem_ball, dist_eq_norm] at hw₁ hw₂
      exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact hu₁.trans_lt hw₁),
        mem_ball.mpr (by rw [dist_eq_norm]; exact hu₂.trans_lt hw₂)⟩
    have hopen : IsOpen (ball ζ₁ ε₁ ∩ ball ζ₂ ε₂) := isOpen_ball.inter isOpen_ball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen u hu_mem
    let θ : ℝ := min (1 / 2) (δ / (2 * ρ))
    have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let u' : ℂ := z₀ + ((1 - θ : ℝ) : ℂ) * (u - z₀)
    have hu'_ball : u' ∈ ball z₀ ρ := by
      rw [mem_ball, dist_eq_norm]
      simp only [u', add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt1.le)]
      rw [hu_norm]
      nlinarith
    have hu'_u : u' ∈ ball u δ := by
      rw [mem_ball, dist_eq_norm]
      have hsub_u : u' - u = -((θ : ℂ) * (u - z₀)) := by simp [u']; ring
      rw [hsub_u, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le, hu_norm]
      have hθ_le : θ ≤ δ / (2 * ρ) := min_le_right _ _
      calc θ * ρ ≤ (δ / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right hθ_le hρ.le
        _ = δ / 2 := by field_simp [hρ.ne']
        _ < δ := half_lt_self hδ_pos
    exact ⟨u', hδ_sub hu'_u, hu'_ball⟩

/-- Local extension around a boundary point `ζ ∈ sphere z₀ ρ` (`ζ ∈ U`, `U` open): given a
solution `y` on `Metric.ball z₀ ρ` (`0 < ρ`), there exists `ε > 0` with `Metric.ball ζ ε ⊆ U`
and a solution `Y` on `Metric.ball ζ ε` agreeing with `y` on `Metric.ball ζ ε ∩ Metric.ball z₀ ρ`.
-/
private lemma exists_local_extension_at_sphere {n : ℕ} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) U)
    {z₀ ζ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hζ : ζ ∈ sphere z₀ ρ) (hζU : ζ ∈ U)
    {y : ℂ → Fin n → ℂ}
    (hy_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ ρ))
    (hy_sol : IsComplexLinearSystemSolOn n A y (ball z₀ ρ)) :
    ∃ ε > 0, ball ζ ε ⊆ U ∧ ∃ Y : ℂ → Fin n → ℂ,
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ Y z i) (ball ζ ε)) ∧
      IsComplexLinearSystemSolOn n A Y (ball ζ ε) ∧
      EqOn Y y (ball ζ ε ∩ ball z₀ ρ) := by
  let e : Fin n → Fin n → ℂ := fun m j ↦ if j = m then 1 else 0
  choose δ hδ_pos hδ_sub φ hφ_init hφ_ana hφ_deriv using
    fun m : Fin n ↦ exists_analyticOnNhd_ball_complex_linear_system hU hA hζU (e m)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let ε₀ : ℝ := Finset.inf' Finset.univ hne δ
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun m _ ↦ hδ_pos m
  have hε₀_sub : ball ζ ε₀ ⊆ U :=
    (ball_subset_ball (Finset.inf'_le δ (Finset.mem_univ ⟨0, hn⟩))).trans (hδ_sub ⟨0, hn⟩)
  let Φ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ Matrix.of fun i m ↦ φ m z i
  have hΦ_det_cont : ContinuousOn (fun z ↦ (Φ z).det) (ball ζ ε₀) := by
    have hentry : ∀ i m : Fin n, ContinuousOn (fun z ↦ Φ z i m) (ball ζ ε₀) := fun i m ↦
      ((hφ_ana m i).mono (ball_subset_ball (Finset.inf'_le δ (Finset.mem_univ m)))).continuousOn
    rw [show (fun z ↦ (Φ z).det) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, Φ z (σ i) i from
      funext fun z ↦ Matrix.det_apply (Φ z)]
    have hsum : ∀ s : Finset (Equiv.Perm (Fin n)),
        ContinuousOn (fun z ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, Φ z (σ i) i)
          (ball ζ ε₀) := by
      intro s
      refine Finset.induction_on s continuousOn_const fun σ s hσ ih ↦ ?_
      simp only [Finset.sum_insert hσ]
      have hprod : ∀ t : Finset (Fin n),
          ContinuousOn (fun z ↦ ∏ i ∈ t, Φ z (σ i) i) (ball ζ ε₀) := by
        intro t
        refine Finset.induction_on t continuousOn_const fun i t hi iht ↦ ?_
        simp only [Finset.prod_insert hi]
        exact (hentry (σ i) i).mul iht
      exact ((hprod Finset.univ).const_smul _).add ih
    exact hsum Finset.univ
  have hΦ_ζ : Φ ζ = 1 := by
    ext i m
    simp [Φ, hφ_init m, e, Matrix.one_apply]
  have hdet_ζ : (Φ ζ).det = 1 := by rw [hΦ_ζ, Matrix.det_one]
  have hdet_nhds : ∀ᶠ z in 𝓝 ζ, (Φ z).det ≠ 0 := by
    have hcontAt : ContinuousAt (fun z ↦ (Φ z).det) ζ :=
      hΦ_det_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hε₀_pos))
    exact hcontAt.eventually (isOpen_ne.mem_nhds (show (Φ ζ).det ≠ 0 by
      rw [hdet_ζ]; exact one_ne_zero))
  obtain ⟨ε₁, hε₁_pos, hε₁_det⟩ := Metric.eventually_nhds_iff_ball.mp hdet_nhds
  let ε : ℝ := min ε₀ ε₁
  have hε_pos : 0 < ε := lt_min hε₀_pos hε₁_pos
  have hε_sub₀ : ball ζ ε ⊆ ball ζ ε₀ := ball_subset_ball (min_le_left _ _)
  have hε_subU : ball ζ ε ⊆ U := hε_sub₀.trans hε₀_sub
  have hdet_ne : ∀ z ∈ ball ζ ε, (Φ z).det ≠ 0 := fun z hz ↦
    hε₁_det z (ball_subset_ball (min_le_right _ _) hz)
  have hΦ_ana : ∀ i m : Fin n, AnalyticOnNhd ℂ (fun z ↦ Φ z i m) (ball ζ ε) := fun i m ↦
    (hφ_ana m i).mono (ball_subset_ball ((min_le_left _ _).trans
      (Finset.inf'_le δ (Finset.mem_univ m))))
  have hΦ_deriv : ∀ z ∈ ball ζ ε, ∀ i m : Fin n,
      HasDerivAt (fun w ↦ Φ w i m) ((A z * Φ z) i m) z := fun z hz i m ↦ by
    have hz_m : z ∈ ball ζ (δ m) :=
      ball_subset_ball ((min_le_left _ _).trans (Finset.inf'_le δ (Finset.mem_univ m))) hz
    simpa [Φ, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hφ_deriv m z hz_m i
  let θ : ℝ := min (1 / 2) (ε / (2 * ρ))
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let w₀ : ℂ := z₀ + ((1 - θ : ℝ) : ℂ) * (ζ - z₀)
  have hζ_norm : ‖ζ - z₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hζ
  have hw₀_ball_z₀ : w₀ ∈ ball z₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    simp only [w₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt1.le), hζ_norm]
    nlinarith
  have hw₀_ball_ζ : w₀ ∈ ball ζ ε := by
    rw [mem_ball, dist_eq_norm]
    have hw₀_sub : w₀ - ζ = -((θ : ℂ) * (ζ - z₀)) := by simp [w₀]; ring
    rw [hw₀_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le, hζ_norm]
    calc θ * ρ ≤ (ε / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
      _ = ε / 2 := by field_simp [hρ.ne']
      _ < ε := half_lt_self hε_pos
  let c : Fin n → ℂ := (Φ w₀)⁻¹ *ᵥ y w₀
  let Y : ℂ → Fin n → ℂ := fun z ↦ Φ z *ᵥ c
  have hY_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ Y z i) (ball ζ ε) := fun i z hz ↦ by
    simp only [Y, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun m _ ↦ (hΦ_ana i m z hz).mul analyticAt_const
  have hY_sol : IsComplexLinearSystemSolOn n A Y (ball ζ ε) := by
    rw [isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball]
    intro z hz i
    have hsum : HasDerivAt (fun w ↦ ∑ m : Fin n, Φ w i m * c m)
        (∑ m : Fin n, (A z * Φ z) i m * c m) z :=
      HasDerivAt.fun_sum fun m _ ↦ (hΦ_deriv z hz i m).mul_const (c m)
    refine hsum.congr_deriv ?_
    simp only [Y, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hY_w₀ : Y w₀ = y w₀ := by
    have hunit : IsUnit (Φ w₀).det := isUnit_iff_ne_zero.mpr (hdet_ne w₀ hw₀_ball_ζ)
    simp only [Y, c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have heq_inter : EqOn Y y (ball ζ ε ∩ ball z₀ ρ) := by
    have hopen_inter : IsOpen (ball ζ ε ∩ ball z₀ ρ) := isOpen_ball.inter isOpen_ball
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp hopen_inter w₀ ⟨hw₀_ball_ζ, hw₀_ball_z₀⟩
    have hsub_ε : ball w₀ r' ⊆ ball ζ ε := hr'_sub.trans inter_subset_left
    have hsub_ρ : ball w₀ r' ⊆ ball z₀ ρ := hr'_sub.trans inter_subset_right
    have heq_w₀ : EqOn Y y (ball w₀ r') := eqOn_ball_of_complex_linear_system hr'_pos
      (fun i j ↦ (hA i j).continuousOn.mono (hsub_ε.trans hε_subU))
      ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hY_sol.mono hsub_ε))
      ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hy_sol.mono hsub_ρ))
      hY_w₀
    have hpre : IsPreconnected (ball ζ ε ∩ ball z₀ ρ) :=
      ((convex_ball ζ ε).inter (convex_ball z₀ ρ)).isPreconnected
    intro z hz
    refine funext fun i ↦ ?_
    have hev : (fun w ↦ Y w i) =ᶠ[𝓝 w₀] (fun w ↦ y w i) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr'_pos)) fun w hw ↦
        congr_fun (heq_w₀ hw) i
    exact ((hY_ana i).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hy_ana i).mono inter_subset_right) hpre ⟨hw₀_ball_ζ, hw₀_ball_z₀⟩ hev hz
  exact ⟨ε, hε_pos, hε_subU, Y, hY_ana, hY_sol, heq_inter⟩

/-- Finite-radius global holomorphic Cauchy existence on `Metric.ball z₀ r` whenever
`ball z₀ r ⊆ eball z₀ R` (in fact `ENNReal.ofReal r < R`). -/
private lemma exists_analyticOnNhd_ball_of_eball {n : ℕ} (hn : 1 ≤ n) {z₀ : ℂ} {R : ℝ≥0∞}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (eball z₀ R))
    (y₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ r)) ∧
      IsComplexLinearSystemSolOn n A y (ball z₀ r) := by
  have hr_sub_eball : ball z₀ r ⊆ eball z₀ R := ball_subset_eball_of_ofReal_lt hrR
  have hcl_sub_eball : closedBall z₀ r ⊆ eball z₀ R := closedBall_subset_eball_of_ofReal_lt hrR
  let Good : ℝ → Prop := fun ρ ↦
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ ρ)) ∧
      IsComplexLinearSystemSolOn n A y (ball z₀ ρ)
  let S : Set ℝ := {ρ ∈ Ioc 0 r | Good ρ}
  have hS_ne : S.Nonempty := by
    obtain ⟨δ, hδ_pos, _, y, hy₀, hy_ana, hy_deriv⟩ :=
      exists_analyticOnNhd_ball_complex_linear_system isOpen_ball
        (fun i j ↦ (hA i j).mono hr_sub_eball) (mem_ball_self hr) y₀
    let ρ₀ : ℝ := min δ r
    have hρ₀_pos : 0 < ρ₀ := lt_min hδ_pos hr
    have hsub : ball z₀ ρ₀ ⊆ ball z₀ δ := ball_subset_ball (min_le_left _ _)
    exact ⟨ρ₀, ⟨hρ₀_pos, min_le_right _ _⟩, y, hy₀, fun i ↦ (hy_ana i).mono hsub,
      (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mpr
        fun z hz i ↦ hy_deriv z (hsub hz) i⟩
  have hS_bdd : BddAbove S := ⟨r, fun _ h ↦ h.1.2⟩
  let ρs : ℝ := sSup S
  have ⟨ρ₀, hρ₀⟩ := hS_ne
  have hρ₀_le : ρ₀ ≤ ρs := le_csSup hS_bdd hρ₀
  have hρs_pos : 0 < ρs := hρ₀.1.1.trans_le hρ₀_le
  have hρs_le : ρs ≤ r := csSup_le hS_ne fun _ h ↦ h.1.2
  have hball_eq : ball z₀ ρs = ⋃ ρ ∈ S, ball z₀ ρ := by
    ext z
    simp only [mem_ball, mem_iUnion, exists_prop]
    constructor
    · intro hz
      obtain ⟨ρ, hρ, hlt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hz
      exact ⟨ρ, hρ, hlt⟩
    · rintro ⟨ρ, hρ, hz⟩
      exact hz.trans_le (le_csSup hS_bdd hρ)
  have hgood_ρs : Good ρs := by
    have hU_sub : (⋃ ρ ∈ S, ball z₀ ρ) ⊆ eball z₀ R := by
      rw [← hball_eq]
      exact (ball_subset_ball hρs_le).trans hr_sub_eball
    obtain ⟨y, hy₀, hy_ana, hy_sol⟩ := exists_glued_complex_linear_system_of_balls hS_ne
      (fun _ h ↦ h.1.1) (fun i j ↦ (hA i j).continuousOn.mono hU_sub) y₀
      (fun _ h ↦ h.2)
    rw [← hball_eq] at hy_ana hy_sol
    exact ⟨y, hy₀, hy_ana, hy_sol⟩
  by_contra hnot
  have hρs_lt : ρs < r := by
    by_contra hge
    have heq : ρs = r := le_antisymm hρs_le (not_lt.mp hge)
    rw [heq] at hgood_ρs
    exact hnot hgood_ρs
  obtain ⟨y, hy₀, hy_ana, hy_sol⟩ := hgood_ρs
  choose ε hε_pos _ Y hY_ana hY_sol hY_eq using
    fun ζ (hζ : ζ ∈ sphere z₀ ρs) ↦ exists_local_extension_at_sphere hn isOpen_eball hA
      hρs_pos hζ (hcl_sub_eball (sphere_subset_closedBall.trans
        (closedBall_subset_closedBall hρs_le) hζ)) hy_ana hy_sol
  let Ucov : Set ℂ := ball z₀ ρs ∪ ⋃ ζ ∈ sphere z₀ ρs, ball ζ (ε ζ ‹_›)
  have hUcov_open : IsOpen Ucov :=
    isOpen_ball.union (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball)
  have hcl_sub_cov : closedBall z₀ ρs ⊆ Ucov := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
    · exact Or.inl (mem_ball.mpr hlt)
    · exact Or.inr (mem_iUnion₂.mpr ⟨z, mem_sphere.mpr heq, mem_ball_self (hε_pos z _)⟩)
  let K : Set ℂ := closedBall z₀ r \ Ucov
  have hK_compact : IsCompact K := (isCompact_closedBall z₀ r).diff hUcov_open
  obtain ⟨η, hη_pos, hη_le, hη_sub⟩ :
      ∃ η > 0, ρs + η ≤ r ∧ ball z₀ (ρs + η) ⊆ Ucov := by
    by_cases hKne : K.Nonempty
    · obtain ⟨zmin, hzmin, hmin⟩ := hK_compact.exists_isMinOn hKne
        (continuous_id.dist continuous_const).continuousOn
      have hzmin_not : zmin ∉ closedBall z₀ ρs := fun h ↦ hzmin.2 (hcl_sub_cov h)
      have hzmin_gt : ρs < dist zmin z₀ := by simpa [mem_closedBall, not_le] using hzmin_not
      let η : ℝ := min (r - ρs) (dist zmin z₀ - ρs)
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hρs_lt) (sub_pos.mpr hzmin_gt)
      refine ⟨η, hη_pos, by linarith [min_le_left (r - ρs) (dist zmin z₀ - ρs)], fun z hz ↦ ?_⟩
      have hz_cl : z ∈ closedBall z₀ r :=
        mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by
          linarith [min_le_left (r - ρs) (dist zmin z₀ - ρs)]))
      by_contra hz_not
      have hz_K : z ∈ K := ⟨hz_cl, hz_not⟩
      have hle := hmin hz_K
      have hlt : dist z z₀ < dist zmin z₀ :=
        (mem_ball.mp hz).trans_le (by linarith [min_le_right (r - ρs) (dist zmin z₀ - ρs)])
      exact (hlt.not_ge hle).elim
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨r - ρs, sub_pos.mpr hρs_lt, by linarith, fun z hz ↦ ?_⟩
      have hz_cl : z ∈ closedBall z₀ r := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
      by_contra hz_not
      have hz_K : z ∈ K := ⟨hz_cl, hz_not⟩
      rw [hKne] at hz_K
      exact hz_K
  have hY_compat : ∀ (ζ₁ : ℂ) (h₁ : ζ₁ ∈ sphere z₀ ρs) (ζ₂ : ℂ) (h₂ : ζ₂ ∈ sphere z₀ ρs),
      EqOn (Y ζ₁ h₁) (Y ζ₂ h₂) (ball ζ₁ (ε ζ₁ h₁) ∩ ball ζ₂ (ε ζ₂ h₂)) := by
    intro ζ₁ h₁ ζ₂ h₂ z hz
    obtain ⟨u₀, hu₀_inter, hu₀_ball⟩ :=
      exists_mem_ball_inter_ball_inter_ball hρs_pos h₁ h₂ ⟨z, hz⟩
    have hpre : IsPreconnected (ball ζ₁ (ε ζ₁ h₁) ∩ ball ζ₂ (ε ζ₂ h₂)) :=
      ((convex_ball ζ₁ (ε ζ₁ h₁)).inter (convex_ball ζ₂ (ε ζ₂ h₂))).isPreconnected
    have hopen3 : IsOpen (ball ζ₁ (ε ζ₁ h₁) ∩ ball ζ₂ (ε ζ₂ h₂) ∩ ball z₀ ρs) :=
      (isOpen_ball.inter isOpen_ball).inter isOpen_ball
    refine funext fun i ↦
      ((hY_ana ζ₁ h₁ i).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
        ((hY_ana ζ₂ h₂ i).mono inter_subset_right) hpre hu₀_inter
        (Filter.eventually_of_mem (hopen3.mem_nhds ⟨hu₀_inter, hu₀_ball⟩) fun w hw ↦ by
          have h1 := congr_fun (hY_eq ζ₁ h₁ ⟨hw.1.1, hw.2⟩) i
          have h2 := congr_fun (hY_eq ζ₂ h₂ ⟨hw.1.2, hw.2⟩) i
          exact h1.trans h2.symm) hz
  classical
  let Yext : ℂ → Fin n → ℂ := fun z ↦
    if z ∈ ball z₀ ρs then y z
    else if h : ∃ ζ, ∃ hζ : ζ ∈ sphere z₀ ρs, z ∈ ball ζ (ε ζ hζ) then
      Y h.choose h.choose_spec.choose z
    else 0
  have hYext_ball : EqOn Yext y (ball z₀ ρs) := fun z hz ↦ by
    dsimp [Yext]
    exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  have hYext_loc : ∀ (ζ : ℂ) (hζ : ζ ∈ sphere z₀ ρs),
      EqOn Yext (Y ζ hζ) (ball ζ (ε ζ hζ)) := by
    intro ζ hζ z hz
    dsimp [Yext]
    split_ifs with h1 h2
    · exact (hY_eq ζ hζ ⟨hz, h1⟩).symm
    · exact hY_compat h2.choose h2.choose_spec.choose ζ hζ ⟨h2.choose_spec.choose_spec, hz⟩
    · exact (h2 ⟨ζ, hζ, hz⟩).elim
  have hGood_ext : Good (ρs + η) := by
    refine ⟨Yext, (hYext_ball (mem_ball_self hρs_pos)).trans hy₀, ?_, ?_⟩
    · intro i z hz
      rcases hη_sub hz with h1 | h2
      · have hev : (fun w ↦ Yext w i) =ᶠ[𝓝 z] (fun w ↦ y w i) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds h1) fun w hw ↦
            congr_fun (hYext_ball hw) i
        exact (hy_ana i z h1).congr hev.symm
      · obtain ⟨ζ, hζ, hz_ζ⟩ := mem_iUnion₂.mp h2
        have hev : (fun w ↦ Yext w i) =ᶠ[𝓝 z] (fun w ↦ Y ζ hζ w i) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ζ) fun w hw ↦
            congr_fun (hYext_loc ζ hζ hw) i
        exact (hY_ana ζ hζ i z hz_ζ).congr hev.symm
    · rw [isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball]
      intro z hz i
      rcases hη_sub hz with h1 | h2
      · have hev : (fun w ↦ Yext w i) =ᶠ[𝓝 z] (fun w ↦ y w i) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds h1) fun w hw ↦
            congr_fun (hYext_ball hw) i
        have hd := ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp hy_sol) z h1 i
        rw [← hYext_ball h1] at hd
        exact hd.congr_of_eventuallyEq hev
      · obtain ⟨ζ, hζ, hz_ζ⟩ := mem_iUnion₂.mp h2
        have hev : (fun w ↦ Yext w i) =ᶠ[𝓝 z] (fun w ↦ Y ζ hζ w i) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ζ) fun w hw ↦
            congr_fun (hYext_loc ζ hζ hw) i
        have hd := ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_ball).mp (hY_sol ζ hζ))
          z hz_ζ i
        rw [← hYext_loc ζ hζ hz_ζ] at hd
        exact hd.congr_of_eventuallyEq hev
  have hmem_S : ρs + η ∈ S := ⟨⟨add_pos hρs_pos hη_pos, hη_le⟩, hGood_ext⟩
  have hle_ρs : ρs + η ≤ ρs := le_csSup hS_bdd hmem_S
  linarith

/-- Global holomorphic Cauchy existence on an arbitrary extended open disk `Metric.eball z₀ R`
(`0 < R ≤ ⊤`): if `A : ℂ → Matrix (Fin n) (Fin n) ℂ` is entrywise complex-analytic on
`Metric.eball z₀ R`, then for every initial vector `y₀ : Fin n → ℂ` there exists an entrywise
complex-analytic solution `y` on `Metric.eball z₀ R` satisfying `y z₀ = y₀`. -/
theorem exists_analyticOnNhd_eball_complex_linear_system {n : ℕ} {z₀ : ℂ} {R : ℝ≥0∞}
    (hR : 0 < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (eball z₀ R))
    (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (eball z₀ R)) ∧
      IsComplexLinearSystemSolOn n A y (eball z₀ R) := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ y₀, rfl, fun i ↦ Fin.elim0 i,
      isComplexLinearSystemSolOn_iff.mpr fun _ _ i ↦ Fin.elim0 i⟩
  | succ m =>
    let T : Set ℝ := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}
    have hT_ne : T.Nonempty := by
      obtain ⟨r_en, hr₁, hr₂⟩ := exists_between (lt_min hR (zero_lt_one : (0 : ℝ≥0∞) < 1))
      have hr_ne_top : r_en ≠ ⊤ := (hr₂.trans_le ((min_le_right _ _).trans le_top)).ne
      refine ⟨r_en.toReal, ENNReal.toReal_pos hr₁.ne' hr_ne_top, ?_⟩
      rw [ENNReal.ofReal_toReal hr_ne_top]
      exact hr₂.trans_le (min_le_left _ _)
    have heball_eq : eball z₀ R = ⋃ r ∈ T, ball z₀ r := by
      ext z
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hz
        obtain ⟨r_en, hr₁, hr₂⟩ := exists_between (mem_eball.mp hz)
        have hr_ne_top : r_en ≠ ⊤ := (hr₂.trans_le le_top).ne
        have hr_pos_en : 0 < r_en := zero_le.trans_lt hr₁
        refine ⟨r_en.toReal, ⟨ENNReal.toReal_pos hr_pos_en.ne' hr_ne_top, ?_⟩, ?_⟩
        · rwa [ENNReal.ofReal_toReal hr_ne_top]
        · rw [mem_ball, ← ENNReal.ofReal_lt_ofReal_iff
            (ENNReal.toReal_pos hr_pos_en.ne' hr_ne_top),
            ENNReal.ofReal_toReal hr_ne_top, ← edist_dist]
          exact hr₁
      · rintro ⟨r, hr, hz⟩
        exact ball_subset_eball_of_ofReal_lt hr.2 hz
    obtain ⟨y, hy₀, hy_ana, hy_sol⟩ := exists_glued_complex_linear_system_of_balls hT_ne
      (fun _ h ↦ h.1) (fun i j ↦ (hA i j).continuousOn.mono (by rw [← heball_eq])) y₀
      (fun r hr ↦ exists_analyticOnNhd_ball_of_eball (Nat.succ_pos m) hA y₀ hr.1 hr.2)
    rw [← heball_eq] at hy_ana hy_sol
    exact ⟨y, hy₀, hy_ana, hy_sol⟩

/-- Combined existence and uniqueness on `Metric.eball z₀ R` (`0 < R ≤ ⊤`) for `n × n`
holomorphic linear differential systems `y'(z) = A(z) *ᵥ y(z)` with `y(z₀) = y₀`, normalized by
vanishing outside `Metric.eball z₀ R` (vacuous when `R = ⊤`). -/
theorem existsUnique_analyticOnNhd_eball_complex_linear_system {n : ℕ} {z₀ : ℂ} {R : ℝ≥0∞}
    (hR : 0 < R) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) (eball z₀ R))
    (y₀ : Fin n → ℂ) :
    ∃! y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (eball z₀ R)) ∧
      IsComplexLinearSystemSolOn n A y (eball z₀ R) ∧
      (∀ z ∉ eball z₀ R, y z = 0) := by
  classical
  obtain ⟨y, hy₀, hy_ana, hy_sol⟩ := exists_analyticOnNhd_eball_complex_linear_system hR hA y₀
  let y' : ℂ → Fin n → ℂ := fun z ↦ if z ∈ eball z₀ R then y z else 0
  have heqOn : EqOn y' y (eball z₀ R) := fun z hz ↦ by
    dsimp [y']
    exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  have hy'₀ : y' z₀ = y₀ := (heqOn (mem_eball_self hR)).trans hy₀
  have hy'_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y' z i) (eball z₀ R) := fun i z hz ↦ by
    have hev : (fun w ↦ y' w i) =ᶠ[𝓝 z] (fun w ↦ y w i) :=
      Filter.eventually_of_mem (isOpen_eball.mem_nhds hz) fun w hw ↦ congr_fun (heqOn hw) i
    exact (hy_ana i z hz).congr hev.symm
  have hy'_sol : IsComplexLinearSystemSolOn n A y' (eball z₀ R) := by
    rw [isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball]
    intro z hz i
    have hev : (fun w ↦ y' w i) =ᶠ[𝓝 z] (fun w ↦ y w i) :=
      Filter.eventually_of_mem (isOpen_eball.mem_nhds hz) fun w hw ↦ congr_fun (heqOn hw) i
    have hd := ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mp hy_sol) z hz i
    rw [← heqOn hz] at hd
    exact hd.congr_of_eventuallyEq hev
  have hy'_out : ∀ z ∉ eball z₀ R, y' z = 0 := fun z hz ↦ by
    dsimp [y']
    exact ite_eq_right_iff.mpr fun h ↦ (hz h).elim
  refine ⟨y', ⟨hy'₀, hy'_ana, hy'_sol, hy'_out⟩, ?_⟩
  rintro y₂ ⟨hy₂₀, _, hy₂_sol, hy₂_out⟩
  ext z i
  by_cases hz : z ∈ eball z₀ R
  · have heq := eqOn_eball_of_complex_linear_system hR (fun r s ↦ (hA r s).continuousOn)
      hy₂_sol hy'_sol (hy₂₀.trans hy'₀.symm) hz
    exact congr_fun heq i
  · rw [hy₂_out z hz, hy'_out z hz]

end GlobalEball

/-! ### 2. Global Disk Existence and Uniqueness for Scalar `n`-th Order Linear ODEs -/

section ScalarEball

/-- Iterated derivatives of a complex-analytic function on an open set remain complex-analytic on
that open set. -/
private lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ U) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k ψ) U
  | 0 => by simpa using hψ
  | k + 1 => by rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDeriv hψ k).deriv

/-- Global holomorphic Cauchy existence on an arbitrary extended open disk `Metric.eball z₀ R`
(`0 < R ≤ ⊤`) for scalar `n`-th order linear differential equations (`1 ≤ n`) with
complex-analytic coefficients `a j`. -/
theorem exists_analyticOnNhd_eball_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {z₀ : ℂ} {R : ℝ≥0∞} (hR : 0 < R) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) (eball z₀ R)) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (eball z₀ R) ∧
      (∀ j : Fin n, iteratedDeriv j.1 ψ z₀ = v₀ j) ∧
      ∀ z ∈ eball z₀ R,
        iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z = 0 := by
  have hcomp_ana :
      ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ companionMatrix n a z i j) (eball z₀ R) :=
    fun i j ↦ by
      by_cases hi : i.1 + 1 < n
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact analyticOnNhd_const
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
  obtain ⟨y, hy₀, hy_ana, hy_sol⟩ :=
    exists_analyticOnNhd_eball_complex_linear_system hR hcomp_ana v₀
  have hy_deriv := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mp hy_sol
  let ψ : ℂ → ℂ := fun z ↦ y z ⟨0, hn⟩
  have hjet : ∀ (k : ℕ) (hk : k < n), ∀ z ∈ eball z₀ R,
      iteratedDeriv k ψ z = y z ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ z _; simp [ψ]
    | succ k ih =>
      intro hk z hz
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hev : iteratedDeriv k ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨k, hk'⟩ :=
        Filter.eventually_of_mem (isOpen_eball.mem_nhds hz) fun w hw ↦ ih hk' w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨k, hk'⟩).deriv,
        companionMatrix_mulVec_apply_of_lt a z (y z) hk]
  refine ⟨ψ, hy_ana ⟨0, hn⟩,
    fun j ↦ by rw [hjet j.1 j.2 z₀ (mem_eball_self hR), hy₀], ?_⟩
  intro z hz
  let m : ℕ := n - 1
  have hm_lt : m < n := Nat.sub_lt hn zero_lt_one
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  have hev : iteratedDeriv m ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨m, hm_lt⟩ :=
    Filter.eventually_of_mem (isOpen_eball.mem_nhds hz) fun w hw ↦ hjet m hm_lt w hw
  have hnot_lt : ¬ ((⟨m, hm_lt⟩ : Fin n).1 + 1 < n) := by simp [hm_succ]
  have hm_eq : iteratedDeriv (m + 1) ψ z = -∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z := by
    rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨m, hm_lt⟩).deriv,
      companionMatrix_mulVec_apply_of_not_lt a z (y z) hnot_lt]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j.1 j.2 z hz]
  rw [hm_succ] at hm_eq
  rw [hm_eq, neg_add_cancel]

/-- Uniqueness on an arbitrary extended open disk `Metric.eball z₀ R` (`0 < R ≤ ⊤`) for
complex-analytic solutions of the scalar `n`-th order linear differential equation with continuous
coefficients `a j`. -/
theorem eqOn_eball_of_scalar_linear_ode {n : ℕ} {z₀ : ℂ} {R : ℝ≥0∞} (hR : 0 < R)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, ContinuousOn (a j) (eball z₀ R))
    {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticOnNhd ℂ ψ₁ (eball z₀ R))
    (hψ₂ : AnalyticOnNhd ℂ ψ₂ (eball z₀ R))
    (heq₁ : ∀ z ∈ eball z₀ R,
      iteratedDeriv n ψ₁ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ₁ z = 0)
    (heq₂ : ∀ z ∈ eball z₀ R,
      iteratedDeriv n ψ₂ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ₂ z = 0)
    (h0 : ∀ j : Fin n, iteratedDeriv j.1 ψ₁ z₀ = iteratedDeriv j.1 ψ₂ z₀) :
    EqOn ψ₁ ψ₂ (eball z₀ R) := by
  cases n with
  | zero =>
    intro z hz
    have h1 : ψ₁ z = 0 := by simpa using heq₁ z hz
    have h2 : ψ₂ z = 0 := by simpa using heq₂ z hz
    exact h1.trans h2.symm
  | succ m =>
    have hcomp_cont : ∀ i j : Fin (m + 1),
        ContinuousOn (fun z ↦ companionMatrix (m + 1) a z i j) (eball z₀ R) := fun i j ↦ by
      by_cases hi : i.1 + 1 < m + 1
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact continuousOn_const
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
    have hsol₁ : IsComplexLinearSystemSolOn (m + 1) (companionMatrix (m + 1) a)
        (fun z j ↦ iteratedDeriv j.1 ψ₁ z) (eball z₀ R) :=
      (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mpr
        (hasDerivAt_jet_of_scalar_linear_ode hψ₁ heq₁)
    have hsol₂ : IsComplexLinearSystemSolOn (m + 1) (companionMatrix (m + 1) a)
        (fun z j ↦ iteratedDeriv j.1 ψ₂ z) (eball z₀ R) :=
      (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mpr
        (hasDerivAt_jet_of_scalar_linear_ode hψ₂ heq₂)
    have heq_jet := eqOn_eball_of_complex_linear_system hR hcomp_cont hsol₁ hsol₂ (funext h0)
    exact fun z hz ↦ by simpa using congr_fun (heq_jet hz) ⟨0, Nat.succ_pos m⟩

end ScalarEball

/-! ### 3. Joint Parametric Holomorphicity on `U ×ˢ Metric.eball w₀ R` -/

section ParametricHolomorphic

open scoped Matrix.Norms.Operator

/-- Complex-continuous entry projection `A ↦ A i j` on `Matrix (Fin n) (Fin n) ℂ` equipped with
the `L∞` operator norm. -/
private noncomputable def matrixEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun A ↦ by
      have h1 : ‖A i j‖₊ ≤ ∑ k : Fin n, ‖A i k‖₊ :=
        Finset.single_le_sum (f := fun k ↦ ‖A i k‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      have h2 : ∑ k : Fin n, ‖A i k‖₊ ≤
          Finset.univ.sup fun r : Fin n ↦ ∑ k : Fin n, ‖A r k‖₊ :=
        Finset.le_sup (f := fun r : Fin n ↦ ∑ k : Fin n, ‖A r k‖₊) (Finset.mem_univ i)
      rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast h1.trans h2

/-- Complex-continuous basis inclusion `c ↦ c • E_{i,j}` into `Matrix (Fin n) (Fin n) ℂ`. -/
private noncomputable def matrixUnitCLM (n : ℕ) (i j : Fin n) :
    ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight
    (Matrix.of fun r s ↦ if r = i ∧ s = j then (1 : ℂ) else 0)

private lemma matrix_eq_sum_matrixUnitCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ i : Fin n, ∑ j : Fin n, matrixUnitCLM n i j (A i j) := by
  ext r s
  simp only [Matrix.sum_apply, matrixUnitCLM, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma continuousOn_matrix_of_entries {X : Type*} [TopologicalSpace X] {n : ℕ}
    {F : X → Matrix (Fin n) (Fin n) ℂ} {s : Set X}
    (hF : ∀ i j : Fin n, ContinuousOn (fun x ↦ F x i j) s) :
    ContinuousOn F s := by
  rw [show F = fun x ↦ ∑ i : Fin n, ∑ j : Fin n, matrixUnitCLM n i j (F x i j) from
    funext fun x ↦ matrix_eq_sum_matrixUnitCLM (F x)]
  have houter : ∀ a : Finset (Fin n),
      ContinuousOn (fun x ↦ ∑ i ∈ a, ∑ j : Fin n, matrixUnitCLM n i j (F x i j)) s := by
    intro a
    refine Finset.induction_on a continuousOn_const fun i a hi iha ↦ ?_
    simp only [Finset.sum_insert hi]
    have hinner : ∀ b : Finset (Fin n),
        ContinuousOn (fun x ↦ ∑ j ∈ b, matrixUnitCLM n i j (F x i j)) s := by
      intro b
      refine Finset.induction_on b continuousOn_const fun j b hj ihb ↦ ?_
      simp only [Finset.sum_insert hj]
      exact ((matrixUnitCLM n i j).continuous.comp_continuousOn (hF i j)).add ihb
    exact (hinner Finset.univ).add iha
  exact houter Finset.univ

/-- A real Fréchet derivative that is the restriction of a `ℂ`-continuous linear map gives a
`ℂ`-Fréchet derivative. -/
private lemma hasFDerivAt_complex_of_restrictScalars {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {f' : E →L[ℂ] F} {x : E}
    (hf : HasFDerivAt f (f'.restrictScalars ℝ) x) :
    HasFDerivAt f f' x := by
  have hlo := (hasFDerivAt_iff_isLittleO (f' := f'.restrictScalars ℝ)).mp hf
  exact hasFDerivAt_iff_isLittleO.mpr hlo

/-- Complex-to-real chain rule along a differentiable curve `γ : ℝ → ℂ`. -/
private lemma hasDerivAt_complex_comp_real {g : ℂ → ℂ} {g' : ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun u ↦ g (γ u)) (γ' * g') t := by
  have h1 := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ γ' = γ' * g' :=
    smul_eq_mul γ' g'
  rwa [heq] at h1

/-- Complex differentiability of the clamped Dyson left series with respect to complex parameters
when the generator family `M : E → ℝ → B` is jointly continuous on `W ×ˢ [0, 1]` and admits a
jointly continuous complex Fréchet derivative `DM_ℂ` on `W ×ˢ [0, 1]`. -/
private lemma differentiableOn_dysonSeriesLeft_extendIcc_complex
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedRing B] [NormedAlgebra ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]
    {W : Set E} (hW : IsOpen W)
    {M : E → ℝ → B} {DM_ℂ : E → ℝ → E →L[ℂ] B}
    (hM_cont : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (W ×ˢ Icc 0 1))
    (hDM_cont : ContinuousOn (fun x : E × ℝ ↦ DM_ℂ x.1 x.2) (W ×ˢ Icc 0 1))
    (hM_deriv : ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun q' ↦ M q' t) (DM_ℂ q t) q) :
    DifferentiableOn ℂ
      (fun q' ↦ TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one (M q')) 1) W := by
  let DM : E → ℝ → E →L[ℝ] B := fun q t ↦ (DM_ℂ q t).restrictScalars ℝ
  have hDM_rcont : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (W ×ˢ Icc 0 1) :=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn hDM_cont
  have hM_rderiv : ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun q' ↦ M q' t) (DM q t) q := fun q hq t ht ↦
    (hM_deriv q hq t ht).restrictScalars ℝ
  let M_ext : E → ℝ → B := fun q ↦ TauCeti.extendIcc 0 1 zero_le_one (M q)
  let DM_ext : E → ℝ → E →L[ℝ] B := fun q ↦ TauCeti.extendIcc 0 1 zero_le_one (DM q)
  intro q hq
  have hΦ_rderiv : HasFDerivAt (fun q' ↦ TauCeti.dysonSeriesLeft (M_ext q') 1)
      (TauCeti.dysonLeftFDeriv M_ext DM_ext q 1) q :=
    TauCeti.hasFDerivAt_dysonSeriesLeft_extendIcc hW zero_le_one hM_cont hDM_rcont
      hM_rderiv hq 1
  have hMq_cont : Continuous (M_ext q) :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
      (hM_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hq, hs⟩)
  have hDM_q_cont : Continuous (DM_ext q) :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one
      (hDM_rcont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hq, hs⟩)
  have hT_smul : ∀ (c : ℂ) (v : E),
      TauCeti.dysonLeftFDeriv M_ext DM_ext q 1 (c • v) =
        c • TauCeti.dysonLeftFDeriv M_ext DM_ext q 1 v := by
    intro c v
    rw [TauCeti.dysonLeftFDeriv_apply hMq_cont hDM_q_cont,
      TauCeti.dysonLeftFDeriv_apply hMq_cont hDM_q_cont]
    have hint : Continuous fun s : ℝ ↦
        TauCeti.linearPropagator (M_ext q) 1 s * DM_ext q s v *
          TauCeti.dysonSeriesLeft (M_ext q) s :=
      (((TauCeti.continuous_linearPropagator hMq_cont).comp
        (continuous_const.prodMk continuous_id)).mul
        (hDM_q_cont.clm_apply continuous_const)).mul
        (TauCeti.continuous_dysonSeriesLeft hMq_cont)
    let Tc : B →L[ℝ] B := (c • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
    have hcomm := Tc.intervalIntegral_comp_comm
      (hint.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    refine Eq.trans ?_ hcomm
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hdm : DM_ext q s (c • v) = c • DM_ext q s v := by
      simp only [DM_ext, TauCeti.extendIcc_apply, DM]
      exact (DM_ℂ q (Set.projIcc 0 1 zero_le_one s)).map_smul c v
    rw [hdm, mul_smul_comm, smul_mul_assoc]
    rfl
  let T_ℂ : E →L[ℂ] B :=
    { toFun := TauCeti.dysonLeftFDeriv M_ext DM_ext q 1
      map_add' := (TauCeti.dysonLeftFDeriv M_ext DM_ext q 1).map_add'
      map_smul' := hT_smul
      cont := (TauCeti.dysonLeftFDeriv M_ext DM_ext q 1).continuous }
  have hT_eq : T_ℂ.restrictScalars ℝ = TauCeti.dysonLeftFDeriv M_ext DM_ext q 1 := by
    ext v; rfl
  exact (hasFDerivAt_complex_of_restrictScalars
    (hT_eq ▸ hΦ_rderiv)).differentiableAt.differentiableWithinAt

/-- Radial Dyson propagator representation on an open disk `Metric.ball w₀ r`: any solution `y` of
`y'(z) = A(z) *ᵥ y(z)` on `ball w₀ r` with `y w₀ = y₀` satisfies
`y w = dysonSeriesLeft (extendIcc 0 1 zero_le_one M) 1 *ᵥ y₀`, where
`M t = (w - w₀) • A (w₀ + t * (w - w₀))`. -/
private lemma eq_dysonSeriesLeft_mulVec_on_ball {n : ℕ} {w₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ ball w₀ r) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) (ball w₀ r))
    {y₀ : Fin n → ℂ} {y : ℂ → Fin n → ℂ} (hy₀ : y w₀ = y₀)
    (hy_sol : ∀ z ∈ ball w₀ r, ∀ i : Fin n, HasDerivAt (fun ζ ↦ y ζ i) ((A z *ᵥ y z) i) z) :
    let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpCompleteSpace
    y w = TauCeti.dysonSeriesLeft
      (TauCeti.extendIcc 0 1 zero_le_one fun t ↦ (w - w₀) • A (w₀ + (t : ℂ) * (w - w₀))) 1 *ᵥ
      y₀ := by
  let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpCompleteSpace
  let γ : ℝ → ℂ := fun t ↦ w₀ + (t : ℂ) * (w - w₀)
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hγ_maps : MapsTo γ (Icc 0 1) (ball w₀ r) := by
    intro t ht
    have hconv := (convex_ball w₀ r) (mem_ball_self hr) hw (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hconv using 1
    simp [γ, Complex.real_smul]; ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w - w₀) t := fun t ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const
      (w - w₀)).const_add w₀
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (w - w₀) • A (γ t)
  have hM_cont : ContinuousOn M (Icc 0 1) :=
    continuousOn_matrix_of_entries fun i j ↦
      continuousOn_const.mul ((hA i j).comp hγ_cont hγ_maps)
  let Γ : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    TauCeti.dysonSeriesLeft (TauCeti.extendIcc 0 1 zero_le_one M)
  let z : ℝ → Fin n → ℂ := fun t ↦ Γ t *ᵥ y₀
  let ζ : ℝ → Fin n → ℂ := fun t ↦ y (γ t)
  have hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (M t *ᵥ z t) t := fun t ht ↦ by
    have hΓ := TauCeti.hasDerivAt_dysonSeriesLeft_extendIcc zero_le_one hM_cont ht
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin n, Γ τ i j * y₀ j)
        (∑ j : Fin n, (M t * Γ t) i j * y₀ j) t :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hij := ((matrixEntryCLM n i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hΓ
        exact hij.mul_const (y₀ j)
    refine hsum.congr_deriv ?_
    change ((M t * Γ t) *ᵥ y₀) i = (M t *ᵥ (Γ t *ᵥ y₀)) i
    rw [Matrix.mulVec_mulVec]
  have hζ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ζ (M t *ᵥ ζ t) t := fun t ht ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hd := hasDerivAt_complex_comp_real (hy_sol (γ t) (hγ_maps ht) i) (hγ_deriv t)
    simpa [M, ζ, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc] using hd
  let f : ℝ → Fin n → ℂ := fun t ↦ z t - ζ t
  let f' : ℝ → Fin n → ℂ := fun t ↦ M t *ᵥ f t
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    rw [hasDerivAt_pi]
    intro i
    have h1 := hasDerivAt_pi.mp (hz_deriv t ht) i
    have h2 := hasDerivAt_pi.mp (hζ_deriv t ht) i
    simpa [f, f', Matrix.mulVec_sub] using h1.fun_sub h2
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Ici t) t := fun t ht ↦
    (hf_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hf0 : f 0 = 0 := by
    have hΓ0 : Γ 0 = 1 := TauCeti.dysonSeriesLeft_zero _
    simp [f, z, ζ, γ, hΓ0, hy₀]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.norm
  let C : ℝ := max C₀ 0
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ C * ‖f t‖ := fun t ht ↦ by
    have hMt : ‖M t‖ ≤ C := by
      have h1 := hC₀ t (Ico_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]
    intro i
    have hrow : ∑ j : Fin n, ‖M t i j‖ ≤ ‖M t‖ := by
      have h2 : ∑ j : Fin n, ‖M t i j‖₊ ≤
          Finset.univ.sup fun r : Fin n ↦ ∑ j : Fin n, ‖M t r j‖₊ :=
        Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin n, ‖M t r j‖₊) (Finset.mem_univ i)
      have h2' : ((∑ j : Fin n, ‖M t i j‖₊ : ℝ≥0) : ℝ) ≤
          ((Finset.univ.sup fun r : Fin n ↦ ∑ j : Fin n, ‖M t r j‖₊ : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr h2
      rw [NNReal.coe_sum] at h2'
      simpa only [coe_nnNorm, Matrix.linfty_opNorm_def] using h2'
    calc ‖f' t i‖ = ‖∑ j : Fin n, M t i j * f t j‖ := rfl
      _ ≤ ∑ j : Fin n, ‖M t i j‖ * ‖f t j‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ fun j ↦ M t i j * f t j
      _ ≤ ∑ j : Fin n, ‖M t i j‖ * ‖f t‖ := by
        gcongr with j; exact norm_le_pi_norm (f t) j
      _ = (∑ j : Fin n, ‖M t i j‖) * ‖f t‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖M t‖ * ‖f t‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg _)
      _ ≤ C * ‖f t‖ := mul_le_mul_of_nonneg_right hMt (norm_nonneg _)
  have hf1 : f 1 = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_right hf0 hbound 1
      ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = w := by simp [γ]
  have hsub1 : z 1 - ζ 1 = 0 := hf1
  rw [sub_eq_zero] at hsub1
  simpa [z, ζ, Γ, hγ1] using hsub1.symm

/-- **Joint parametric holomorphicity for first-order complex linear ODE systems.** If the
coefficient matrix `A(p, w)` is jointly complex-analytic on `U ×ˢ Metric.eball w₀ R` (`U` open in
a finite-dimensional complex normed space `V`, `0 < R ≤ ⊤`) and the initial data `y₀(p)` is
complex-analytic on `U`, then any family `y(p, w)` solving `∂_w y(p, w) = A(p, w) *ᵥ y(p, w)`
on `Metric.eball w₀ R` with `y(p, w₀) = y₀(p)` is jointly complex-analytic on
`U ×ˢ Metric.eball w₀ R`. -/
theorem analyticOnNhd_parametric_eball_complex_linear_system
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} {U : Set V} (hU : IsOpen U) {w₀ : ℂ} {R : ℝ≥0∞} (_hR : 0 < R)
    {A : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun q : V × ℂ ↦ A q.1 q.2 i j) (U ×ˢ eball w₀ R))
    {y₀ : V → Fin n → ℂ} (hy₀ : ∀ i : Fin n, AnalyticOnNhd ℂ (fun p ↦ y₀ p i) U)
    {y : V → ℂ → Fin n → ℂ} (hy_init : ∀ p ∈ U, y p w₀ = y₀ p)
    (hy_sol : ∀ p ∈ U, IsComplexLinearSystemSolOn n (fun z ↦ A p z) (y p) (eball w₀ R)) :
    ∀ i : Fin n, AnalyticOnNhd ℂ (fun q : V × ℂ ↦ y q.1 q.2 i) (U ×ˢ eball w₀ R) := by
  let _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpCompleteSpace
  intro i q₀ hq₀
  rcases hq₀ with ⟨hp₀, hw₁⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU q₀.1 hp₀
  obtain ⟨r_en, hr₁, hr₂⟩ := exists_between (mem_eball.mp hw₁)
  have hr_ne_top : r_en ≠ ⊤ := (hr₂.trans_le le_top).ne
  have hr_pos_en : 0 < r_en := zero_le.trans_lt hr₁
  let r : ℝ := r_en.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hr_pos_en.ne' hr_ne_top
  have hrR : ENNReal.ofReal r < R := by rwa [ENNReal.ofReal_toReal hr_ne_top]
  have hr_sub : ball w₀ r ⊆ eball w₀ R := ball_subset_eball_of_ofReal_lt hrR
  have hw₁_ball : q₀.2 ∈ ball w₀ r := by
    rw [mem_ball, ← ENNReal.ofReal_lt_ofReal_iff hr_pos, ENNReal.ofReal_toReal hr_ne_top,
      ← edist_dist]
    exact hr₁
  let W : Set (V × ℂ) := ball q₀.1 δ ×ˢ ball w₀ r
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_ball
  have hW_mem : q₀ ∈ W := ⟨mem_ball_self hδ_pos, hw₁_ball⟩
  let DA : Fin n → Fin n → V × ℂ → (V × ℂ) →L[ℂ] ℂ :=
    fun r₁ s₁ q ↦ fderiv ℂ (fun q' : V × ℂ ↦ A q'.1 q'.2 r₁ s₁) q
  have hDA_cont : ∀ r₁ s₁ : Fin n, ContinuousOn (DA r₁ s₁) (U ×ˢ eball w₀ R) := fun r₁ s₁ ↦
    (hA r₁ s₁).fderiv.continuousOn
  let φ : (V × ℂ) → ℝ → V × ℂ := fun q t ↦ (q.1, w₀ + (t : ℂ) * (q.2 - w₀))
  have hφ_mem : ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, φ q t ∈ U ×ˢ eball w₀ R := fun q hq t ht ↦ by
    refine ⟨hδ_sub hq.1, hr_sub ?_⟩
    have hconv := (convex_ball w₀ r) (mem_ball_self hr_pos) hq.2 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hconv using 1
    simp [φ, Complex.real_smul]; ring
  have hφ_cont : Continuous (fun x : (V × ℂ) × ℝ ↦ φ x.1 x.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        ((continuous_snd.comp continuous_fst).sub continuous_const)))
  let L : ℝ → (V × ℂ) →L[ℂ] (V × ℂ) := fun t ↦
    (ContinuousLinearMap.inl ℂ V ℂ).comp (ContinuousLinearMap.fst ℂ V ℂ) +
      (t : ℂ) • (ContinuousLinearMap.inr ℂ V ℂ).comp (ContinuousLinearMap.snd ℂ V ℂ)
  have hL_cont : Continuous L :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hφ_deriv : ∀ (q : V × ℂ) (t : ℝ), HasFDerivAt (fun q' ↦ φ q' t) (L t) q := fun q t ↦ by
    have h1 : HasFDerivAt (fun q' : V × ℂ ↦ (q'.1, (0 : ℂ)))
        ((ContinuousLinearMap.inl ℂ V ℂ).comp (ContinuousLinearMap.fst ℂ V ℂ)) q :=
      (ContinuousLinearMap.inl ℂ V ℂ).hasFDerivAt.comp q
        (ContinuousLinearMap.fst ℂ V ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun q' : V × ℂ ↦ ((0 : V), w₀ + (t : ℂ) * (q'.2 - w₀)))
        ((t : ℂ) • (ContinuousLinearMap.inr ℂ V ℂ).comp (ContinuousLinearMap.snd ℂ V ℂ)) q := by
      have hs : HasFDerivAt (fun q' : V × ℂ ↦ w₀ + (t : ℂ) * (q'.2 - w₀))
          ((t : ℂ) • ContinuousLinearMap.snd ℂ V ℂ) q :=
        (((ContinuousLinearMap.snd ℂ V ℂ).hasFDerivAt.sub_const w₀).const_smul
          (t : ℂ)).const_add w₀
      have hr := (ContinuousLinearMap.inr ℂ V ℂ).hasFDerivAt.comp q hs
      rw [ContinuousLinearMap.comp_smul] at hr
      exact hr
    convert h1.add h2 using 1
    ext q' <;> simp [φ]
  let M : (V × ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun q t ↦ (q.2 - w₀) • A (φ q t).1 (φ q t).2
  let Dg : Fin n → Fin n → (V × ℂ) → ℝ → (V × ℂ) →L[ℂ] ℂ := fun r₁ s₁ q t ↦
    (q.2 - w₀) • ((DA r₁ s₁ (φ q t)).comp (L t)) +
      A (φ q t).1 (φ q t).2 r₁ s₁ • ContinuousLinearMap.snd ℂ V ℂ
  let DM_ℂ : (V × ℂ) → ℝ → (V × ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ := fun q t ↦
    ∑ r₁ : Fin n, ∑ s₁ : Fin n, (matrixUnitCLM n r₁ s₁).postcomp (V × ℂ) (Dg r₁ s₁ q t)
  have hAφ_cont : ∀ r₁ s₁ : Fin n,
      ContinuousOn (fun x : (V × ℂ) × ℝ ↦ A (φ x.1 x.2).1 (φ x.1 x.2).2 r₁ s₁)
        (W ×ˢ Icc 0 1) := fun r₁ s₁ ↦
    (hA r₁ s₁).continuousOn.comp hφ_cont.continuousOn fun x hx ↦ hφ_mem x.1 hx.1 x.2 hx.2
  have hM_cont : ContinuousOn (fun x : (V × ℂ) × ℝ ↦ M x.1 x.2) (W ×ˢ Icc 0 1) :=
    continuousOn_matrix_of_entries fun r₁ s₁ ↦
      (((continuous_snd.comp continuous_fst).sub continuous_const).continuousOn).mul
        (hAφ_cont r₁ s₁)
  have hDg_cont : ∀ r₁ s₁ : Fin n,
      ContinuousOn (fun x : (V × ℂ) × ℝ ↦ Dg r₁ s₁ x.1 x.2) (W ×ˢ Icc 0 1) := fun r₁ s₁ ↦ by
    have hDAφ : ContinuousOn (fun x : (V × ℂ) × ℝ ↦ DA r₁ s₁ (φ x.1 x.2)) (W ×ˢ Icc 0 1) :=
      (hDA_cont r₁ s₁).comp hφ_cont.continuousOn fun x hx ↦ hφ_mem x.1 hx.1 x.2 hx.2
    have hLφ : ContinuousOn (fun x : (V × ℂ) × ℝ ↦ L x.2) (W ×ˢ Icc 0 1) :=
      (hL_cont.comp continuous_snd).continuousOn
    have hcomp : ContinuousOn (fun x : (V × ℂ) × ℝ ↦ (DA r₁ s₁ (φ x.1 x.2)).comp (L x.2))
        (W ×ˢ Icc 0 1) :=
      ((ContinuousLinearMap.compL ℂ (V × ℂ) (V × ℂ) ℂ).continuous.comp_continuousOn
        hDAφ).clm_apply hLφ
    have hterm1 : ContinuousOn (fun x : (V × ℂ) × ℝ ↦
        (x.1.2 - w₀) • ((DA r₁ s₁ (φ x.1 x.2)).comp (L x.2))) (W ×ˢ Icc 0 1) :=
      (((continuous_snd.comp continuous_fst).sub continuous_const).continuousOn).smul hcomp
    have hterm2 : ContinuousOn (fun x : (V × ℂ) × ℝ ↦
        A (φ x.1 x.2).1 (φ x.1 x.2).2 r₁ s₁ • ContinuousLinearMap.snd ℂ V ℂ) (W ×ˢ Icc 0 1) :=
      (hAφ_cont r₁ s₁).smul continuousOn_const
    exact hterm1.add hterm2
  have hDM_ℂ_cont : ContinuousOn (fun x : (V × ℂ) × ℝ ↦ DM_ℂ x.1 x.2) (W ×ˢ Icc 0 1) := by
    have houter : ∀ a : Finset (Fin n), ContinuousOn (fun x : (V × ℂ) × ℝ ↦
        ∑ r₁ ∈ a, ∑ s₁ : Fin n, (matrixUnitCLM n r₁ s₁).postcomp (V × ℂ)
          (Dg r₁ s₁ x.1 x.2)) (W ×ˢ Icc 0 1) := by
      intro a
      refine Finset.induction_on a continuousOn_const fun r₁ a hr₁ iha ↦ ?_
      simp only [Finset.sum_insert hr₁]
      have hinner : ∀ b : Finset (Fin n), ContinuousOn (fun x : (V × ℂ) × ℝ ↦
          ∑ s₁ ∈ b, (matrixUnitCLM n r₁ s₁).postcomp (V × ℂ)
            (Dg r₁ s₁ x.1 x.2)) (W ×ˢ Icc 0 1) := by
        intro b
        refine Finset.induction_on b continuousOn_const fun s₁ b hs₁ ihb ↦ ?_
        simp only [Finset.sum_insert hs₁]
        exact (((matrixUnitCLM n r₁ s₁).postcomp (V × ℂ)).continuous.comp_continuousOn
          (hDg_cont r₁ s₁)).add ihb
      exact (hinner Finset.univ).add iha
    exact houter Finset.univ
  have hM_cderiv : ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun q' ↦ M q' t) (DM_ℂ q t) q := fun q hq t ht ↦ by
    have hscalar : ∀ r₁ s₁ : Fin n, HasFDerivAt
        (fun q' : V × ℂ ↦ (q'.2 - w₀) * A (φ q' t).1 (φ q' t).2 r₁ s₁) (Dg r₁ s₁ q t) q := by
      intro r₁ s₁
      have hc : HasFDerivAt (fun q' : V × ℂ ↦ q'.2 - w₀) (ContinuousLinearMap.snd ℂ V ℂ) q :=
        (ContinuousLinearMap.snd ℂ V ℂ).hasFDerivAt.sub_const w₀
      have hA_diff : HasFDerivAt (fun q' : V × ℂ ↦ A q'.1 q'.2 r₁ s₁)
          (DA r₁ s₁ (φ q t)) (φ q t) :=
        (hA r₁ s₁ (φ q t) (hφ_mem q hq t ht)).differentiableAt.hasFDerivAt
      have hcomp_A := hA_diff.comp q (hφ_deriv q t)
      exact hc.mul hcomp_A
    have hentry : ∀ r₁ s₁ : Fin n, HasFDerivAt
        (fun q' : V × ℂ ↦ matrixUnitCLM n r₁ s₁
          ((q'.2 - w₀) * A (φ q' t).1 (φ q' t).2 r₁ s₁))
        ((matrixUnitCLM n r₁ s₁).postcomp (V × ℂ) (Dg r₁ s₁ q t)) q := fun r₁ s₁ ↦
      (matrixUnitCLM n r₁ s₁).hasFDerivAt.comp q (hscalar r₁ s₁)
    have hsum : HasFDerivAt (fun q' : V × ℂ ↦ ∑ r₁ : Fin n, ∑ s₁ : Fin n,
        matrixUnitCLM n r₁ s₁ ((q'.2 - w₀) * A (φ q' t).1 (φ q' t).2 r₁ s₁))
        (DM_ℂ q t) q :=
      HasFDerivAt.fun_sum fun r₁ _ ↦ HasFDerivAt.fun_sum fun s₁ _ ↦ hentry r₁ s₁
    convert hsum using 1
    funext q'
    exact matrix_eq_sum_matrixUnitCLM (M q' t)
  let M_ext : (V × ℂ) → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun q ↦ TauCeti.extendIcc 0 1 zero_le_one (M q)
  have hΦ_diff : DifferentiableOn ℂ (fun q' ↦ TauCeti.dysonSeriesLeft (M_ext q') 1) W :=
    differentiableOn_dysonSeriesLeft_extendIcc_complex hW_open hM_cont hDM_ℂ_cont hM_cderiv
  let Ysol : V × ℂ → ℂ := fun q ↦
    ∑ j : Fin n, TauCeti.dysonSeriesLeft (M_ext q) 1 i j * y₀ q.1 j
  have hYsol_diff : DifferentiableOn ℂ Ysol W := by
    have hsum : ∀ s : Finset (Fin n),
        DifferentiableOn ℂ (fun q ↦ ∑ j ∈ s, TauCeti.dysonSeriesLeft (M_ext q) 1 i j * y₀ q.1 j)
          W := by
      intro s
      refine Finset.induction_on s (differentiableOn_const 0) fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      have hΦ_ij : DifferentiableOn ℂ (fun q ↦ TauCeti.dysonSeriesLeft (M_ext q) 1 i j) W :=
        (matrixEntryCLM n i j).differentiable.comp_differentiableOn hΦ_diff
      have hy₀_j : DifferentiableOn ℂ (fun q : V × ℂ ↦ y₀ q.1 j) W :=
        (hy₀ j).differentiableOn.comp differentiable_fst.differentiableOn
          fun q hq ↦ hδ_sub hq.1
      exact (hΦ_ij.mul hy₀_j).add ih
    exact hsum Finset.univ
  have hYsol_ana : AnalyticOnNhd ℂ Ysol W := hYsol_diff.analyticOnNhd_of_finiteDimensional hW_open
  have heq_W : ∀ q ∈ W, y q.1 q.2 i = Ysol q := fun q hq ↦ by
    have hsol_q := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mp
      (hy_sol q.1 (hδ_sub hq.1))
    have hball_eq := eq_dysonSeriesLeft_mulVec_on_ball hr_pos hq.2
      (fun r₁ s₁ ↦ (hA r₁ s₁).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨hδ_sub hq.1, hr_sub hz⟩)
      (hy_init q.1 (hδ_sub hq.1))
      (fun z hz l ↦ hsol_q z (hr_sub hz) l)
    simpa [Ysol, M_ext, M, φ, Matrix.mulVec, dotProduct] using congr_fun hball_eq i
  have hev : (fun q : V × ℂ ↦ y q.1 q.2 i) =ᶠ[𝓝 q₀] Ysol :=
    Filter.eventually_of_mem (hW_open.mem_nhds hW_mem) heq_W
  exact (hYsol_ana q₀ hW_mem).congr hev.symm

/-- **Joint parametric holomorphicity for scalar `n`-th order complex linear ODEs (`1 ≤ n`).** If
the coefficients `a(p, j, w)` are jointly complex-analytic on `U ×ˢ Metric.eball w₀ R` (`U` open
in a finite-dimensional complex normed space `V`, `0 < R ≤ ⊤`), the initial jet data `v₀(p)` is
complex-analytic on `U`, and for each `p ∈ U`, `ψ p` is complex-analytic on `Metric.eball w₀ R`
solving `ψ_p^{(n)}(z) + ∑ j, a(p, j, z) ψ_p^{(j)}(z) = 0` with `ψ_p^{(j)}(w₀) = v₀(p, j)`, then
`(p, w) ↦ ψ p w` is jointly complex-analytic on `U ×ˢ Metric.eball w₀ R`. -/
theorem analyticOnNhd_parametric_eball_scalar_linear_ode
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (hn : 1 ≤ n) {U : Set V} (hU : IsOpen U) {w₀ : ℂ} {R : ℝ≥0∞} (hR : 0 < R)
    {a : V → Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (fun q : V × ℂ ↦ a q.1 j q.2) (U ×ˢ eball w₀ R))
    {v₀ : V → Fin n → ℂ} (hv₀ : ∀ j : Fin n, AnalyticOnNhd ℂ (fun p ↦ v₀ p j) U)
    {ψ : V → ℂ → ℂ}
    (hψ_ana : ∀ p ∈ U, AnalyticOnNhd ℂ (ψ p) (eball w₀ R))
    (hψ_init : ∀ p ∈ U, ∀ j : Fin n, iteratedDeriv j.1 (ψ p) w₀ = v₀ p j)
    (hψ_ode : ∀ p ∈ U, ∀ z ∈ eball w₀ R,
      iteratedDeriv n (ψ p) z + ∑ j : Fin n, a p j z * iteratedDeriv j.1 (ψ p) z = 0) :
    AnalyticOnNhd ℂ (fun q : V × ℂ ↦ ψ q.1 q.2) (U ×ˢ eball w₀ R) := by
  let A : V → ℂ → Matrix (Fin n) (Fin n) ℂ := fun p z ↦ companionMatrix n (a p) z
  have hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun q : V × ℂ ↦ A q.1 q.2 i j) (U ×ˢ eball w₀ R) :=
    fun i j ↦ by
      by_cases hi : i.1 + 1 < n
      · simp only [A, companionMatrix_apply, hi, ↓reduceIte]; exact analyticOnNhd_const
      · simp only [A, companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
  let y : V → ℂ → Fin n → ℂ := fun p z j ↦ iteratedDeriv j.1 (ψ p) z
  have hy_init : ∀ p ∈ U, y p w₀ = v₀ p := fun p hp ↦ funext (hψ_init p hp)
  have hy_sol : ∀ p ∈ U, IsComplexLinearSystemSolOn n (fun z ↦ A p z) (y p) (eball w₀ R) :=
    fun p hp ↦ (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball).mpr
      (hasDerivAt_jet_of_scalar_linear_ode (hψ_ana p hp) (hψ_ode p hp))
  simpa [y] using analyticOnNhd_parametric_eball_complex_linear_system hU hR hA hv₀ hy_init hy_sol
    ⟨0, hn⟩

end ParametricHolomorphic

/-! ### 4. Entire Parametric Exponential Witness -/

section Witness

/-- Entire parametric exponential witness: `y(p, w) = (fun _ : Fin 1 ↦ Complex.exp (p * w))`
solves the `1 × 1` parametric complex linear ODE `y'(w) = p * y(w)` with `y(p, 0) = 1` on
`Metric.eball 0 ⊤`, is uniquely determined by this Cauchy problem on `Metric.eball 0 ⊤`, and is
jointly complex-analytic on `Set.univ ×ˢ Metric.eball 0 ⊤` via
`PaperLib.ODE.analyticOnNhd_parametric_eball_complex_linear_system`. -/
theorem parametric_exp_analyticOnNhd_complex_linear_system :
    let A : ℂ → ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun p _ ↦ Matrix.of fun _ _ ↦ p
    let y : ℂ → ℂ → Fin 1 → ℂ := fun p w _ ↦ Complex.exp (p * w)
    (∀ p : ℂ, y p 0 = fun _ ↦ 1) ∧
    (∀ p : ℂ, IsComplexLinearSystemSolOn 1 (fun z ↦ A p z) (y p) (eball 0 ⊤)) ∧
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ y q.1 q.2 0) (univ ×ˢ eball 0 ⊤) ∧
    ∀ (p : ℂ) {y₁ : ℂ → Fin 1 → ℂ}, y₁ 0 = (fun _ ↦ 1) →
      IsComplexLinearSystemSolOn 1 (fun z ↦ A p z) y₁ (eball 0 ⊤) →
      EqOn y₁ (y p) (eball 0 ⊤) := by
  let A : ℂ → ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun p _ ↦ Matrix.of fun _ _ ↦ p
  let y : ℂ → ℂ → Fin 1 → ℂ := fun p w _ ↦ Complex.exp (p * w)
  have hy_init : ∀ p ∈ (univ : Set ℂ), y p 0 = fun _ ↦ 1 := fun p _ ↦ by
    ext i; simp [y]
  have hy_sol : ∀ p ∈ (univ : Set ℂ),
      IsComplexLinearSystemSolOn 1 (fun z ↦ A p z) (y p) (eball 0 ⊤) := fun p _ ↦ by
    rw [isComplexLinearSystemSolOn_of_isOpen_iff isOpen_eball]
    intro z _ _
    have hd : HasDerivAt (fun w ↦ Complex.exp (p * w)) (Complex.exp (p * z) * (p * 1)) z :=
      ((hasDerivAt_id z).const_mul p).cexp
    refine hd.congr_deriv ?_
    simp [A, y, Matrix.mulVec, dotProduct]; ring
  have hA_ana : ∀ i j : Fin 1,
      AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ A q.1 q.2 i j) (univ ×ˢ eball 0 ⊤) := fun _ _ ↦
    analyticOnNhd_fst
  have hy_ana : AnalyticOnNhd ℂ (fun q : ℂ × ℂ ↦ y q.1 q.2 0) (univ ×ˢ eball 0 ⊤) :=
    analyticOnNhd_parametric_eball_complex_linear_system isOpen_univ (by simp : (0 : ℝ≥0∞) < ⊤)
      hA_ana (fun _ ↦ analyticOnNhd_const) hy_init hy_sol 0
  refine ⟨fun p ↦ hy_init p (mem_univ p), fun p ↦ hy_sol p (mem_univ p), hy_ana,
    fun p y₁ hy₁_init hy₁_sol ↦ ?_⟩
  exact eqOn_eball_of_complex_linear_system (by simp : (0 : ℝ≥0∞) < ⊤)
    (fun _ _ ↦ continuousOn_const) hy₁_sol (hy_sol p (mem_univ p))
    (hy₁_init.trans (hy_init p (mem_univ p)).symm)

end Witness

end PaperLib.ODE

