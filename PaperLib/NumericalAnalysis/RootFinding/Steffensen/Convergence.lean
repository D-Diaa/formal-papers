module

public import PaperLib.NumericalAnalysis.RootFinding.Steffensen.Basic
public import PaperLib.NumericalAnalysis.RootFinding.Steffensen.OrderEstimator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.RootFinding.Steffensen.NormBounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Scalar Convergence and Derivative Analysis of Steffensen and Memory-Accelerated Methods

Local Q-quadratic convergence rates, exact integral and derivative formulas, Approximated
Computational Order of Convergence (ACOC) recovery, and silver-ratio error decay for
memory-accelerated Steffensen iterations on $\mathbb{R}$.

## Main declarations

- `PaperLib.NumericalAnalysis.steffensenDerivEst_eq_integral`,
  `PaperLib.NumericalAnalysis.hasDerivAt_steffensenDerivEst`,
  `PaperLib.NumericalAnalysis.hasDerivAt_steffensenDerivEst_of_eq_zero`,
  `PaperLib.NumericalAnalysis.deriv_steffensenDerivEst_at_root`,
  `PaperLib.NumericalAnalysis.contDiffAt_steffensenDerivEst`,
  `PaperLib.NumericalAnalysis.contDiffAt_steffensenDerivEst_of_eq_zero`,
  `PaperLib.NumericalAnalysis.hasDerivAt_steffensenStep`,
  `PaperLib.NumericalAnalysis.deriv_steffensenStep_at_root`,
  `PaperLib.NumericalAnalysis.secondDeriv_steffensenStep`,
  `PaperLib.NumericalAnalysis.secondDeriv_steffensenStep_at_root`.
- `PaperLib.NumericalAnalysis.exists_quadratic_step_bound_steffensen`,
  `PaperLib.NumericalAnalysis.exists_quadratic_convergence_steffensenIter`,
  `PaperLib.NumericalAnalysis.tendsto_asymptotic_ratio_steffensenIter`,
  `PaperLib.NumericalAnalysis.tendsto_acocOrder_steffensenIter`.
- `PaperLib.NumericalAnalysis.exists_silverRatio_bound_accelSteffensenIter`.
- `PaperLib.NumericalAnalysis.steffensenStep_sq_sub_two_secondDeriv`.
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section IntegralAndDerivativeFormulas

/-- Fundamental-theorem integral representation of `PaperLib.NumericalAnalysis.steffensenDerivEst`:
$\mathrm{dslope}(f, x, x + g(f(x))) = \int_0^1 f'(x + t \, g(f(x))) \, \mathrm{d}t$ whenever $f$ is
$C^1$ on the segment between $x$ and $x + g(f(x))$. -/
theorem steffensenDerivEst_eq_integral {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.uIcc x (x + g (f x)))) :
    steffensenDerivEst f g x = ∫ t in (0 : ℝ)..1, deriv f (x + t * g (f x)) := by
  rw [steffensenDerivEst_def, dslope_eq_integral_of_contDiffOn_uIcc hf, add_sub_cancel_left]

private lemma exists_Ioo_contDiffOn_of_uIcc {f : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hf : ∀ y ∈ Set.uIcc a b, ContDiffAt ℝ k f y) :
    ∃ L R : ℝ, a ∈ Set.Ioo L R ∧ b ∈ Set.Ioo L R ∧ ContDiffOn ℝ k f (Set.Ioo L R) := by
  classical
  set m : ℝ := min a b; set M : ℝ := max a b; have hmM : m ≤ M := min_le_max
  have hcover : ∀ y : ℝ, ∃ r > 0, y ∈ Set.Icc m M → ContDiffOn ℝ k f (Metric.ball y r) := by
    intro y; by_cases hy : y ∈ Set.Icc m M
    · obtain ⟨u, hu, hfu⟩ := (hf y (Set.Icc_min_max (a := a) (b := b) ▸ hy)).contDiffOn
        le_rfl (by simp)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
      exact ⟨r, hr, fun _ ↦ hfu.mono hball⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hy⟩
  choose r hr_pos hr_cd using hcover
  obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun y ↦ Metric.ball y (r y / 2)) fun y _ ↦ Metric.ball_mem_nhds y (half_pos (hr_pos y))
  have ht_ne : t.Nonempty := by
    by_contra ht_empty; rw [Finset.not_nonempty_iff_eq_empty] at ht_empty
    have hm_cov := ht_cov ⟨le_rfl, hmM⟩; simp [ht_empty] at hm_cov
  obtain ⟨y₀, _, hy₀_min⟩ := t.exists_min_image (fun y ↦ r y / 2) ht_ne
  set δ : ℝ := r y₀ / 2; have hδ_pos : 0 < δ := half_pos (hr_pos y₀)
  refine ⟨m - δ, M + δ, ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩,
    ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩, fun z hz ↦ ?_⟩
  set w : ℝ := max m (min M z)
  have hw_mem : w ∈ Set.Icc m M := ⟨le_max_left m _, max_le hmM (min_le_left M z)⟩
  have hzw : dist z w < δ := by
    rw [Real.dist_eq, abs_lt]; dsimp only [w]
    rcases le_total z M with hzM | hMz
    · rw [min_eq_right hzM]; rcases le_total m z with hmz | hzm
      · rw [max_eq_right hmz, sub_self]; exact ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
      · rw [max_eq_left hzm]; exact ⟨by linarith [hz.1], by linarith⟩
    · rw [min_eq_left hMz, max_eq_right hmM]; exact ⟨by linarith, by linarith [hz.2]⟩
  obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hw_mem)
  have h1 : δ ≤ r y / 2 := hy₀_min y hy_t
  have h2 : dist w y < r y / 2 := Metric.mem_ball.mp hy_ball
  have hzy : dist z y < r y := by linarith [dist_triangle z w y]
  exact ((hr_cd y (ht_sub y hy_t)).contDiffAt (Metric.isOpen_ball.mem_nhds hzy)).contDiffWithinAt

private lemma contDiffOn_deriv_convex_comb_Ioo {f : ℝ → ℝ} {L R : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (Set.Ioo L R)) :
    ContDiffOn ℝ n (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) ↦ deriv f (p.1 + t * (p.2 - p.1)))
      ((Set.Ioo L R ×ˢ Set.Ioo L R) ×ˢ Set.uIcc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + q.2 * (q.1.2 - q.1.1))
      ((Set.Ioo L R ×ˢ Set.Ioo L R) ×ˢ Set.uIcc (0 : ℝ) 1) (Set.Ioo L R) := fun q hq ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hq
    simpa [smul_eq_mul] using (convex_Ioo L R).add_smul_sub_mem hq.1.1 hq.1.2 hq.2
  exact (hf.deriv_of_isOpen isOpen_Ioo le_rfl).comp (by fun_prop) hmaps

/-- Derivative of `PaperLib.NumericalAnalysis.steffensenDerivEst f g` at $x$ by differentiating
under the integral sign when $f$ is $C^2$ along the divided-difference segment $[x, x +
g(f(x))]$ and $g$ is differentiable at $f(x)$. -/
theorem hasDerivAt_steffensenDerivEst {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ y ∈ Set.uIcc x (x + g (f x)), ContDiffAt ℝ 2 f y)
    (hg : DifferentiableAt ℝ g (f x)) :
    HasDerivAt (steffensenDerivEst f g)
      (∫ t in (0 : ℝ)..1,
        deriv (deriv f) (x + t * g (f x)) * (1 + t * deriv g (f x) * deriv f x)) x := by
  obtain ⟨L, R, hx_mem, hxp_mem, hfI⟩ := exists_Ioo_contDiffOn_of_uIcc hf
  set F : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦ deriv f (p.1 + t * (p.2 - p.1))
  have hI_nhds : Set.Ioo L R ×ˢ Set.Ioo L R ∈ 𝓝 (x, x + g (f x)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx_mem, hxp_mem⟩
  have hD : HasFDerivAt (fun p : ℝ × ℝ ↦ dslope f p.1 p.2)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ ↦ F p t) (x, x + g (f x)))
      (x, x + g (f x)) := by
    refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := (0 : ℝ))
      (b := 1) hI_nhds (contDiffOn_deriv_convex_comb_Ioo (n := 1) hfI)).congr_of_eventuallyEq ?_
    filter_upwards [hI_nhds] with p hp
    exact dslope_eq_integral_of_contDiffOn_uIcc
      ((hfI.of_le (by norm_num)).mono (uIcc_subset_of_convex (convex_Ioo L R) hp.1 hp.2))
  have hfx_diff : DifferentiableAt ℝ f x := (hf x left_mem_uIcc).differentiableAt (by norm_num)
  have hψ : HasDerivAt (fun y : ℝ ↦ (y, y + g (f y))) (1, 1 + deriv g (f x) * deriv f x) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_id x).add (hg.hasDerivAt.comp x hfx_diff.hasDerivAt))
  have hcomp := hD.comp_hasDerivAt x hψ
  have hfun : (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) ∘ (fun y : ℝ ↦ (y, y + g (f y))) =
      steffensenDerivEst f g := by ext y; exact (steffensenDerivEst_def f g y).symm
  rw [hfun] at hcomp
  have hf' : ContDiffOn ℝ 1 (deriv f) (Set.Ioo L R) := hfI.deriv_of_isOpen isOpen_Ioo le_rfl
  set F' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun t ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ F p t) (x, x + g (f x))
  have hF'_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      F' t = deriv (deriv f) (x + t * g (f x)) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ +
          t • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hmem : x + t * g (f x) ∈ Set.Ioo L R := by
      simpa [smul_eq_mul] using (convex_Ioo L R).add_smul_sub_mem hx_mem hxp_mem ht
    have hf'd : HasDerivAt (deriv f) (deriv (deriv f) (x + t * g (f x)))
        ((fun p : ℝ × ℝ ↦ p.1 + t * (p.2 - p.1)) (x, x + g (f x))) := by
      simpa using ((hf' (x + t * g (f x)) hmem).contDiffAt
        (isOpen_Ioo.mem_nhds hmem)).differentiableAt one_ne_zero |>.hasDerivAt
    exact (hf'd.comp_hasFDerivAt (x, x + g (f x)) (ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt.add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt.sub
        (ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt)).const_smul t))).fderiv
  have hF'_cont : ContinuousOn F' (Set.uIcc (0 : ℝ) 1) := by
    have hmaps : MapsTo (fun t : ℝ ↦ x + t * g (f x)) (Set.uIcc (0 : ℝ) 1) (Set.Ioo L R) :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        simpa [smul_eq_mul] using (convex_Ioo L R).add_smul_sub_mem hx_mem hxp_mem ht
    exact (((hf'.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp (by fun_prop) hmaps).smul
      (by fun_prop)).congr fun t ht ↦ hF'_eq t ht
  have happly : (∫ t in (0 : ℝ)..1, F' t) (1, 1 + deriv g (f x) * deriv f x) =
      ∫ t in (0 : ℝ)..1,
        deriv (deriv f) (x + t * g (f x)) * (1 + t * deriv g (f x) * deriv f x) := by
    set v : ℝ × ℝ := (1, 1 + deriv g (f x) * deriv f x)
    change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, F' t) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.apply ℝ ℝ v) hF'_cont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    change F' t v = _; rw [hF'_eq t ht]
    simp only [v, smul_apply, add_apply, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  rwa [happly] at hcomp

/-- Specialization of `PaperLib.NumericalAnalysis.hasDerivAt_steffensenDerivEst` when the
perturbation $g(f(x))$ vanishes, requiring $C^2$ regularity of $f$ only at $x$. -/
theorem hasDerivAt_steffensenDerivEst_of_eq_zero {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : DifferentiableAt ℝ g (f x)) (h0 : g (f x) = 0) :
    HasDerivAt (steffensenDerivEst f g)
      (deriv (deriv f) x * (1 + (1 / 2 : ℝ) * deriv g (f x) * deriv f x)) x := by
  have hd := hasDerivAt_steffensenDerivEst (fun y hy ↦ by
    rw [h0, add_zero, Set.uIcc_self, Set.mem_singleton_iff] at hy; exact hy ▸ hf) hg
  have hint : ∫ t in (0 : ℝ)..1,
      deriv (deriv f) (x + t * g (f x)) * (1 + t * deriv g (f x) * deriv f x) =
      deriv (deriv f) x * (1 + (1 / 2 : ℝ) * deriv g (f x) * deriv f x) := by
    have hfun : (fun t : ℝ ↦
        deriv (deriv f) (x + t * g (f x)) * (1 + t * deriv g (f x) * deriv f x)) =
        fun t : ℝ ↦ deriv (deriv f) x +
          (deriv (deriv f) x * deriv g (f x) * deriv f x) * t := by
      ext t; rw [h0, mul_zero, add_zero]; ring
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
      (ContinuousOn.intervalIntegrable (by fun_prop)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  rwa [hint] at hd

/-- Derivative of `PaperLib.NumericalAnalysis.steffensenDerivEst f g` at a root $f(x^*) = 0$ with
$g(0) = 0$: $h'_{f,g}(x^*) = f''(x^*)\bigl(1 + \frac{1}{2} g'(0) f'(x^*)\bigr)$. -/
theorem deriv_steffensenDerivEst_at_root {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0) (hg0 : g 0 = 0) :
    deriv (steffensenDerivEst f g) xStar =
      deriv (deriv f) xStar * (1 + (1 / 2 : ℝ) * deriv g 0 * deriv f xStar) := by
  have hd := (hasDerivAt_steffensenDerivEst_of_eq_zero hf (hfx ▸ hg) (by rw [hfx, hg0])).deriv
  rwa [hfx] at hd

/-- $C^n$ regularity of `PaperLib.NumericalAnalysis.steffensenDerivEst f g` at $x$ when $f$ is
$C^{n+1}$ along $[x, x + g(f(x))]$ and $g$ is $C^n$ at $f(x)$. -/
theorem contDiffAt_steffensenDerivEst {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ∀ y ∈ Set.uIcc x (x + g (f x)), ContDiffAt ℝ (n + 1) f y)
    (hg : ContDiffAt ℝ n g (f x)) :
    ContDiffAt ℝ n (steffensenDerivEst f g) x := by
  obtain ⟨L, R, hx_mem, hxp_mem, hfI⟩ := exists_Ioo_contDiffOn_of_uIcc hf
  have hD_on : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) (Set.Ioo L R ×ˢ Set.Ioo L R) := by
    refine ((contDiffOn_deriv_convex_comb_Ioo hfI).parametric_intervalIntegral (μ := volume)
      (isOpen_Ioo.prod isOpen_Ioo)).congr fun p hp ↦ ?_
    have hn1 : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 := by exact_mod_cast Nat.le_add_left 1 n
    exact dslope_eq_integral_of_contDiffOn_uIcc
      ((hfI.of_le hn1).mono (uIcc_subset_of_convex (convex_Ioo L R) hp.1 hp.2))
  have hfx_cd : ContDiffAt ℝ n f x :=
    (hf x left_mem_uIcc).of_le (by exact_mod_cast Nat.le_add_right n 1)
  have hcomp := (hD_on.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx_mem, hxp_mem⟩)).comp x
    (contDiffAt_id.prodMk (contDiffAt_id.add (hg.comp x hfx_cd)))
  have hfun : ((fun p : ℝ × ℝ ↦ dslope f p.1 p.2) ∘
      fun x_1 : ℝ ↦ (id x_1, id x_1 + (g ∘ f) x_1)) = steffensenDerivEst f g := by
    ext y; exact (steffensenDerivEst_def f g y).symm
  rwa [hfun] at hcomp

/-- Specialization of `PaperLib.NumericalAnalysis.contDiffAt_steffensenDerivEst` when $g(f(x)) = 0$,
requiring $C^{n+1}$ regularity of $f$ only at $x$. -/
theorem contDiffAt_steffensenDerivEst_of_eq_zero {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) (hg : ContDiffAt ℝ n g (f x)) (h0 : g (f x) = 0) :
    ContDiffAt ℝ n (steffensenDerivEst f g) x :=
  contDiffAt_steffensenDerivEst (fun y hy ↦ by
    rw [h0, add_zero, Set.uIcc_self, Set.mem_singleton_iff] at hy; exact hy ▸ hf) hg

/-- Derivative of `PaperLib.NumericalAnalysis.steffensenStep f g` at $x$ whenever $f$ and
`PaperLib.NumericalAnalysis.steffensenDerivEst f g` are differentiable at $x$ and the denominator is
nonzero. -/
theorem hasDerivAt_steffensenStep {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ (steffensenDerivEst f g) x)
    (hh0 : steffensenDerivEst f g x ≠ 0) :
    HasDerivAt (steffensenStep f g)
      (1 - (deriv f x * steffensenDerivEst f g x -
        deriv (steffensenDerivEst f g) x * f x) / (steffensenDerivEst f g x) ^ 2) x := by
  have hfun : steffensenStep f g = fun y ↦ y - f y / steffensenDerivEst f g y := by
    ext y; exact steffensenStep_def f g y
  rw [hfun]
  convert (hasDerivAt_id x).sub (hf.hasDerivAt.div hh.hasDerivAt hh0) using 1
  · ext y; simp [div_eq_mul_inv]
  · ring

/-- Vanishing of the first derivative of `PaperLib.NumericalAnalysis.steffensenStep f g` at a simple
root $f(x^*) = 0$ ($f'(x^*) \ne 0$) with $g(0) = 0$. -/
theorem deriv_steffensenStep_at_root {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0) :
    deriv (steffensenStep f g) xStar = 0 := by
  have hh_deriv := hasDerivAt_steffensenDerivEst_of_eq_zero hf (hfx ▸ hg) (by rw [hfx, hg0])
  have hh0 : steffensenDerivEst f g xStar ≠ 0 := by rwa [steffensenDerivEst_of_root hfx hg0]
  have hv := hasDerivAt_steffensenStep (hf.differentiableAt (by norm_num))
    hh_deriv.differentiableAt hh0
  rw [hv.deriv, steffensenDerivEst_of_root hfx hg0, hfx]; field_simp; ring

private lemma differentiableAt_deriv_of_contDiffAt_two {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (deriv φ) x := by
  obtain ⟨u, hu, hφu⟩ := hφ.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
  exact ((hφu.mono hball).deriv_of_isOpen Metric.isOpen_ball le_rfl).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) |>.differentiableAt one_ne_zero

/-- Second derivative formula for `PaperLib.NumericalAnalysis.steffensenStep f g` at $x$ when $f$
and `PaperLib.NumericalAnalysis.steffensenDerivEst f g` are $C^2$ at $x$ and the denominator is
nonzero. -/
theorem secondDeriv_steffensenStep {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 (steffensenDerivEst f g) x)
    (hh0 : steffensenDerivEst f g x ≠ 0) :
    deriv (deriv (steffensenStep f g)) x =
      -((deriv (deriv f) x * steffensenDerivEst f g x -
          deriv (deriv (steffensenDerivEst f g)) x * f x) /
        (steffensenDerivEst f g x) ^ 2) +
        2 * (deriv (steffensenDerivEst f g) x / steffensenDerivEst f g x) *
          (1 - deriv (steffensenStep f g) x) := by
  set h := steffensenDerivEst f g; set v := steffensenStep f g
  have hv'_ev : deriv v =ᶠ[𝓝 x]
      fun y ↦ 1 - (deriv f y * h y - deriv h y * f y) / (h y) ^ 2 := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp),
      hh.continuousAt.eventually_ne hh0] with y hfy hhy hy0
    exact (hasDerivAt_steffensenStep (hfy.differentiableAt (by norm_num))
      (hhy.differentiableAt (by norm_num)) hy0).deriv
  have hnum : HasDerivAt (fun y ↦ deriv f y * h y - deriv h y * f y)
      (deriv (deriv f) x * h x - deriv (deriv h) x * f x) x := by
    convert ((differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt.mul
      (hh.differentiableAt (by norm_num)).hasDerivAt).sub
      ((differentiableAt_deriv_of_contDiffAt_two hh).hasDerivAt.mul
        (hf.differentiableAt (by norm_num)).hasDerivAt) using 1; ring
  have hden : HasDerivAt (fun y ↦ (h y) ^ 2) (2 * h x * deriv h x) x := by
    convert (hh.differentiableAt (by norm_num)).hasDerivAt.pow 2 using 1; ring
  have hv'' := ((hasDerivAt_const x (1 : ℝ)).sub
    (hnum.div hden (pow_ne_zero 2 hh0))).congr_of_eventuallyEq hv'_ev |>.deriv
  have hv' : deriv v x = 1 - (deriv f x * h x - deriv h x * f x) / (h x) ^ 2 :=
    hv'_ev.self_of_nhds
  rw [hv'', hv']; field_simp; ring

/-- Exact second derivative of `PaperLib.NumericalAnalysis.steffensenStep f g` at a simple root
$f(x^*) = 0$ ($f'(x^*) \ne 0$) with $g(0) = 0$: $v''_{f,g}(x^*) =
\frac{f''(x^*)}{f'(x^*)}\bigl(1 + g'(0) f'(x^*)\bigr)$. -/
theorem secondDeriv_steffensenStep_at_root {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hg : ContDiffAt ℝ 2 g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0) :
    deriv (deriv (steffensenStep f g)) xStar =
      (deriv (deriv f) xStar / deriv f xStar) * (1 + deriv g 0 * deriv f xStar) := by
  have hh_cd : ContDiffAt ℝ 2 (steffensenDerivEst f g) xStar :=
    contDiffAt_steffensenDerivEst_of_eq_zero hf (hfx ▸ hg) (by rw [hfx, hg0])
  have hh0 : steffensenDerivEst f g xStar ≠ 0 := by rwa [steffensenDerivEst_of_root hfx hg0]
  have hf2 : ContDiffAt ℝ 2 f xStar := hf.of_le (by norm_num)
  rw [secondDeriv_steffensenStep hf2 hh_cd hh0,
    deriv_steffensenDerivEst_at_root hf2 (hg.differentiableAt (by norm_num)) hfx hg0,
    deriv_steffensenStep_at_root hf2 (hg.differentiableAt (by norm_num)) hfx hf' hg0,
    steffensenDerivEst_of_root hfx hg0, hfx]
  field_simp; ring

end IntegralAndDerivativeFormulas

section LocalQuadraticConvergenceAndACOC

private lemma scalar_lip_deriv_of_fderiv
    {φ : ℝ → ℝ} {x₀ ρ L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, x ∈ Metric.closedBall x₀ ρ → y ∈ Metric.closedBall x₀ ρ →
      ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ L * ‖y - x‖) :
    ∀ y z, y ∈ Metric.closedBall x₀ ρ → z ∈ Metric.closedBall x₀ ρ →
      |deriv φ y - deriv φ z| ≤ L * |y - z| := by
  intro y z hy hz
  calc |deriv φ y - deriv φ z|
      = ‖(fderiv ℝ φ y - fderiv ℝ φ z) 1‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ φ y - fderiv ℝ φ z‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L * ‖y - z‖) * 1 :=
        mul_le_mul (hlip z y hz hy) (by norm_num : ‖(1 : ℝ)‖ ≤ 1) (norm_nonneg _)
          (mul_nonneg hL (norm_nonneg _))
    _ = L * |y - z| := by simp [Real.norm_eq_abs]

/-- Local Q-quadratic step error bound $|v_{f,g}(x) - x^*| \le C |x - x^*|^2$ around a simple
root $f(x^*) = 0$ ($f'(x^*) \ne 0$) for $C^2$ maps $f$ and differentiable $g$ with $g(0) = 0$. -/
theorem exists_quadratic_step_bound_steffensen {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ Metric.closedBall xStar r,
      |steffensenStep f g x - xStar| ≤ C * |x - xStar| ^ 2 := by
  obtain ⟨ρ, hρ, L_f, hL_f, L_f', hL_f', hf_ball, hlip_f, hlip_f', _⟩ :=
    exists_closedBall_contDiff_bounds hf
  obtain ⟨r_g, hr_g, L_g, hL_g, hlip_g⟩ := exists_lip_bound_at hg
  have h_pos : 0 < |deriv f xStar| := abs_pos.mpr hf'
  set r : ℝ := min (ρ / 2) (min (r_g / (L_f + 1))
    (min ((ρ / 2) / (L_g * L_f + 1)) ((|deriv f xStar| / 2) / (L_f' * (1 + L_g * L_f) + 1))))
  have hr : 0 < r := by positivity
  set C : ℝ := (2 / |deriv f xStar|) * (L_f' * (1 + L_g * L_f)); have hC : 0 ≤ C := by positivity
  have hlip_f'' := scalar_lip_deriv_of_fderiv hL_f' hlip_f'
  refine ⟨r, hr, C, hC, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have hx_rho : x ∈ Metric.closedBall xStar ρ := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hx.trans ((min_le_left _ _).trans (half_le_self hρ.le))
  have hxStar_rho : xStar ∈ Metric.closedBall xStar ρ := Metric.mem_closedBall_self hρ.le
  have hfx_bound : |f x| ≤ L_f * |x - xStar| := by
    simpa [hfx] using hlip_f xStar x hxStar_rho hx_rho
  obtain ⟨hgfx_bound, hgfx_rho⟩ := perturbation_norm_le_of_lip hr_g hL_g hL_f (by positivity)
    hg0 hlip_g hfx_bound (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hxp_rho : x + g (f x) ∈ Metric.closedBall xStar ρ := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    calc |x + g (f x) - xStar| = |(x - xStar) + g (f x)| := by ring_nf
      _ ≤ |x - xStar| + |g (f x)| := abs_add_le _ _
      _ ≤ ρ / 2 + ρ / 2 := add_le_add (hx.trans (min_le_left _ _)) hgfx_rho
      _ = ρ := add_halves ρ
  have hh_diff : |steffensenDerivEst f g x - deriv f xStar| ≤ |deriv f xStar| / 2 := by
    have hd := dslope_sub_dslope_le_of_lip_deriv (by linarith : ρ < 2 * ρ) hL_f'
      (hf_ball.of_le (by norm_num)) hlip_f'' hx_rho hxp_rho hxStar_rho hxStar_rho
    rw [← steffensenDerivEst_def, dslope_same] at hd
    have h1 : |x - xStar| ≤ (1 + L_g * L_f) * |x - xStar| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [mul_nonneg hL_g hL_f])
    have h2 : |x + g (f x) - xStar| ≤ (1 + L_g * L_f) * |x - xStar| := by
      calc |x + g (f x) - xStar| = |(x - xStar) + g (f x)| := by ring_nf
        _ ≤ |x - xStar| + |g (f x)| := abs_add_le _ _
        _ ≤ |x - xStar| + L_g * L_f * |x - xStar| := add_le_add le_rfl hgfx_bound
        _ = (1 + L_g * L_f) * |x - xStar| := by ring
    exact hd.trans ((mul_le_mul_of_nonneg_left (max_le h1 h2) hL_f').trans
      ((by ring_nf : L_f' * ((1 + L_g * L_f) * |x - xStar|) =
        L_f' * (1 + L_g * L_f) * |x - xStar|).symm ▸
        mul_div_add_one_le (mul_nonneg hL_f' (by positivity)) (by positivity)
          (hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hh_low : |deriv f xStar| / 2 ≤ |steffensenDerivEst f g x| := by
    have htri := abs_sub_abs_le_abs_sub (deriv f xStar) (steffensenDerivEst f g x)
    rw [abs_sub_comm] at htri; linarith
  have hh_ne : steffensenDerivEst f g x ≠ 0 := abs_pos.mp (by linarith)
  have hf_slope : f x = (x - xStar) * dslope f xStar x := by
    have hsub := sub_smul_dslope f xStar x; rw [hfx, sub_zero, smul_eq_mul] at hsub; exact hsub.symm
  have hslope_diff : |steffensenDerivEst f g x - dslope f xStar x| ≤
      L_f' * (1 + L_g * L_f) * |x - xStar| := by
    have hd := dslope_sub_dslope_le_of_lip_deriv (by linarith : ρ < 2 * ρ) hL_f'
      (hf_ball.of_le (by norm_num)) hlip_f'' hx_rho hxp_rho hxStar_rho hx_rho
    rw [← steffensenDerivEst_def, add_sub_cancel_left] at hd
    have h01 : 1 ≤ 1 + L_g * L_f := by linarith [mul_nonneg hL_g hL_f]
    have hmax : max |x - xStar| |g (f x)| ≤ (1 + L_g * L_f) * |x - xStar| :=
      max_le (le_mul_of_one_le_left (abs_nonneg _) h01)
        (hgfx_bound.trans (mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg hL_g hL_f]) (abs_nonneg _)))
    exact hd.trans ((mul_le_mul_of_nonneg_left hmax hL_f').trans_eq (by ring))
  have hstep_eq : steffensenStep f g x - xStar =
      (x - xStar) * (steffensenDerivEst f g x - dslope f xStar x) / steffensenDerivEst f g x := by
    rw [steffensenStep_def, hf_slope]; field_simp; ring
  rw [hstep_eq, abs_div, abs_mul]
  calc |x - xStar| * |steffensenDerivEst f g x - dslope f xStar x| / |steffensenDerivEst f g x|
      ≤ (|x - xStar| * (L_f' * (1 + L_g * L_f) * |x - xStar|)) / (|deriv f xStar| / 2) := by
        gcongr
    _ = C * |x - xStar| ^ 2 := by simp only [C]; ring

/-- Local Q-quadratic convergence of `PaperLib.NumericalAnalysis.steffensenIter` on a closed ball
around a simple root $f(x^*) = 0$ ($f'(x^*) \ne 0$). -/
theorem exists_quadratic_convergence_steffensenIter {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x₀ ∈ Metric.closedBall xStar r,
      (∀ n, steffensenIter f g x₀ n ∈ Metric.closedBall xStar r) ∧
      (∀ n, |steffensenIter f g x₀ (n + 1) - xStar| ≤
        C * |steffensenIter f g x₀ n - xStar| ^ 2) ∧
      Filter.Tendsto (steffensenIter f g x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨r₁, hr₁, C, hC, hbound⟩ :=
    exists_quadratic_step_bound_steffensen hf hg hfx hf' hg0
  have hbound' : ∀ x ∈ Metric.closedBall xStar r₁,
      ‖steffensenStep f g x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hbound x hx
  obtain ⟨r, hr, hconv⟩ := tendsto_of_quadratic_contraction hr₁ hC hbound'
  refine ⟨r, hr, C, hC, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hmem, hquad, htend⟩ := hconv x₀ hx₀
  have hiter_eq : steffensenIter f g x₀ = fun n ↦ (steffensenStep f g)^[n] x₀ :=
    funext (steffensenIter_def f g x₀)
  rw [hiter_eq]; exact ⟨hmem, fun n ↦ by simpa [Real.norm_eq_abs] using hquad n, htend⟩

private lemma isLittleO_sub_taylor_two_of_contDiffAt {v : ℝ → ℝ} {xStar : ℝ}
    (hv : ContDiffAt ℝ 2 v xStar) :
    (fun x ↦ v x - v xStar - deriv v xStar * (x - xStar) -
      (1 / 2 : ℝ) * deriv (deriv v) xStar * (x - xStar) ^ 2) =o[𝓝 xStar]
      fun x ↦ (x - xStar) ^ 2 := by
  set R : ℝ → ℝ := fun x ↦ v x - v xStar - deriv v xStar * (x - xStar) -
    (1 / 2 : ℝ) * deriv (deriv v) xStar * (x - xStar) ^ 2
  have hRxStar : R xStar = 0 := by simp [R]
  have hv_ev : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ v y :=
    (hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hv'_o : (fun y ↦ deriv v y - deriv v xStar - deriv (deriv v) xStar * (y - xStar))
      =o[𝓝 xStar] fun y ↦ y - xStar := by
    have h0 := hasDerivAt_iff_isLittleO.mp
      (differentiableAt_deriv_of_contDiffAt_two hv).hasDerivAt
    simpa [smul_eq_mul, mul_comm] using h0
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hv_ev.and (hv'_o.def hε))
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdiff_on : ∀ y ∈ Set.uIcc xStar x,
      HasDerivAt R (deriv v y - deriv v xStar - deriv (deriv v) xStar * (y - xStar)) y := by
    intro y hy
    have hvy := (hball (uIcc_subset_of_convex (convex_ball xStar δ)
      (Metric.mem_ball_self hδ) hx hy)).1.hasDerivAt
    have h1 := hvy.sub_const (v xStar)
    have h2 := ((hasDerivAt_id y).sub_const xStar).const_mul (deriv v xStar)
    have h3 := (((hasDerivAt_id y).sub_const xStar).pow 2).const_mul
      ((1 / 2 : ℝ) * deriv (deriv v) xStar)
    have hfn : ((fun x ↦ v x - v xStar) - fun y ↦ deriv v xStar * (id y - xStar)) -
        (fun y ↦ 1 / 2 * deriv (deriv v) xStar * ((fun x ↦ id x - xStar) ^ 2) y) = R := by
      ext z; simp only [R, Pi.sub_apply, Pi.pow_apply, id_eq]
    have hder : (deriv v y - deriv v xStar * 1 -
        1 / 2 * deriv (deriv v) xStar * (↑2 * (id y - xStar) ^ (2 - 1) * 1)) =
        deriv v y - deriv v xStar - deriv (deriv v) xStar * (y - xStar) := by
      simp only [id_eq]; ring
    exact hder ▸ hfn ▸ (h1.sub h2).sub h3
  have hcont_on : ContinuousOn R (Set.uIcc xStar x) :=
    fun y hy ↦ (hdiff_on y hy).continuousAt.continuousWithinAt
  have hmvt : ∃ c ∈ Set.uIcc xStar x,
      R x - R xStar = (x - xStar) *
        (deriv v c - deriv v xStar - deriv (deriv v) xStar * (c - xStar)) := by
    rcases le_total xStar x with hle | hle
    · rw [Set.uIcc_of_le hle]; rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨xStar, ⟨le_rfl, le_rfl⟩, by simp⟩
      · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope R _ hlt (Set.uIcc_of_le hle ▸ hcont_on)
          (fun y hy ↦ hdiff_on y (Set.uIcc_of_le hle ▸ Ioo_subset_Icc_self hy))
        refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq; linarith
    · rw [Set.uIcc_of_ge hle]; rcases hle.eq_or_lt with hlt_eq | hlt
      · subst hlt_eq; exact ⟨x, ⟨le_rfl, le_rfl⟩, by simp⟩
      · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope R _ hlt (Set.uIcc_of_ge hle ▸ hcont_on)
          (fun y hy ↦ hdiff_on y (Set.uIcc_of_ge hle ▸ Ioo_subset_Icc_self hy))
        refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hceq; linarith
  obtain ⟨c, hc_mem, hReq⟩ := hmvt
  have hc_bound := (hball (uIcc_subset_of_convex (convex_ball xStar δ)
    (Metric.mem_ball_self hδ) hx hc_mem)).2
  simp only [Real.norm_eq_abs] at hc_bound
  have hcx : |c - xStar| ≤ |x - xStar| := by
    rw [Set.mem_uIcc] at hc_mem; rcases hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
  rw [hRxStar, sub_zero] at hReq
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.norm_eq_abs, hReq, abs_mul]
  calc |x - xStar| * |deriv v c - deriv v xStar - deriv (deriv v) xStar * (c - xStar)|
      ≤ |x - xStar| * (ε * |c - xStar|) := mul_le_mul_of_nonneg_left hc_bound (abs_nonneg _)
    _ ≤ |x - xStar| * (ε * |x - xStar|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcx hε.le) (abs_nonneg _)
    _ = ε * |(x - xStar) ^ 2| := by rw [abs_pow]; ring

/-- Asymptotic quadratic error constant
$|x_{n+1} - x^*| / |x_n - x^*|^2 \to \frac{1}{2}|v''_{f,g}(x^*)|$ for convergent
`PaperLib.NumericalAnalysis.steffensenIter` sequences near a simple root of a $C^3$ function $f$
with $C^2$ perturbation $g$. -/
theorem tendsto_asymptotic_ratio_steffensenIter {f g : ℝ → ℝ} {xStar x₀ : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hg : ContDiffAt ℝ 2 g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0)
    (htend : Filter.Tendsto (steffensenIter f g x₀) Filter.atTop (nhds xStar))
    (hne : ∀ᶠ n in Filter.atTop, steffensenIter f g x₀ n ≠ xStar) :
    Filter.Tendsto
      (fun n ↦ |steffensenIter f g x₀ (n + 1) - xStar| /
        |steffensenIter f g x₀ n - xStar| ^ 2)
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * |deriv (deriv f) xStar / deriv f xStar *
        (1 + deriv g 0 * deriv f xStar)|)) := by
  set v := steffensenStep f g
  have hh_cd : ContDiffAt ℝ 2 (steffensenDerivEst f g) xStar :=
    contDiffAt_steffensenDerivEst_of_eq_zero hf (hfx ▸ hg) (by rw [hfx, hg0])
  have hh0 : steffensenDerivEst f g xStar ≠ 0 := by rwa [steffensenDerivEst_of_root hfx hg0]
  have hv_cd : ContDiffAt ℝ 2 v xStar := by
    have hfun : v = fun y ↦ y - f y / steffensenDerivEst f g y := by
      ext y; exact steffensenStep_def f g y
    rw [hfun]; exact contDiffAt_id.sub ((hf.of_le (by norm_num)).div hh_cd hh0)
  have ho_within :
      (fun x ↦ v x - v xStar - deriv v xStar * (x - xStar) -
        (1 / 2 : ℝ) * deriv (deriv v) xStar * (x - xStar) ^ 2) =o[𝓝[≠] xStar]
      fun x ↦ (x - xStar) ^ 2 :=
    (isLittleO_sub_taylor_two_of_contDiffAt hv_cd).mono nhdsWithin_le_nhds
  have hv0 : v xStar = xStar := steffensenStep_of_root hfx
  have hv1 : deriv v xStar = 0 := deriv_steffensenStep_at_root
    (hf.of_le (by norm_num)) (hg.differentiableAt (by norm_num)) hfx hf' hg0
  have hstep_lim : Tendsto (fun x ↦ |v x - xStar| / |x - xStar| ^ 2) (𝓝[≠] xStar)
      (nhds ((1 / 2 : ℝ) * |deriv (deriv f) xStar / deriv f xStar *
        (1 + deriv g 0 * deriv f xStar)|)) := by
    have hsub_lim : Tendsto
        (fun x ↦ (v x - xStar) / (x - xStar) ^ 2 - (1 / 2 : ℝ) * deriv (deriv v) xStar)
        (𝓝[≠] xStar) (nhds 0) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ xStar) hsq
        exact False.elim (hx (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))))] at ho_within
      refine ho_within.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ xStar)
      have hne0 : x - xStar ≠ 0 := sub_ne_zero.mpr hx
      rw [hv0, hv1]; field_simp; ring
    have hquot_lim : Tendsto (fun x ↦ (v x - xStar) / (x - xStar) ^ 2)
        (𝓝[≠] xStar) (nhds ((1 / 2 : ℝ) * deriv (deriv v) xStar)) := by
      simpa using hsub_lim.add_const ((1 / 2 : ℝ) * deriv (deriv v) xStar)
    convert hquot_lim.abs using 1
    · ext x; rw [abs_div, abs_pow]
    · simp only [v, secondDeriv_steffensenStep_at_root hf hg hfx hf' hg0, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (hstep_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
    hne)).congr' ?_
  filter_upwards with n
  change |steffensenStep f g (steffensenIter f g x₀ n) - xStar| /
    |steffensenIter f g x₀ n - xStar| ^ 2 = _
  rw [← steffensenIter_succ]

/-- Convergence of the ACOC estimator `PaperLib.NumericalAnalysis.acocOrder` to $2$ for
non-stationary convergent `PaperLib.NumericalAnalysis.steffensenIter` sequences near a
nondegenerate simple root. -/
theorem tendsto_acocOrder_steffensenIter {f g : ℝ → ℝ} {xStar x₀ : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hg : ContDiffAt ℝ 2 g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0)
    (hnondeg : deriv (deriv f) xStar * (1 + deriv g 0 * deriv f xStar) ≠ 0)
    (htend : Filter.Tendsto (steffensenIter f g x₀) Filter.atTop (nhds xStar))
    (hne : ∀ᶠ n in Filter.atTop, steffensenIter f g x₀ n ≠ xStar) :
    Filter.Tendsto (acocOrder (steffensenIter f g x₀)) Filter.atTop (nhds 2) := by
  have hC : 0 < (1 / 2 : ℝ) *
      |deriv (deriv f) xStar / deriv f xStar * (1 + deriv g 0 * deriv f xStar)| := by
    refine mul_pos (by norm_num) (abs_pos.mpr ?_)
    rw [div_mul_eq_mul_div, div_ne_zero_iff]; exact ⟨hnondeg, hf'⟩
  exact tendsto_acocOrder_two hC htend hne
    (tendsto_asymptotic_ratio_steffensenIter hf hg hfx hf' hg0 htend hne)

end LocalQuadraticConvergenceAndACOC

section MemoryAcceleratedSteffensen

/-- Local trajectory convergence and two-step silver-ratio error decay
$|x_{n+1} - x^*| \le C |x_n - x^*|^2 |x_{n-1} - x^*|$ ($n \ge 1$) for the memory-accelerated
Steffensen scheme `PaperLib.NumericalAnalysis.accelSteffensenIter` near a simple root when $g'(0) =
1$. -/
theorem exists_silverRatio_bound_accelSteffensenIter {f g : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g 0)
    (hfx : f xStar = 0) (hf' : deriv f xStar ≠ 0) (hg0 : g 0 = 0) (hg' : deriv g 0 = 1) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x₀ γ₀,
      |x₀ - xStar| ≤ r → |γ₀ - (-1 / deriv f xStar)| ≤ r →
      Filter.Tendsto (accelSteffensenIter f g x₀ γ₀) Filter.atTop (nhds xStar) ∧
      ∀ n ≥ 1, |accelSteffensenIter f g x₀ γ₀ (n + 1) - xStar| ≤
        C * |accelSteffensenIter f g x₀ γ₀ n - xStar| ^ 2 *
          |accelSteffensenIter f g x₀ γ₀ (n - 1) - xStar| := by
  obtain ⟨ρ₁, hρ₁, L₁, hL₁, L₂, hL₂, hf_ball, hlip_f, hlip_f', hquad_f⟩ :=
    exists_closedBall_contDiff_bounds hf
  obtain ⟨ρ₂, hρ₂, G₁, hG₁, G₂, hG₂, _, hlip_g, _, hquad_g⟩ :=
    exists_closedBall_contDiff_bounds hg
  have hf'_pos : 0 < |deriv f xStar| := abs_pos.mpr hf'
  set M : ℝ := 2 / |deriv f xStar| + 1; have hM_pos : 0 < M := by positivity
  set K_h : ℝ := L₂ * (1 + G₁ * M * L₁); have hK_h : 0 ≤ K_h := by positivity
  set C₀ : ℝ := (2 / |deriv f xStar|) * (K_h + L₂); have hC₀ : 0 ≤ C₀ := by positivity
  set C : ℝ := (2 / |deriv f xStar|) * L₂ *
    (2 * K_h / |deriv f xStar| + M * L₂ + G₂ * M ^ 2 * L₁ ^ 2)
  have hC : 0 ≤ C := by positivity
  set r : ℝ := min 1 (min (ρ₁ / 2) (min (ρ₂ / (M * L₁ + 1))
    (min ((ρ₁ / 2) / (G₁ * M * L₁ + 1))
      (min ((|deriv f xStar| / 2) / (K_h + 1)) (1 / (2 * (C₀ + 1)))))))
  have hr : 0 < r := by positivity
  have hC₀r : C₀ * r ≤ 1 / 2 := by
    have hr_c0 : r ≤ 1 / (2 * (C₀ + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    calc C₀ * r ≤ C₀ * (1 / (2 * (C₀ + 1))) := mul_le_mul_of_nonneg_left hr_c0 hC₀
      _ ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  have hlip_f'' := scalar_lip_deriv_of_fderiv hL₂ hlip_f'
  have hstep : ∀ x γ : ℝ, |x - xStar| ≤ r → |γ| ≤ M →
      let h := steffensenDerivEst f (unifiedSteffensenKernel g γ) x
      |h - deriv f xStar| ≤ K_h * |x - xStar| ∧ |deriv f xStar| / 2 ≤ |h| ∧ |-1 / h| ≤ M ∧
      |(x - f x / h) - xStar| ≤ C₀ * |x - xStar| ^ 2 ∧
      |(x - f x / h) - xStar| ≤ (1 / 2 : ℝ) * |x - xStar| ∧
      |(x - f x / h) - xStar| ≤ (2 / |deriv f xStar|) * L₂ * |x - xStar| *
        (|x - xStar| * |1 + γ * deriv f xStar| +
          (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x - xStar| ^ 2) := by
    intro x γ hx hγ; dsimp only
    set δ : ℝ := g (γ * f x); set h : ℝ := steffensenDerivEst f (unifiedSteffensenKernel g γ) x
    have hx_rho : x ∈ Metric.closedBall xStar ρ₁ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hx.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hρ₁.le)))
    have hxStar_rho : xStar ∈ Metric.closedBall xStar ρ₁ := Metric.mem_closedBall_self hρ₁.le
    have hfx_bound : |f x| ≤ L₁ * |x - xStar| := by
      simpa [hfx] using hlip_f xStar x hxStar_rho hx_rho
    have hγfx_abs : |γ * f x| ≤ M * L₁ * |x - xStar| :=
      (abs_mul γ (f x)).symm ▸ (mul_le_mul hγ hfx_bound (abs_nonneg _) hM_pos.le).trans_eq (by ring)
    have hlip_g0 : ∀ z ∈ Metric.closedBall 0 ρ₂, |g z - g 0| ≤ G₁ * |z - 0| := fun z hz ↦ by
      simpa [Real.norm_eq_abs] using hlip_g 0 z (Metric.mem_closedBall_self hρ₂.le) hz
    have hd1 : |x - xStar| ≤ ρ₂ / (M * L₁ + 1) :=
      hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd2 : |x - xStar| ≤ (ρ₁ / 2) / (G₁ * (M * L₁) + 1) := by
      rw [← mul_assoc]; exact hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨hδ_bound, hδ_rho⟩ := perturbation_norm_le_of_lip hρ₂ hG₁ (mul_nonneg hM_pos.le hL₁)
      (by positivity : 0 ≤ ρ₁ / 2) hg0 hlip_g0 hγfx_abs hd1 hd2
    have hxp_rho : x + δ ∈ Metric.closedBall xStar ρ₁ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      calc |x + δ - xStar| = |(x - xStar) + δ| := by ring_nf
        _ ≤ |x - xStar| + |δ| := abs_add_le _ _
        _ ≤ ρ₁ / 2 + ρ₁ / 2 := add_le_add (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
            hδ_rho
        _ = ρ₁ := add_halves ρ₁
    have hh_eq_dslope : h = dslope f x (x + δ) := by
      simp [h, δ, steffensenDerivEst_def, unifiedSteffensenKernel_apply]
    have hh_diff : |h - deriv f xStar| ≤ K_h * |x - xStar| := by
      have hd := dslope_sub_dslope_le_of_lip_deriv (by linarith : ρ₁ < 2 * ρ₁) hL₂
        (hf_ball.of_le (by norm_num)) hlip_f'' hx_rho hxp_rho hxStar_rho hxStar_rho
      rw [← hh_eq_dslope, dslope_same] at hd
      have h1 : |x - xStar| ≤ (1 + G₁ * M * L₁) * |x - xStar| :=
        le_mul_of_one_le_left (abs_nonneg _)
          (by linarith [mul_nonneg (mul_nonneg hG₁ hM_pos.le) hL₁])
      have h2 : |x + δ - xStar| ≤ (1 + G₁ * M * L₁) * |x - xStar| := by
        calc |x + δ - xStar| = |(x - xStar) + δ| := by ring_nf
          _ ≤ |x - xStar| + |δ| := abs_add_le _ _
          _ ≤ |x - xStar| + G₁ * (M * L₁) * |x - xStar| := add_le_add le_rfl hδ_bound
          _ = (1 + G₁ * M * L₁) * |x - xStar| := by ring
      exact hd.trans ((mul_le_mul_of_nonneg_left (max_le h1 h2) hL₂).trans_eq
        (by simp only [K_h]; ring))
    have hKh_r : K_h * |x - xStar| ≤ |deriv f xStar| / 2 :=
      mul_div_add_one_le hK_h (by positivity) (hx.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))
    have hh_low : |deriv f xStar| / 2 ≤ |h| := by
      have htri := abs_sub_abs_le_abs_sub (deriv f xStar) h; rw [abs_sub_comm] at htri; linarith
    have hh_ne : h ≠ 0 := abs_pos.mp (by linarith)
    have hγ1 : |-1 / h| ≤ M := by
      rw [abs_div, abs_neg, abs_one]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hh_low).trans_eq'
        (by ring) |>.trans (by simp only [M]; linarith)
    have hx1_eq : (x - f x / h) - xStar = ((x - xStar) * h - f x) / h := by field_simp; ring
    have hquad_f' : |f x - deriv f xStar * (x - xStar)| ≤ L₂ * |x - xStar| ^ 2 := by
      simpa [hfx, Real.norm_eq_abs, smul_eq_mul, mul_comm] using
        hquad_f xStar x hxStar_rho hx_rho
    have hx1_quad : |(x - f x / h) - xStar| ≤ C₀ * |x - xStar| ^ 2 := by
      rw [hx1_eq, abs_div]
      have hnum : |(x - xStar) * h - f x| ≤ (K_h + L₂) * |x - xStar| ^ 2 := by
        rw [(by ring : (x - xStar) * h - f x =
          (x - xStar) * (h - deriv f xStar) - (f x - deriv f xStar * (x - xStar)))]
        calc |(x - xStar) * (h - deriv f xStar) - (f x - deriv f xStar * (x - xStar))|
            ≤ |x - xStar| * |h - deriv f xStar| + |f x - deriv f xStar * (x - xStar)| :=
              (abs_sub _ _).trans_eq (by rw [abs_mul])
          _ ≤ |x - xStar| * (K_h * |x - xStar|) + L₂ * |x - xStar| ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hh_diff (abs_nonneg _)) hquad_f'
          _ = (K_h + L₂) * |x - xStar| ^ 2 := by ring
      calc |(x - xStar) * h - f x| / |h|
          ≤ ((K_h + L₂) * |x - xStar| ^ 2) / (|deriv f xStar| / 2) :=
            (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hh_low)
        _ = C₀ * |x - xStar| ^ 2 := by simp only [C₀]; ring
    have hx1_half : |(x - f x / h) - xStar| ≤ (1 / 2 : ℝ) * |x - xStar| :=
      hx1_quad.trans ((by ring_nf : C₀ * |x - xStar| ^ 2 = C₀ * |x - xStar| * |x - xStar|).symm ▸
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx hC₀).trans hC₀r) (abs_nonneg _))
    have hnum_refined : |(x - xStar) * h - f x| ≤ L₂ * |x - xStar| * |x - xStar + δ| := by
      have hf_slope : f x = (x - xStar) * dslope f x xStar := by
        have hsub := sub_smul_dslope f xStar x
        rw [hfx, sub_zero, smul_eq_mul, dslope_symm f xStar x] at hsub; exact hsub.symm
      have hd := dslope_sub_dslope_le_of_lip_deriv (by linarith : ρ₁ < 2 * ρ₁) hL₂
        (hf_ball.of_le (by norm_num)) hlip_f'' hx_rho hxp_rho hx_rho hxStar_rho
      rw [← hh_eq_dslope, sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hd
      rw [(by rw [hf_slope]; ring : (x - xStar) * h - f x = (x - xStar) * (h - dslope f x xStar)),
        abs_mul]
      exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (by ring_nf)
    have hδ_split : |x - xStar + δ| ≤ |x - xStar| * |1 + γ * deriv f xStar| +
        (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x - xStar| ^ 2 := by
      have hγfx_rho : γ * f x ∈ Metric.closedBall (0 : ℝ) ρ₂ := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hγfx_abs.trans (mul_div_add_one_le (mul_nonneg hM_pos.le hL₁) hρ₂.le hd1)
      have hquad_g' : |g (γ * f x) - γ * f x| ≤ G₂ * |γ * f x| ^ 2 := by
        simpa [hg0, hg', Real.norm_eq_abs, smul_eq_mul] using
          hquad_g 0 (γ * f x) (Metric.mem_closedBall_self hρ₂.le) hγfx_rho
      have hγfx_sq : |γ * f x| ^ 2 ≤ M ^ 2 * L₁ ^ 2 * |x - xStar| ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) hγfx_abs 2).trans_eq (by ring)
      rw [(by simp only [δ]; ring : x - xStar + δ =
        (x - xStar) * (1 + γ * deriv f xStar) + γ * (f x - deriv f xStar * (x - xStar)) +
          (g (γ * f x) - γ * f x))]
      calc |(x - xStar) * (1 + γ * deriv f xStar) + γ * (f x - deriv f xStar * (x - xStar)) +
            (g (γ * f x) - γ * f x)|
          ≤ |x - xStar| * |1 + γ * deriv f xStar| + |γ| * |f x - deriv f xStar * (x - xStar)| +
              |g (γ * f x) - γ * f x| := by
            have h1 := abs_add_le ((x - xStar) * (1 + γ * deriv f xStar) +
              γ * (f x - deriv f xStar * (x - xStar))) (g (γ * f x) - γ * f x)
            have h2 := abs_add_le ((x - xStar) * (1 + γ * deriv f xStar))
              (γ * (f x - deriv f xStar * (x - xStar)))
            rw [abs_mul, abs_mul] at h2; linarith
        _ ≤ |x - xStar| * |1 + γ * deriv f xStar| + M * (L₂ * |x - xStar| ^ 2) +
              G₂ * (M ^ 2 * L₁ ^ 2 * |x - xStar| ^ 2) :=
            add_le_add (add_le_add le_rfl (mul_le_mul hγ hquad_f' (abs_nonneg _) hM_pos.le))
              (hquad_g'.trans (mul_le_mul_of_nonneg_left hγfx_sq hG₂))
        _ = |x - xStar| * |1 + γ * deriv f xStar| +
              (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x - xStar| ^ 2 := by ring
    refine ⟨hh_diff, hh_low, hγ1, hx1_quad, hx1_half, ?_⟩
    rw [hx1_eq, abs_div]
    calc |(x - xStar) * h - f x| / |h|
        ≤ (L₂ * |x - xStar| * (|x - xStar| * |1 + γ * deriv f xStar| +
            (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x - xStar| ^ 2)) / (|deriv f xStar| / 2) := by
          gcongr; exact hnum_refined.trans (mul_le_mul_of_nonneg_left hδ_split (by positivity))
      _ = (2 / |deriv f xStar|) * L₂ * |x - xStar| *
            (|x - xStar| * |1 + γ * deriv f xStar| +
              (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x - xStar| ^ 2) := by ring
  refine ⟨r, hr, C, hC, fun x₀ γ₀ hx₀ hγ₀ ↦ ?_⟩
  have hγ₀M : |γ₀| ≤ M := by
    have hr0 : r ≤ 1 := min_le_left _ _
    have htri := abs_sub_abs_le_abs_sub γ₀ (-1 / deriv f xStar)
    have hinv : |-1 / deriv f xStar| = 1 / |deriv f xStar| := by rw [abs_div, abs_neg, abs_one]
    have h12 : 1 / |deriv f xStar| ≤ 2 / |deriv f xStar| := by gcongr; norm_num
    have hM_def : M = 2 / |deriv f xStar| + 1 := rfl; linarith [hM_def]
  have hinv : ∀ n, |accelSteffensenIter f g x₀ γ₀ n - xStar| ≤ (1 / 2 : ℝ) ^ n * r ∧
      |accelSteffensenGamma f g x₀ γ₀ n| ≤ M := by
    intro n; induction n with
    | zero => simpa using ⟨hx₀, hγ₀M⟩
    | succ n ih =>
      rw [accelSteffensenIter_succ, accelSteffensenGamma_succ]
      have hxn : |accelSteffensenIter f g x₀ γ₀ n - xStar| ≤ r :=
        ih.1.trans (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num)))
      obtain ⟨_, _, hγ1, _, hx1_half, _⟩ := hstep _ _ hxn ih.2
      exact ⟨hx1_half.trans
        ((mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans_eq (by ring)), hγ1⟩
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const r)
    simpa [Real.norm_eq_abs] using (hinv n).1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [Nat.add_sub_cancel]
    set x_m := accelSteffensenIter f g x₀ γ₀ m; set γ_m := accelSteffensenGamma f g x₀ γ₀ m
    set x_m1 := accelSteffensenIter f g x₀ γ₀ (m + 1)
    set γ_m1 := accelSteffensenGamma f g x₀ γ₀ (m + 1)
    have hxm_r : |x_m - xStar| ≤ r :=
      (hinv m).1.trans (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have hxm1_r : |x_m1 - xStar| ≤ r :=
      (hinv (m + 1)).1.trans (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num)))
    obtain ⟨hhm_diff, hhm_low, _, hxm1_quad, _, _⟩ := hstep x_m γ_m hxm_r (hinv m).2
    have hxm1_eq : x_m1 =
        x_m - f x_m / steffensenDerivEst f (unifiedSteffensenKernel g γ_m) x_m :=
      accelSteffensenIter_succ f g x₀ γ₀ m
    have hγm1_eq : γ_m1 = -1 / steffensenDerivEst f (unifiedSteffensenKernel g γ_m) x_m :=
      accelSteffensenGamma_succ f g x₀ γ₀ m
    set h_m := steffensenDerivEst f (unifiedSteffensenKernel g γ_m) x_m
    have hhm_ne : h_m ≠ 0 := abs_pos.mp (by linarith)
    have h1γ : |1 + γ_m1 * deriv f xStar| ≤ (2 * K_h / |deriv f xStar|) * |x_m - xStar| := by
      have hid : 1 + γ_m1 * deriv f xStar = (h_m - deriv f xStar) / h_m := by
        rw [hγm1_eq]; field_simp; ring
      rw [hid, abs_div]
      calc |h_m - deriv f xStar| / |h_m|
          ≤ (K_h * |x_m - xStar|) / (|deriv f xStar| / 2) := by gcongr
        _ = (2 * K_h / |deriv f xStar|) * |x_m - xStar| := by ring
    have hxm1_sq : |x_m1 - xStar| ^ 2 ≤ |x_m1 - xStar| * |x_m - xStar| := by
      have hq : |x_m1 - xStar| ≤ C₀ * |x_m - xStar| ^ 2 := by simpa [hxm1_eq] using hxm1_quad
      calc |x_m1 - xStar| ^ 2 = |x_m1 - xStar| * |x_m1 - xStar| := by ring
        _ ≤ |x_m1 - xStar| * (C₀ * |x_m - xStar| ^ 2) := by gcongr
        _ = (C₀ * |x_m - xStar|) * |x_m1 - xStar| * |x_m - xStar| := by ring
        _ ≤ (C₀ * r) * |x_m1 - xStar| * |x_m - xStar| := by gcongr
        _ ≤ 1 * |x_m1 - xStar| * |x_m - xStar| := by gcongr; linarith
        _ = |x_m1 - xStar| * |x_m - xStar| := by ring
    obtain ⟨_, _, _, _, _, hxm2_ref⟩ := hstep x_m1 γ_m1 hxm1_r (hinv (m + 1)).2
    rw [accelSteffensenIter_succ f g x₀ γ₀ (m + 1)]
    calc |(x_m1 - f x_m1 / steffensenDerivEst f (unifiedSteffensenKernel g γ_m1) x_m1) - xStar|
        ≤ (2 / |deriv f xStar|) * L₂ * |x_m1 - xStar| *
            (|x_m1 - xStar| * |1 + γ_m1 * deriv f xStar| +
              (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * |x_m1 - xStar| ^ 2) := hxm2_ref
      _ ≤ (2 / |deriv f xStar|) * L₂ * |x_m1 - xStar| *
            (|x_m1 - xStar| * ((2 * K_h / |deriv f xStar|) * |x_m - xStar|) +
              (M * L₂ + G₂ * M ^ 2 * L₁ ^ 2) * (|x_m1 - xStar| * |x_m - xStar|)) := by gcongr
      _ = C * |x_m1 - xStar| ^ 2 * |x_m - xStar| := by simp only [C]; ring

end MemoryAcceleratedSteffensen

section Examples

/-- Worked example: for $f(x) = x^2 - 2$ and the classical Steffensen perturbation
$g = \mathrm{id}$ at $x^* = \sqrt{2}$, the second derivative of
`PaperLib.NumericalAnalysis.steffensenStep` is $2 + \sqrt{2} / 2$. -/
theorem steffensenStep_sq_sub_two_secondDeriv :
    deriv (deriv (steffensenStep (fun x : ℝ ↦ x ^ 2 - 2) id)) (Real.sqrt 2) =
      2 + Real.sqrt 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - 2
  have hf : ContDiffAt ℝ 3 f (Real.sqrt 2) := by
    have hcd : ContDiff ℝ 3 f := by change ContDiff ℝ 3 (fun x : ℝ ↦ x ^ 2 - 2); fun_prop
    exact hcd.contDiffAt
  have hg : ContDiffAt ℝ 2 (id : ℝ → ℝ) 0 := contDiff_id.contDiffAt
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hfx : f (Real.sqrt 2) = 0 := by simp [f, hsq]
  have hdf : deriv f = fun x : ℝ ↦ 2 * x := by ext x; simp [f]
  have hddf : deriv (deriv f) (Real.sqrt 2) = 2 := by rw [hdf]; simp
  have hf' : deriv f (Real.sqrt 2) = 2 * Real.sqrt 2 := by rw [hdf]
  have hne0 : deriv f (Real.sqrt 2) ≠ 0 := by rw [hf']; positivity
  have hg' : deriv (id : ℝ → ℝ) 0 = 1 := congr_fun deriv_id'' 0
  rw [secondDeriv_steffensenStep_at_root hf hg hfx hne0 rfl, hddf, hf', hg']
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp
  nlinarith [hsq]

end Examples

end PaperLib.NumericalAnalysis
