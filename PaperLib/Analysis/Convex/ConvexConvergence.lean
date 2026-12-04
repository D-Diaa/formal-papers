module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Locally Uniform Convergence of One-Dimensional Convex Functions and Derivatives

One-dimensional Rockafellar convex convergence theorems and automatic $C^1$ regularity of
differentiable convex functions on open subsets of `ℝ`, built on `TauCeti.convexOn_of_tendsto`
(pointwise limits preserve convexity) and `Mathlib.Analysis.Convex`:

1. **Secant Lipschitz bound on compact subintervals**: For `u` convex on `s ⊆ ℝ` and
   `a' < a ≤ b < b'` with `a', b' ∈ s`, the secant slopes of `u` on `[a, b]` are sandwiched by
   exterior slopes at `(a', a)` and `(b, b')`, yielding an explicit uniform Lipschitz constant on
   `[a, b]` (`Convex.abs_sub_le_of_convexOn_Icc`).
2. **Locally uniform convergence (1D Rockafellar function convergence)**: Pointwise convergence of
   eventually convex functions on an open set `s ⊆ ℝ` upgrades automatically to locally uniform
   convergence on `s` (`Convex.tendstoLocallyUniformlyOn_of_convexOn`), uniform convergence on
   every compact `K ⊆ s` (`Convex.tendstoUniformlyOn_of_convexOn`), and global locally uniform
   convergence on `ℝ` (`Convex.tendstoLocallyUniformly_of_convexOn_univ`).
3. **Automatic $C^1$ regularity**: Every convex function differentiable on an open set `s ⊆ ℝ`
   has a continuous derivative on `s` (`Convex.continuousOn_deriv_of_convexOn`), hence is `C^1` on
   `s` (`Convex.contDiffOn_one_of_convexOn`), with global specialization
   `Convex.continuous_deriv_of_convexOn_univ`.
4. **Convergence of derivatives (1D Rockafellar derivative convergence)**: Pointwise convergence of
   eventually convex functions implies pointwise convergence of derivatives at every
   differentiability point (`Convex.tendsto_deriv_of_convexOn`), and upgrades to locally uniform
   convergence on open sets (`Convex.tendstoLocallyUniformlyOn_deriv_of_convexOn`), uniform
   convergence on compact subsets (`Convex.tendstoUniformlyOn_deriv_of_convexOn`), and global
   locally uniform convergence on `ℝ`
   (`Convex.tendstoLocallyUniformly_deriv_of_convexOn_univ`).
5. **Non-vacuity and sharpness witnesses**: Quadratic perturbations `x ↦ x ^ 2 + x / (n + 1)`
   converge locally uniformly together with their derivatives to `x ↦ x ^ 2`
   (`Convex.convexConvergence_quadratic_witness`), while smooth convex approximations
   `x ↦ √(x ^ 2 + 1 / (n + 1))` converge locally uniformly to `|·|` yet their derivatives fail
   to converge uniformly on `[-1, 1]` because `|·|` is not differentiable at `0`
   (`Convex.not_tendstoUniformlyOn_deriv_abs_smoothing_witness`).

## Main declarations

* Secant Lipschitz bound: `Convex.abs_sub_le_of_convexOn_Icc`
* Function convergence: `Convex.tendstoLocallyUniformlyOn_of_convexOn`,
  `Convex.tendstoUniformlyOn_of_convexOn`, `Convex.tendstoLocallyUniformly_of_convexOn_univ`
* Automatic $C^1$ regularity: `Convex.continuousOn_deriv_of_convexOn`,
  `Convex.contDiffOn_one_of_convexOn`, `Convex.continuous_deriv_of_convexOn_univ`
* Derivative convergence: `Convex.tendsto_deriv_of_convexOn`,
  `Convex.tendstoLocallyUniformlyOn_deriv_of_convexOn`,
  `Convex.tendstoUniformlyOn_deriv_of_convexOn`,
  `Convex.tendstoLocallyUniformly_deriv_of_convexOn_univ`
* Witnesses: `Convex.convexConvergence_quadratic_witness`,
  `Convex.not_tendstoUniformlyOn_deriv_abs_smoothing_witness`
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### Secant Lipschitz bound and locally uniform convergence -/

section FunctionConvergence

/-- Explicit Lipschitz bound for a convex function on a compact subinterval `[a, b] ⊆ s` buffered
by exterior points `a' < a` and `b < b'` in `s`: every pair `x, y ∈ [a, b]` satisfies
`|u y - u x| ≤ max |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)| * |y - x|`. -/
theorem abs_sub_le_of_convexOn_Icc {s : Set ℝ} {u : ℝ → ℝ} {a' a b b' : ℝ}
    (hu : ConvexOn ℝ s u) (ha' : a' ∈ s) (hb' : b' ∈ s)
    (ha'a : a' < a) (hab : a ≤ b) (hbb' : b < b')
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |u y - u x| ≤
      max |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)| * |y - x| := by
  have hsub : Icc a' b' ⊆ s := hu.1.ordConnected.out ha' hb'
  have ha : a ∈ s := hsub ⟨ha'a.le, hab.trans hbb'.le⟩
  have hb : b ∈ s := hsub ⟨ha'a.le.trans hab, hbb'.le⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (u y), abs_sub_comm y]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hx_s : x ∈ s := hsub ⟨ha'a.le.trans hx.1, hx.2.trans hbb'.le⟩
  have hy_s : y ∈ s := hsub ⟨ha'a.le.trans hy.1, hy.2.trans hbb'.le⟩
  have hlow : (u a - u a') / (a - a') ≤ (u y - u x) / (y - x) := by
    have h1 : (u a - u a') / (a - a') ≤ (u x - u a') / (x - a') :=
      hu.secant_mono ha' ha hx_s ha'a.ne' (ha'a.trans_le hx.1).ne' hx.1
    have h2 : (u x - u a') / (x - a') ≤ (u y - u x) / (y - x) :=
      hu.slope_mono_adjacent ha' hy_s (ha'a.trans_le hx.1) hlt
    exact h1.trans h2
  have hhigh : (u y - u x) / (y - x) ≤ (u b' - u b) / (b' - b) := by
    have h1 : (u y - u x) / (y - x) ≤ (u b' - u y) / (b' - y) :=
      hu.slope_mono_adjacent hx_s hb' hlt (hy.2.trans_lt hbb')
    have h2 : (u y - u b') / (y - b') ≤ (u b - u b') / (b - b') :=
      hu.secant_mono hb' hy_s hb (hy.2.trans_lt hbb').ne hbb'.ne hy.2
    have h2' : (u b' - u y) / (b' - y) ≤ (u b' - u b) / (b' - b) := by
      have hy_eq : (u b' - u y) / (b' - y) = (u y - u b') / (y - b') := by
        rw [← neg_div_neg_eq]; ring
      have hb_eq : (u b' - u b) / (b' - b) = (u b - u b') / (b - b') := by
        rw [← neg_div_neg_eq]; ring
      rwa [hy_eq, hb_eq]
    exact h1.trans h2'
  have hslope_abs :
      |(u y - u x) / (y - x)| ≤ max |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlow)
    · exact hhigh.trans ((le_abs_self _).trans (le_max_right _ _))
  have hpos : 0 < y - x := sub_pos.mpr hlt
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hslope_abs
  simpa only [abs_of_pos hpos] using hslope_abs

/-- Pointwise convergence of eventually convex functions on an open set `s ⊆ ℝ` is uniform on
every compact subinterval `[a, b] ⊆ s`. -/
private lemma tendstoUniformlyOn_Icc_of_convexOn {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hs : IsOpen s) (hab : a ≤ b) (hsub : Icc a b ⊆ s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    TendstoUniformlyOn f g l (Icc a b) := by
  rcases l.eq_or_neBot with rfl | _
  · simp [TendstoUniformlyOn]
  have hg : ConvexOn ℝ s g := TauCeti.convexOn_of_tendsto hf hfg
  have ha : a ∈ s := hsub (left_mem_Icc.mpr hab)
  have hb : b ∈ s := hsub (right_mem_Icc.mpr hab)
  obtain ⟨a', ha'a, ha'⟩ : ∃ a', a' < a ∧ a' ∈ s := Eventually.exists_lt (hs.mem_nhds ha)
  obtain ⟨b', hbb', hb'⟩ : ∃ b', b < b' ∧ b' ∈ s := Eventually.exists_gt (hs.mem_nhds hb)
  set sL : ℝ := (g a - g a') / (a - a')
  set sR : ℝ := (g b' - g b) / (b' - b)
  set L : ℝ := max |sL| |sR| + 1
  have hL_pos : 0 < L := by
    have h0 : 0 ≤ max |sL| |sR| := le_trans (abs_nonneg sL) (le_max_left _ _)
    linarith
  have hg_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g y - g x| ≤ L * |y - x| := by
    intro x hx y hy
    have h1 := abs_sub_le_of_convexOn_Icc hg ha' hb' ha'a hab hbb' hx hy
    have h2 : max |sL| |sR| ≤ L := le_add_of_nonneg_right zero_le_one
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have htendL : Tendsto (fun n ↦ |(f n a - f n a') / (a - a')|) l (𝓝 |sL|) :=
    (((hfg a ha).sub (hfg a' ha')).div_const (a - a')).abs
  have htendR : Tendsto (fun n ↦ |(f n b' - f n b) / (b' - b)|) l (𝓝 |sR|) :=
    (((hfg b' hb').sub (hfg b hb)).div_const (b' - b)).abs
  have hevL : ∀ᶠ n in l, |(f n a - f n a') / (a - a')| < L :=
    htendL.eventually (gt_mem_nhds (by linarith [le_max_left |sL| |sR|]))
  have hevR : ∀ᶠ n in l, |(f n b' - f n b) / (b' - b)| < L :=
    htendR.eventually (gt_mem_nhds (by linarith [le_max_right |sL| |sR|]))
  have hf_lip : ∀ᶠ n in l, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f n y - f n x| ≤ L * |y - x| := by
    filter_upwards [hf, hevL, hevR] with n hn hLn hRn x hx y hy
    have h1 := abs_sub_le_of_convexOn_Icc hn ha' hb' ha'a hab hbb' hx hy
    have h2 : max |(f n a - f n a') / (a - a')| |(f n b' - f n b) / (b' - b)| ≤ L :=
      max_le hLn.le hRn.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ : ℝ := ε / (3 * L)
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun c (_ : c ∈ Icc a b) ↦ Metric.isOpen_ball (x := c) (ε := δ))
    (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self hδ))
  have hpts : ∀ᶠ n in l, ∀ c ∈ t, dist (g c) (f n c) < ε / 3 := by
    have hfin : ∀ᶠ n in l, ∀ c ∈ ht_fin.toFinset, dist (g c) (f n c) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c hc
      have hc_s : c ∈ s := hsub (ht_sub (ht_fin.mem_toFinset.mp hc))
      filter_upwards [Metric.tendsto_nhds.mp (hfg c hc_s) (ε / 3) (by positivity)] with n hn
      rwa [dist_comm]
    filter_upwards [hfin] with n hn c hc
    exact hn c (ht_fin.mem_toFinset.mpr hc)
  filter_upwards [hf_lip, hpts] with n hlip hpt x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hc_Icc : c ∈ Icc a b := ht_sub hct
  have hdist_xc : |x - c| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hxc
  have h1 : dist (g x) (g c) ≤ L * |x - c| := by
    simpa only [Real.dist_eq] using hg_lip c hc_Icc x hx
  have h2 : dist (f n c) (f n x) ≤ L * |x - c| := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hlip c hc_Icc x hx
  have hLδ : L * |x - c| < ε / 3 := by
    have hmul : L * |x - c| < L * δ := mul_lt_mul_of_pos_left hdist_xc hL_pos
    have hcalc : L * δ = ε / 3 := by
      simp only [δ]
      field_simp [hL_pos.ne']
    linarith
  have htri1 := dist_triangle (g x) (g c) (f n c)
  have htri2 := dist_triangle (g x) (f n c) (f n x)
  linarith [hpt c hct]

/-- **1D Rockafellar function convergence (locally uniform form).** If a filter family of functions
on an open set `s ⊆ ℝ` is eventually convex on `s` and converges pointwise on `s` to `g`, then the
convergence is locally uniform on `s`. -/
theorem tendstoLocallyUniformlyOn_of_convexOn {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hs : IsOpen s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g l s := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  have hδ : 0 < r / 2 := half_pos hr
  have hsub : Icc (x - r / 2) (x + r / 2) ⊆ s := by
    intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨Icc (x - r / 2) (x + r / 2),
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  exact tendstoUniformlyOn_Icc_of_convexOn hs (by linarith) hsub hf hfg

/-- **1D Rockafellar function convergence (compact-subset form).** Under pointwise convergence of
eventually convex functions on an open set `s ⊆ ℝ`, convergence is uniform on every compact
subset `K ⊆ s`. -/
theorem tendstoUniformlyOn_of_convexOn {ι : Type*} {l : Filter ι} {s K : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    TendstoUniformlyOn f g l K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
    (tendstoLocallyUniformlyOn_of_convexOn hs hf hfg) K hKs hK

/-- **1D Rockafellar function convergence (global form).** Pointwise convergence on `ℝ` of
eventually globally convex functions is locally uniform on `ℝ`. -/
theorem tendstoLocallyUniformly_of_convexOn_univ {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in l, ConvexOn ℝ Set.univ (f n))
    (hfg : ∀ x, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) :
    TendstoLocallyUniformly f g l :=
  tendstoLocallyUniformlyOn_univ.mp
    (tendstoLocallyUniformlyOn_of_convexOn isOpen_univ hf fun x _ ↦ hfg x)

end FunctionConvergence

/-! ### Automatic $C^1$ regularity of differentiable convex functions -/

section AutomaticC1

/-- At a differentiability point `x` in an open set `s ⊆ ℝ`, for any `ε > 0` there is `r > 0`
such that `Metric.ball x r ⊆ s`, `x ± r ∈ s`, and both symmetric secants lie within `ε` of
`deriv g x`. -/
private lemma exists_secant_bounds_of_differentiableAt {s : Set ℝ} {g : ℝ → ℝ} {x ε : ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hg : DifferentiableAt ℝ g x) (hε : 0 < ε) :
    ∃ r > 0, Metric.ball x r ⊆ s ∧ x + r ∈ s ∧ x - r ∈ s ∧
      slope g x (x + r) < deriv g x + ε ∧ deriv g x - ε < slope g (x - r) x := by
  have hslope : Tendsto (slope g x) (𝓝[≠] x) (𝓝 (deriv g x)) :=
    hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have hnear : ∀ᶠ t in 𝓝[≠] x, |slope g x t - deriv g x| < ε := by
    filter_upwards [Metric.tendsto_nhds.mp hslope ε hε] with t ht
    simpa only [Real.dist_eq] using ht
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp hs x hx
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := hnear
  let r : ℝ := min r₀ r₁ / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hr₁)
  have hr_lt_r0 : r < r₀ := by
    have hle : min r₀ r₁ ≤ r₀ := min_le_left r₀ r₁
    dsimp only [r]
    linarith
  have hr_lt_r1 : r < r₁ := by
    have hle : min r₀ r₁ ≤ r₁ := min_le_right r₀ r₁
    dsimp only [r]
    linarith
  refine ⟨r, hr, (Metric.ball_subset_ball hr_lt_r0.le).trans hr₀_ball, ?_, ?_, ?_, ?_⟩
  · refine hr₀_ball ?_
    rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
  · refine hr₀_ball ?_
    rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
  · have hlt : dist (x + r) x < r₁ := by
      rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    linarith [(abs_lt.mp (hr₁_bound hlt (by linarith : x + r ≠ x))).2]
  · have hlt : dist (x - r) x < r₁ := by
      rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    rw [slope_comm]
    linarith [(abs_lt.mp (hr₁_bound hlt (by linarith : x - r ≠ x))).1]

/-- Every differentiable convex function on an open set `s ⊆ ℝ` has a continuous derivative on
`s`. -/
theorem continuousOn_deriv_of_convexOn {s : Set ℝ} {g : ℝ → ℝ}
    (hs : IsOpen s) (hg : ConvexOn ℝ s g) (hdiff : DifferentiableOn ℝ g s) :
    ContinuousOn (deriv g) s := by
  have hdiff_at : ∀ z ∈ s, DifferentiableAt ℝ g z :=
    fun z hz ↦ (hdiff z hz).differentiableAt (hs.mem_nhds hz)
  have hmono : MonotoneOn (deriv g) s := hg.monotoneOn_deriv hdiff_at
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hr_ball, hxr, hxl, hxr_slope, hxl_slope⟩ :=
    exists_secant_bounds_of_differentiableAt hs hx (hdiff_at x hx) (half_pos hε)
  have hgx_cont : ContinuousAt g x := (hdiff_at x hx).continuousAt
  have hcontR : ContinuousAt (fun y ↦ (g (x + r) - g y) / (x + r - y)) x :=
    (continuousAt_const.sub hgx_cont).div (continuousAt_const.sub continuousAt_id)
      (by linarith)
  have hcontL : ContinuousAt (fun y ↦ (g y - g (x - r)) / (y - (x - r))) x :=
    (hgx_cont.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (by linarith)
  have hvalR : (g (x + r) - g x) / (x + r - x) < deriv g x + ε := by
    have heq : (g (x + r) - g x) / (x + r - x) = slope g x (x + r) := by
      rw [slope_def_field]
    linarith
  have hvalL : deriv g x - ε < (g x - g (x - r)) / (x - (x - r)) := by
    have heq : (g x - g (x - r)) / (x - (x - r)) = slope g (x - r) x := by
      rw [slope_def_field]
    linarith
  obtain ⟨δ₁, hδ₁, hR⟩ := Metric.eventually_nhds_iff.mp
    (hcontR.tendsto.eventually (gt_mem_nhds hvalR))
  obtain ⟨δ₂, hδ₂, hL⟩ := Metric.eventually_nhds_iff.mp
    (hcontL.tendsto.eventually (lt_mem_nhds hvalL))
  refine ⟨min (min r δ₁) δ₂, lt_min (lt_min hr hδ₁) hδ₂, fun y hy ↦ ?_⟩
  have hy_r_dist : dist y x < r := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy_r : |y - x| < r := by simpa only [Real.dist_eq] using hy_r_dist
  have hy_s : y ∈ s := hr_ball hy_r_dist
  have hy_d1 : dist y x < δ₁ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy_d2 : dist y x < δ₂ := hy.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  rcases le_total x y with hxy | hyx
  · have h1 : deriv g x ≤ deriv g y := hmono hx hy_s hxy
    have h2 : deriv g y ≤ slope g y (x + r) :=
      hg.deriv_le_slope hy_s hxr (by linarith [(abs_lt.mp hy_r).2]) (hdiff_at y hy_s)
    have h3 : slope g y (x + r) < deriv g x + ε := by
      simpa only [slope_def_field] using hR hy_d1
    constructor <;> linarith
  · have h1 : deriv g y ≤ deriv g x := hmono hy_s hx hyx
    have h2 : slope g (x - r) y ≤ deriv g y :=
      hg.slope_le_deriv hxl hy_s (by linarith [(abs_lt.mp hy_r).1]) (hdiff_at y hy_s)
    have h3 : deriv g x - ε < slope g (x - r) y := by
      simpa only [slope_def_field] using hL hy_d2
    constructor <;> linarith

/-- Every differentiable convex function on an open set `s ⊆ ℝ` is continuously differentiable
(`ContDiffOn ℝ 1 g s`). -/
theorem contDiffOn_one_of_convexOn {s : Set ℝ} {g : ℝ → ℝ}
    (hs : IsOpen s) (hg : ConvexOn ℝ s g) (hdiff : DifferentiableOn ℝ g s) :
    ContDiffOn ℝ 1 g s := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨hdiff, ?_, contDiffOn_zero.mpr (continuousOn_deriv_of_convexOn hs hg hdiff)⟩
  intro h0
  exact absurd h0 (by simp)

/-- Global specialization of automatic $C^1$ regularity: a convex function differentiable on `ℝ`
has a continuous derivative on `ℝ`. -/
theorem continuous_deriv_of_convexOn_univ {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g) :
    Continuous (deriv g) :=
  continuousOn_univ.mp (continuousOn_deriv_of_convexOn isOpen_univ hg hdiff.differentiableOn)

end AutomaticC1

/-! ### Convergence of derivatives (1D Rockafellar derivative convergence) -/

section DerivativeConvergence

/-- **1D Rockafellar derivative convergence (pointwise form).** If eventually convex functions
`f n` on an open set `s ⊆ ℝ` converge pointwise on `s` to `g`, `f n` is eventually differentiable
at `x ∈ s`, and `g` is differentiable at `x`, then `deriv (f n) x → deriv g x`. -/
theorem tendsto_deriv_of_convexOn {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ y ∈ s, Tendsto (fun n ↦ f n y) l (𝓝 (g y)))
    (hf_diff : ∀ᶠ n in l, DifferentiableAt ℝ (f n) x)
    (hg_diff : DifferentiableAt ℝ g x) :
    Tendsto (fun n ↦ deriv (f n) x) l (𝓝 (deriv g x)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, _, hxr, hxl, hxr_slope, hxl_slope⟩ :=
    exists_secant_bounds_of_differentiableAt hs hx hg_diff (half_pos hε)
  have htendR : Tendsto (fun n ↦ slope (f n) x (x + δ)) l (𝓝 (slope g x (x + δ))) := by
    simpa only [slope_def_field] using ((hfg (x + δ) hxr).sub (hfg x hx)).div_const (x + δ - x)
  have htendL : Tendsto (fun n ↦ slope (f n) (x - δ) x) l (𝓝 (slope g (x - δ) x)) := by
    simpa only [slope_def_field] using ((hfg x hx).sub (hfg (x - δ) hxl)).div_const (x - (x - δ))
  have hevR : ∀ᶠ n in l, slope (f n) x (x + δ) < deriv g x + ε :=
    htendR.eventually (gt_mem_nhds (by linarith))
  have hevL : ∀ᶠ n in l, deriv g x - ε < slope (f n) (x - δ) x :=
    htendL.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hf, hf_diff, hevL, hevR] with n hn hdn hLn hRn
  have hupper : deriv (f n) x ≤ slope (f n) x (x + δ) :=
    hn.deriv_le_slope hx hxr (by linarith) hdn
  have hlower : slope (f n) (x - δ) x ≤ deriv (f n) x :=
    hn.slope_le_deriv hxl hx (by linarith) hdn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Pólya's theorem on a compact interval: pointwise convergence of eventually monotone functions
to a continuous limit on `[a, b]` is uniform on `[a, b]`. -/
private lemma tendstoUniformlyOn_Icc_of_monotoneOn {ι : Type*} {l : Filter ι} {a b : ℝ}
    {u : ι → ℝ → ℝ} {v : ℝ → ℝ} (hab : a ≤ b)
    (hu : ∀ᶠ n in l, MonotoneOn (u n) (Icc a b))
    (hv_cont : ContinuousOn v (Icc a b)) (hv_mono : MonotoneOn v (Icc a b))
    (huv : ∀ x ∈ Icc a b, Tendsto (fun n ↦ u n x) l (𝓝 (v x))) :
    TendstoUniformlyOn u v l (Icc a b) := by
  rcases l.eq_or_neBot with rfl | _
  · simp [TendstoUniformlyOn]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hlt
  · filter_upwards [Metric.tendsto_nhds.mp (huv a (left_mem_Icc.mpr le_rfl)) ε hε] with n hn x hx
    have hxa : x = a := le_antisymm hx.2 hx.1
    rw [hxa, dist_comm]
    exact hn
  have hunif : UniformContinuousOn v (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hv_cont
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  set M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_lt : (b - a) / (M : ℝ) < δ := by
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hm' : (b - a) / δ < (M : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    exact (div_lt_iff₀ hM_pos).mpr (by
      have := (div_lt_iff₀ hδ).mp hm'
      linarith)
  set t : Fin (M + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (M : ℝ))
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc a b := by
    intro k
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hstep_nn : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
    refine ⟨by simp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val], ?_⟩
    simp only [t]
    have hmul : (k : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le hstep_nn
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
    linarith
  have hgrid_tend : ∀ᶠ n in l, ∀ k : Fin (M + 1), |u n (t k) - v (t k)| < ε / 2 := by
    rw [eventually_all]
    intro k
    filter_upwards [Metric.tendsto_nhds.mp (huv (t k) (ht_mem k)) (ε / 2) (half_pos hε)] with n hn
    simpa only [Real.dist_eq] using hn
  filter_upwards [hu, hgrid_tend] with n hmono_n hpt x hx
  have hex : ∃ j : Fin M, t j.castSucc ≤ x ∧ x ≤ t j.succ := by
    rcases hx.2.eq_or_lt with rfl | hxb
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
      · exact (ht_mem ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).2
      · simp only [t, Fin.val_succ, M]
        have hM_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hM_ne]
        ring_nf
        exact le_rfl
    · set s_val : ℝ := (x - a) * (M : ℝ) / (b - a)
      have hs_nn : 0 ≤ s_val := by
        have h1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have h2 : 0 < b - a := sub_pos.mpr hlt
        positivity
      have hs_lt : s_val < (M : ℝ) := by
        have hba : 0 < b - a := sub_pos.mpr hlt
        rw [div_lt_iff₀ hba]
        have hxa : x - a < b - a := sub_lt_sub_right hxb a
        nlinarith
      set k : ℕ := ⌊s_val⌋₊
      have hk_lt : k < M := (Nat.floor_lt hs_nn).mpr hs_lt
      have hk_le : (k : ℝ) ≤ s_val := Nat.floor_le hs_nn
      have hs_lt_succ : s_val < (k : ℝ) + 1 := Nat.lt_floor_add_one s_val
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · simp only [t, Fin.val_castSucc]
        have hba : 0 < b - a := sub_pos.mpr hlt
        have h1 : (k : ℝ) * ((b - a) / (M : ℝ)) ≤ s_val * ((b - a) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have h2 : s_val * ((b - a) / (M : ℝ)) = x - a := by
          simp only [s_val]
          field_simp [hba.ne', hM_pos.ne']
        linarith
      · simp only [t, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have hba : 0 < b - a := sub_pos.mpr hlt
        have h1 : s_val * ((b - a) / (M : ℝ)) ≤ ((k : ℝ) + 1) * ((b - a) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_lt_succ.le (by positivity)
        have h2 : s_val * ((b - a) / (M : ℝ)) = x - a := by
          simp only [s_val]
          field_simp [hba.ne', hM_pos.ne']
        linarith
  obtain ⟨j, hj1, hj2⟩ := hex
  have hstep_dist : dist (t j.succ) (t j.castSucc) < δ := by
    rw [Real.dist_eq]
    have hdiff : t j.succ - t j.castSucc = (b - a) / (M : ℝ) := by
      simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, abs_of_pos (div_pos (sub_pos.mpr hlt) hM_pos)]
    exact hstep_lt
  have hv_gap : |v (t j.succ) - v (t j.castSucc)| < ε / 2 := by
    simpa only [Real.dist_eq] using
      hδ_bound (t j.succ) (ht_mem j.succ) (t j.castSucc) (ht_mem j.castSucc) hstep_dist
  have hu_low : u n (t j.castSucc) ≤ u n x := hmono_n (ht_mem j.castSucc) hx hj1
  have hu_high : u n x ≤ u n (t j.succ) := hmono_n hx (ht_mem j.succ) hj2
  have hv_low : v (t j.castSucc) ≤ v x := hv_mono (ht_mem j.castSucc) hx hj1
  have hv_high : v x ≤ v (t j.succ) := hv_mono hx (ht_mem j.succ) hj2
  have hpt1 := abs_lt.mp (hpt j.castSucc)
  have hpt2 := abs_lt.mp (hpt j.succ)
  have hgap := abs_lt.mp hv_gap
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **1D Rockafellar derivative convergence (locally uniform form).** If eventually convex,
eventually differentiable functions `f n` on an open set `s ⊆ ℝ` converge pointwise on `s` to a
differentiable function `g`, then `deriv (f n) → deriv g` locally uniformly on `s`. -/
theorem tendstoLocallyUniformlyOn_deriv_of_convexOn {ι : Type*} {l : Filter ι} {s : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hs : IsOpen s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) l (𝓝 (g x)))
    (hf_diff : ∀ᶠ n in l, DifferentiableOn ℝ (f n) s)
    (hg_diff : DifferentiableOn ℝ g s) :
    TendstoLocallyUniformlyOn (fun n ↦ deriv (f n)) (deriv g) l s := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ _ _ ↦ ⟨s, self_mem_nhdsWithin, by simp⟩
  have hg : ConvexOn ℝ s g := TauCeti.convexOn_of_tendsto hf hfg
  have hg_cont : ContinuousOn (deriv g) s := continuousOn_deriv_of_convexOn hs hg hg_diff
  have hg_mono : MonotoneOn (deriv g) s :=
    hg.monotoneOn_deriv fun y hy ↦ (hg_diff y hy).differentiableAt (hs.mem_nhds hy)
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  have hδ : 0 < r / 2 := half_pos hr
  have hsub : Icc (x - r / 2) (x + r / 2) ⊆ s := by
    intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨Icc (x - r / 2) (x + r / 2),
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  refine tendstoUniformlyOn_Icc_of_monotoneOn (by linarith) ?_ (hg_cont.mono hsub)
    (hg_mono.mono hsub) fun y hy ↦ ?_
  · filter_upwards [hf, hf_diff] with n hn hdn
    exact (hn.monotoneOn_deriv fun z hz ↦ (hdn z hz).differentiableAt (hs.mem_nhds hz)).mono hsub
  · have hy_s : y ∈ s := hsub hy
    refine tendsto_deriv_of_convexOn hs hy_s hf hfg ?_
      ((hg_diff y hy_s).differentiableAt (hs.mem_nhds hy_s))
    filter_upwards [hf_diff] with n hdn
    exact (hdn y hy_s).differentiableAt (hs.mem_nhds hy_s)

/-- **1D Rockafellar derivative convergence (compact-subset form).** Under the hypotheses of
`Convex.tendstoLocallyUniformlyOn_deriv_of_convexOn`, the derivatives converge uniformly on every
compact subset `K ⊆ s`. -/
theorem tendstoUniformlyOn_deriv_of_convexOn {ι : Type*} {l : Filter ι} {s K : Set ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hf : ∀ᶠ n in l, ConvexOn ℝ s (f n))
    (hfg : ∀ x ∈ s, Tendsto (fun n ↦ f n x) l (𝓝 (g x)))
    (hf_diff : ∀ᶠ n in l, DifferentiableOn ℝ (f n) s)
    (hg_diff : DifferentiableOn ℝ g s) :
    TendstoUniformlyOn (fun n ↦ deriv (f n)) (deriv g) l K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).mp
    (tendstoLocallyUniformlyOn_deriv_of_convexOn hs hf hfg hf_diff hg_diff) K hKs hK

/-- **1D Rockafellar derivative convergence (global form).** If eventually convex, eventually
differentiable functions on `ℝ` converge pointwise to a differentiable function `g`, then
`deriv (f n) → deriv g` locally uniformly on `ℝ`. -/
theorem tendstoLocallyUniformly_deriv_of_convexOn_univ {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in l, ConvexOn ℝ Set.univ (f n))
    (hfg : ∀ x, Tendsto (fun n ↦ f n x) l (𝓝 (g x)))
    (hf_diff : ∀ᶠ n in l, Differentiable ℝ (f n))
    (hg_diff : Differentiable ℝ g) :
    TendstoLocallyUniformly (fun n ↦ deriv (f n)) (deriv g) l :=
  tendstoLocallyUniformlyOn_univ.mp <|
    tendstoLocallyUniformlyOn_deriv_of_convexOn isOpen_univ hf (fun x _ ↦ hfg x)
      (hf_diff.mono fun _ h ↦ h.differentiableOn) hg_diff.differentiableOn

end DerivativeConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `ℝ`: the quadratic perturbations `f n x = x ^ 2 + x / (n + 1)`
are globally convex and differentiable, converge locally uniformly to `g x = x ^ 2`, and their
derivatives converge locally uniformly to the continuous derivative `deriv g`. -/
theorem convexConvergence_quadratic_witness :
    let f : ℕ → ℝ → ℝ := fun n x ↦ x ^ 2 + x / ((n : ℝ) + 1)
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    (∀ n, ConvexOn ℝ Set.univ (f n)) ∧ (∀ n, Differentiable ℝ (f n)) ∧
      Differentiable ℝ g ∧ Continuous (deriv g) ∧
      TendstoLocallyUniformly f g atTop ∧
      TendstoLocallyUniformly (fun n ↦ deriv (f n)) (deriv g) atTop := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ x ^ 2 + x / ((n : ℝ) + 1)
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hf_hasDeriv (n : ℕ) (x : ℝ) : HasDerivAt (f n) (2 * x + 1 / ((n : ℝ) + 1)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ t / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) x :=
      (hasDerivAt_id x).div_const ((n : ℝ) + 1)
    exact h1.add h2
  have hf_diff (n : ℕ) : Differentiable ℝ (f n) := fun x ↦ (hf_hasDeriv n x).differentiableAt
  have hf_conv (n : ℕ) : ConvexOn ℝ Set.univ (f n) := by
    refine Monotone.convexOn_univ_of_deriv (hf_diff n) fun x y hxy ↦ ?_
    rw [(hf_hasDeriv n x).deriv, (hf_hasDeriv n y).deriv]
    linarith
  have hg_diff : Differentiable ℝ g := fun x ↦ (hasDerivAt_pow 2 x).differentiableAt
  have hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x
    have h0 : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [f, g, add_zero] using tendsto_const_nhds.add h0
  have hg_conv : ConvexOn ℝ Set.univ g :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall hf_conv) fun x _ ↦ hpt x
  exact ⟨hf_conv, hf_diff, hg_diff, continuous_deriv_of_convexOn_univ hg_conv hg_diff,
    tendstoLocallyUniformly_of_convexOn_univ (Eventually.of_forall hf_conv) hpt,
    tendstoLocallyUniformly_deriv_of_convexOn_univ (Eventually.of_forall hf_conv) hpt
      (Eventually.of_forall hf_diff) hg_diff⟩

/-- Sharpness counterexample: the smooth globally convex approximations
`f n x = √(x ^ 2 + 1 / (n + 1))` converge locally uniformly on `ℝ` to `g x = |x|`, yet `g` is not
differentiable at `0` and `deriv (f n)` fails to converge uniformly on `[-1, 1]` to any function
(its pointwise limit is `0` at `0`, `1` on `(0, ∞)`, and `-1` on `(-∞, 0)`). -/
theorem not_tendstoUniformlyOn_deriv_abs_smoothing_witness :
    let f : ℕ → ℝ → ℝ := fun n x ↦ Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))
    let g : ℝ → ℝ := fun x ↦ |x|
    (∀ n, ContDiff ℝ ⊤ (f n)) ∧ (∀ n, ConvexOn ℝ Set.univ (f n)) ∧
      TendstoLocallyUniformly f g atTop ∧ ¬ DifferentiableAt ℝ g 0 ∧
      (∀ n, deriv (f n) 0 = 0) ∧
      (∀ x > 0, Tendsto (fun n ↦ deriv (f n) x) atTop (𝓝 1)) ∧
      (∀ x < 0, Tendsto (fun n ↦ deriv (f n) x) atTop (𝓝 (-1))) ∧
      ¬ ∃ h : ℝ → ℝ, TendstoUniformlyOn (fun n ↦ deriv (f n)) h atTop (Icc (-1) 1) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))
  let g : ℝ → ℝ := fun x ↦ |x|
  have hpos (n : ℕ) (x : ℝ) : 0 < x ^ 2 + 1 / ((n : ℝ) + 1) := by positivity
  have hf_smooth (n : ℕ) : ContDiff ℝ ⊤ (f n) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦ (hpos n x).ne'
  have hf_hasDeriv (n : ℕ) (x : ℝ) :
      HasDerivAt (f n) (x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1))) x := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1 / ((n : ℝ) + 1)) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (1 / ((n : ℝ) + 1))
    refine (hinner.sqrt (hpos n x).ne').congr_deriv ?_
    have hsq : Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hpos n x)).ne'
    field_simp [hsq]
  have hf_deriv (n : ℕ) (x : ℝ) :
      deriv (f n) x = x / Real.sqrt (x ^ 2 + 1 / ((n : ℝ) + 1)) :=
    (hf_hasDeriv n x).deriv
  have hf_conv (n : ℕ) : ConvexOn ℝ Set.univ (f n) := by
    refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hf_hasDeriv n x).differentiableAt) ?_
    intro x y hxy
    rw [hf_deriv n x, hf_deriv n y]
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    have hx_pos : 0 < Real.sqrt (x ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hy_pos : 0 < Real.sqrt (y ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hx_pos hy_pos]
    rcases le_or_gt 0 x with hx0 | hx0
    · have hy0 : 0 ≤ y := hx0.trans hxy
      have hsq : (x * Real.sqrt (y ^ 2 + c)) ^ 2 ≤ (y * Real.sqrt (x ^ 2 + c)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_le_sq.mpr (show |x| ≤ |y| by rwa [abs_of_nonneg hx0, abs_of_nonneg hy0])]
      exact le_of_sq_le_sq hsq (mul_nonneg hy0 hx_pos.le)
    · rcases le_or_gt 0 y with hy0 | hy0
      · exact (mul_nonpos_of_nonpos_of_nonneg hx0.le hy_pos.le).trans
          (mul_nonneg hy0 hx_pos.le)
      · have hsq : ((-y) * Real.sqrt (x ^ 2 + c)) ^ 2 ≤ ((-x) * Real.sqrt (y ^ 2 + c)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hxy_abs : |y| ≤ |x| := by
            rw [abs_of_neg hx0, abs_of_neg hy0]; linarith
          nlinarith [sq_le_sq.mpr hxy_abs]
        have hle := le_of_sq_le_sq hsq (mul_nonneg (by linarith) hy_pos.le)
        linarith
  have hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun n : ℕ ↦ x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add h0
    simpa only [Function.comp_def, f, g, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto _).comp hsum
  have hloc : TendstoLocallyUniformly f g atTop :=
    tendstoLocallyUniformly_of_convexOn_univ (Eventually.of_forall hf_conv) hpt
  have hd0 : ∀ n, deriv (f n) 0 = 0 := fun n ↦ by simp [hf_deriv]
  have hd_pos : ∀ x > 0, Tendsto (fun n ↦ deriv (f n) x) atTop (𝓝 1) := by
    intro x hx
    have hlim : Tendsto (fun n ↦ x / f n x) atTop (𝓝 (x / |x|)) :=
      tendsto_const_nhds.div (hpt x) (abs_pos.mpr hx.ne').ne'
    simpa only [f, hf_deriv, abs_of_pos hx, div_self hx.ne'] using hlim
  have hd_neg : ∀ x < 0, Tendsto (fun n ↦ deriv (f n) x) atTop (𝓝 (-1)) := by
    intro x hx
    have hlim : Tendsto (fun n ↦ x / f n x) atTop (𝓝 (x / |x|)) :=
      tendsto_const_nhds.div (hpt x) (abs_pos.mpr hx.ne).ne'
    simpa only [f, hf_deriv, abs_of_neg hx, div_neg, div_self hx.ne] using hlim
  have hnot_unif :
      ¬ ∃ h : ℝ → ℝ, TendstoUniformlyOn (fun n ↦ deriv (f n)) h atTop (Icc (-1) 1) := by
    rintro ⟨h, hh⟩
    have hcont : ContinuousOn h (Icc (-1) 1) := hh.continuousOn <|
      (Eventually.of_forall fun n ↦
        ((hf_smooth n).contDiffOn.continuousOn_deriv_of_isOpen isOpen_univ (by simp)).mono
          (subset_univ _)).frequently
    have hh0 : h 0 = 0 := by
      have h0_mem : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
      have h1 : Tendsto (fun n ↦ deriv (f n) 0) atTop (𝓝 (h 0)) := hh.tendsto_at h0_mem
      have h2 : Tendsto (fun n ↦ deriv (f n) 0) atTop (𝓝 0) := by
        simpa only [hd0] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    have hh_pos : ∀ x ∈ Ioc (0 : ℝ) 1, h x = 1 := by
      intro x hx
      have hx_mem : x ∈ Icc (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
      exact tendsto_nhds_unique (hh.tendsto_at hx_mem) (hd_pos x hx.1)
    have hlim1 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      exact (hh_pos x hx).symm
    have hlim0 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0_mem : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
      have hca : ContinuousWithinAt h (Icc (-1) 1) 0 := hcont 0 h0_mem
      have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (-1) 1] 0 :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
          fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
      simpa only [hh0] using hca.tendsto.mono_left hsub_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
    norm_num at h01
  exact ⟨hf_smooth, hf_conv, hloc, not_differentiableAt_abs_zero, hd0, hd_pos, hd_neg, hnot_unif⟩

end Witnesses

end Convex
