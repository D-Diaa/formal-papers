module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.Coarea.Integral

/-!
# Stable Solutions of Semilinear Elliptic Equations

Foundational definitions and analytic tools for classical and weak stable solutions of the
semilinear elliptic equation `-Δ u = f(u)` on open domains `Ω ⊆ ℝⁿ = EuclideanSpace ℝ (Fin n)` with
locally Lipschitz nonlinearity `f : ℝ → ℝ`.

## Main declarations

- **Lower Dini derivative**: `lowerDeriv`, `lowerDeriv_def`, `lowerDeriv_const`,
  `lowerDeriv_eq_deriv`, `lowerDeriv_const_mul`, `lowerDeriv_nonneg_of_monotone`,
  `lowerDeriv_mono_of_convex`, `sub_le_lowerDeriv_mul_of_convex`,
  `abs_lowerDeriv_le_of_lipschitzOnWith`, `locallyBounded_lowerDeriv_of_locallyLipschitz`,
  `measurable_lowerDeriv_of_locallyLipschitz`.
- **Classical and weak stable solutions**: `IsClassicalStableSolution`,
  `isClassicalStableSolution_iff`, `IsWeakStableSolution`, `isWeakStableSolution_iff`,
  `IsClassicalStableSolution.mono`, `IsClassicalStableSolution.comp_add_smul`,
  `IsClassicalStableSolution.comp_add_smul_two`,
  `IsClassicalStableSolution.stability_of_lipschitz_hasCompactSupport`,
  `IsClassicalStableSolution.stability_of_contDiff_hasCompactSupport`.
- **Stampacchia null-set and difference-quotient lemmas**: `ae_fderiv_eq_zero_of_mem_null`,
  `ae_tendsto_comp_div_eq_lowerDeriv_mul`.
- **Non-vacuity and non-tautology witnesses**: `isClassicalStableSolution_const_one`,
  `isClassicalStableSolution_neg_norm_sq`, `not_isClassicalStableSolution_norm_sq`,
  `exists_not_isClassicalStableSolution_linear`, `isWeakStableSolution_const`,
  `exists_not_isWeakStableSolution_const`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient NNReal Topology

/-! ### Lower Dini Derivative -/

section LowerDeriv

/-- The lower Dini derivative of `f : ℝ → ℝ` at `t : ℝ`, defined as the `liminf` of difference
quotients `(f (t + h) - f t) / h` as `h → 0`, `h ≠ 0`. -/
def lowerDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Filter.liminf (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[≠] 0)

/-- Unfolding lemma for `lowerDeriv`. -/
theorem lowerDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    lowerDeriv f t = Filter.liminf (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[≠] 0) :=
  rfl

/-- The lower Dini derivative of a constant function is zero. -/
@[simp]
theorem lowerDeriv_const (c t : ℝ) : lowerDeriv (fun _ ↦ c) t = 0 := by
  simp [lowerDeriv]

/-- At a point of differentiability, the lower Dini derivative agrees with `deriv`. -/
theorem lowerDeriv_eq_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    lowerDeriv f t = deriv f t := by
  have hlim : Tendsto (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[≠] 0) (𝓝 (deriv f t)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ by simpa⟩
      simpa only [add_zero] using
        ((continuous_const_add t).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine (h1.comp h2).congr fun h ↦ ?_
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  exact hlim.liminf_eq

/-- Scaling a function by a nonnegative constant `c` scales `lowerDeriv` by `c`. -/
theorem lowerDeriv_const_mul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (t : ℝ) :
    lowerDeriv (fun s ↦ c * f s) t = c * lowerDeriv f t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [lowerDeriv]
  · simp only [lowerDeriv, Filter.liminf_eq]
    set S : Set ℝ := {b : ℝ | ∀ᶠ h in 𝓝[≠] (0 : ℝ), b ≤ (f (t + h) - f t) / h}
    have hset : {a : ℝ | ∀ᶠ h in 𝓝[≠] (0 : ℝ), a ≤ (c * f (t + h) - c * f t) / h} =
        (fun b ↦ c * b) '' S := by
      ext a
      simp only [mem_ofPred_eq, Set.mem_image, S]
      constructor
      · intro ha
        refine ⟨a / c, ha.mono fun h hh ↦ ?_, mul_div_cancel₀ a hc_pos.ne'⟩
        rw [div_le_iff₀ hc_pos]
        exact hh.trans_eq (by ring)
      · rintro ⟨b, hb, rfl⟩
        exact hb.mono fun h hh ↦ (mul_le_mul_of_nonneg_left hh hc_pos.le).trans_eq (by ring)
    rw [hset]
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    by_cases hbdd : BddAbove S
    · exact ((OrderIso.mulLeft₀ c hc_pos).map_csSup' hS hbdd).symm
    · have hnot : ¬ BddAbove ((fun b ↦ c * b) '' S) := by
        rintro ⟨M, hM⟩
        exact hbdd ⟨M / c, fun b hb ↦ (le_div_iff₀ hc_pos).2
          (mul_comm c b ▸ hM (mem_image_of_mem _ hb))⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot, mul_zero]

/-- A monotone function has nonnegative lower Dini derivative everywhere. -/
theorem lowerDeriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    0 ≤ lowerDeriv f t := by
  have hnonneg : ∀ᶠ h : ℝ in 𝓝[≠] 0, (0 : ℝ) ≤ (f (t + h) - f t) / h :=
    eventually_nhdsWithin_of_forall fun h hh ↦ by
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · exact div_nonneg_of_nonpos (sub_nonpos.2 (hf (by linarith))) hneg.le
      · exact div_nonneg (sub_nonneg.2 (hf (by linarith))) hpos.le
  by_cases hcob : (𝓝[≠] (0 : ℝ)).IsCoboundedUnder (· ≥ ·) (fun h ↦ (f (t + h) - f t) / h)
  · exact le_liminf_of_le hcob hnonneg
  · simp only [lowerDeriv, Filter.liminf_eq]
    rw [Real.sSup_of_not_bddAbove (by rwa [Filter.IsCoboundedUnder, Filter.IsCobounded] at hcob)]

private theorem slope_sub_add_eq {f : ℝ → ℝ} {t h : ℝ} (hne : h ≠ 0) :
    (f t - f (t + h)) / (t - (t + h)) = (f (t + h) - f t) / h := by
  field_simp [hne]; ring

private theorem isBoundedUnder_ge_slope_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (t : ℝ) :
    (𝓝[≠] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun h ↦ (f (t + h) - f t) / h) := by
  refine ⟨(f t - f (t - 1)) / 1, eventually_nhdsWithin_iff.2
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      fun h hh hne ↦ ?_)⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h2 := hf.secant_mono_aux3 (mem_univ (t - 1)) (mem_univ t) (y := t + h)
      (by linarith [hh.1]) (by linarith)
    rw [sub_sub_cancel, div_one, slope_sub_add_eq hneg.ne] at h2
    simpa using h2
  · have h1 := hf.slope_mono_adjacent (mem_univ (t - 1)) (mem_univ (t + h)) (y := t)
      (by linarith) (by linarith)
    rwa [sub_sub_cancel, add_sub_cancel_left] at h1

private theorem isCoboundedUnder_ge_slope_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (t : ℝ) :
    (𝓝[≠] (0 : ℝ)).IsCoboundedUnder (· ≥ ·) (fun h ↦ (f (t + h) - f t) / h) := by
  refine ⟨(f (t + 1) - f t) / 1, fun a ha ↦ ?_⟩
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, a ≤ (f (t + h) - f t) / h :=
    nhdsWithin_mono (0 : ℝ) (fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.1 hx).ne') ha
  have hub : ∀ᶠ h : ℝ in 𝓝[>] 0, (f (t + h) - f t) / h ≤ (f (t + 1) - f t) / 1 := by
    refine eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) fun h hh (hpos : h ∈ Ioi 0) ↦ ?_)
    simpa only [add_sub_cancel_left] using hf.secant_mono_aux2 (mem_univ t) (mem_univ (t + 1))
      (y := t + h) (by linarith [mem_Ioi.1 hpos]) (by linarith [hh.2])
  obtain ⟨_, h1, h2⟩ := (hle.and hub).exists
  exact h1.trans h2

private theorem slope_le_lowerDeriv_of_lt_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (hab : a < b) :
    (f b - f a) / (b - a) ≤ lowerDeriv f b := by
  refine le_liminf_of_le (isCoboundedUnder_ge_slope_of_convex hf b) (eventually_nhdsWithin_iff.2
    (Filter.eventually_of_mem (Ioo_mem_nhds (sub_neg.2 hab) zero_lt_one) fun h hh hne ↦ ?_))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h1 := hf.secant_mono_aux3 (mem_univ a) (mem_univ b) (y := b + h)
      (by linarith [hh.1]) (by linarith)
    rwa [slope_sub_add_eq hneg.ne] at h1
  · simpa only [add_sub_cancel_left] using
      hf.slope_mono_adjacent (mem_univ a) (mem_univ (b + h)) (y := b) hab (by linarith)

private theorem lowerDeriv_le_slope_of_lt_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (hab : a < b) :
    lowerDeriv f a ≤ (f b - f a) / (b - a) := by
  refine liminf_le_of_frequently_le (Filter.Frequently.filter_mono (Eventually.frequently
    (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) fun h _ (hneg : h ∈ Iio 0) ↦ ?_)))
    (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Iio (0 : ℝ)) ↦ (mem_Iio.1 hx).ne))
    (isBoundedUnder_ge_slope_of_convex hf a)
  have h1 := hf.slope_mono_adjacent (mem_univ (a + h)) (mem_univ b) (y := a)
    (by linarith [mem_Iio.1 hneg]) hab
  rwa [slope_sub_add_eq (mem_Iio.1 hneg).ne] at h1

/-- The lower Dini derivative of a convex function on `ℝ` is monotone. -/
theorem lowerDeriv_mono_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Monotone (lowerDeriv f) := fun _ _ hab ↦
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (lowerDeriv_le_slope_of_lt_of_convex hf hlt).trans (slope_le_lowerDeriv_of_lt_of_convex hf hlt)

/-- Secant-slope lower-Dini inequality for convex functions on `ℝ`:
`f b - f a ≤ lowerDeriv f b * (b - a)` whenever `a ≤ b`. -/
theorem sub_le_lowerDeriv_mul_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {a b : ℝ} (hab : a ≤ b) :
    f b - f a ≤ lowerDeriv f b * (b - a) :=
  hab.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hlt ↦
    (div_le_iff₀ (sub_pos.2 hlt)).1 (slope_le_lowerDeriv_of_lt_of_convex hf hlt)

/-- If `f` is `L`-Lipschitz on a neighborhood of `t`, then `|lowerDeriv f t| ≤ L`. -/
theorem abs_lowerDeriv_le_of_lipschitzOnWith {f : ℝ → ℝ} {L : ℝ≥0} {s : Set ℝ} {t : ℝ}
    (hf : LipschitzOnWith L f s) (hs : s ∈ 𝓝 t) :
    |lowerDeriv f t| ≤ L := by
  have hmem : (fun h : ℝ ↦ t + h) ⁻¹' s ∈ 𝓝 (0 : ℝ) :=
    (continuous_const_add t).continuousAt.preimage_mem_nhds
      (by simpa only [zero_add, add_zero] using hs)
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, |(f (t + h) - f t) / h| ≤ (L : ℝ) :=
    eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem hmem fun h hh hne ↦ by
      have hdist := hf.dist_le_mul (t + h) hh t (mem_of_mem_nhds hs)
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hdist
      rw [abs_div, div_le_iff₀ (abs_pos.2 hne)]; exact hdist)
  have hle : ∀ᶠ h : ℝ in 𝓝[≠] 0, (f (t + h) - f t) / h ≤ (L : ℝ) :=
    hbound.mono fun _ hh ↦ (abs_le.1 hh).2
  have hge : ∀ᶠ h : ℝ in 𝓝[≠] 0, -(L : ℝ) ≤ (f (t + h) - f t) / h :=
    hbound.mono fun _ hh ↦ (abs_le.1 hh).1
  have hb_le : (𝓝[≠] (0 : ℝ)).IsBoundedUnder (· ≤ ·) (fun h ↦ (f (t + h) - f t) / h) := ⟨L, hle⟩
  refine abs_le.2 ⟨le_liminf_of_le hb_le.isCoboundedUnder_ge hge,
    liminf_le_of_le ⟨-L, hge⟩ fun b hb ↦ let ⟨_, h1, h2⟩ := (hb.and hle).exists; h1.trans h2⟩

/-- The lower Dini derivative of a locally Lipschitz function is bounded on compact sets. -/
theorem locallyBounded_lowerDeriv_of_locallyLipschitz {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ t ∈ K, |lowerDeriv f t| ≤ M := by
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.cthickening : IsCompact (cthickening (1 : ℝ) K))
  exact ⟨L, fun t ht ↦ abs_lowerDeriv_le_of_lipschitzOnWith hL (Filter.mem_of_superset
    (ball_mem_nhds t zero_lt_one)
    (fun y hy ↦ mem_cthickening_of_dist_le y t 1 K ht (mem_ball.1 hy).le))⟩

/-- A locally Lipschitz function on `ℝ` has measurable lower Dini derivative, proved via a
countable rational `iSup`/`iInf` representation of the `liminf` of continuous difference
quotients. -/
theorem measurable_lowerDeriv_of_locallyLipschitz {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    Measurable (lowerDeriv f) := by
  let s : ℕ → Set ℝ := fun k ↦ ball (0 : ℝ) (1 / ((k : ℝ) + 1)) \ {0}
  have hs_open : ∀ k, IsOpen (s k) := fun k ↦ isOpen_ball.sdiff isClosed_singleton
  have hs_ne : ∀ k, Nonempty {r : ℚ // (r : ℝ) ∈ s k} := fun k ↦
    ⟨⟨1 / ((k : ℚ) + 2), mem_ball_zero_iff.2 (by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; push_cast
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)),
      by simp only [mem_singleton_iff]; positivity⟩⟩
  have hrep : ∀ t : ℝ, lowerDeriv f t =
      ⨆ k : ℕ, ⨅ r : {r : ℚ // (r : ℝ) ∈ s k}, (f (t + r) - f t) / r := fun t ↦ by
    let q : ℝ → ℝ := fun h ↦ (f (t + h) - f t) / h
    obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall t 1)
    have hq_bound : ∀ k, ∀ h ∈ s k, -(L : ℝ) ≤ q h ∧ q h ≤ L := fun k h hh ↦ by
      have hh1 : |h| ≤ 1 := by
        have := mem_ball_zero_iff.1 hh.1; rw [Real.norm_eq_abs] at this
        exact this.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
      have hdist := hL.dist_le_mul (t + h) (by simpa [dist_eq_norm, Real.norm_eq_abs] using hh1) t
        (mem_closedBall_self zero_le_one)
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hdist
      exact abs_le.1 (by rw [abs_div, div_le_iff₀ (abs_pos.2 hh.2)]; exact hdist)
    have hq_cont : ContinuousOn q {0}ᶜ :=
      ((hf.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).continuousOn.div continuousOn_id fun _ hx ↦ hx
    let I : ℕ → ℝ := fun k ↦ ⨅ r : {r : ℚ // (r : ℝ) ∈ s k}, q r
    have hI_bdd : ∀ k, BddBelow (range fun r : {r : ℚ // (r : ℝ) ∈ s k} ↦ q r) := fun k ↦
      ⟨-L, by rintro _ ⟨r, rfl⟩; exact (hq_bound k r r.2).1⟩
    have hI_le : ∀ k, I k ≤ L := fun k ↦ by
      obtain ⟨r₀⟩ := hs_ne k; exact (ciInf_le (hI_bdd k) r₀).trans (hq_bound k r₀ r₀.2).2
    have hI_mem : ∀ k, ∀ h ∈ s k, I k ≤ q h := fun k h hh ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
        ((hq_cont.continuousAt (isOpen_compl_singleton.mem_nhds hh.2)).tendsto
          (ball_mem_nhds (q h) hε))
      obtain ⟨r, hr1, hr2⟩ := Rat.denseRange_cast.exists_mem_open
        ((hs_open k).inter isOpen_ball) ⟨h, ⟨hh, mem_ball_self hδ⟩⟩
      have hdist : dist (q r) (q h) < ε := hball hr2
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.1 hdist, ciInf_le (hI_bdd k) ⟨r, hr1⟩]
    have hbasis : ∀ P : ℝ → Prop, (∀ᶠ h in 𝓝[≠] (0 : ℝ), P h) ↔ ∃ k : ℕ, ∀ h ∈ s k, P h := by
      intro P; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨fun ⟨ε, hε, hP⟩ ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
        ⟨k, fun h hh ↦ hP (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hh.1).trans hk)) hh.2⟩,
        fun ⟨k, hP⟩ ↦ ⟨1 / ((k : ℝ) + 1), by positivity, fun h hh hne ↦ hP h ⟨hh, hne⟩⟩⟩
    let S : Set ℝ := {a : ℝ | ∀ᶠ h in 𝓝[≠] (0 : ℝ), a ≤ q h}
    have hS_ne : S.Nonempty := ⟨-L, (hbasis _).2 ⟨0, fun h hh ↦ (hq_bound 0 h hh).1⟩⟩
    have hS_bdd : BddAbove S := ⟨L, fun a ha ↦ by
      obtain ⟨k, hk⟩ := (hbasis _).1 ha; obtain ⟨r₀⟩ := hs_ne k
      exact (hk r₀ r₀.2).trans (hq_bound k r₀ r₀.2).2⟩
    refine le_antisymm ?_ (ciSup_le fun k ↦ le_csSup hS_bdd ((hbasis _).2 ⟨k, hI_mem k⟩))
    refine csSup_le hS_ne fun a ha ↦ ?_
    obtain ⟨k, hk⟩ := (hbasis _).1 ha
    have haI : a ≤ I k := le_ciInf fun r ↦ hk r r.2
    exact haI.trans (le_ciSup (⟨L, by rintro _ ⟨k', rfl⟩; exact hI_le k'⟩ : BddAbove (range I)) k)
  rw [funext hrep]
  exact Measurable.iSup fun k ↦ Measurable.iInf fun r ↦
    ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).div_const _ |>.measurable

end LowerDeriv

/-! ### Classical and Weak Stable Solutions -/

section StableSolutions

variable {n : ℕ}

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a classical stable solution to `-Δ u = f(u)`
on an open set `Ω` if `u` is `C²` on `Ω`, `-Δ u = f(u)` pointwise on `Ω`, and the linearized
second-variation stability inequality holds for every test function `φ ∈ 𝓓(Ω, ℝ)` with
potential `lowerDeriv f (u x)`. -/
def IsClassicalStableSolution (Ω : Opens (EuclideanSpace ℝ (Fin n))) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ (∀ x ∈ Ω, -Δ u x = f (u x)) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (φ x) ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2

/-- Unfolding characterization of `IsClassicalStableSolution`. -/
theorem isClassicalStableSolution_iff (Ω : Opens (EuclideanSpace ℝ (Fin n))) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalStableSolution Ω f u ↔
      ContDiffOn ℝ 2 u Ω ∧ (∀ x ∈ Ω, -Δ u x = f (u x)) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (φ x) ^ 2 ≤
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
  Iff.rfl

/-- Accessor for `ContDiffOn ℝ 2 u Ω` of a classical stable solution. -/
theorem IsClassicalStableSolution.contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalStableSolution Ω f u) :
    ContDiffOn ℝ 2 u Ω :=
  hu.1

/-- Accessor for the pointwise PDE `-Δ u x = f (u x)` of a classical stable solution. -/
theorem IsClassicalStableSolution.laplacian_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalStableSolution Ω f u) {x : _}
    (hx : x ∈ Ω) :
    -Δ u x = f (u x) :=
  hu.2.1 x hx

/-- Accessor for the stability inequality against test functions. -/
theorem IsClassicalStableSolution.stability {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalStableSolution Ω f u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (φ x) ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
  hu.2.2 φ

/-- A Sobolev function `u ∈ W^{1,2}(Ω)` is a weak stable solution to `-Δ u = f(u)` on `Ω` if
`f ∘ u` and `lowerDeriv f ∘ u` are locally integrable on `Ω`, `-Δ u = f(u)` holds in the
distributional sense against `𝓓(Ω, ℝ)`, and the stability inequality holds for every
`φ ∈ 𝓓(Ω, ℝ)`. -/
def IsWeakStableSolution (Ω : Opens (EuclideanSpace ℝ (Fin n))) (f : ℝ → ℝ)
    (u : W1p volume Ω 2) : Prop :=
  LocallyIntegrableOn (fun x ↦ f (W1p.value u x)) Ω volume ∧
    LocallyIntegrableOn (fun x ↦ lowerDeriv f (W1p.value u x)) Ω volume ∧
    (∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f (W1p.value u x) * φ x) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (W1p.value u x) * (φ x) ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2

/-- Unfolding characterization of `IsWeakStableSolution`. -/
theorem isWeakStableSolution_iff (Ω : Opens (EuclideanSpace ℝ (Fin n))) (f : ℝ → ℝ)
    (u : W1p volume Ω 2) :
    IsWeakStableSolution Ω f u ↔
      LocallyIntegrableOn (fun x ↦ f (W1p.value u x)) Ω volume ∧
        LocallyIntegrableOn (fun x ↦ lowerDeriv f (W1p.value u x)) Ω volume ∧
        (∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f (W1p.value u x) * φ x) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (W1p.value u x) * (φ x) ^ 2 ≤
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
  Iff.rfl

/-- Accessor for local integrability of `f ∘ u` of a weak stable solution. -/
theorem IsWeakStableSolution.locallyIntegrableOn_comp {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : ℝ → ℝ} {u : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u) :
    LocallyIntegrableOn (fun x ↦ f (W1p.value u x)) Ω volume :=
  hu.1

/-- Accessor for local integrability of `lowerDeriv f ∘ u` of a weak stable solution. -/
theorem IsWeakStableSolution.locallyIntegrableOn_lowerDeriv {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : ℝ → ℝ} {u : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u) :
    LocallyIntegrableOn (fun x ↦ lowerDeriv f (W1p.value u x)) Ω volume :=
  hu.2.1

/-- Accessor for the weak PDE identity of a weak stable solution. -/
theorem IsWeakStableSolution.weak_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f (W1p.value u x) * φ x :=
  hu.2.2.1 φ

/-- Accessor for the stability inequality of a weak stable solution. -/
theorem IsWeakStableSolution.stability {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ}
    {u : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (W1p.value u x) * (φ x) ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 :=
  hu.2.2.2 φ

/-- Classical stable solutions restrict to smaller open subsets. -/
theorem IsClassicalStableSolution.mono {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ Ω)
    {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalStableSolution Ω f u) :
    IsClassicalStableSolution U f u := by
  refine ⟨hu.contDiffOn.mono hU, fun x hx ↦ hu.laplacian_eq (hU hx), fun φ ↦ ?_⟩
  let ψ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) = φ := by
    ext x; simp [ψ, TestFunction.monoCLM_apply, hU]
  have hstab := hu.stability ψ
  have hlhs : ∫ x in (U : Set _), lowerDeriv f (u x) * (φ x) ^ 2 =
      ∫ x in (Ω : Set _), lowerDeriv f (u x) * (ψ x) ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [φ.zero_on_compl hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [ψ.zero_on_compl hx], hψ]
  have hrhs : ∫ x in (U : Set _), ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 =
      ∫ x in (Ω : Set _), ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient_of_notMem_tsupport (f := (φ : _ → ℝ)) fun h ↦ hx (φ.tsupport_subset h)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient_of_notMem_tsupport (f := (ψ : _ → ℝ)) fun h ↦ hx (ψ.tsupport_subset h)], hψ]
  linarith

private theorem setIntegral_ball_comp_add_smul {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    {R t : ℝ} (ht : 0 < t) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ z ∉ ball y R, g z = 0) :
    ∫ z in ball y R, g z = t ^ n * ∫ x in ball 0 (R / t), g (t • x + y) := by
  have hg' : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (R / t), g (t • x + y) = 0 := fun x hx ↦
    hg _ fun hmem ↦ hx <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht.le] at hmem
      exact mem_ball_zero_iff.2 ((lt_div_iff₀' ht).2 hmem)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg', ← integral_add_right_eq_self g y]
  have hscale := Measure.integral_comp_smul volume (fun w ↦ g (w + y)) t
  rw [finrank_euclideanSpace_fin, abs_inv, abs_of_nonneg (pow_nonneg ht.le n), smul_eq_mul]
    at hscale
  exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n ht.ne')).1 hscale.symm

/-- Translation-dilation invariance of classical stable solutions on balls: if `u` is a classical
stable solution to `-Δ u = f(u)` on `B(y, R)` and `t > 0`, then `v(x) = u(t • x + y)` is a
classical stable solution to `-Δ v = (t^2 * f)(v)` on `B(0, R / t)`. -/
theorem IsClassicalStableSolution.comp_add_smul {y : EuclideanSpace ℝ (Fin n)} {R t : ℝ}
    (ht : 0 < t) {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution ⟨ball y R, isOpen_ball⟩ f u) :
    IsClassicalStableSolution ⟨ball 0 (R / t), isOpen_ball⟩ (fun s ↦ t ^ 2 * f s)
      (fun x ↦ u (t • x + y)) := by
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) ↦ t • x + y)
      (ball 0 (R / t)) (ball y R) := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) ht).trans_eq (mul_div_cancel₀ R ht.ne')
  refine ⟨hu.contDiffOn.comp ((((contDiff_id :
      ContDiff ℝ 2 (id : EuclideanSpace ℝ (Fin n) → _)).const_smul t).add
        contDiff_const).contDiffOn) hmaps,
    fun x hx ↦ ?_, fun φ ↦ ?_⟩
  · have hΔ : Δ (fun x ↦ u (t • x + y)) x = t ^ 2 * Δ u (t • x + y) := by
      have h1 : Δ (fun x ↦ u (t • x + y)) x = Δ (fun x ↦ (fun z ↦ u (z + y)) (t • x)) x := rfl
      rw [h1, congrFun (laplacian_comp_smul_right t (fun z ↦ u (z + y))) x,
        congrFun (laplacian_comp_add_right u y) (t • x)]
      simp [smul_eq_mul]
    rw [hΔ, neg_mul_eq_mul_neg, hu.laplacian_eq (hmaps hx)]
  · let ψFun : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (t⁻¹ • (z - y))
    have hψ_smooth : ContDiff ℝ ∞ ψFun :=
      φ.contDiff.comp ((contDiff_const (c := t⁻¹)).smul (contDiff_id.sub contDiff_const))
    let hHomeo : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.addRight (-y)).trans (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))
    have hψ_comp : ψFun = (φ : _ → ℝ) ∘ hHomeo := by
      ext z; simp [ψFun, hHomeo, sub_eq_add_neg]
    have hψ_supp : tsupport ψFun ⊆ ball y R := fun z hz ↦ by
      rw [hψ_comp, tsupport_comp_eq_preimage] at hz
      have hmem := φ.tsupport_subset hz
      change t⁻¹ • (z + -y) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / t) at hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
        ← sub_eq_add_neg] at hmem
      rw [mem_ball, dist_eq_norm]
      calc ‖z - y‖ = t * (t⁻¹ * ‖z - y‖) := by field_simp [ht.ne']
        _ < t * (R / t) := mul_lt_mul_of_pos_left hmem ht
        _ = R := mul_div_cancel₀ R ht.ne'
    let ψ : 𝓓(⟨ball y R, isOpen_ball⟩, ℝ) :=
      ⟨ψFun, hψ_smooth, hψ_comp ▸ φ.hasCompactSupport.comp_homeomorph hHomeo, hψ_supp⟩
    have hstab := hu.stability ψ
    dsimp only [Opens.coe_mk] at hstab
    have hDψ : ∀ z, ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) z‖ ^ 2 =
        t⁻¹ ^ 2 * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (t⁻¹ • (z - y))‖ ^ 2 := fun z ↦ by
      rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
      have hfderiv : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) z =
          t⁻¹ • fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (t⁻¹ • (z - y)) := by
        have h1 : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) = fun w ↦ (fun q ↦ φ (t⁻¹ • q)) (w - y) := rfl
        rw [h1, fderiv_comp_sub (f := fun q ↦ (φ : _ → ℝ) (t⁻¹ • q)) y,
          fderiv_comp_smul (f := (φ : _ → ℝ))]
      rw [hfderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow]
    have hlhs_eq : ∫ z in ball y R, lowerDeriv f (u z) * (ψ z) ^ 2 =
        t ^ n * ∫ x in ball 0 (R / t), lowerDeriv f (u (t • x + y)) * (φ x) ^ 2 := by
      rw [setIntegral_ball_comp_add_smul ht _ fun z hz ↦ by simp [ψ.zero_on_compl hz]]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ψ, ψFun, inv_smul_smul₀ ht.ne'])
    have hrhs_eq : ∫ z in ball y R, ‖∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) z‖ ^ 2 =
        t ^ n * (t⁻¹ ^ 2 * ∫ x in ball 0 (R / t),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) := by
      rw [setIntegral_ball_comp_add_smul ht _ fun z hz ↦ by
        simp [gradient_of_notMem_tsupport (f := (ψ : _ → ℝ)) fun h ↦ hz (ψ.tsupport_subset h)]]
      congr 1; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [hDψ (t • x + y), add_sub_cancel_right, inv_smul_smul₀ ht.ne'])
    rw [hlhs_eq, hrhs_eq] at hstab
    have hmul : ∫ x in ball 0 (R / t),
        lowerDeriv (fun s ↦ t ^ 2 * f s) (u (t • x + y)) * (φ x) ^ 2 =
        t ^ 2 * ∫ x in ball 0 (R / t), lowerDeriv f (u (t • x + y)) * (φ x) ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [lowerDeriv_const_mul (by positivity)]; ring)
    dsimp only [Opens.coe_mk]
    rw [hmul]
    calc t ^ 2 * ∫ x in ball 0 (R / t), lowerDeriv f (u (t • x + y)) * (φ x) ^ 2
        ≤ t ^ 2 * (t⁻¹ ^ 2 * ∫ x in ball 0 (R / t),
            ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (pow_pos ht n)).1 hstab) (by positivity)
      _ = ∫ x in ball 0 (R / t), ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]

/-- Specialization of `IsClassicalStableSolution.comp_add_smul` from `B(y, 2t)` to `B(0, 2)`. -/
theorem IsClassicalStableSolution.comp_add_smul_two {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 < t) {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution ⟨ball y (2 * t), isOpen_ball⟩ f u) :
    IsClassicalStableSolution ⟨ball 0 2, isOpen_ball⟩ (fun s ↦ t ^ 2 * f s)
      (fun x ↦ u (t • x + y)) := by
  simpa only [mul_div_cancel_right₀ (2 : ℝ) ht.ne'] using hu.comp_add_smul ht

private theorem measurable_lowerDeriv_comp {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ContinuousOn u s) (hs : IsOpen s) :
    AEStronglyMeasurable (fun x ↦ lowerDeriv f (u x)) (volume.restrict s) :=
  ((measurable_lowerDeriv_of_locallyLipschitz hf).comp_aemeasurable
    (hu.aemeasurable hs.measurableSet)).aestronglyMeasurable

private theorem integrableOn_indicator_const_of_isCompact
    {L Ω : Set (EuclideanSpace ℝ (Fin n))} (hL : IsCompact L) (c : ℝ) :
    IntegrableOn (L.indicator fun _ ↦ c) Ω volume :=
  ((integrable_indicator_iff hL.measurableSet).2
    (integrableOn_const hL.measure_lt_top.ne)).integrableOn

/-- Extending the stability inequality from `𝓓(Ω, ℝ)` to compactly supported Lipschitz test
functions via mollification and Rademacher's theorem. -/
theorem IsClassicalStableSolution.stability_of_lipschitz_hasCompactSupport
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    {K₀ : ℝ≥0} {ξ : EuclideanSpace ℝ (Fin n) → ℝ} (hξ : LipschitzWith K₀ ξ)
    (hξc : HasCompactSupport ξ) (hξs : tsupport ξ ⊆ Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (ξ x) ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ ξ x‖ ^ 2 := by
  obtain ⟨δ, hδ, hδΩ⟩ := hξc.isCompact.exists_cthickening_subset_open Ω.isOpen hξs
  let L : Set (EuclideanSpace ℝ (Fin n)) := cthickening δ (tsupport ξ)
  have hL : IsCompact L := hξc.isCompact.cthickening
  obtain ⟨M₀, hM₀⟩ := locallyBounded_lowerDeriv_of_locallyLipschitz hf
    (hL.image_of_continuousOn (hu.contDiffOn.continuousOn.mono hδΩ))
  let M : ℝ := max M₀ 0
  have hM : ∀ x ∈ L, |lowerDeriv f (u x)| ≤ M := fun x hx ↦
    (hM₀ (u x) (mem_image_of_mem u hx)).trans (le_max_left _ _)
  obtain ⟨S₀, hS₀⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  let S : ℝ := max S₀ 0
  have hSξ : ∀ x, |ξ x| ≤ S := fun x ↦ by
    rw [← Real.norm_eq_abs]; exact (hS₀ x).trans (le_max_left _ _)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking hδ
  have hρ_out : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hδ
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn := Eventually.of_forall fun k ↦
    (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hδ k).le
  let φFun : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ξ
  have hφ_supp : ∀ k, tsupport (φFun k) ⊆ L := fun k ↦ by
    have h1 : Function.support (φFun k) ⊆ thickening (ρ k).rOut (tsupport ξ) := by
      refine (support_convolution_subset _).trans ?_
      rw [(ρ k).support_normed_eq, ← ball_add_zero]; exact add_subset_add_left (subset_tsupport ξ)
    have hle : (ρ k).rOut ≤ δ := by
      rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ.le (by linarith)
    exact (closure_mono h1).trans ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_mono hle _))
  let φ : ℕ → 𝓓(Ω, ℝ) := fun k ↦
    ⟨φFun k, (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed
        hξ.continuous.locallyIntegrable,
      hL.of_isClosed_subset (isClosed_tsupport _) (hφ_supp k), (hφ_supp k).trans hδΩ⟩
  have hφ_coe : ∀ k, (φ k : EuclideanSpace ℝ (Fin n) → ℝ) = φFun k := fun _ ↦ rfl
  have hunif : TendstoUniformly φFun ξ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_out hξ.uniformContinuous
  have hlhs_tendsto :
      Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          lowerDeriv f (u x) * (φ k x) ^ 2) atTop
        (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (ξ x) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (L.indicator fun _ ↦ M * (S + 1) ^ 2) (Eventually.of_forall fun k ↦
        (measurable_lowerDeriv_comp hf hu.contDiffOn.continuousOn Ω.isOpen).mul
          ((φ k).continuous.pow 2).aestronglyMeasurable) ?_
      (integrableOn_indicator_const_of_isCompact hL _) ?_
    · filter_upwards [tendstoUniformly_iff.1 hunif 1 one_pos] with k hk
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_)
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL, Real.norm_eq_abs, abs_mul, abs_pow]
        have hφx : |φ k x| ≤ S + 1 := by
          have hd := hk x; rw [dist_comm, Real.dist_eq] at hd
          have hfx : φ k x = φFun k x := rfl
          rw [hfx]; linarith [abs_sub_abs_le_abs_sub (φFun k x) (ξ x), hSξ x]
        exact mul_le_mul (hM x hxL) (pow_le_pow_left₀ (abs_nonneg _) hφx 2) (by positivity)
          (le_max_right M₀ 0)
      · have h0 : φ k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxL (hφ_supp k h)
        rw [indicator_of_notMem hxL, h0]; simp
    · exact (ae_restrict_iff' Ω.isOpen.measurableSet).2
        (ae_of_all _ fun x _ ↦ Tendsto.const_mul _ ((hunif.tendsto_at x).pow 2))
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsq_eq : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖∇ g x‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ g x (b i)) ^ 2 := fun g x ↦ by
    rw [← b.sum_sq_inner_left (∇ g x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
  have hrhs_tendsto :
      Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖∇ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) atTop
        (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ ξ x‖ ^ 2)) := by
    have hcoord_ae : ∀ i : Fin n, ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ fderiv ℝ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) atTop
          (𝓝 (fderiv ℝ ξ x (b i))) := fun i ↦ by
      filter_upwards [hξ.ae_tendsto_fderiv_normed_convolution_apply hρ_out hρ_ratio (b i),
        hξ.ae_differentiableAt (μ := volume)] with x hx hd
      simpa only [hφ_coe, hd.lineDeriv_eq_fderiv] using hx
    have hnorm_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun k ↦ ‖∇ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) atTop
          (𝓝 (‖fderiv ℝ ξ x‖ ^ 2)) := by
      filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hcoord_ae)] with x hx
      have hsq_ξ : ‖fderiv ℝ ξ x‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ ξ x (b i)) ^ 2 := by
        rw [← norm_gradient_eq_norm_fderiv, hsq_eq]
      simp_rw [hsq_eq, hsq_ξ]
      exact tendsto_finsetSum _ fun i _ ↦ (hx i).pow 2
    refine tendsto_integral_of_dominated_convergence (L.indicator fun _ ↦ (n : ℝ) * (K₀ : ℝ) ^ 2)
      (fun k ↦ ((measurable_gradient _).norm.pow_const 2).aestronglyMeasurable)
      (integrableOn_indicator_const_of_isCompact hL _)
      (fun k ↦ (ae_restrict_iff' Ω.isOpen.measurableSet).2 (ae_of_all _ fun x _ ↦ ?_))
      hnorm_ae
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq_eq]
      calc ∑ i : Fin n, (fderiv ℝ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) ^ 2
          ≤ ∑ _i : Fin n, (K₀ : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hle := hξ.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ k) x (b i)
            rw [b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs] at hle
            rw [hφ_coe, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (n : ℝ) * (K₀ : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [indicator_of_notMem hxL,
        gradient_of_notMem_tsupport (f := (φ k : _ → ℝ)) fun h ↦ hxL (hφ_supp k h)]; simp
  exact le_of_tendsto_of_tendsto' hlhs_tendsto hrhs_tendsto fun k ↦ hu.stability (φ k)

/-- Extending the stability inequality from `𝓓(Ω, ℝ)` to compactly supported `C¹` test functions
via Lipschitz approximation. -/
theorem IsClassicalStableSolution.stability_of_contDiff_hasCompactSupport
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsClassicalStableSolution Ω f u) (hf : LocallyLipschitz f)
    {ξ : EuclideanSpace ℝ (Fin n) → ℝ} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξs : tsupport ξ ⊆ Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), lowerDeriv f (u x) * (ξ x) ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ξ x‖ ^ 2 := by
  obtain ⟨S, hS⟩ := (hξ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hξc.fderiv ℝ)
  let K₀ : ℝ≥0 := ⟨max S 0, le_max_right _ _⟩
  have hLip : LipschitzWith K₀ ξ :=
    lipschitzWith_of_nnNorm_fderiv_le (hξ.differentiable one_ne_zero) fun x ↦
      Subtype.coe_le_coe.1 ((hS x).trans (le_max_left _ _))
  simpa only [norm_gradient_eq_norm_fderiv] using
    hu.stability_of_lipschitz_hasCompactSupport hf hLip hξc hξs

end StableSolutions

/-! ### Stampacchia Null-Set and Difference-Quotient Lemmas -/

section Stampacchia

variable {n : ℕ}

/-- A locally Lipschitz function `f : ℝ → ℝ` is differentiable Lebesgue-almost everywhere. -/
theorem locallyLipschitz_ae_differentiableAt {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ f t := by
  have hpiece : ∀ m : ℕ, ∀ᵐ t : ℝ ∂volume, t ∈ ball (0 : ℝ) (m + 1) → DifferentiableAt ℝ f t :=
    fun m ↦ by
      obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : ℝ) (m + 1))
      filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht htm
      exact (ht (ball_subset_closedBall htm)).differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds htm) ball_subset_closedBall)
  filter_upwards [ae_all_iff.2 hpiece] with t ht
  obtain ⟨m, hm⟩ := exists_nat_gt ‖t‖
  exact ht m (mem_ball_zero_iff.2 (hm.trans (lt_add_one (m : ℝ))))

/-- **Stampacchia null-set zero-gradient lemma**: for any `u : EuclideanSpace ℝ (Fin n) → ℝ`,
open set `Ω`, and Lebesgue-null set `N : Set ℝ`, we have `fderiv ℝ u x = 0` for almost every
`x ∈ Ω` with `u x ∈ N`. (Holds unconditionally via the coarea formula on `{fderiv ℝ u ≠ 0}`.) -/
theorem ae_fderiv_eq_zero_of_mem_null (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), u x ∈ N → fderiv ℝ u x = 0 := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
  have hnull : volume (u ⁻¹' M ∩ {x | fderiv ℝ u x ≠ 0}) = 0 := by
    rw [volume_preimage_inter_setOf_fderiv_ne_zero hMm, setLIntegral_measure_zero M _ hM0]
  have hsub : volume (u ⁻¹' N ∩ {x | fderiv ℝ u x ≠ 0}) = 0 :=
    measure_mono_null (inter_subset_inter_left _ (preimage_mono hNM)) hnull
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hsub)] with x hx hux
  by_contra hne; exact hx ⟨hux, hne⟩

/-- **Almost-everywhere chain rule for difference quotients with locally Lipschitz outer
function**: if `f : ℝ → ℝ` is locally Lipschitz, `(U h x - u x) / h → v x` on `Ω`, and
`fderiv ℝ u x = 0 → v x = 0` on `Ω`, then `(f (U h x) - f (u x)) / h → lowerDeriv f (u x) * v x`
almost everywhere on `Ω`. -/
theorem ae_tendsto_comp_div_eq_lowerDeriv_mul {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ∀ x ∈ Ω, Tendsto (fun h ↦ (U h x - u x) / h) (𝓝[≠] 0) (𝓝 (v x)))
    (hv : ∀ x ∈ Ω, fderiv ℝ u x = 0 → v x = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun h ↦ (f (U h x) - f (u x)) / h) (𝓝[≠] 0) (𝓝 (lowerDeriv f (u x) * v x)) := by
  set N : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ f t}
  have hN : volume N = 0 := ae_iff.1 (locallyLipschitz_ae_differentiableAt hf)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_fderiv_eq_zero_of_mem_null Ω u hN] with x hxΩ hxN
  have hU_tend : Tendsto (fun h ↦ U h x) (𝓝[≠] 0) (𝓝 (u x)) := by
    have hmul : Tendsto (fun h : ℝ ↦ ((U h x - u x) / h) * h + u x) (𝓝[≠] 0) (𝓝 (v x * 0 + u x)) :=
      ((hU x hxΩ).mul nhdsWithin_le_nhds).add tendsto_const_nhds
    simp only [mul_zero, zero_add] at hmul
    exact hmul.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ by
      rw [div_mul_cancel₀ _ hh, sub_add_cancel])
  by_cases hdiff : DifferentiableAt ℝ f (u x)
  · rw [lowerDeriv_eq_deriv hdiff]
    have hdslope : Tendsto (fun h ↦ dslope f (u x) (U h x)) (𝓝[≠] 0) (𝓝 (deriv f (u x))) := by
      have h0 : Tendsto (dslope f (u x)) (𝓝 (u x)) (𝓝 (deriv f (u x))) := by
        simpa only [dslope_same] using (continuousAt_dslope_same.2 hdiff).tendsto
      exact h0.comp hU_tend
    exact (hdslope.mul (hU x hxΩ)).congr fun h ↦ by
      rw [← mul_div_assoc, mul_comm (dslope f (u x) (U h x)), ← smul_eq_mul, sub_smul_dslope]
  · have hv0 : v x = 0 := hv x hxΩ (hxN hdiff)
    rw [hv0, mul_zero]
    obtain ⟨L, s, hs, hLip⟩ := hf (u x)
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero' (g := fun h ↦ (L : ℝ) * ‖(U h x - u x) / h‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [hv0] using (tendsto_const_nhds (x := (L : ℝ))).mul (hU x hxΩ).norm))
    filter_upwards [hU_tend hs, eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun _ hne ↦ hne)] with h hh hne
    have hdist := hLip.dist_le_mul (U h x) hh (u x) (mem_of_mem_nhds hs)
    rw [Real.dist_eq, Real.dist_eq] at hdist
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hne)]
    calc |f (U h x) - f (u x)| ≤ L * |U h x - u x| := hdist
      _ = (L * ‖(U h x - u x) / h‖) * |h| := by
          rw [Real.norm_eq_abs, abs_div, mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.2 hne)]

end Stampacchia

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness: the constant function `1` is a classical stable solution to `-Δ u = 0` on
every open set `Ω`. -/
theorem isClassicalStableSolution_const_one {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsClassicalStableSolution Ω 0 (fun _ ↦ 1) := by
  refine ⟨contDiffOn_const, fun _ _ ↦ by simp, fun φ ↦ ?_⟩
  simp only [show lowerDeriv (0 : ℝ → ℝ) 1 = 0 from lowerDeriv_const 0 1, zero_mul, integral_zero]
  exact setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _

/-- Positive witness: `u(x) = -‖x‖²` is a classical stable solution to `-Δ u = 2n` on every
open set `Ω`. -/
theorem isClassicalStableSolution_neg_norm_sq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsClassicalStableSolution Ω (fun _ ↦ 2 * (n : ℝ)) (fun x ↦ -‖x‖ ^ 2) := by
  refine ⟨((contDiff_id.norm_sq ℝ).neg).contDiffOn, fun x _ ↦ ?_, fun φ ↦ ?_⟩
  · change -Δ (-(fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)) x = 2 * (n : ℝ)
    rw [laplacian_neg, Pi.neg_apply, laplacian_norm_sq, finrank_euclideanSpace_fin, neg_neg]
  · simp only [lowerDeriv_const, zero_mul, integral_zero]
    exact setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _

/-- Negative witness (PDE failure): for `n ≥ 1`, `u(x) = ‖x‖²` is not a classical stable solution
to `-Δ u = 0` on `⊤`. -/
theorem not_isClassicalStableSolution_norm_sq {n : ℕ} (hn : 0 < n) :
    ¬ IsClassicalStableSolution (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 0 (fun x ↦ ‖x‖ ^ 2) := by
  intro h
  have h0 := h.laplacian_eq (x := 0) (mem_univ _)
  rw [laplacian_norm_sq, finrank_euclideanSpace_fin] at h0
  simp only [Pi.zero_apply] at h0; linarith [show (0 : ℝ) < 2 * (n : ℝ) by positivity]

/-- Negative witness (instability failure): on `ℝ¹`, there exists `c > 0` such that the zero
solution `u ≡ 0` of `-Δ u = c u` is not classically stable. -/
theorem exists_not_isClassicalStableSolution_linear :
    ∃ c : ℝ, 0 < c ∧
      ¬ IsClassicalStableSolution (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (fun t ↦ c * t) 0 := by
  obtain ⟨φ, -, _, hφ1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (E := EuclideanSpace ℝ (Fin 1)) (n := ⊤) (μ := volume) (Ω := ⊤) isOpen_univ ⟨0, mem_univ _⟩
    (subset_univ _)
  have hφ_int : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hφ_pos : 0 < ∫ x, (φ x) ^ 2 := by
    have hne : ∃ x, (φ x) ^ 2 ≠ 0 := by
      by_contra! h0
      have h0' : ∀ x, φ x = 0 := fun x ↦ sq_eq_zero_iff.1 (h0 x)
      simp [h0'] at hφ1
    obtain ⟨x₀, hx₀⟩ := hne
    exact integral_pos_of_integrable_nonneg_ne_zero (φ.continuous.pow 2) hφ_int
      (fun _ ↦ sq_nonneg _) hx₀
  let c : ℝ := ((∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2) + 1) / ∫ x, (φ x) ^ 2
  refine ⟨c, div_pos (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one)
    hφ_pos, fun h ↦ ?_⟩
  have hstab := h.stability φ
  have hd : lowerDeriv (fun t ↦ c * t) 0 = c := by rw [lowerDeriv_eq_deriv (by fun_prop)]; simp
  have hlhs : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))),
      lowerDeriv (fun t ↦ c * t) ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x) * (φ x) ^ 2 =
      c * ∫ x, (φ x) ^ 2 := by
    simp only [Opens.coe_top, Measure.restrict_univ, Pi.zero_apply, hd, integral_const_mul]
  have hrhs : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))),
      ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 =
      ∫ x, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 := by simp
  rw [hlhs, hrhs] at hstab
  dsimp only [c] at hstab
  rw [div_mul_cancel₀ _ hφ_pos.ne'] at hstab
  linarith

private theorem integral_inner_gradient_const_eq_zero {n : ℕ}
    (B : Opens (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n))))]
    (c : ℝ) (φ : 𝓓(B, ℝ)) :
    ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (W1p.const c : W1p volume B 2) x,
        ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  have hgrad_ae : ⇑(W1p.gradient (W1p.const c : W1p volume B 2)) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    rw [W1p.gradient_const]; exact Lp.coeFn_zero _ _ _
  rw [integral_congr_ae (hgrad_ae.mono fun x hx ↦ by rw [hx, Pi.zero_apply, inner_zero_left]),
    integral_zero]

/-- Positive weak-solution witness: on the unit ball, there exists a constant Sobolev function
with value `1` that is a weak stable solution to `-Δ u = 0`. -/
theorem isWeakStableSolution_const {n : ℕ} :
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩ 2,
      W1p.value u =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)] 1 ∧
      IsWeakStableSolution ⟨ball (0 : EuclideanSpace ℝ (Fin n)) 1, isOpen_ball⟩ 0 u := by
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  have hloc : LocallyIntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
      (B : Set (EuclideanSpace ℝ (Fin n))) volume := locallyIntegrableOn_zero
  refine ⟨W1p.const 1, ?_, hloc, by simpa only [lowerDeriv_const, Pi.zero_def] using hloc,
    fun φ ↦ ?_, fun φ ↦ ?_⟩
  · change ⇑(W1p.value (W1p.const (1 : ℝ) : W1p volume B 2)) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))] _
    rw [W1p.value_const]
    exact Lp.coeFn_const (p := 2) (μ := volume.restrict (B : Set (EuclideanSpace ℝ (Fin n))))
      (1 : ℝ)
  · rw [integral_inner_gradient_const_eq_zero B 1 φ]; simp
  · have hz : ∀ x, lowerDeriv (0 : ℝ → ℝ) (W1p.value (W1p.const 1 : W1p volume B 2) x) = 0 :=
      fun _ ↦ by simpa only [Pi.zero_def] using lowerDeriv_const 0 _
    simp_rw [hz, zero_mul, integral_zero]
    exact setIntegral_nonneg B.isOpen.measurableSet fun _ _ ↦ sq_nonneg _

/-- Negative weak-solution witness: on the unit ball in `ℝ¹`, the constant Sobolev function `0`
is not a weak stable solution to `-Δ u = 1`. -/
theorem exists_not_isWeakStableSolution_const :
    ∃ u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ 2,
      ¬ IsWeakStableSolution
          ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ (fun _ ↦ 1) u := by
  let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  refine ⟨W1p.const 0, fun h ↦ ?_⟩
  obtain ⟨φ, -, _, hφ1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (E := EuclideanSpace ℝ (Fin 1)) (n := ⊤) (μ := volume) (Ω := B) isOpen_ball
    ⟨0, mem_ball_self zero_lt_one⟩ subset_rfl
  have heq := h.weak_eq φ
  rw [integral_inner_gradient_const_eq_zero B 0 φ, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by simp [φ.zero_on_compl hx]] at heq
  simp only [one_mul] at heq
  linarith

end Witnesses

end TauCeti.PDE
