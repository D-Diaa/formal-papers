module

public import PaperLib.Analysis.RotationalWaterWaves.GwSolitaryPde
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# $C^{2,\gamma}(\overline{S})$ Regularity, Decay, and Solitary Qualitative Bounds

This module completes the regularity and qualitative analysis of the Banach fixed point
`fp : GwFixedPoint S` produced by `StripBackground.exists_gwFixedPoint`:

1. **Strip $C^2$ and Hölder regularity**: using elementary partial-derivative mean-value and
   bounded-Lipschitz algebra on `closedUnitStrip = ℝ × [0, 1]`, we prove
   `ContDiffOn ℝ 2 (Function.uncurry (PaperLib.WaterWave.GwFixedPoint.h fp)) closedUnitStrip`
   and `MemStripC2Holder γ (PaperLib.WaterWave.GwFixedPoint.h fp)` for every `γ ∈ (0, 1)`, hence
   `IsDubreilJacotinHeightSolution γ S.ω (laminarBernoulli ...)
   (PaperLib.WaterWave.GwFixedPoint.h fp)`.
2. **Sharp exponential decay and qualitative geometry**: using the weighted Fourier decay of the
   `3/2`-exponentially weighted components and `KdvGreenPhys` bounds, we establish sharp pointwise
   bounds on `aTilde`, `aTilde'`, `Vre`, `Vpre`, and `VXre`, yielding:
   - `GwFixedPoint.tendstoLaminarInStripAtInfty` (uniform $C^1(\overline{S})$ convergence to the
     laminar stream at infinity),
   - `GwFixedPoint.c1_close_of_lam_bound` (uniform $C^1(\overline{S})$ closeness `< ε`), and
   - `GwFixedPoint.isSymmetricMonotoneSolitaryOnStrip_of_lam_bound` (even symmetry, strict
     positive elevation `H(p) < h(q, p)`, and strict crest monotonicity `h_q(q, p) < 0` for
     `q > 0`, `p ∈ (0, 1]`).

## Main declarations

- `WaterWave.GwFixedPoint.memStripC2Holder`: `PaperLib.WaterWave.GwFixedPoint.h fp` lies in
  $C^{2,\gamma}(\overline{S})$.
- `WaterWave.GwFixedPoint.isDubreilJacotinHeightSolution`: `PaperLib.WaterWave.GwFixedPoint.h fp`
  is a classical Dubreil--Jacotin height solution.
- `WaterWave.GwFixedPoint.tendstoLaminarInStripAtInfty`: uniform $C^1(\overline{S})$ decay to
  the laminar profile as $|q| \to \infty$.
- `WaterWave.GwFixedPoint.c1_close_of_lam_bound`: uniform $C^1(\overline{S})$ smallness.
- `WaterWave.GwFixedPoint.isSymmetricMonotoneSolitaryOnStrip_of_lam_bound`: symmetric monotone
  solitary wave of elevation centered at $q_0 = 0$.
-/

public section

namespace WaterWave

open Filter Set MeasureTheory
open scoped Topology
open PaperLib.Analysis.RotationalWaterWaves

/-! ### Private Strip Calculus and Bounded-Lipschitz Helpers -/

private def BddLipOnStrip (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
    (∀ z ∈ closedUnitStrip, |f z.1 z.2| ≤ B) ∧
    (∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ L * dist z₁ z₂)

private lemma bddLip_of_partials {f fq fp : ℝ → ℝ → ℝ} {B Lq Lp : ℝ}
    (hB : 0 ≤ B) (hLq : 0 ≤ Lq) (hLp : 0 ≤ Lp)
    (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |f q p| ≤ B)
    (hdq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ f q' p) (fq q p) q)
    (hdp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun p' ↦ f q p') (fp q p) (Icc 0 1) p)
    (hbq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |fq q p| ≤ Lq)
    (hbp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |fp q p| ≤ Lp) : BddLipOnStrip f := by
  refine ⟨B, Lq + Lp, hB, add_nonneg hLq hLp, fun z hz ↦ hbdd z.1 z.2 hz.2,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hq : |f z₁.1 z₁.2 - f z₂.1 z₁.2| ≤ Lq * |z₁.1 - z₂.1| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ ↦ (hdq q z₁.2 hz₁.2).hasDerivWithinAt)
      (fun q _ ↦ by simpa only [Real.norm_eq_abs] using hbq q z₁.2 hz₁.2)
      convex_univ (mem_univ z₂.1) (mem_univ z₁.1)
  have hp : |f z₂.1 z₁.2 - f z₂.1 z₂.2| ≤ Lp * |z₁.2 - z₂.2| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun p hp' ↦ hdp z₂.1 p hp')
      (fun p hp' ↦ by simpa only [Real.norm_eq_abs] using hbp z₂.1 p hp')
      (convex_Icc (0 : ℝ) 1) hz₂.2 hz₁.2
  have h1 : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  calc |f z₁.1 z₁.2 - f z₂.1 z₂.2|
      ≤ |f z₁.1 z₁.2 - f z₂.1 z₁.2| + |f z₂.1 z₁.2 - f z₂.1 z₂.2| := abs_sub_le _ _ _
    _ ≤ Lq * |z₁.1 - z₂.1| + Lp * |z₁.2 - z₂.2| := add_le_add hq hp
    _ ≤ Lq * dist z₁ z₂ + Lp * dist z₁ z₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hLq) (mul_le_mul_of_nonneg_left h2 hLp)
    _ = _ := by ring

private lemma bddLip_const (c : ℝ) : BddLipOnStrip (fun _ _ ↦ c) :=
  ⟨|c|, 0, abs_nonneg c, le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩

private lemma bddLip_congr {f g : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f)
    (h : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, g q p = f q p) : BddLipOnStrip g := by
  obtain ⟨B, L, hB, hL, hbdd, hlip⟩ := hf
  exact ⟨B, L, hB, hL, fun z hz ↦ by rw [h z.1 z.2 hz.2]; exact hbdd z hz,
    fun z₁ hz₁ z₂ hz₂ ↦ by rw [h z₁.1 z₁.2 hz₁.2, h z₂.1 z₂.2 hz₂.2]; exact hlip z₁ hz₁ z₂ hz₂⟩

private lemma bddLip_add {f g : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f) (hg : BddLipOnStrip g) :
    BddLipOnStrip (fun q p ↦ f q p + g q p) := by
  obtain ⟨Bf, Lf, hBf, hLf, hbf, hlf⟩ := hf; obtain ⟨Bg, Lg, hBg, hLg, hbg, hlg⟩ := hg
  refine ⟨Bf + Bg, Lf + Lg, add_nonneg hBf hBg, add_nonneg hLf hLg,
    fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hbf z hz) (hbg z hz)),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h0 := add_le_add (hlf z₁ hz₁ z₂ hz₂) (hlg z₁ hz₁ z₂ hz₂)
  calc |(f z₁.1 z₁.2 + g z₁.1 z₁.2) - (f z₂.1 z₂.2 + g z₂.1 z₂.2)|
      ≤ |f z₁.1 z₁.2 - f z₂.1 z₂.2| + |g z₁.1 z₁.2 - g z₂.1 z₂.2| := by
        simpa only [add_sub_add_comm] using abs_add_le _ _
    _ ≤ _ := by linarith

private lemma bddLip_sub {f g : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f) (hg : BddLipOnStrip g) :
    BddLipOnStrip (fun q p ↦ f q p - g q p) := by
  obtain ⟨Bf, Lf, hBf, hLf, hbf, hlf⟩ := hf; obtain ⟨Bg, Lg, hBg, hLg, hbg, hlg⟩ := hg
  refine ⟨Bf + Bg, Lf + Lg, add_nonneg hBf hBg, add_nonneg hLf hLg,
    fun z hz ↦ (abs_sub _ _).trans (add_le_add (hbf z hz) (hbg z hz)),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h0 := add_le_add (hlf z₁ hz₁ z₂ hz₂) (hlg z₁ hz₁ z₂ hz₂)
  calc |(f z₁.1 z₁.2 - g z₁.1 z₁.2) - (f z₂.1 z₂.2 - g z₂.1 z₂.2)|
      ≤ |f z₁.1 z₁.2 - f z₂.1 z₂.2| + |g z₁.1 z₁.2 - g z₂.1 z₂.2| := by
        simpa only [sub_sub_sub_comm] using abs_sub _ _
    _ ≤ _ := by linarith

private lemma bddLip_mul {f g : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f) (hg : BddLipOnStrip g) :
    BddLipOnStrip (fun q p ↦ f q p * g q p) := by
  obtain ⟨Bf, Lf, hBf, hLf, hbf, hlf⟩ := hf; obtain ⟨Bg, Lg, hBg, hLg, hbg, hlg⟩ := hg
  refine ⟨Bf * Bg, Bf * Lg + Bg * Lf, mul_nonneg hBf hBg, by positivity, fun z hz ↦ by
      rw [abs_mul]; exact mul_le_mul (hbf z hz) (hbg z hz) (abs_nonneg _) hBf,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [show f z₁.1 z₁.2 * g z₁.1 z₁.2 - f z₂.1 z₂.2 * g z₂.1 z₂.2 =
      f z₁.1 z₁.2 * (g z₁.1 z₁.2 - g z₂.1 z₂.2) + (f z₁.1 z₁.2 - f z₂.1 z₂.2) * g z₂.1 z₂.2
    by ring]
  calc _ ≤ |f z₁.1 z₁.2| * |g z₁.1 z₁.2 - g z₂.1 z₂.2| +
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| * |g z₂.1 z₂.2| := by
        simpa only [abs_mul] using abs_add_le (f z₁.1 z₁.2 * (g z₁.1 z₁.2 - g z₂.1 z₂.2))
          ((f z₁.1 z₁.2 - f z₂.1 z₂.2) * g z₂.1 z₂.2)
    _ ≤ Bf * (Lg * dist z₁ z₂) + (Lf * dist z₁ z₂) * Bg :=
        add_le_add (mul_le_mul (hbf z₁ hz₁) (hlg z₁ hz₁ z₂ hz₂) (abs_nonneg _) hBf)
          (mul_le_mul (hlf z₁ hz₁ z₂ hz₂) (hbg z₂ hz₂) (abs_nonneg _) (mul_nonneg hLf dist_nonneg))
    _ = _ := by ring

private lemma bddLip_div_of_ge {f g : ℝ → ℝ → ℝ} {c : ℝ} (hf : BddLipOnStrip f)
    (hg : BddLipOnStrip g) (hc : 0 < c) (hge : ∀ z ∈ closedUnitStrip, c ≤ g z.1 z.2) :
    BddLipOnStrip (fun q p ↦ f q p / g q p) := by
  obtain ⟨_, Lg, _, hLg, _, hlg⟩ := hg
  have hinv : BddLipOnStrip (fun q p ↦ (g q p)⁻¹) := by
    refine ⟨c⁻¹, c⁻¹ ^ 2 * Lg, inv_nonneg.mpr hc.le, by positivity, fun z hz ↦ ?_,
      fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hge z hz)))]; exact inv_anti₀ hc (hge z hz)
    · have hg1 := hc.trans_le (hge z₁ hz₁); have hg2 := hc.trans_le (hge z₂ hz₂)
      rw [show (g z₁.1 z₁.2)⁻¹ - (g z₂.1 z₂.2)⁻¹ =
          (g z₂.1 z₂.2 - g z₁.1 z₁.2) / (g z₁.1 z₁.2 * g z₂.1 z₂.2) by
        field_simp [hg1.ne', hg2.ne'], abs_div, abs_sub_comm, abs_of_pos (mul_pos hg1 hg2),
        div_eq_mul_inv]
      have hden : (g z₁.1 z₁.2 * g z₂.1 z₂.2)⁻¹ ≤ c⁻¹ ^ 2 := by
        rw [sq, ← mul_inv]
        exact inv_anti₀ (mul_pos hc hc) (mul_le_mul (hge z₁ hz₁) (hge z₂ hz₂) hc.le hg1.le)
      calc _ ≤ (Lg * dist z₁ z₂) * c⁻¹ ^ 2 :=
            mul_le_mul (hlg z₁ hz₁ z₂ hz₂) hden (inv_nonneg.mpr (mul_pos hg1 hg2).le)
              (mul_nonneg hLg dist_nonneg)
        _ = _ := by ring
  exact bddLip_congr (bddLip_mul hf hinv) fun q p _ ↦ div_eq_mul_inv _ _

private lemma bddLip_continuousOn {f : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f) :
    ContinuousOn (Function.uncurry f) closedUnitStrip := by
  obtain ⟨_, L, _, hL, _, hlip⟩ := hf; rw [Metric.continuousOn_iff]
  intro z hz ε hε; refine ⟨ε / (L + 1), div_pos hε (by linarith), fun z' hz' hdist ↦ ?_⟩
  rw [Real.dist_eq]; have hL1 : 0 < L + 1 := by linarith
  calc |f z'.1 z'.2 - f z.1 z.2| ≤ L * dist z' z := hlip z' hz' z hz
    _ ≤ (L + 1) * dist z' z := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

private lemma bddLip_holder {f : ℝ → ℝ → ℝ} (hf : BddLipOnStrip f) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ := by
  obtain ⟨B, L, hB, hL, hbdd, hlip⟩ := hf
  refine ⟨max (2 * B) L, le_trans hL (le_max_right _ _), fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rcases le_or_gt (dist z₁ z₂) 1 with hd | hd
  · rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with h0 | hpos
    · have heq := dist_eq_zero.mp h0.symm; subst heq; simp [Real.zero_rpow hγ₀.ne']
    · have hrp : dist z₁ z₂ ≤ dist z₁ z₂ ^ γ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hγ₁.le
      exact (hlip z₁ hz₁ z₂ hz₂).trans (mul_le_mul (le_max_right _ _) hrp dist_nonneg
        (le_trans hL (le_max_right _ _)))
  · have hrp : 1 ≤ dist z₁ z₂ ^ γ := Real.one_le_rpow hd.le hγ₀.le
    calc |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ |f z₁.1 z₁.2| + |f z₂.1 z₂.2| := abs_sub _ _
      _ ≤ 2 * B * 1 := by linarith [hbdd z₁ hz₁, hbdd z₂ hz₂]
      _ ≤ _ := mul_le_mul (le_max_left _ _) hrp zero_le_one
          (le_trans (by linarith) (le_max_left _ _))

private lemma hasFDerivWithinAt_closedUnitStrip_of_partials {f fq fp : ℝ → ℝ → ℝ}
    (hfq_cont : ContinuousOn (Function.uncurry fq) closedUnitStrip)
    (hdq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ f q' p) (fq q p) q)
    (hdp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun p' ↦ f q p') (fp q p) (Icc 0 1) p)
    {z : ℝ × ℝ} (hz : z ∈ closedUnitStrip) :
    HasFDerivWithinAt (Function.uncurry f)
      (fq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fp z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      closedUnitStrip z := by
  rcases z with ⟨q, p⟩; have hp : p ∈ Icc (0 : ℝ) 1 := hz.2
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hdp q p hp))) hc2)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousOn_iff.mp hfq_cont (q, p) hz (c / 2) hc2
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨q', p'⟩ ⟨hdist, hz'⟩ ↦ ?_⟩
  have hdistm : dist (q', p') (q, p) < min δ₁ δ₂ := Metric.mem_ball.mp hdist
  have hp' : p' ∈ Icc (0 : ℝ) 1 := hz'.2
  have hfst : dist q' q ≤ dist (q', p') (q, p) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist p' p ≤ dist (q', p') (q, p) := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hterm2 : |f q p' - f q p - fp q p * (p' - p)| ≤ c / 2 * |p' - p| := by
    have hmem : p' ∈ Metric.ball p δ₁ ∩ Icc (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt hsnd (lt_of_lt_of_le hdistm (min_le_left _ _)), hp'⟩
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul,
      mul_comm (p' - p) (fp q p)] using hδ₁_spec hmem
  have hterm1 : |f q' p' - f q p' - fq q p * (q' - q)| ≤ c / 2 * |q' - q| := by
    let g : ℝ → ℝ := fun t ↦ f t p' - fq q p * t
    have hdg : ∀ t ∈ uIcc q q', HasDerivWithinAt g (fq t p' - fq q p) (uIcc q q') t := fun t _ ↦
      ((hdq t p' hp').sub ((hasDerivAt_id t).const_mul (fq q p) |>.congr_deriv
        (mul_one _))).hasDerivWithinAt
    have hbg : ∀ t ∈ uIcc q q', ‖fq t p' - fq q p‖ ≤ c / 2 := fun t ht ↦ by
      have htq : |t - q| ≤ |q' - q| := by
        rw [mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
      have hdist2 := lt_of_lt_of_le hdistm (min_le_right _ _)
      have hdt : dist (t, p') (q, p) < δ₂ := by
        rw [Prod.dist_eq]
        refine max_lt (lt_of_le_of_lt ?_ hdist2) (lt_of_le_of_lt hsnd hdist2)
        rw [Real.dist_eq]; exact htq.trans (by simpa only [Real.dist_eq] using hfst)
      simpa only [Real.norm_eq_abs, Real.dist_eq, Function.uncurry_apply_pair] using
        (hδ₂_spec (t, p') ⟨mem_univ t, hp'⟩ hdt).le
    simpa only [g, Real.norm_eq_abs, show f q' p' - fq q p * q' - (f q p' - fq q p * q) =
      f q' p' - f q p' - fq q p * (q' - q) by ring] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdg hbg (convex_uIcc q q')
        left_mem_uIcc right_mem_uIcc
  have h1 : |q' - q| ≤ ‖(q', p') - (q, p)‖ := by rw [← dist_eq_norm, ← Real.dist_eq]; exact hfst
  have h2 : |p' - p| ≤ ‖(q', p') - (q, p)‖ := by rw [← dist_eq_norm, ← Real.dist_eq]; exact hsnd
  rw [Set.mem_ofPred_eq]; dsimp only [Function.uncurry_apply_pair]; rw [Real.norm_eq_abs]
  rw [show (fq q p • ContinuousLinearMap.fst ℝ ℝ ℝ + fp q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((q', p') - (q, p)) = fq q p * (q' - q) + fp q p * (p' - p) by simp [smul_eq_mul]]
  rw [show f q' p' - f q p - (fq q p * (q' - q) + fp q p * (p' - p)) =
    (f q' p' - f q p' - fq q p * (q' - q)) + (f q p' - f q p - fp q p * (p' - p)) by ring]
  calc _ ≤ |f q' p' - f q p' - fq q p * (q' - q)| + |f q p' - f q p - fp q p * (p' - p)| :=
        abs_add_le _ _
    _ ≤ c / 2 * |q' - q| + c / 2 * |p' - p| := add_le_add hterm1 hterm2
    _ ≤ c / 2 * ‖(q', p') - (q, p)‖ + c / 2 * ‖(q', p') - (q, p)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hc2.le) (mul_le_mul_of_nonneg_left h2 hc2.le)
    _ = _ := by ring

private lemma contDiffOn_one_closedUnitStrip_of_partials {f fq fp : ℝ → ℝ → ℝ}
    (hfq_cont : ContinuousOn (Function.uncurry fq) closedUnitStrip)
    (hfp_cont : ContinuousOn (Function.uncurry fp) closedUnitStrip)
    (hdq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ f q' p) (fq q p) q)
    (hdp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun p' ↦ f q p') (fp q p) (Icc 0 1) p) :
    ContDiffOn ℝ 1 (Function.uncurry f) closedUnitStrip ∧
      ∀ z ∈ closedUnitStrip, fderivWithin ℝ (Function.uncurry f) closedUnitStrip z =
        fq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fp z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hfd : ∀ z ∈ closedUnitStrip, HasFDerivWithinAt (Function.uncurry f)
      (fq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fp z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      closedUnitStrip z := fun z hz ↦
    hasFDerivWithinAt_closedUnitStrip_of_partials hfq_cont hdq hdp hz
  have hfdeq : ∀ z ∈ closedUnitStrip, fderivWithin ℝ (Function.uncurry f) closedUnitStrip z =
      fq z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fp z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    fun z hz ↦ (hfd z hz).fderivWithin (uniqueDiffOn_closedUnitStrip z hz)
  refine ⟨?_, hfdeq⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by simp,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_closedUnitStrip]
  refine ⟨fun z hz ↦ (hfd z hz).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact ((hfq_cont.smul continuousOn_const).add (hfp_cont.smul continuousOn_const)).congr
    fun z hz ↦ hfdeq z hz

private lemma wfInv_even_decay_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f₀ f₃₂ : WeightedFourier E m} (heven : wfReflect f₀ = f₀)
    (hcons : ∀ X : ℝ, wfInv f₃₂ X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv f₀ X) (X : ℝ) :
    ‖wfInv f₀ X‖ ≤ ‖f₃₂‖ * Real.exp (-(3 / 2) * |X|) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → ‖wfInv f₀ t‖ ≤ ‖f₃₂‖ * Real.exp (-(3 / 2) * t) by
    rcases le_total 0 X with hX | hX
    · simpa only [abs_of_nonneg hX] using hpos X hX
    · have hev : wfInv f₀ X = wfInv f₀ (-X) := by rw [← wfInv_wfReflect f₀, heven]
      rw [abs_of_nonpos hX, hev]; exact hpos (-X) (neg_nonneg.mpr hX)
  intro t _
  have h1 := norm_wfInv_le f₃₂ t
  rw [hcons t, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(3 / 2) * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -(3 / 2) * t + 3 / 2 * t = 0 by ring,
    Real.exp_zero, one_mul, mul_comm] at h2
  exact h2

private lemma abs_re_evalClamped_wfInv_le {m : ℕ} (f : WeightedFourier StripSlice m) (X p : ℝ) :
    |(evalClamped (wfInv f X) p).re| ≤ ‖f‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_evalClamped_le _ p).trans (norm_wfInv_le f X))

private lemma norm_intSliceCLM_le {p : ℝ} (hp : 0 ≤ p) (f : StripSlice) :
    ‖intSliceCLM p f‖ ≤ p * ‖f‖ := by
  rw [intSliceCLM_apply]
  calc ‖∫ q in (0 : ℝ)..p, evalClamped f q‖
      ≤ ‖f‖ * |p - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun q _ ↦ norm_evalClamped_le f q
    _ = p * ‖f‖ := by rw [sub_zero, abs_of_nonneg hp, mul_comm]

private lemma hasDerivAt_evalClamped_wfInv_re_wfDeriv_loc {n : ℕ}
    (f : WeightedFourier StripSlice n) (k : ℕ) (hk : k + 1 ≤ n)
    (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (evalClamped (wfInv (PaperLib.WaterWave.wfDeriv k 0
        (wfEmbed (by omega : 0 + k ≤ n) f)) t) p).re)
      (evalClamped (wfInv (PaperLib.WaterWave.wfDeriv (k + 1) 0
        (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X) p).re X := by
  have h1 := PaperLib.WaterWave.hasDerivAt_wfInv_wfDeriv f k hk X
  have h2 := (Complex.reCLM.comp
    ((evalPtCLM ⟨p, hp⟩).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt X h1
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', evalPtCLM_apply,
    Complex.reCLM_apply, ← evalClamped_of_mem _ hp] using h2

private lemma hasDerivAt_intSlice_wfInv_re_wfDeriv_loc {n : ℕ}
    (f : WeightedFourier StripSlice n) (k : ℕ) (hk : k + 1 ≤ n) (X p : ℝ) :
    HasDerivAt
      (fun t ↦ (intSliceCLM p (wfInv (PaperLib.WaterWave.wfDeriv k 0
        (wfEmbed (by omega : 0 + k ≤ n) f)) t)).re)
      (intSliceCLM p (wfInv (PaperLib.WaterWave.wfDeriv (k + 1) 0
        (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X)).re X := by
  have h1 := PaperLib.WaterWave.hasDerivAt_wfInv_wfDeriv f k hk X
  exact (Complex.reCLM.comp
    ((intSliceCLM p).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt X h1

private lemma hasDerivWithinAt_intSlice_re_p (f : StripSlice) (p : ℝ) :
    HasDerivWithinAt (fun p' ↦ (intSliceCLM p' f).re)
      (evalClamped f p).re (Icc (0 : ℝ) 1) p := by
  have hfun : (fun p' ↦ (intSliceCLM p' f).re) =
      fun p' ↦ ∫ q in (0 : ℝ)..p', (evalClamped f q).re := by
    ext p'
    rw [intSliceCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_evalClamped f).intervalIntegrable 0 p')]
    rfl
  rw [hfun]
  have hc : Continuous (fun q ↦ (evalClamped f q).re) :=
    Complex.continuous_re.comp (continuous_evalClamped f)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 p)
    (hc.aestronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt).hasDerivWithinAt

private def BddX (g g' : ℝ → ℝ → ℝ) : Prop :=
  ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
    (∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |g X p| ≤ M) ∧
    (∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ g t p) (g' X p) X ∧ |g' X p| ≤ B)

private lemma bddX_const {c : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ p ∈ Icc (0 : ℝ) 1, |c p| ≤ M) : BddX (fun _ p ↦ c p) (fun _ _ ↦ 0) :=
  ⟨M, 0, hM, le_rfl, fun _ p hp ↦ hc p hp, fun X _ _ ↦ ⟨hasDerivAt_const X _, by simp⟩⟩

private lemma bddX_add {f f' g g' : ℝ → ℝ → ℝ} (hf : BddX f f') (hg : BddX g g') :
    BddX (fun X p ↦ f X p + g X p) (fun X p ↦ f' X p + g' X p) := by
  obtain ⟨Mf, Bf, hMf, hBf, hbf, hdf⟩ := hf; obtain ⟨Mg, Bg, hMg, hBg, hbg, hdg⟩ := hg
  exact ⟨Mf + Mg, Bf + Bg, add_nonneg hMf hMg, add_nonneg hBf hBg,
    fun X p hp ↦ (abs_add_le _ _).trans (add_le_add (hbf X p hp) (hbg X p hp)),
    fun X p hp ↦ ⟨(hdf X p hp).1.add (hdg X p hp).1,
      (abs_add_le _ _).trans (add_le_add (hdf X p hp).2 (hdg X p hp).2)⟩⟩

private lemma bddX_sub {f f' g g' : ℝ → ℝ → ℝ} (hf : BddX f f') (hg : BddX g g') :
    BddX (fun X p ↦ f X p - g X p) (fun X p ↦ f' X p - g' X p) := by
  obtain ⟨Mf, Bf, hMf, hBf, hbf, hdf⟩ := hf; obtain ⟨Mg, Bg, hMg, hBg, hbg, hdg⟩ := hg
  exact ⟨Mf + Mg, Bf + Bg, add_nonneg hMf hMg, add_nonneg hBf hBg,
    fun X p hp ↦ (abs_sub _ _).trans (add_le_add (hbf X p hp) (hbg X p hp)),
    fun X p hp ↦ ⟨(hdf X p hp).1.sub (hdg X p hp).1,
      (abs_sub _ _).trans (add_le_add (hdf X p hp).2 (hdg X p hp).2)⟩⟩

private lemma bddX_mul {f f' g g' : ℝ → ℝ → ℝ} (hf : BddX f f') (hg : BddX g g') :
    BddX (fun X p ↦ f X p * g X p) (fun X p ↦ f' X p * g X p + f X p * g' X p) := by
  obtain ⟨Mf, Bf, hMf, hBf, hbf, hdf⟩ := hf; obtain ⟨Mg, Bg, hMg, hBg, hbg, hdg⟩ := hg
  refine ⟨Mf * Mg, Bf * Mg + Mf * Bg, mul_nonneg hMf hMg, by positivity,
    fun X p hp ↦ by rw [abs_mul]; exact mul_le_mul (hbf X p hp) (hbg X p hp) (abs_nonneg _) hMf,
    fun X p hp ↦ ⟨(hdf X p hp).1.mul (hdg X p hp).1, (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hdf X p hp).2 (hbg X p hp) (abs_nonneg _) hBf
  · rw [abs_mul]; exact mul_le_mul (hbf X p hp) (hdg X p hp).2 (abs_nonneg _) hMf

private lemma bddX_div_of_ge {f f' g g' : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : BddX f f') (hg : BddX g g') (hc : 0 < c)
    (hge : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, c ≤ g X p) :
    BddX (fun X p ↦ f X p / g X p) (fun X p ↦ (f' X p * g X p - f X p * g' X p) / g X p ^ 2) := by
  obtain ⟨Mf, Bf, hMf, hBf, hbf, hdf⟩ := hf; obtain ⟨Mg, Bg, hMg, hBg, hbg, hdg⟩ := hg
  refine ⟨Mf / c, (Bf * Mg + Mf * Bg) / c ^ 2, div_nonneg hMf hc.le, by positivity,
    fun X p hp ↦ ?_, fun X p hp ↦ ?_⟩
  · have hg_pos := hc.trans_le (hge X p hp); rw [abs_div, abs_of_pos hg_pos]
    exact div_le_div₀ hMf (hbf X p hp) hc (hge X p hp)
  · have hg_pos := hc.trans_le (hge X p hp)
    refine ⟨(hdf X p hp).1.div (hdg X p hp).1 hg_pos.ne', ?_⟩
    rw [abs_div, abs_of_pos (sq_pos_of_pos hg_pos)]
    refine div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hge X p hp) 2)
    · rw [abs_mul]; exact mul_le_mul (hdf X p hp).2 (hbg X p hp) (abs_nonneg _) hBf
    · rw [abs_mul]; exact mul_le_mul (hbf X p hp) (hdg X p hp).2 (abs_nonneg _) hMf

private def BddX2 (g : ℝ → ℝ → ℝ) : Prop := ∃ g' g'' : ℝ → ℝ → ℝ, BddX g g' ∧ BddX g' g''

private lemma bddX2_const {c : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ p ∈ Icc (0 : ℝ) 1, |c p| ≤ M) : BddX2 (fun _ p ↦ c p) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, bddX_const hM hc, bddX_const le_rfl fun _ _ ↦ by simp⟩

private lemma bddX2_const_num (c : ℝ) : BddX2 (fun _ _ ↦ c) :=
  bddX2_const (abs_nonneg c) fun _ _ ↦ le_rfl

private lemma bddX2_add {f g : ℝ → ℝ → ℝ} (hf : BddX2 f) (hg : BddX2 g) :
    BddX2 (fun X p ↦ f X p + g X p) := by
  obtain ⟨_, _, hf1, hf2⟩ := hf; obtain ⟨_, _, hg1, hg2⟩ := hg
  exact ⟨_, _, bddX_add hf1 hg1, bddX_add hf2 hg2⟩

private lemma bddX2_sub {f g : ℝ → ℝ → ℝ} (hf : BddX2 f) (hg : BddX2 g) :
    BddX2 (fun X p ↦ f X p - g X p) := by
  obtain ⟨_, _, hf1, hf2⟩ := hf; obtain ⟨_, _, hg1, hg2⟩ := hg
  exact ⟨_, _, bddX_sub hf1 hg1, bddX_sub hf2 hg2⟩

private lemma bddX2_mul {f g : ℝ → ℝ → ℝ} (hf : BddX2 f) (hg : BddX2 g) :
    BddX2 (fun X p ↦ f X p * g X p) := by
  obtain ⟨_, _, hf1, hf2⟩ := hf; obtain ⟨_, _, hg1, hg2⟩ := hg
  exact ⟨_, _, bddX_mul hf1 hg1, bddX_add (bddX_mul hf2 hg1) (bddX_mul hf1 hg2)⟩

private lemma bddX2_div_of_ge {f g : ℝ → ℝ → ℝ} {c : ℝ} (hf : BddX2 f) (hg : BddX2 g)
    (hc : 0 < c) (hge : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, c ≤ g X p) :
    BddX2 (fun X p ↦ f X p / g X p) := by
  obtain ⟨_, _, hf1, hf2⟩ := hf; obtain ⟨_, _, hg1, hg2⟩ := hg
  exact ⟨_, _, bddX_div_of_ge hf1 hg1 hc hge,
    bddX_div_of_ge (bddX_sub (bddX_mul hf2 hg1) (bddX_mul hf1 hg2))
      (by simpa only [sq] using bddX_mul hg1 hg1) (sq_pos_of_pos hc)
      fun X p hp ↦ pow_le_pow_left₀ hc.le (hge X p hp) 2⟩

private lemma bddX2_deriv {f df df2 : ℝ → ℝ → ℝ} (hf : BddX2 f)
    (hd1 : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f t p) (df X p) X)
    (hd2 : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ df t p) (df2 X p) X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |df2 X p| ≤ B := by
  obtain ⟨f', f'', ⟨_, _, _, _, _, hbd1⟩, ⟨_, B, _, hB, _, hbd2⟩⟩ := hf
  refine ⟨B, hB, fun X p hp ↦ ?_⟩
  have heq : (fun t ↦ df t p) = fun t ↦ f' t p :=
    funext fun t ↦ (hd1 t p hp).unique (hbd1 t p hp).1
  rw [(show HasDerivAt (fun t ↦ f' t p) (df2 X p) X from heq ▸ hd2 X p hp).unique (hbd2 X p hp).1]
  exact (hbd2 X p hp).2

/-! ### Qualitative Threshold Constants on `GwBounds` -/

/-- Uniform $C^1(\overline{S})$ amplitude-and-decay constant depending only on `P : GwBounds`. -/
@[expose] noncomputable def gwC1Const (P : GwBounds) : ℝ :=
  3 * ((4 * (P.M₁ / P.k₁) + 300 * P.m₁⁻¹ * P.MR) * P.Cφ + 10 * P.Rv)

/-- Uniform positive-elevation margin constant depending only on `P : GwBounds`. -/
@[expose] noncomputable def gwElevConst (P : GwBounds) : ℝ :=
  125 * P.m₁⁻¹ * P.MR * P.Cφ + P.Rv

/-- Uniform crest-monotonicity margin constant depending only on `P : GwBounds`. -/
@[expose] noncomputable def gwMonoConst (P : GwBounds) : ℝ :=
  501 * Real.exp 1 * P.m₁⁻¹ * P.MR * P.Cφ + 100 * Real.exp (3 / 2) * P.Rv

lemma gwC1Const_def (P : GwBounds) :
    gwC1Const P = 3 * ((4 * (P.M₁ / P.k₁) + 300 * P.m₁⁻¹ * P.MR) * P.Cφ + 10 * P.Rv) := rfl

lemma gwElevConst_def (P : GwBounds) :
    gwElevConst P = 125 * P.m₁⁻¹ * P.MR * P.Cφ + P.Rv := rfl

lemma gwMonoConst_def (P : GwBounds) :
    gwMonoConst P = 501 * Real.exp 1 * P.m₁⁻¹ * P.MR * P.Cφ + 100 * Real.exp (3 / 2) * P.Rv := rfl

lemma gwC1Const_pos (P : GwBounds) : 0 < gwC1Const P := by
  rw [gwC1Const_def]
  have := P.hM₁_pos; have := P.hk₁; have := P.hm₁; have := P.hMR_pos
  have := P.hCφ_pos; have := P.hRv_pos; positivity

lemma gwElevConst_pos (P : GwBounds) : 0 < gwElevConst P := by
  rw [gwElevConst_def]; have := P.hm₁; have := P.hMR_pos; have := P.hCφ_pos; have := P.hRv_pos
  positivity

lemma gwMonoConst_pos (P : GwBounds) : 0 < gwMonoConst P := by
  rw [gwMonoConst_def]; have := P.hm₁; have := P.hMR_pos; have := P.hCφ_pos; have := P.hRv_pos
  positivity

namespace GwFixedPoint

open PaperLib.WaterWave (wfDeriv norm_wfDeriv_le)
open PaperLib.WaterWave.GwFixedPoint
open PaperLib.WaterWave.GwFixedPoint.Internal

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

/-! ### Part 1: Uniform $C^2(\overline{S})$ and $C^{2,\gamma}(\overline{S})$ Regularity -/

private lemma abs_A_uniform (X : ℝ) :
    |A fp X| ≤ S.M₁ / S.k₁ + S.lam * ‖stateB0 fp.x‖ := by
  rw [A_eq]
  have hMK : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
    div_le_div₀ (S.hm₁.trans_le S.hM₁).le S.hM1Val_hi S.hk₁ S.hK1Val_lo
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le),
    abs_of_nonneg (kdvSechSq_nonneg X)]
  have h1 := mul_le_mul hMK (kdvSechSq_le_one X) (kdvSechSq_nonneg X)
    (div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le)
  linarith [abs_aTilde_le_norm fp X]

private lemma abs_A'_uniform (X : ℝ) :
    |A' fp X| ≤ S.M₁ / S.k₁ + S.lam * (2 * Real.pi * ‖stateB0 fp.x‖) := by
  rw [A'_eq]
  have hMK : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
    div_le_div₀ (S.hm₁.trans_le S.hM₁).le S.hM1Val_hi S.hk₁ S.hK1Val_lo
  have hst : |kdvSechSq X * kdvTanh X| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (kdvSechSq_nonneg X)]
    simpa using mul_le_mul (kdvSechSq_le_one X) (abs_kdvTanh_le_one X) (abs_nonneg _) zero_le_one
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)]
  have h1 := mul_le_mul hMK hst (abs_nonneg _) (div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le)
  linarith [abs_aTilde'_le_norm fp X]

private lemma abs_A''_uniform (X : ℝ) :
    |A'' fp X| ≤ (5 / 2) * (S.M₁ / S.k₁) + S.lam * ((2 * Real.pi) ^ 2 * ‖stateB0 fp.x‖) := by
  rw [A''_eq_val]
  have hMK : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
    div_le_div₀ (S.hm₁.trans_le S.hM₁).le S.hM1Val_hi S.hk₁ S.hK1Val_lo
  have hsc : |kdvSechSq X - (3 / 2) * kdvSechSq X ^ 2| ≤ 5 / 2 := by
    have h0 := kdvSechSq_nonneg X; have h1 := kdvSechSq_le_one X
    have hsq : kdvSechSq X ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)]
  have h1 := mul_le_mul hMK hsc (abs_nonneg _) (div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le)
  linarith [abs_aTilde''_le_norm fp X]

private lemma abs_A'''_uniform (X : ℝ) :
    |A''' fp X| ≤ 4 * (S.M₁ / S.k₁) + S.lam * ((2 * Real.pi) ^ 3 * ‖stateB0 fp.x‖) := by
  rw [A'''_eq]
  have hMK : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
    div_le_div₀ (S.hm₁.trans_le S.hM₁).le S.hM1Val_hi S.hk₁ S.hK1Val_lo
  have hsc : |-(kdvSechSq X * kdvTanh X) * (1 - 3 * kdvSechSq X)| ≤ 4 := by
    have h0 := kdvSechSq_nonneg X; have h1 := kdvSechSq_le_one X; have ht := abs_kdvTanh_le_one X
    have h13 : |1 - 3 * kdvSechSq X| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg h0]
    have hst : kdvSechSq X * |kdvTanh X| ≤ 1 := by
      simpa using mul_le_mul h1 ht (abs_nonneg _) zero_le_one
    simpa using mul_le_mul hst h13 (abs_nonneg _) zero_le_one
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)]
  have h1 := mul_le_mul hMK hsc (abs_nonneg _) (div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le)
  linarith [abs_aTilde'''_le_norm fp X]

private lemma abs_H_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : |S.H p| ≤ S.M₀ := by
  have hdH : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S.H (S.a t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    rw [S.H_eq, S.a_eq]
    exact hasDerivWithinAt_laminarHeightProfile (S.Ω_eq ▸ S.hΩ_cont) S.hs ht
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdH
    (fun t ht ↦ by rw [Real.norm_eq_abs, abs_of_pos (S.ha_pos ht)]; exact S.ha_hi ht)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) hp
  rw [S.H_eq, laminarHeightProfile_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp.1, ← S.H_eq] at hmvt
  exact hmvt.trans (by nlinarith [S.hm₀.trans_le (S.ha_lo hp |>.trans (S.ha_hi hp)), hp.2])

private lemma bddLip_omega : BddLipOnStrip (fun _ p ↦ S.ω p) :=
  bddLip_of_partials S.hMω le_rfl S.hMω (fun _ p hp ↦ (S.hω_bdd p hp).1)
    (fun q p _ ↦ hasDerivAt_const q (S.ω p))
    (fun _ p hp ↦ (S.hω.differentiableOn one_ne_zero p hp).hasDerivWithinAt)
    (fun _ _ _ ↦ by simp) (fun _ p hp ↦ (S.hω_bdd p hp).2)

private lemma VpXre_eq_evalClamped (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    VpXre fp X p =
      (evalClamped (wfInv (wfDeriv 1 0
        (wfEmbed (by omega : 0 + 1 ≤ 3) (stateVp0 fp.x))) X) p).re := by
  have h1 := hasDerivAt_Vpre_X fp X hp
  rw [show (fun t ↦ Vpre fp t p) = fun t ↦ (evalClamped (wfInv (wfDeriv 0 0
      (wfEmbed (by omega : 0 + 0 ≤ 3) (stateVp0 fp.x))) t) p).re from funext fun t ↦ by
    rw [PaperLib.WaterWave.wfDeriv_zero, wfInv_embed]
    exact PaperLib.WaterWave.GwFixedPoint.Internal.Vpre_eq fp t p] at h1
  exact h1.unique (hasDerivAt_evalClamped_wfInv_re_wfDeriv_loc (stateVp0 fp.x) 0 (by omega) X hp)

private lemma hasDerivAt_VpXre_X_evalClamped (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VpXre fp t p)
      (evalClamped (wfInv (wfDeriv 2 0
        (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))) X) p).re X := by
  rw [show (fun t ↦ VpXre fp t p) = fun t ↦ (evalClamped (wfInv (wfDeriv 1 0
      (wfEmbed (by omega : 0 + 1 ≤ 3) (stateVp0 fp.x))) t) p).re from
    funext fun t ↦ VpXre_eq_evalClamped fp t hp]
  exact hasDerivAt_evalClamped_wfInv_re_wfDeriv_loc (stateVp0 fp.x) 1 (by omega) X hp

private lemma VXXre_eq_intSlice (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    VXXre fp X p =
      (intSliceCLM p (wfInv (wfDeriv 2 0
        (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))) X)).re := by
  have h1 := hasDerivAt_VXre_X fp X hp
  rw [show (fun t ↦ VXre fp t p) = fun t ↦ (intSliceCLM p (wfInv (wfDeriv 1 0
      (wfEmbed (by omega : 0 + 1 ≤ 3) (stateVp0 fp.x))) t)).re from
    funext fun t ↦ VXre_eq_intSlice fp t hp] at h1
  exact h1.unique (hasDerivAt_intSlice_wfInv_re_wfDeriv_loc (stateVp0 fp.x) 1 (by omega) X p)

private lemma abs_VXXXre_le_norm (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |VXXXre fp X p| ≤ (2 * Real.pi) ^ 3 * ‖stateVp0 fp.x‖ := by
  have h1 := hasDerivAt_VXXre_X fp X hp
  rw [show (fun t ↦ VXXre fp t p) = fun t ↦ (intSliceCLM p (wfInv (wfDeriv 2 0
      (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))) t)).re from
    funext fun t ↦ VXXre_eq_intSlice fp t hp] at h1
  rw [h1.unique (hasDerivAt_intSlice_wfInv_re_wfDeriv_loc (stateVp0 fp.x) 2 (by omega) X p)]
  refine (Complex.abs_re_le_norm _).trans ((norm_intSliceCLM_le hp.1 _).trans ?_)
  calc p * ‖wfInv (wfDeriv 3 0 (wfEmbed (by omega : 0 + 3 ≤ 3) (stateVp0 fp.x))) X‖
      ≤ 1 * ((2 * Real.pi) ^ 3 * ‖stateVp0 fp.x‖) := by
        refine mul_le_mul hp.2 ((norm_wfInv_le _ X).trans ?_) (norm_nonneg _) zero_le_one
        exact (norm_wfDeriv_le 3 0 _).trans
          (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity))
    _ = _ := one_mul _

private lemma abs_VpXXre_le_norm (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |VpXXre fp X p| ≤ (2 * Real.pi) ^ 2 * ‖stateVp0 fp.x‖ := by
  have h1 := hasDerivWithinAt_VXXre_p fp X hp
  have h2 := (hasDerivWithinAt_intSlice_re_p
    (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))) X) p).congr
    (fun p' hp' ↦ VXXre_eq_intSlice fp X hp') (VXXre_eq_intSlice fp X hp)
  have hu := uniqueDiffOn_Icc zero_lt_one p hp
  rw [(h1.derivWithin hu).symm.trans (h2.derivWithin hu)]
  exact (abs_re_evalClamped_wfInv_le _ X p).trans <|
    (norm_wfDeriv_le 2 0 _).trans (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity))

private lemma exists_WXXre_bound :
    ∃ BWXX : ℝ, 0 ≤ BWXX ∧ ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |WXXre fp X p| ≤ BWXX := by
  have hCφ_nn : 0 ≤ S.Cφ := (S.hcφ.trans_le S.hCφ).le
  have hM0_nn : 0 ≤ S.M₀ := (S.hm₀.trans_le ((S.ha_lo (left_mem_Icc.mpr zero_le_one)).trans
    (S.ha_hi (left_mem_Icc.mpr zero_le_one)))).le
  have hMK_nn : 0 ≤ S.M₁ / S.k₁ := div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le
  have hlam_nn : 0 ≤ S.lam := S.hlam_pos.le
  have hphi_abs : ∀ p ∈ Icc (0 : ℝ) 1, |S.φ p| ≤ S.Cφ := fun p hp ↦ by
    rw [abs_of_nonneg (le_trans (mul_nonneg S.hcφ.le hp.1) (S.hφ_bdd p hp).1)]
    exact (S.hφ_bdd p hp).2.1
  have hphid_abs : ∀ p ∈ Icc (0 : ℝ) 1, |derivWithin S.φ (Icc (0 : ℝ) 1) p| ≤ S.Cφ :=
    fun p hp ↦ by
      rw [abs_of_nonneg (le_trans S.hcφ.le (S.hφ_bdd p hp).2.2.1)]
      exact (S.hφ_bdd p hp).2.2.2.1
  have ha_abs : ∀ p ∈ Icc (0 : ℝ) 1, |S.a p| ≤ S.M₀ := fun p hp ↦ by
    rw [abs_of_pos (S.ha_pos hp)]; exact S.ha_hi hp
  have hA_b : BddX2 (fun X _ ↦ A fp X) := by
    refine ⟨fun X _ ↦ A' fp X, fun X _ ↦ A'' fp X,
      ⟨_, _, ?_, ?_, fun X _ _ ↦ fp.abs_A_uniform X,
        fun X _ _ ↦ ⟨hasDerivAt_A fp X, fp.abs_A'_uniform X⟩⟩,
      ⟨_, _, ?_, ?_, fun X _ _ ↦ fp.abs_A'_uniform X,
        fun X _ _ ↦ ⟨hasDerivAt_A'_to_A'' fp X, fp.abs_A''_uniform X⟩⟩⟩ <;> positivity
  have hA'_b : BddX2 (fun X _ ↦ A' fp X) := by
    refine ⟨fun X _ ↦ A'' fp X, fun X _ ↦ A''' fp X,
      ⟨_, _, ?_, ?_, fun X _ _ ↦ fp.abs_A'_uniform X,
        fun X _ _ ↦ ⟨hasDerivAt_A'_to_A'' fp X, fp.abs_A''_uniform X⟩⟩,
      ⟨_, _, ?_, ?_, fun X _ _ ↦ fp.abs_A''_uniform X,
        fun X _ _ ↦ ⟨hasDerivAt_A'' fp X, fp.abs_A'''_uniform X⟩⟩⟩ <;> positivity
  let VpXX' : ℝ → ℝ → ℝ := fun X p ↦
    (evalClamped (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))) X) p).re
  have hVpXX'_bd : ∀ X p : ℝ, |VpXX' X p| ≤ (2 * Real.pi) ^ 2 * ‖stateVp0 fp.x‖ :=
    fun X p ↦ (abs_re_evalClamped_wfInv_le _ X p).trans <| (norm_wfDeriv_le 2 0 _).trans
      (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity))
  have hVpre_b : BddX2 (Vpre fp) :=
    ⟨VpXre fp, VpXX',
      ⟨_, _, norm_nonneg _, by positivity, fun X p _ ↦ abs_Vpre_le_norm fp X p,
        fun X p hp ↦ ⟨hasDerivAt_Vpre_X fp X hp, abs_VpXre_le_norm fp X p⟩⟩,
      ⟨_, _, by positivity, by positivity, fun X p _ ↦ abs_VpXre_le_norm fp X p,
        fun X p hp ↦ ⟨hasDerivAt_VpXre_X_evalClamped fp X hp, hVpXX'_bd X p⟩⟩⟩
  have hVXre_b : BddX2 (VXre fp) :=
    ⟨VXXre fp, VXXXre fp,
      ⟨_, _, by positivity, by positivity, fun X p _ ↦ abs_VXre_le_norm fp X p,
        fun X p hp ↦ ⟨hasDerivAt_VXre_X fp X hp, abs_VXXre_le_norm fp X p⟩⟩,
      ⟨_, _, by positivity, by positivity, fun X p _ ↦ abs_VXXre_le_norm fp X p,
        fun X p hp ↦ ⟨hasDerivAt_VXXre_X fp X hp, abs_VXXXre_le_norm fp X hp⟩⟩⟩
  have hup_b : BddX2 (fun X p ↦
      A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p) :=
    bddX2_add (bddX2_mul hA_b (bddX2_const hCφ_nn hphid_abs))
      (bddX2_mul (bddX2_const_num (S.lam ^ 2)) hVpre_b)
  have hux_b : BddX2 (fun X p ↦ A' fp X * S.φ p + S.lam ^ 2 * VXre fp X p) :=
    bddX2_add (bddX2_mul hA'_b (bddX2_const hCφ_nn hphi_abs))
      (bddX2_mul (bddX2_const_num (S.lam ^ 2)) hVXre_b)
  have ha_b : BddX2 (fun _ p ↦ S.a p) := bddX2_const hM0_nn ha_abs
  have ha3_b : BddX2 (fun _ p ↦ S.a p ^ 3) := bddX2_const (pow_nonneg hM0_nn 3) fun p hp ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_abs p hp) 3
  have hnum_b := bddX2_add (bddX2_add
    (bddX2_mul (bddX2_mul (bddX2_mul (bddX2_const_num 3) ha_b) hup_b) hup_b)
    (bddX2_mul (bddX2_const_num (2 * S.lam ^ 2)) (bddX2_mul hup_b (bddX2_mul hup_b hup_b))))
    (bddX2_mul (bddX2_mul (bddX2_const_num (S.lam ^ 2)) ha3_b) (bddX2_mul hux_b hux_b))
  have hhp_b := bddX2_add ha_b (bddX2_mul (bddX2_const_num (S.lam ^ 2)) hup_b)
  have hden_b := bddX2_mul (bddX2_mul (bddX2_const_num 2) ha3_b) (bddX2_mul hhp_b hhp_b)
  have hc_den : 0 < 2 * S.m₀ ^ 3 * (S.m₀ / 2) ^ 2 := by have := S.hm₀; positivity
  have hden_ge : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, 2 * S.m₀ ^ 3 * (S.m₀ / 2) ^ 2 ≤
      2 * S.a p ^ 3 * ((S.a p + S.lam ^ 2 *
        (A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p)) *
        (S.a p + S.lam ^ 2 *
          (A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p))) :=
    fun X p hp ↦ by
      have hge := stripDerivP_h_ge fp (X / S.lam) hp
      rw [stripDerivP_h fp (X / S.lam) hp, mul_div_cancel₀ X S.hlam_pos.ne'] at hge
      have hm0 := S.hm₀; have ha_nn : 0 ≤ S.a p := hm0.le.trans (S.ha_lo hp)
      have hsq1 : (S.m₀ / 2) ^ 2 ≤ (S.a p + S.lam ^ 2 *
          (A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p)) *
          (S.a p + S.lam ^ 2 *
            (A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p)) := by
        rw [sq]; exact mul_self_le_mul_self (by positivity) hge
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le (S.ha_lo hp) 3)
        zero_le_two) hsq1 (by positivity) (by positivity)
  have hW_b := bddX2_sub (bddX2_div_of_ge hVpre_b ha3_b (pow_pos S.hm₀ 3)
    fun _ p hp ↦ pow_le_pow_left₀ S.hm₀.le (S.ha_lo hp) 3)
    (bddX2_div_of_ge hnum_b hden_b hc_den hden_ge)
  have hW_eq : ∀ X : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, Wre fp X p = Vpre fp X p / S.a p ^ 3 -
      (let up := A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p
      let ux := A' fp X * S.φ p + S.lam ^ 2 * VXre fp X p
      (3 * S.a p * up * up + 2 * S.lam ^ 2 * (up * (up * up)) +
        S.lam ^ 2 * S.a p ^ 3 * (ux * ux)) /
      (2 * S.a p ^ 3 * ((S.a p + S.lam ^ 2 * up) * (S.a p + S.lam ^ 2 * up)))) :=
    fun X p hp ↦ by
      have hN := Nre_eq fp (X / S.lam) hp; rw [mul_div_cancel₀ X S.hlam_pos.ne'] at hN
      have hWre : Wre fp X p = Vpre fp X p / S.a p ^ 3 - Nre fp X p := by
        rw [Vpre_eq_aCube fp X hp, mul_div_cancel_left₀ _ (pow_ne_zero 3 (S.ha_ne hp)),
          add_sub_cancel_right]
      rw [hWre, hN]; ring
  exact bddX2_deriv hW_b
    (fun X p hp ↦ (hasDerivAt_Wre_X fp X hp).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hW_eq t p hp).symm))
    fun X p hp ↦ hasDerivAt_WXre_X fp X hp

private lemma exists_bddLip_bundle :
    BddLipOnStrip (h fp) ∧
    BddLipOnStrip (stripDerivQ (h fp)) ∧
    BddLipOnStrip (stripDerivP (h fp)) ∧
    BddLipOnStrip (stripDerivQQ (h fp)) ∧
    BddLipOnStrip (stripDerivQP (h fp)) ∧
    BddLipOnStrip (stripDerivPP (h fp)) := by
  set BA := S.M₁ / S.k₁ + S.lam * ‖stateB0 fp.x‖
  set BA1 := S.M₁ / S.k₁ + S.lam * (2 * Real.pi * ‖stateB0 fp.x‖)
  set BA2 := (5 / 2) * (S.M₁ / S.k₁) + S.lam * ((2 * Real.pi) ^ 2 * ‖stateB0 fp.x‖)
  set BA3 := 4 * (S.M₁ / S.k₁) + S.lam * ((2 * Real.pi) ^ 3 * ‖stateB0 fp.x‖)
  have hlam_nn : 0 ≤ S.lam := S.hlam_pos.le; have hMω_nn : 0 ≤ S.Mω := S.hMω
  have hm0_pos : 0 < S.m₀ := S.hm₀
  have hM0_nn : 0 ≤ S.M₀ := (S.hm₀.trans_le ((S.ha_lo (left_mem_Icc.mpr zero_le_one)).trans
    (S.ha_hi (left_mem_Icc.mpr zero_le_one)))).le
  have hCφ_nn : 0 ≤ S.Cφ := (S.hcφ.trans_le S.hCφ).le
  have hMK_nn : 0 ≤ S.M₁ / S.k₁ := div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le
  have hBA : 0 ≤ BA := (by positivity); have hBA1 : 0 ≤ BA1 := (by positivity)
  have hBA2 : 0 ≤ BA2 := (by positivity); have hBA3 : 0 ≤ BA3 := (by positivity)
  have hphi_abs : ∀ p ∈ Icc (0 : ℝ) 1, |S.φ p| ≤ S.Cφ := fun p hp ↦ by
    rw [abs_of_nonneg (le_trans (mul_nonneg S.hcφ.le hp.1) (S.hφ_bdd p hp).1)]
    exact (S.hφ_bdd p hp).2.1
  have hphid_abs : ∀ p ∈ Icc (0 : ℝ) 1, |derivWithin S.φ (Icc (0 : ℝ) 1) p| ≤ S.Cφ :=
    fun p hp ↦ by
      rw [abs_of_nonneg (le_trans S.hcφ.le (S.hφ_bdd p hp).2.2.1)]; exact (S.hφ_bdd p hp).2.2.2.1
  set V0n := ‖V0 fp‖; set Vp0n := ‖stateVp0 fp.x‖
  set Bh := S.M₀ + S.lam ^ 2 * (BA * S.Cφ + S.lam ^ 2 * V0n)
  set Bhq := S.lam ^ 3 * (BA1 * S.Cφ + S.lam ^ 2 * (2 * Real.pi * V0n))
  set Bhp := S.M₀ + S.lam ^ 2 * (BA * S.Cφ + S.lam ^ 2 * Vp0n)
  set Bhqq := S.lam ^ 4 * (BA2 * S.Cφ + S.lam ^ 2 * ((2 * Real.pi) ^ 2 * V0n))
  set Bhqp := S.lam ^ 3 * (BA1 * S.Cφ + S.lam ^ 2 * (2 * Real.pi * Vp0n))
  have hBh_nn : 0 ≤ Bh := (by positivity); have hBhq_nn : 0 ≤ Bhq := (by positivity)
  have hBhp_nn : 0 ≤ Bhp := (by positivity); have hBhqq_nn : 0 ≤ Bhqq := (by positivity)
  have hBhqp_nn : 0 ≤ Bhqp := (by positivity)
  have hlin_bd : ∀ a b φv Ma Mb : ℝ, |a| ≤ Ma → 0 ≤ Ma → |φv| ≤ S.Cφ → |b| ≤ Mb →
      |a * φv + S.lam ^ 2 * b| ≤ Ma * S.Cφ + S.lam ^ 2 * Mb := fun a b φv Ma Mb ha hMa hφ hb ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hφ (abs_nonneg _) hMa
    · rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hbdd_h : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |h fp q p| ≤ Bh := fun q p hp ↦ by
    rw [h_apply]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul (S.lam ^ 2), abs_of_nonneg (sq_nonneg S.lam)]
    exact add_le_add (abs_H_le (S := S) hp) (mul_le_mul_of_nonneg_left
      (hlin_bd _ _ _ _ _ (fp.abs_A_uniform _) hBA (hphi_abs p hp) (abs_Vre_le_norm fp _ p))
      (sq_nonneg _))
  have hbdd_hq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivQ (h fp) q p| ≤ Bhq := fun q p hp ↦ by
    rw [stripDerivQ_h fp q hp, abs_mul, abs_of_nonneg (pow_nonneg hlam_nn 3)]
    exact mul_le_mul_of_nonneg_left
      (hlin_bd _ _ _ _ _ (fp.abs_A'_uniform _) hBA1 (hphi_abs p hp) (abs_VXre_le_norm fp _ p))
      (by positivity)
  have hbdd_hp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivP (h fp) q p| ≤ Bhp := fun q p hp ↦ by
    rw [stripDerivP_h fp q hp]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (S.ha_pos hp)]; exact S.ha_hi hp
    · rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
      exact mul_le_mul_of_nonneg_left
        (hlin_bd _ _ _ _ _ (fp.abs_A_uniform _) hBA (hphid_abs p hp) (abs_Vpre_le_norm fp _ p))
        (sq_nonneg _)
  have hbdd_hqq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivQQ (h fp) q p| ≤ Bhqq :=
    fun q p hp ↦ by
      rw [stripDerivQQ_h fp q hp, abs_mul, abs_of_nonneg (pow_nonneg hlam_nn 4)]
      exact mul_le_mul_of_nonneg_left
        (hlin_bd _ _ _ _ _ (fp.abs_A''_uniform _) hBA2 (hphi_abs p hp) (abs_VXXre_le_norm fp _ p))
        (by positivity)
  have hbdd_hqp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivQP (h fp) q p| ≤ Bhqp :=
    fun q p hp ↦ by
      rw [stripDerivQP_h fp q hp, abs_mul, abs_of_nonneg (pow_nonneg hlam_nn 3)]
      exact mul_le_mul_of_nonneg_left (hlin_bd _ _ _ _ _ (fp.abs_A'_uniform _) hBA1
        (hphid_abs p hp) (abs_VpXre_le_norm fp _ p)) (by positivity)
  set m2 := S.m₀ / 2; have hm2 : 0 < m2 := half_pos S.hm₀
  set Bhpp := Bhp ^ 2 * (2 * (Bhq / m2) * Bhqp + Bhqq + S.Mω * Bhp)
  have hBhpp_nn : 0 ≤ Bhpp := by positivity
  have hbdd_hpp : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |stripDerivPP (h fp) q p| ≤ Bhpp :=
    fun q p hp ↦ by
      rw [stripDerivPP_h fp q hp, abs_mul]
      have hfac : |stripDerivP (h fp) q p ^ 2 / (1 + stripDerivQ (h fp) q p ^ 2)| ≤ Bhp ^ 2 := by
        have hden : 1 ≤ 1 + stripDerivQ (h fp) q p ^ 2 := by
          linarith [sq_nonneg (stripDerivQ (h fp) q p)]
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
        calc _ ≤ stripDerivP (h fp) q p ^ 2 / 1 :=
              div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden
          _ = |stripDerivP (h fp) q p| ^ 2 := by rw [div_one, sq_abs]
          _ ≤ Bhp ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbdd_hp q p hp) 2
      have hhp_ge := stripDerivP_h_ge fp q hp; have hhp_pos := hm2.trans_le hhp_ge
      have hrat : |stripDerivQ (h fp) q p / stripDerivP (h fp) q p| ≤ Bhq / m2 := by
        rw [abs_div, abs_of_pos hhp_pos]; exact div_le_div₀ hBhq_nn (hbdd_hq q p hp) hm2 hhp_ge
      have hbr : |2 * (stripDerivQ (h fp) q p / stripDerivP (h fp) q p) *
            stripDerivQP (h fp) q p - stripDerivQQ (h fp) q p + S.ω p * stripDerivP (h fp) q p| ≤
          2 * (Bhq / m2) * Bhqp + Bhqq + S.Mω * Bhp := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrat zero_le_two) (hbdd_hqp q p hp)
            (abs_nonneg _) (by positivity)
        · exact hbdd_hqq q p hp
        · rw [abs_mul]; exact mul_le_mul (S.hω_bdd p hp).1 (hbdd_hp q p hp) (abs_nonneg _) S.hMω
      exact mul_le_mul hfac hbr (abs_nonneg _) (sq_nonneg Bhp)
  have hbl_h : BddLipOnStrip (h fp) := bddLip_of_partials hBh_nn hBhq_nn hBhp_nn hbdd_h
    (fun q p hp ↦ (hasDerivAt_h_q fp q hp).congr_deriv (stripDerivQ_h fp q hp).symm)
    (fun q p hp ↦ (hasDerivWithinAt_h_p fp q hp).congr_deriv (stripDerivP_h fp q hp).symm)
    hbdd_hq hbdd_hp
  have hbl_hq : BddLipOnStrip (stripDerivQ (h fp)) :=
    bddLip_of_partials hBhq_nn hBhqq_nn hBhqp_nn hbdd_hq
      (fun q p hp ↦ (hasDerivAt_stripDerivQ_h_q fp q hp).congr_deriv (stripDerivQQ_h fp q hp).symm)
      (fun q p hp ↦ hasDerivWithinAt_stripDerivQ_h_p fp q hp) hbdd_hqq hbdd_hqp
  have hbl_hp : BddLipOnStrip (stripDerivP (h fp)) :=
    bddLip_of_partials hBhp_nn hBhqp_nn hBhpp_nn hbdd_hp
      (fun q p hp ↦ (hasDerivAt_stripDerivP_h_q fp q hp).congr_deriv (stripDerivQP_h fp q hp).symm)
      (fun q p hp ↦ (hasDerivWithinAt_stripDerivP_h_p fp q hp).congr_deriv
        (stripDerivPP_h fp q hp).symm) hbdd_hqp hbdd_hpp
  set Lhqq_q := S.lam ^ 5 * (BA3 * S.Cφ + S.lam ^ 2 * ((2 * Real.pi) ^ 3 * Vp0n))
  set Lhqq_p := S.lam ^ 4 * (BA2 * S.Cφ + S.lam ^ 2 * ((2 * Real.pi) ^ 2 * Vp0n))
  have hbl_hqq : BddLipOnStrip (stripDerivQQ (h fp)) := by
    refine bddLip_of_partials (fq := fun q p ↦ S.lam ^ 5 *
        (A''' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXXXre fp (S.lam * q) p))
      (fp := fun q p ↦ S.lam ^ 4 * (A'' fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * VpXXre fp (S.lam * q) p))
      hBhqq_nn (by positivity : 0 ≤ Lhqq_q) (by positivity : 0 ≤ Lhqq_p)
      hbdd_hqq (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_)
    · rw [show (fun q' ↦ stripDerivQQ (h fp) q' p) = fun q' ↦ S.lam ^ 4 *
          (A'' fp (S.lam * q') * S.φ p + S.lam ^ 2 * VXXre fp (S.lam * q') p) from
        funext fun q' ↦ stripDerivQQ_h fp q' hp]
      have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
        simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
      have h1 := ((hasDerivAt_A'' fp (S.lam * q)).comp q hlin).mul_const (S.φ p)
      have h2 := ((hasDerivAt_VXXre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 2)
      refine ((h1.add h2).const_mul (S.lam ^ 4)).congr_deriv ?_; ring
    · have h1 := (S.hφ_c2.differentiableOn (by decide) p hp).hasDerivWithinAt.const_mul
        (A'' fp (S.lam * q))
      have h2 := (hasDerivWithinAt_VXXre_p fp (S.lam * q) hp).const_mul (S.lam ^ 2)
      refine ((h1.add h2).const_mul (S.lam ^ 4)).congr (fun p' hp' ↦ stripDerivQQ_h fp q hp')
        (stripDerivQQ_h fp q hp)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg S.hlam_pos.le 5)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_mul]; exact mul_le_mul (fp.abs_A'''_uniform _) (hphi_abs p hp) (abs_nonneg _) hBA3
      · rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
        exact mul_le_mul_of_nonneg_left (abs_VXXXre_le_norm fp _ hp) (sq_nonneg _)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg S.hlam_pos.le 4)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_mul]; exact mul_le_mul (fp.abs_A''_uniform _) (hphid_abs p hp) (abs_nonneg _) hBA2
      · rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
        exact mul_le_mul_of_nonneg_left (abs_VpXXre_le_norm fp _ hp) (sq_nonneg _)
  obtain ⟨BWXX, hBWXX, hbd_WXX⟩ := exists_WXXre_bound fp
  set BDq := 2 * S.lam ^ 3 * BA1 * (S.Cφ / S.m₀ ^ 3) + 2 * S.lam ^ 5 * (2 * Real.pi * ‖W0 fp‖)
  set LDq_q := 2 * S.lam ^ 4 * BA2 * (S.Cφ / S.m₀ ^ 3) + 2 * S.lam ^ 6 * BWXX
  set LDq_p := 2 * S.lam ^ 5 * BA1 * (S.Cφ / S.m₀) + 2 * S.lam ^ 5 * ‖wfDeriv 1 0 (gW0 fp)‖
  have hphi_div_a3 : ∀ p ∈ Icc (0 : ℝ) 1,
      |derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3| ≤ S.Cφ / S.m₀ ^ 3 := fun p hp ↦ by
    rw [abs_div, abs_of_pos (pow_pos (S.ha_pos hp) 3)]
    exact div_le_div₀ hCφ_nn (hphid_abs p hp) (pow_pos S.hm₀ 3)
      (pow_le_pow_left₀ S.hm₀.le (S.ha_lo hp) 3)
  have hphi_div_a : ∀ p ∈ Icc (0 : ℝ) 1, |S.φ p / S.a p| ≤ S.Cφ / S.m₀ := fun p hp ↦ by
    rw [abs_div, abs_of_pos (S.ha_pos hp)]
    exact div_le_div₀ hCφ_nn (hphi_abs p hp) S.hm₀ (S.ha_lo hp)
  have hbdd_Dq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |Dq fp q p| ≤ BDq := fun q p hp ↦ by
    rw [Dq_eq]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul (-2 : ℝ), abs_neg, abs_of_pos zero_lt_two,
        abs_of_nonneg (pow_nonneg S.hlam_pos.le 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (fp.abs_A'_uniform _) (by positivity))
        (hphi_div_a3 p hp) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (pow_nonneg S.hlam_pos.le 5)]
      exact mul_le_mul_of_nonneg_left (abs_WXre_le_norm fp _ p) (by positivity)
  have hbl_Dq : BddLipOnStrip (Dq fp) := by
    refine bddLip_of_partials (B := BDq) (Lq := LDq_q) (Lp := LDq_p)
      (fq := fun q p ↦ -2 * S.lam ^ 4 * A'' fp (S.lam * q) *
        (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) - 2 * S.lam ^ 6 * WXXre fp (S.lam * q) p)
      (fp := fun q p ↦ 2 * S.lam ^ 5 * A' fp (S.lam * q) * (S.φ p / S.a p) -
        2 * S.lam ^ 5 * WXpRe fp (S.lam * q) p) (by positivity) (by positivity) (by positivity)
      hbdd_Dq (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_) (fun q p hp ↦ ?_)
    · have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
        simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
      have h1 := (((hasDerivAt_A'_to_A'' fp (S.lam * q)).comp q hlin).const_mul
        (-2 * S.lam ^ 3)).mul_const (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3)
      have h2 := ((hasDerivAt_WXre_X fp (S.lam * q) hp).comp q hlin).const_mul (2 * S.lam ^ 5)
      exact ((h1.sub h2).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun q' ↦ Dq_eq fp q' p)
    · have hrob : HasDerivWithinAt (fun p' ↦ derivWithin S.φ (Icc (0 : ℝ) 1) p' / S.a p' ^ 3)
          (-(S.lam ^ 2) * (S.φ p / S.a p)) (Icc (0 : ℝ) 1) p := by
        rw [S.a_eq]; exact S.hprinc.robin.2.2.2.2 p hp
      have h1 := hrob.const_mul (-2 * S.lam ^ 3 * A' fp (S.lam * q))
      have h2 := (hasDerivWithinAt_WXre_p_re fp (S.lam * q) hp).const_mul (2 * S.lam ^ 5)
      exact ((h1.sub h2).congr_deriv (by ring)).congr (fun p' _ ↦ Dq_eq fp q p') (Dq_eq fp q p)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul (-2 : ℝ), abs_neg, abs_of_pos zero_lt_two,
          abs_of_nonneg (pow_nonneg S.hlam_pos.le 4)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (fp.abs_A''_uniform _) (by positivity))
          (hphi_div_a3 p hp) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (pow_nonneg S.hlam_pos.le 6)]
        exact mul_le_mul_of_nonneg_left (hbd_WXX _ p hp) (by positivity)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_nonneg (pow_nonneg S.hlam_pos.le 5)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (fp.abs_A'_uniform _) (by positivity))
          (hphi_div_a p hp) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (pow_nonneg S.hlam_pos.le 5)]
        exact mul_le_mul_of_nonneg_left (abs_WXpRe_le fp _ p) (by positivity)
  set BD := (1 + Bhq ^ 2) / m2 ^ 2; set LD_p := 2 * (Bhqq / m2 + Bhq / m2 ^ 2 * Bhqp + S.Mω)
  have hbl_D : BddLipOnStrip (D fp) := by
    refine bddLip_of_partials (by positivity : 0 ≤ BD) (by positivity : 0 ≤ BDq)
      (by positivity : 0 ≤ LD_p) (fun q p hp ↦ ?_) (fun q p hp ↦ hasDerivAt_D_q fp q hp)
      (fun q p hp ↦ hasDerivWithinAt_D_p fp q hp) hbdd_Dq (fun q p hp ↦ ?_)
    · rw [abs_of_pos (D_pos fp q hp), D_eq_ratio fp q hp]
      have hsq : stripDerivQ (h fp) q p ^ 2 ≤ Bhq ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_hq q p hp) 2
      exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hm2)
        (pow_le_pow_left₀ hm2.le (stripDerivP_h_ge fp q hp) 2)
    · rw [abs_mul, abs_of_pos zero_lt_two]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ?_ ?_)) (S.hω_bdd p hp).1)) zero_le_two
      · rw [abs_div, abs_of_pos (stripDerivP_h_pos fp q hp)]
        exact div_le_div₀ hBhqq_nn (hbdd_hqq q p hp) hm2 (stripDerivP_h_ge fp q hp)
      · rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (stripDerivP_h_pos fp q hp))]
        exact mul_le_mul (div_le_div₀ hBhq_nn (hbdd_hq q p hp) (sq_pos_of_pos hm2)
          (pow_le_pow_left₀ hm2.le (stripDerivP_h_ge fp q hp) 2)) (hbdd_hqp q p hp)
          (abs_nonneg _) (by positivity)
  have hBhp_pos : 0 < Bhp := by
    have hM0_pos : 0 < S.M₀ := S.hm₀.trans_le ((S.ha_lo (left_mem_Icc.mpr zero_le_one)).trans
      (S.ha_hi (left_mem_Icc.mpr zero_le_one)))
    positivity
  set cD := (Bhp ^ 2)⁻¹; have hcD : 0 < cD := inv_pos.mpr (sq_pos_of_pos hBhp_pos)
  have hD_ge : ∀ z ∈ closedUnitStrip, cD ≤ D fp z.1 z.2 := fun z hz ↦ by
    rw [D_eq_ratio fp z.1 hz.2]
    have hhp_sq : stripDerivP (h fp) z.1 z.2 ^ 2 ≤ Bhp ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_hp z.1 z.2 hz.2) 2
    calc cD = 1 / Bhp ^ 2 := (one_div _).symm
      _ ≤ _ := div_le_div₀ (by positivity)
          (by linarith [sq_nonneg (stripDerivQ (h fp) z.1 z.2)])
          (sq_pos_of_pos (stripDerivP_h_pos fp z.1 hz.2)) hhp_sq
  have hbl_hqp : BddLipOnStrip (stripDerivQP (h fp)) := by
    have hnum := bddLip_sub (bddLip_mul (bddLip_const 2) (bddLip_mul hbl_hq hbl_hqq))
      (bddLip_mul (bddLip_mul hbl_hp hbl_hp) hbl_Dq)
    have hden := bddLip_mul (bddLip_const 2) (bddLip_mul hbl_hp hbl_D)
    refine bddLip_congr (bddLip_div_of_ge (c := 2 * m2 * cD) hnum hden (by positivity)
      fun z hz ↦ ?_) fun q p hp ↦ ?_
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul (stripDerivP_h_ge fp z.1 hz.2)
        (hD_ge z hz) hcD.le (hm2.le.trans (stripDerivP_h_ge fp z.1 hz.2)))
        zero_le_two).trans_eq' (by ring)
    · rw [stripDerivQP_h_eq_alg fp q hp]; ring
  have hbl_hpp : BddLipOnStrip (stripDerivPP (h fp)) := by
    have h1q2 := bddLip_add (bddLip_const 1) (bddLip_mul hbl_hq hbl_hq)
    have hfac := bddLip_div_of_ge (bddLip_mul hbl_hp hbl_hp) h1q2 zero_lt_one fun z _ ↦ by
      linarith [mul_self_nonneg (stripDerivQ (h fp) z.1 z.2)]
    have hrat := bddLip_div_of_ge hbl_hq hbl_hp hm2 (fun z hz ↦ stripDerivP_h_ge fp z.1 hz.2)
    have hbr := bddLip_add
      (bddLip_sub (bddLip_mul (bddLip_mul (bddLip_const 2) hrat) hbl_hqp) hbl_hqq)
      (bddLip_mul (bddLip_omega (S := S)) hbl_hp)
    refine bddLip_congr (bddLip_mul hfac hbr) fun q p hp ↦ ?_
    rw [stripDerivPP_h fp q hp]; ring
  exact ⟨hbl_h, hbl_hq, hbl_hp, hbl_hqq, hbl_hqp, hbl_hpp⟩

/-- Classical $C^2(\overline{S})$ regularity of the fixed-point height function `h fp`. -/
theorem contDiffOn_h :
    ContDiffOn ℝ 2 (Function.uncurry (PaperLib.WaterWave.GwFixedPoint.h fp)) closedUnitStrip := by
  obtain ⟨_, hbl_hq, hbl_hp, hbl_hqq, hbl_hqp, hbl_hpp⟩ := fp.exists_bddLip_bundle
  have h1_h := contDiffOn_one_closedUnitStrip_of_partials
    (bddLip_continuousOn hbl_hq) (bddLip_continuousOn hbl_hp)
    (fun q p hp ↦ (hasDerivAt_h_q fp q hp).congr_deriv (stripDerivQ_h fp q hp).symm)
    (fun q p hp ↦ (hasDerivWithinAt_h_p fp q hp).congr_deriv (stripDerivP_h fp q hp).symm)
  have h1_hq := (contDiffOn_one_closedUnitStrip_of_partials
    (bddLip_continuousOn hbl_hqq) (bddLip_continuousOn hbl_hqp)
    (fun q p hp ↦ (hasDerivAt_stripDerivQ_h_q fp q hp).congr_deriv (stripDerivQQ_h fp q hp).symm)
    (fun q p hp ↦ hasDerivWithinAt_stripDerivQ_h_p fp q hp)).1
  have h1_hp := (contDiffOn_one_closedUnitStrip_of_partials
    (bddLip_continuousOn hbl_hqp) (bddLip_continuousOn hbl_hpp)
    (fun q p hp ↦ (hasDerivAt_stripDerivP_h_q fp q hp).congr_deriv (stripDerivQP_h fp q hp).symm)
    (fun q p hp ↦ (hasDerivWithinAt_stripDerivP_h_p fp q hp).congr_deriv
      (stripDerivPP_h fp q hp).symm)).1
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_closedUnitStrip]
  refine ⟨h1_h.1.differentiableOn (by simp), fun h ↦ by simp at h, ?_⟩
  exact ((h1_hq.smul contDiffOn_const).add (h1_hp.smul contDiffOn_const)).congr
    fun z hz ↦ h1_h.2 z hz

/-- Classical $C^{2,\gamma}(\overline{S})$ Hölder regularity of `h fp` for every
$\gamma \in (0, 1)$. -/
theorem memStripC2Holder {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    MemStripC2Holder γ (PaperLib.WaterWave.GwFixedPoint.h fp) := by
  obtain ⟨hbl_h, hbl_hq, hbl_hp, hbl_hqq, hbl_hqp, hbl_hpp⟩ := fp.exists_bddLip_bundle
  obtain ⟨H1, hH1, hh1⟩ := bddLip_holder hbl_hqq hγ₀ hγ₁
  obtain ⟨H2, _, hh2⟩ := bddLip_holder hbl_hqp hγ₀ hγ₁
  obtain ⟨H3, _, hh3⟩ := bddLip_holder hbl_hpp hγ₀ hγ₁
  obtain ⟨B1, _, hB1, _, hb1, _⟩ := hbl_h; obtain ⟨B2, _, _, _, hb2, _⟩ := hbl_hq
  obtain ⟨B3, _, _, _, hb3, _⟩ := hbl_hp; obtain ⟨B4, _, _, _, hb4, _⟩ := hbl_hqq
  obtain ⟨B5, _, _, _, hb5, _⟩ := hbl_hqp; obtain ⟨B6, _, _, _, hb6, _⟩ := hbl_hpp
  set B := max (max B1 (max B2 B3)) (max B4 (max B5 B6)); set H := max H1 (max H2 H3)
  have hB : 0 ≤ B := le_trans hB1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hH : 0 ≤ H := le_trans hH1 (le_max_left _ _)
  refine memStripC2Holder_of_common_bounds hγ₀ hγ₁ fp.contDiffOn_h hB hH
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · exact ⟨(hb1 z hz).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hb2 z hz).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
      (hb3 z hz).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _))),
      (hb4 z hz).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hb5 z hz).trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))),
      (hb6 z hz).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  · have hd := Real.rpow_nonneg (dist_nonneg (x := z₁) (y := z₂)) γ
    exact ⟨(hh1 z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd),
      (hh2 z₁ hz₁ z₂ hz₂).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hd),
      (hh3 z₁ hz₁ z₂ hz₂).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hd)⟩

/-- `h fp` is a classical $C^{2,\gamma}(\overline{S})$ Dubreil--Jacotin height solution with
vorticity `S.ω` and laminar Bernoulli constant `laminarBernoulli (vorticityPrimitive S.ω) S.s`. -/
theorem isDubreilJacotinHeightSolution {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    IsDubreilJacotinHeightSolution γ S.ω (laminarBernoulli (vorticityPrimitive S.ω) S.s)
      (PaperLib.WaterWave.GwFixedPoint.h fp) :=
  (isDubreilJacotinHeightSolution_iff _ _ _ _).mpr
    ⟨fp.memStripC2Holder hγ₀ hγ₁,
      ⟨S.m₀ / 2, half_pos S.hm₀, fun z hz ↦ stripDerivP_h_ge fp z.1 hz.2⟩,
      fun z hz ↦ dubreilJacotinOp_h_eq_zero fp z.1 ⟨hz.2.1.le, hz.2.2.le⟩,
      top_bernoulli fp, h_zero fp⟩

/-! ### Part 2: Sharp Exponential Decay Bounds -/

private lemma phi_le_Cφ_mul_p {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : S.φ p ≤ S.Cφ * p := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (S.hφ_c2.differentiableOn (by decide) t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.hcφ.le.trans (S.hφ_bdd t ht).2.2.1)]
      exact (S.hφ_bdd t ht).2.2.2.1) (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) hp
  simpa only [S.hprinc.robin.2.2.1, sub_zero, Real.norm_eq_abs, abs_of_nonneg hp.1,
    abs_of_nonneg (le_trans (mul_nonneg S.hcφ.le hp.1) (S.hφ_bdd p hp).1)] using hmvt

private lemma norm_wfInv_R_le (hlam : S.lam ≤ S.bounds.lamFp) (X : ℝ) :
    ‖wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x) X‖ ≤
      (S.m₁⁻¹ * S.bounds.MR) * Real.exp (-(3 / 2) * |X|) := by
  have hcons : ∀ t, wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S fp.x) t =
      ((Real.exp ((3 / 2) * t) : ℝ) : ℂ) •
        wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x) t := fun t ↦ by
    simpa only [smul_eq_mul] using fp.hconsR t
  have hnorm : ‖((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S fp.x‖ ≤ S.m₁⁻¹ * S.bounds.MR := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg S.hM1Val_pos.le]
    exact mul_le_mul (inv_anti₀ S.hm₁ S.hM1Val_lo) (S.norm_nlRKdVScaled32_le hlam fp.hx_mem)
      (norm_nonneg _) (inv_nonneg.mpr S.hm₁.le)
  exact (wfInv_even_decay_gen fp.hevenR hcons X).trans
    (mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le)

lemma abs_aTilde_le (hlam : S.lam ≤ S.bounds.lamFp) (X : ℝ) :
    |PaperLib.WaterWave.GwFixedPoint.aTilde fp X| ≤
      (125 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * Real.exp (-|X|) := by
  set R₀ := ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x
  have hR_even : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by rw [← wfInv_wfReflect R₀, fp.hevenR]
  have hB : 0 ≤ S.m₁⁻¹ * S.bounds.MR := mul_nonneg (inv_nonneg.mpr S.hm₁.le) S.bounds.hMR_pos.le
  have hg := norm_kdvGreenPhys_le (contDiff_wfInv R₀).continuous hR_even hB
    (fp.norm_wfInv_R_le hlam) X
  have heq := congrArg (‖·‖) (aTilde_eq_kdvGreenPhys fp X)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg S.lam)] at heq
  rw [heq]; exact (mul_le_mul_of_nonneg_left hg (sq_nonneg S.lam)).trans_eq (by ring)

lemma abs_aTilde'_le (hlam : S.lam ≤ S.bounds.lamFp) (X : ℝ) :
    |PaperLib.WaterWave.GwFixedPoint.aTilde' fp X| ≤
      (300 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * Real.exp (-|X|) := by
  set R₀ := ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x
  have h1 : HasDerivAt (fun t ↦ (aTilde fp t : ℂ)) (aTilde' fp X : ℂ) X :=
    (hasDerivAt_aTilde fp X).ofReal_comp
  have h2 : HasDerivAt (fun t ↦ ((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhys (wfInv R₀) t)
      (((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhysDeriv (wfInv R₀) X) X :=
    (hasDerivAt_kdvGreenPhys (contDiff_wfInv R₀).continuous X).const_mul _
  rw [show (fun t ↦ (aTilde fp t : ℂ)) = fun t ↦ ((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhys (wfInv R₀) t
    from funext (aTilde_eq_kdvGreenPhys fp)] at h1
  have hder := congrArg (‖·‖) (h1.unique h2)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg S.lam)] at hder
  have hR_even : ∀ t, wfInv R₀ (-t) = wfInv R₀ t := fun t ↦ by rw [← wfInv_wfReflect R₀, fp.hevenR]
  have hB : 0 ≤ S.m₁⁻¹ * S.bounds.MR := mul_nonneg (inv_nonneg.mpr S.hm₁.le) S.bounds.hMR_pos.le
  have hg := norm_kdvGreenPhysDeriv_le (contDiff_wfInv R₀).continuous hR_even hB
    (fp.norm_wfInv_R_le hlam) X
  rw [hder]; exact (mul_le_mul_of_nonneg_left hg (sq_nonneg S.lam)).trans_eq (by ring)

private lemma hasDerivAt_aTilde'_loc (X : ℝ) : HasDerivAt (aTilde' fp) (aTilde'' fp X) X := by
  have hfun : aTilde' fp =
      fun t ↦ A' fp t - (-(S.M1Val / S.K1Val) * (kdvSechSq t * kdvTanh t)) := by
    ext t; rw [A'_eq]; ring
  have hd0 : HasDerivAt (fun t ↦ -(S.M1Val / S.K1Val) * (kdvSechSq t * kdvTanh t))
      ((S.M1Val / S.K1Val) * (kdvSechSq X - (3 / 2) * kdvSechSq X ^ 2)) X :=
    ((hasDerivAt_kdvSechSq_deriv X).const_mul (S.M1Val / S.K1Val)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring)
  rw [hfun]; refine ((hasDerivAt_A'_to_A'' fp X).sub hd0).congr_deriv ?_; rw [A''_eq_val]; ring

lemma abs_aTilde'_le_min (hlam : S.lam ≤ S.bounds.lamFp) {X : ℝ} (hX : 0 ≤ X) :
    |PaperLib.WaterWave.GwFixedPoint.aTilde' fp X| ≤
      (501 * Real.exp 1 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * min X 1 * Real.exp (-X) := by
  have hm1_pos := S.hm₁; have hMR_pos := S.bounds.hMR_pos
  have hB_nn : 0 ≤ S.m₁⁻¹ * S.bounds.MR :=
    mul_nonneg (inv_nonneg.mpr S.hm₁.le) S.bounds.hMR_pos.le
  rcases le_total X 1 with hX1 | h1X
  · have hdd : ∀ t : ℝ, |aTilde'' fp t| ≤ (501 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 := fun t ↦ by
      rw [aTilde''_eq fp t]
      have h13 : |1 - 3 * kdvSechSq t| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [kdvSechSq_nonneg t, kdvSechSq_le_one t]
      have he1 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))
      have htilde : |aTilde fp t| ≤ (125 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 :=
        (fp.abs_aTilde_le hlam t).trans (by
          simpa using mul_le_mul_of_nonneg_left he1 (by positivity))
      have hR : |S.M1Val⁻¹ * (wfInv (nlRKdVScaled0 S fp.x) t).re| ≤ S.m₁⁻¹ * S.bounds.MR := by
        rw [show S.M1Val⁻¹ * (wfInv (nlRKdVScaled0 S fp.x) t).re =
            (wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x) t).re by
          rw [wfInv_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]]
        have he2 : Real.exp (-(3 / 2) * |t|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
        exact (Complex.abs_re_le_norm _).trans ((fp.norm_wfInv_R_le hlam t).trans
          (by simpa using mul_le_mul_of_nonneg_left he2 hB_nn))
      refine (abs_add_le _ _).trans ?_
      rw [mul_assoc (S.lam ^ 2), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
      have hmul1 := mul_le_mul h13 htilde (abs_nonneg _) (by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_left hR (sq_nonneg S.lam)
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_aTilde'_loc fp t).hasDerivWithinAt)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hdd t) convex_univ (mem_univ 0) (mem_univ X)
    rw [aTilde'_zero fp, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hX] at hmvt
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-X) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [min_eq_left hX1]
    calc |aTilde' fp X| ≤ (501 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * X * 1 := by linarith
      _ ≤ (501 * S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * X * (Real.exp 1 * Real.exp (-X)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  · rw [min_eq_right h1X, mul_one]
    have h1 := fp.abs_aTilde'_le hlam X; rw [abs_of_nonneg hX] at h1
    have h300 : 300 ≤ 501 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
    have hfac : 0 ≤ (S.m₁⁻¹ * S.bounds.MR) * S.lam ^ 2 * Real.exp (-X) := by positivity
    nlinarith

private lemma norm_wfInv_Vp0_le (X : ℝ) :
    ‖wfInv (stateVp0 fp.x) X‖ ≤ S.bounds.Rv * Real.exp (-(3 / 2) * |X|) := by
  exact (wfInv_even_decay_gen (hsym fp).even_fluxP0 (hsym fp).weight_fluxP X).trans
    (mul_le_mul_of_nonneg_right fp.hx_mem.2.2.2.1 (Real.exp_pos _).le)

lemma abs_Vpre_le (X : ℝ) {p : ℝ} :
    |PaperLib.WaterWave.GwFixedPoint.Vpre fp X p| ≤
      S.bounds.Rv * Real.exp (-(3 / 2) * |X|) := by
  rw [PaperLib.WaterWave.GwFixedPoint.Internal.Vpre_eq fp X p]
  exact (Complex.abs_re_le_norm _).trans ((norm_evalClamped_le _ p).trans (fp.norm_wfInv_Vp0_le X))

lemma abs_Vre_le (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |PaperLib.WaterWave.GwFixedPoint.Vre fp X p| ≤
      S.bounds.Rv * p * Real.exp (-(3 / 2) * |X|) := by
  rw [Vre_eq_intSlice fp X hp]
  calc |(intSliceCLM p (wfInv (stateVp0 fp.x) X)).re|
      ≤ p * ‖wfInv (stateVp0 fp.x) X‖ :=
        (Complex.abs_re_le_norm _).trans (norm_intSliceCLM_le hp.1 _)
    _ ≤ p * (S.bounds.Rv * Real.exp (-(3 / 2) * |X|)) :=
        mul_le_mul_of_nonneg_left (fp.norm_wfInv_Vp0_le X) hp.1
    _ = _ := by ring

lemma abs_VXre_le (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |PaperLib.WaterWave.GwFixedPoint.VXre fp X p| ≤
      10 * S.bounds.Rv * p * Real.exp (-(3 / 2) * |X|) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t →
      |VXre fp t p| ≤ 10 * S.bounds.Rv * p * Real.exp (-(3 / 2) * t) by
    rcases le_total 0 X with hX | hX
    · simpa only [abs_of_nonneg hX] using hpos X hX
    · have hneg : |VXre fp X p| = |VXre fp (-X) p| := by rw [VXre_neg fp, abs_neg]
      rw [hneg, abs_of_nonpos hX]; exact hpos (-X) (neg_nonneg.mpr hX)
  intro t ht
  set vp₀ := fp.x.fluxP0
  set vp₃₂ := fp.x.fluxPW
  have hs : ∀ u : ℝ, wfInv vp₃₂ u = ((Real.exp ((3 / 2) * u) : ℝ) : ℂ) • wfInv vp₀ u :=
    (hsym fp).weight_fluxP
  have hRv : ‖vp₃₂‖ ≤ S.bounds.Rv := fp.hx_mem.2.2.2.1
  have hvp0_raw : ‖wfInv vp₀ t‖ ≤ S.bounds.Rv * Real.exp (-(3 / 2) * |t|) :=
    fp.norm_wfInv_Vp0_le t
  have hd_lhs := hasDerivAt_wfInv vp₃₂ t
  have hexp : HasDerivAt (fun u : ℝ ↦ ((Real.exp ((3 / 2) * u) : ℝ) : ℂ))
      (((3 / 2 : ℝ) : ℂ) * ((Real.exp ((3 / 2) * t) : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (3 / 2 : ℝ) * u) (3 / 2) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    simpa only [Complex.ofReal_mul, mul_comm] using h1.exp.ofReal_comp
  have hd_rhs : HasDerivAt
      (fun u ↦ ((Real.exp ((3 / 2) * u) : ℝ) : ℂ) • wfInv vp₀ u)
      (((Real.exp ((3 / 2) * t) : ℝ) : ℂ) •
        (((3 / 2 : ℝ) : ℂ) • wfInv vp₀ t + wfInv (wfMulFreq 2 vp₀) t)) t := by
    refine (hexp.smul (hasDerivAt_wfInv vp₀ t)).congr_deriv ?_; module
  rw [show wfInv vp₃₂ = fun u ↦ ((Real.exp ((3 / 2) * u) : ℝ) : ℂ) •
      wfInv vp₀ u from funext hs] at hd_lhs
  have heq := congrArg (fun v : StripSlice ↦ ((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) • v)
    (hd_lhs.unique hd_rhs)
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    show -(3 / 2) * t + 3 / 2 * t = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul] at heq
  have hsol : wfInv (wfMulFreq 2 vp₀) t =
      ((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) • wfInv (wfMulFreq 2 vp₃₂) t -
        ((3 / 2 : ℝ) : ℂ) • wfInv vp₀ t := by rw [heq]; abel
  have hnorm_vpx : ‖wfInv (wfMulFreq 2 vp₀) t‖ ≤
      10 * S.bounds.Rv * Real.exp (-(3 / 2) * t) := by
    rw [hsol]
    have h1 : ‖((Real.exp (-(3 / 2) * t) : ℝ) : ℂ) • wfInv (wfMulFreq 2 vp₃₂) t‖ ≤
        Real.exp (-(3 / 2) * t) * (2 * Real.pi * S.bounds.Rv) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((norm_wfInv_le _ t).trans ((norm_wfMulFreq_le _).trans
        (mul_le_mul_of_nonneg_left hRv (by positivity)))) (Real.exp_pos _).le
    have h2 : ‖((3 / 2 : ℝ) : ℂ) • wfInv vp₀ t‖ ≤
        (3 / 2) * (S.bounds.Rv * Real.exp (-(3 / 2) * t)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [abs_of_nonneg ht] at hvp0_raw
      exact mul_le_mul_of_nonneg_left hvp0_raw (by norm_num)
    have hpi : 2 * Real.pi + 3 / 2 ≤ 10 := by linarith [Real.pi_lt_d2]
    have hfac : 0 ≤ S.bounds.Rv * Real.exp (-(3 / 2) * t) :=
      mul_nonneg S.bounds.hRv_pos.le (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (by nlinarith)
  have hvx_eq : wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (stateVp0 fp.x))) t =
      wfInv (wfMulFreq 2 vp₀) t := by
    have h1 := PaperLib.WaterWave.hasDerivAt_wfInv_wfDeriv vp₀ 0 (by omega) t
    simp only [PaperLib.WaterWave.wfDeriv_zero, wfInv_embed] at h1
    exact h1.unique (hasDerivAt_wfInv vp₀ t)
  rw [VXre_eq_intSlice fp t hp, hvx_eq]
  exact (Complex.abs_re_le_norm _).trans ((norm_intSliceCLM_le hp.1 _).trans
    ((mul_le_mul_of_nonneg_left hnorm_vpx hp.1).trans_eq (by ring)))

lemma abs_VXre_le_min {X : ℝ} (hX : 0 ≤ X) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |PaperLib.WaterWave.GwFixedPoint.VXre fp X p| ≤
      (100 * Real.exp (3 / 2) * S.bounds.Rv) * p * min X 1 * Real.exp (-(3 / 2) * X) := by
  have hRv_nn : 0 ≤ S.bounds.Rv := S.bounds.hRv_pos.le
  rcases le_total X 1 with hX1 | h1X
  · have hder : ∀ t : ℝ, HasDerivAt (fun u ↦ VXre fp u p)
        (intSliceCLM p (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3)
          (stateVp0 fp.x))) t)).re t := fun t ↦ by
      rw [show (fun u ↦ VXre fp u p) = fun u ↦ (intSliceCLM p (wfInv (wfDeriv 1 0
          (wfEmbed (by omega : 0 + 1 ≤ 3) (stateVp0 fp.x))) u)).re from
        funext fun u ↦ VXre_eq_intSlice fp u hp]
      exact hasDerivAt_intSlice_wfInv_re_wfDeriv_loc (stateVp0 fp.x) 1 (by omega) t p
    have hpi2 : (2 * Real.pi) * (2 * Real.pi) ≤ 100 := by
      have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
    have hbd : ∀ t : ℝ, |(intSliceCLM p (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3)
          (stateVp0 fp.x))) t)).re| ≤ 100 * S.bounds.Rv * p := fun t ↦ by
      have hn : ‖wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))‖ ≤
          100 * S.bounds.Rv := by
        have hle := (norm_wfDeriv_le 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) (stateVp0 fp.x))).trans
          (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity))
        rw [sq] at hle
        exact hle.trans (mul_le_mul hpi2 (norm_stateVp0_le fp) (norm_nonneg _) (by norm_num))
      exact (Complex.abs_re_le_norm _).trans ((norm_intSliceCLM_le hp.1 _).trans
        ((mul_le_mul_of_nonneg_left ((norm_wfInv_le _ t).trans hn) hp.1).trans_eq (by ring)))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hder t).hasDerivWithinAt)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hbd t) convex_univ (mem_univ 0) (mem_univ X)
    rw [VXre_zero_X fp p, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hX] at hmvt
    have hexp : 1 ≤ Real.exp (3 / 2) * Real.exp (-(3 / 2) * X) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [min_eq_left hX1]
    calc |VXre fp X p| ≤ 100 * S.bounds.Rv * p * X * 1 := by linarith
      _ ≤ 100 * S.bounds.Rv * p * X * (Real.exp (3 / 2) * Real.exp (-(3 / 2) * X)) :=
          mul_le_mul_of_nonneg_left hexp (have := hp.1; by positivity)
      _ = _ := by ring
  · rw [min_eq_right h1X, mul_one]
    have h1 := fp.abs_VXre_le X hp; rw [abs_of_nonneg hX] at h1
    have h10 : 10 ≤ 100 * Real.exp (3 / 2) := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hfac : 0 ≤ S.bounds.Rv * p * Real.exp (-(3 / 2) * X) :=
      mul_nonneg (mul_nonneg hRv_nn hp.1) (Real.exp_pos _).le
    nlinarith

/-! ### Part 3: Uniform $C^1$ Decay, Smallness, and Solitary Wave Geometry -/

/-- Combined exponential $C^1(\overline{S})$ decay bound for `h fp` relative to the laminar stream.
-/
theorem c1_exp_decay (hlam : S.lam ≤ S.bounds.lamFp) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |PaperLib.WaterWave.GwFixedPoint.h fp q p -
        laminarHeightProfile (vorticityPrimitive S.ω) S.s p| +
      |stripDerivQ (PaperLib.WaterWave.GwFixedPoint.h fp) q p| +
      |stripDerivP (PaperLib.WaterWave.GwFixedPoint.h fp) q p -
        laminarDerivProfile (vorticityPrimitive S.ω) S.s p| ≤
      S.lam ^ 2 * gwC1Const S.bounds * Real.exp (-S.lam * |q|) := by
  set X := S.lam * q
  have hXabs : |X| = S.lam * |q| := by rw [abs_mul, abs_of_pos S.hlam_pos]
  have hlam2_le1 : S.lam ^ 2 ≤ 1 := by have hl := S.hlam_sq.trans (min_le_right _ _); linarith
  have hlam_le1 : S.lam ≤ 1 := by nlinarith [S.hlam_pos]
  have hexp32 : Real.exp (-(3 / 2) * |X|) ≤ Real.exp (-|X|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg X])
  have hMK : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
    div_le_div₀ (S.hm₁.trans_le S.hM₁).le S.hM1Val_hi S.hk₁ S.hK1Val_lo
  have hm1_pos := S.hm₁; have hMR_pos := S.bounds.hMR_pos; have hRv_pos := S.bounds.hRv_pos
  have hMK_nn : 0 ≤ S.M₁ / S.k₁ := div_nonneg (S.hm₁.trans_le S.hM₁).le S.hk₁.le
  have hCφ_nn : 0 ≤ S.Cφ := (S.hcφ.trans_le S.hCφ).le
  have hphi_abs : |S.φ p| ≤ S.Cφ := by
    rw [abs_of_nonneg (le_trans (mul_nonneg S.hcφ.le hp.1) (S.hφ_bdd p hp).1)]
    exact (S.hφ_bdd p hp).2.1
  have hphid_abs : |derivWithin S.φ (Icc (0 : ℝ) 1) p| ≤ S.Cφ := by
    rw [abs_of_nonneg (S.hcφ.le.trans (S.hφ_bdd p hp).2.2.1)]; exact (S.hφ_bdd p hp).2.2.2.1
  have hB_nn : 0 ≤ S.m₁⁻¹ * S.bounds.MR := mul_nonneg (inv_nonneg.mpr S.hm₁.le) hMR_pos.le
  set K := 4 * (S.M₁ / S.k₁) + 300 * S.m₁⁻¹ * S.bounds.MR
  set M := K * S.Cφ + 10 * S.bounds.Rv
  have hfac : 0 ≤ (S.m₁⁻¹ * S.bounds.MR) * Real.exp (-|X|) := mul_nonneg hB_nn (Real.exp_pos _).le
  have hA : |A fp X| ≤ K * Real.exp (-|X|) := by
    rw [A_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le),
      abs_of_nonneg (kdvSechSq_nonneg X)]
    have hs := mul_le_mul hMK (kdvSechSq_le_four_exp X) (kdvSechSq_nonneg X) hMK_nn
    have ht := fp.abs_aTilde_le hlam X; nlinarith
  have hA' : |A' fp X| ≤ K * Real.exp (-|X|) := by
    rw [A'_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)]
    have hst : |kdvSechSq X * kdvTanh X| ≤ 4 * Real.exp (-|X|) := by
      rw [abs_mul, abs_of_nonneg (kdvSechSq_nonneg X)]
      simpa using mul_le_mul (kdvSechSq_le_four_exp X) (abs_kdvTanh_le_one X)
        (abs_nonneg _) (by positivity)
    have h1 := mul_le_mul hMK hst (abs_nonneg _) hMK_nn
    have ht := fp.abs_aTilde'_le hlam X; nlinarith
  have hV : |Vre fp X p| ≤ 10 * S.bounds.Rv * Real.exp (-|X|) :=
    (fp.abs_Vre_le X hp).trans (mul_le_mul (by nlinarith [hp.2]) hexp32 (Real.exp_pos _).le
      (by positivity))
  have hVp : |Vpre fp X p| ≤ 10 * S.bounds.Rv * Real.exp (-|X|) :=
    (fp.abs_Vpre_le X).trans (mul_le_mul (by linarith) hexp32 (Real.exp_pos _).le
      (by positivity))
  have hVX : |VXre fp X p| ≤ 10 * S.bounds.Rv * Real.exp (-|X|) :=
    (fp.abs_VXre_le X hp).trans (mul_le_mul (by nlinarith [hp.2]) hexp32 (Real.exp_pos _).le
      (by positivity))
  have hcomb : ∀ a b φv : ℝ, |a| ≤ K * Real.exp (-|X|) → |φv| ≤ S.Cφ →
      |b| ≤ 10 * S.bounds.Rv * Real.exp (-|X|) →
      |a * φv + S.lam ^ 2 * b| ≤ M * Real.exp (-|X|) := fun a b φv ha hφv hb ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
    have h1 := mul_le_mul ha hφv (abs_nonneg _) (by positivity)
    have h2 : S.lam ^ 2 * |b| ≤ 10 * S.bounds.Rv * Real.exp (-|X|) := by
      simpa using mul_le_mul hlam2_le1 hb (abs_nonneg _) zero_le_one
    linarith
  have h1 : |h fp q p - laminarHeightProfile (vorticityPrimitive S.ω) S.s p| ≤
      S.lam ^ 2 * M * Real.exp (-|X|) := by
    rw [h_apply, S.H_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
    calc S.lam ^ 2 * |A fp X * S.φ p + S.lam ^ 2 * Vre fp X p|
        ≤ S.lam ^ 2 * (M * Real.exp (-|X|)) :=
          mul_le_mul_of_nonneg_left (hcomb _ _ _ hA hphi_abs hV) (sq_nonneg _)
      _ = _ := by ring
  have h2 : |stripDerivQ (h fp) q p| ≤ S.lam ^ 2 * M * Real.exp (-|X|) := by
    rw [stripDerivQ_h fp q hp, abs_mul, abs_of_nonneg (pow_nonneg S.hlam_pos.le 3)]
    have hlam3 : S.lam ^ 3 ≤ S.lam ^ 2 := by nlinarith [sq_nonneg S.lam]
    calc S.lam ^ 3 * |A' fp X * S.φ p + S.lam ^ 2 * VXre fp X p|
        ≤ S.lam ^ 2 * (M * Real.exp (-|X|)) :=
          mul_le_mul hlam3 (hcomb _ _ _ hA' hphi_abs hVX) (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h3 : |stripDerivP (h fp) q p - laminarDerivProfile (vorticityPrimitive S.ω) S.s p| ≤
      S.lam ^ 2 * M * Real.exp (-|X|) := by
    rw [stripDerivP_h fp q hp, S.a_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (sq_nonneg S.lam)]
    calc S.lam ^ 2 * |A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p|
        ≤ S.lam ^ 2 * (M * Real.exp (-|X|)) :=
          mul_le_mul_of_nonneg_left (hcomb _ _ _ hA hphid_abs hVp) (sq_nonneg _)
      _ = _ := by ring
  have hM_eq : gwC1Const S.bounds = 3 * M := by
    rw [gwC1Const_def, S.bounds_M₁, S.bounds_k₁, S.bounds_m₁, S.bounds_Cφ]
  rw [hM_eq, show -S.lam * |q| = -|X| by rw [hXabs]; ring]
  linarith

/-- Uniform $C^1(\overline{S})$ convergence of `h fp` to the laminar stream at infinity. -/
theorem tendstoLaminarInStripAtInfty (hlam : S.lam ≤ S.bounds.lamFp) :
    TendstoLaminarInStripAtInfty (vorticityPrimitive S.ω) S.s
      (PaperLib.WaterWave.GwFixedPoint.h fp) := by
  rw [tendstoLaminarInStripAtInfty_iff]; intro ε hε
  set C := S.lam ^ 2 * gwC1Const S.bounds
  have hC : 0 < C := mul_pos (sq_pos_of_pos S.hlam_pos) (gwC1Const_pos S.bounds)
  refine ⟨Real.log (C / ε + 1) / S.lam, fun q hq p hp ↦ ?_⟩
  have hlt : C * Real.exp (-S.lam * |q|) < ε := by
    have hlog_le : Real.log (C / ε + 1) ≤ S.lam * |q| := by
      have hm := mul_le_mul_of_nonneg_left hq S.hlam_pos.le
      rwa [mul_div_cancel₀ _ S.hlam_pos.ne'] at hm
    have hexp_le : Real.exp (-S.lam * |q|) ≤ (C / ε + 1)⁻¹ := by
      rw [show -S.lam * |q| = -(S.lam * |q|) by ring, Real.exp_neg]
      rw [← Real.exp_log (by positivity : 0 < C / ε + 1)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_le)
    calc C * Real.exp (-S.lam * |q|) ≤ C * (C / ε + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hC.le
      _ < C * (C / ε)⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ (div_pos hC hε) (by linarith)) hC
      _ = ε := by field_simp [hC.ne', hε.ne']
  have hsum := (fp.c1_exp_decay hlam q hp).trans_lt hlt
  refine ⟨by linarith [abs_nonneg (stripDerivQ (h fp) q p),
      abs_nonneg (stripDerivP (h fp) q p - laminarDerivProfile (vorticityPrimitive S.ω) S.s p)],
    by linarith [abs_nonneg (h fp q p - laminarHeightProfile (vorticityPrimitive S.ω) S.s p),
      abs_nonneg (stripDerivP (h fp) q p - laminarDerivProfile (vorticityPrimitive S.ω) S.s p)],
    by linarith [abs_nonneg (h fp q p - laminarHeightProfile (vorticityPrimitive S.ω) S.s p),
      abs_nonneg (stripDerivQ (h fp) q p)]⟩

/-- Uniform $C^1(\overline{S})$ closeness `< ε` from the explicit threshold
`S.lam ^ 2 * gwC1Const S.bounds < ε`. -/
theorem c1_close_of_lam_bound (hlam : S.lam ≤ S.bounds.lamFp) {ε : ℝ}
    (hε_lam : S.lam ^ 2 * gwC1Const S.bounds < ε) (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |PaperLib.WaterWave.GwFixedPoint.h fp q p -
        laminarHeightProfile (vorticityPrimitive S.ω) S.s p| +
      |stripDerivQ (PaperLib.WaterWave.GwFixedPoint.h fp) q p| +
      |stripDerivP (PaperLib.WaterWave.GwFixedPoint.h fp) q p -
        laminarDerivProfile (vorticityPrimitive S.ω) S.s p| < ε := by
  have he : Real.exp (-S.lam * |q|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [S.hlam_pos, abs_nonneg q])
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg S.lam) (gwC1Const_pos S.bounds).le)
  linarith [fp.c1_exp_decay hlam q hp]

/-- Symmetric monotone solitary wave of positive elevation centered at $q_0 = 0$ under the
explicit elevation and monotonicity thresholds on `S.lam`. -/
theorem isSymmetricMonotoneSolitaryOnStrip_of_lam_bound
    (hlam : S.lam ≤ S.bounds.lamFp)
    (helev : S.lam ^ 2 * gwElevConst S.bounds < (S.m₁ / S.K₁) * S.cφ)
    (hmono : S.lam ^ 2 * gwMonoConst S.bounds < (S.m₁ / S.K₁) * S.cφ / 4) :
    IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive S.ω) S.s
      (PaperLib.WaterWave.GwFixedPoint.h fp) 0 := by
  rw [isSymmetricMonotoneSolitaryOnStrip_iff]
  have hm1_pos := S.hm₁; have hMR_pos := S.bounds.hMR_pos; have hRv_pos := S.bounds.hRv_pos
  have hMK_lo : S.m₁ / S.K₁ ≤ S.M1Val / S.K1Val :=
    div_le_div₀ S.hM1Val_pos.le S.hM1Val_lo S.hK1Val_pos S.hK1Val_hi
  refine ⟨fun q p _ ↦ by simpa only [mul_zero, zero_sub] using h_neg fp q p,
    fun q p hp ↦ ?_, fun q hq p hp ↦ ?_⟩
  · have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩; set X := S.lam * q
    have hphi_lo : S.cφ * p ≤ S.φ p := (S.hφ_bdd p hpIcc).1
    have hphi_hi : S.φ p ≤ S.Cφ * p := phi_le_Cφ_mul_p (S := S) hpIcc
    have hphi_nn : 0 ≤ S.φ p := le_trans (mul_nonneg S.hcφ.le hp.1.le) hphi_lo
    have h1 := mul_le_mul hMK_lo (exp_le_kdvSechSq X) (Real.exp_pos _).le
      (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)
    have hmain : (S.m₁ / S.K₁) * S.cφ * p * Real.exp (-|X|) ≤
        (S.M1Val / S.K1Val) * kdvSechSq X * S.φ p :=
      ((mul_le_mul h1 hphi_lo (mul_nonneg S.hcφ.le hp.1.le)
        (mul_nonneg (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)
          (kdvSechSq_nonneg X))).trans_eq (by ring)).trans_eq' (by ring)
    have hrem1 : |aTilde fp X * S.φ p| ≤
        S.lam ^ 2 * (125 * S.m₁⁻¹ * S.bounds.MR * S.Cφ) * p * Real.exp (-|X|) := by
      rw [abs_mul, abs_of_nonneg hphi_nn]
      exact (mul_le_mul (fp.abs_aTilde_le hlam X) hphi_hi hphi_nn (by positivity)).trans_eq
        (by ring)
    have he : Real.exp (-(3 / 2) * |X|) ≤ Real.exp (-|X|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg X])
    have hrem2 : |S.lam ^ 2 * Vre fp X p| ≤ S.lam ^ 2 * S.bounds.Rv * p * Real.exp (-|X|) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
      exact (mul_le_mul_of_nonneg_left ((fp.abs_Vre_le X hpIcc).trans
        (mul_le_mul_of_nonneg_left he (mul_nonneg hRv_pos.le hp.1.le))) (sq_nonneg _)).trans_eq
        (by ring)
    have hgap : 0 < ((S.m₁ / S.K₁) * S.cφ - S.lam ^ 2 * gwElevConst S.bounds) *
        (p * Real.exp (-|X|)) := mul_pos (sub_pos.mpr helev) (mul_pos hp.1 (Real.exp_pos _))
    rw [gwElevConst_def, S.bounds_m₁, S.bounds_Cφ] at hgap
    have hin : 0 < A fp X * S.φ p + S.lam ^ 2 * Vre fp X p := by
      rw [A_eq, add_mul]
      linarith [neg_abs_le (aTilde fp X * S.φ p), neg_abs_le (S.lam ^ 2 * Vre fp X p)]
    rw [h_apply, S.H_eq]; linarith [mul_pos (sq_pos_of_pos S.hlam_pos) hin]
  · have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
    set X := S.lam * q; have hX : 0 < X := mul_pos S.hlam_pos hq
    have hmin_pos : 0 < min X 1 := lt_min hX zero_lt_one
    have hphi_lo : S.cφ * p ≤ S.φ p := (S.hφ_bdd p hpIcc).1
    have hphi_hi : S.φ p ≤ S.Cφ * p := phi_le_Cφ_mul_p (S := S) hpIcc
    have hphi_nn : 0 ≤ S.φ p := le_trans (mul_nonneg S.hcφ.le hp.1.le) hphi_lo
    have h1 := mul_le_mul hMK_lo (kdvSechSq_mul_kdvTanh_ge hX.le)
      (mul_nonneg (div_nonneg hmin_pos.le (by norm_num)) (Real.exp_pos _).le)
      (div_nonneg S.hM1Val_pos.le S.hK1Val_pos.le)
    have hmain : (S.m₁ / S.K₁) * S.cφ / 4 * p * min X 1 * Real.exp (-X) ≤
        (S.M1Val / S.K1Val) * (kdvSechSq X * kdvTanh X) * S.φ p :=
      ((mul_le_mul h1 hphi_lo (mul_nonneg S.hcφ.le hp.1.le)
        (le_trans (mul_nonneg (div_nonneg S.hm₁.le (S.hk₁.trans_le S.hK₁).le)
          (mul_nonneg (div_nonneg hmin_pos.le (by norm_num)) (Real.exp_pos _).le)) h1)).trans_eq
        (by ring)).trans_eq' (by ring)
    have hrem1 : |aTilde' fp X * S.φ p| ≤
        S.lam ^ 2 * (501 * Real.exp 1 * S.m₁⁻¹ * S.bounds.MR * S.Cφ) *
          p * min X 1 * Real.exp (-X) := by
      rw [abs_mul, abs_of_nonneg hphi_nn]
      exact (mul_le_mul (fp.abs_aTilde'_le_min hlam hX.le) hphi_hi hphi_nn (by positivity)).trans_eq
        (by ring)
    have he : Real.exp (-(3 / 2) * X) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
    have hrem2 : |S.lam ^ 2 * VXre fp X p| ≤
        S.lam ^ 2 * (100 * Real.exp (3 / 2) * S.bounds.Rv) * p * min X 1 * Real.exp (-X) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg S.lam)]
      exact (mul_le_mul_of_nonneg_left ((fp.abs_VXre_le_min hX.le hpIcc).trans
        (mul_le_mul_of_nonneg_left he (have := hp.1.le; by positivity)))
        (sq_nonneg _)).trans_eq (by ring)
    have hgap : 0 < ((S.m₁ / S.K₁) * S.cφ / 4 - S.lam ^ 2 * gwMonoConst S.bounds) *
        (p * min X 1 * Real.exp (-X)) :=
      mul_pos (sub_pos.mpr hmono) (mul_pos (mul_pos hp.1 hmin_pos) (Real.exp_pos _))
    rw [gwMonoConst_def, S.bounds_m₁, S.bounds_Cφ] at hgap
    have hin : A' fp X * S.φ p + S.lam ^ 2 * VXre fp X p < 0 := by
      rw [A'_eq, add_mul, neg_mul]
      linarith [le_abs_self (aTilde' fp X * S.φ p), le_abs_self (S.lam ^ 2 * VXre fp X p)]
    rw [stripDerivQ_h fp q hpIcc]; exact mul_neg_of_pos_of_neg (pow_pos S.hlam_pos 3) hin

end GwFixedPoint

end WaterWave
