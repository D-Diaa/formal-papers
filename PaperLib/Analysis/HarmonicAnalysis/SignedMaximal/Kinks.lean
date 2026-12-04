module

public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.HarmonicAnalysis.SignedMaximal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.HarmonicAnalysis.SignedMaximal.Regularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Radial Bump Monotonicity, Double-Bump Kinks, and Second-Derivative Obstructions

Strict radial monotonicity of `PaperLib.MeasureTheory.signedMaximal1D` for smooth even bumps,
flat-top sharpness, exterior differentiability, double-bump kinks for
`PaperLib.MeasureTheory.signedMaximal1D` and `PaperLib.MeasureTheory.centeredSignedMaximal1D`,
and refutation of global $L^p$ ($1 \le p \le \infty$) second-derivative bounds on `ℝ`.

## Main results

* Monotonicity & sharpness:
  `PaperLib.MeasureTheory.strictAntiOn_Icc_zero_one_normalizedRadialBump`,
  `PaperLib.MeasureTheory.strictAntiOn_Ici_one_signedMaximal1D_of_even_antitoneOn`,
  `PaperLib.MeasureTheory.strictMonoOn_Iic_neg_one_signedMaximal1D_of_even_antitoneOn`,
  `PaperLib.MeasureTheory.strictAntiOn_Ici_signedMaximal1D_of_even_strictAntiOn`,
  `PaperLib.MeasureTheory.strictMonoOn_Iic_signedMaximal1D_of_even_strictAntiOn`,
  `PaperLib.MeasureTheory.exists_smooth_even_antitoneOn_bump_not_strictMonoOn_signedMaximal1D`.
* Exterior differentiability & kinks:
  `PaperLib.MeasureTheory.differentiableAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn`,
  `PaperLib.MeasureTheory.deriv_signedMaximal1D_neg_of_one_lt_of_even_strictAntiOn`,
  `PaperLib.MeasureTheory.deriv_signedMaximal1D_neg_eq_neg`,
  `PaperLib.MeasureTheory.hasDerivWithinAt_signedMaximal1D_doubleBump_two_Iic_zero`,
  `PaperLib.MeasureTheory.hasDerivWithinAt_signedMaximal1D_doubleBump_two_Ici_zero`,
  `PaperLib.MeasureTheory.not_differentiableAt_zero_signedMaximal1D_doubleBump_two`,
  `PaperLib.MeasureTheory.exists_not_differentiableAt_centeredSignedMaximal1D_doubleBump_two`.
* $L^p$ second-derivative failure:
  `PaperLib.MeasureTheory.not_exists_memLp_secondDeriv_signedMaximal1D_doubleBump_two`,
  `PaperLib.MeasureTheory.not_exists_memLp_secondDeriv_signedMaximal1D_bound`,
  `PaperLib.MeasureTheory.not_exists_memLp_secondDeriv_centeredSignedMaximal1D_bound`.

## Implementation notes

* Smooth even bumps merely antitone on $(0, \infty)$ can plateau near $0$, making $\mathrm{M} g$
  constant on a subinterval of $(-1, 1)$; strict monotonicity holds on $(-\infty, -1]$ and
  $[1, \infty)$, and on half-lines when $g$ is strictly decreasing on $[0, 1]$.

## References

* J. M. Aldaz and J. Pérez Lázaro, *Functions of bounded variation, the derivative of the one
  dimensional maximal function, and applications to inequalities*, Trans. Amer. Math. Soc. **359**
  (2006), no. 5, 2443–2461, `doi:10.1090/s0002-9947-06-04347-9`.
* H. Tanaka, *A remark on the derivative of the one-dimensional Hardy-Littlewood maximal function*,
  Bull. Austral. Math. Soc. **65** (2002), no. 2, 253–258, `doi:10.1017/s0004972700020293`.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*, Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139047081`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, 2015, `doi:10.1201/b18333`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace PaperLib.MeasureTheory

section BumpMonotonicityAndKinks

/-- Strict radial decrease of the canonical 1D `normalizedRadialBump` on `[0, 1]`. -/
theorem strictAntiOn_Icc_zero_one_normalizedRadialBump :
    StrictAntiOn (normalizedRadialBump : ℝ → ℝ) (Icc 0 1) := fun u hu v hv huv ↦ by
  rw [normalizedRadialBump_apply, normalizedRadialBump_apply]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (integral_radialSmoothBump_pos (E := ℝ)))
  rw [radialSmoothBump_apply, radialSmoothBump_apply]
  have h1 : 1 - ‖v‖ ^ 2 < 1 - ‖u‖ ^ 2 := by
    rw [Real.norm_of_nonneg hu.1, Real.norm_of_nonneg hv.1]; nlinarith [hu.1, hv.1]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [show 1 - ‖(1 : ℝ)‖ ^ 2 = 0 by norm_num, expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos (by rw [Real.norm_of_nonneg hu.1]; nlinarith [hu.1])
  · have hv_pos : 0 < 1 - ‖v‖ ^ 2 := by rw [Real.norm_of_nonneg hv.1]; nlinarith [hv.1]
    simp only [expNegInvGlue, not_le.mpr hv_pos, not_le.mpr (hv_pos.trans h1), ↓reduceIte]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ hv_pos h1))

private lemma antitoneOn_Ici_of_continuous_antitoneOn_Ioi {g : ℝ → ℝ} (hg : Continuous g)
    (hanti : AntitoneOn g (Ioi 0)) : AntitoneOn g (Ici 0) := fun a ha b hb hab ↦ by
  rcases (mem_Ici.mp ha).eq_or_lt with rfl | ha_pos
  · rcases (mem_Ici.mp hb).eq_or_lt with rfl | hb_pos
    · exact le_rfl
    · refine ge_of_tendsto ((hg.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT hb_pos] with _ h using hanti h.1 hb_pos h.2.le
  · exact hanti ha_pos (ha_pos.trans_le hab) hab

private lemma antitoneOn_Ioi_of_strictAntiOn_Icc {g : ℝ → ℝ}
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    AntitoneOn g (Ioi 0) := fun u hu v hv huv ↦ by
  rcases le_or_gt v 1 with hv1 | hv1
  · exact hstrict.antitoneOn ⟨(mem_Ioi.mp hu).le, huv.trans hv1⟩ ⟨(mem_Ioi.mp hv).le, hv1⟩ huv
  · rw [hsupp v (le_abs.mpr (Or.inl hv1.le))]
    rcases le_or_gt u 1 with hu1 | hu1
    · exact hsupp 1 (by norm_num) ▸
        hstrict.antitoneOn ⟨(mem_Ioi.mp hu).le, hu1⟩ ⟨zero_le_one, le_rfl⟩ hu1
    · rw [hsupp u (le_abs.mpr (Or.inl hu1.le))]

private lemma even_abs_apply {g : ℝ → ℝ} (heven : ∀ t : ℝ, g (-t) = g t) (t : ℝ) : g |t| = g t := by
  rcases le_or_gt 0 t with ht | ht <;> [rw [abs_of_nonneg ht]; rw [abs_of_neg ht, heven]]

private lemma signedMaximal1D_even {g : ℝ → ℝ} (heven : ∀ t : ℝ, g (-t) = g t) (x : ℝ) :
    signedMaximal1D g (-x) = signedMaximal1D g x := by
  simpa [funext heven] using (signedMaximal1D_comp_neg g x).symm

private lemma nonneg_of_even_antitoneOn_supp {g : ℝ → ℝ} (hg_cont : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hanti : AntitoneOn g (Ioi 0))
    (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) (t : ℝ) : 0 ≤ g t := by
  rw [← even_abs_apply heven t]
  rcases le_or_gt |t| 1 with h1 | h1
  · exact hsupp 1 (by norm_num) ▸
      antitoneOn_Ici_of_continuous_antitoneOn_Ioi hg_cont hanti (abs_nonneg t) zero_le_one h1
  · rw [hsupp |t| (by rw [abs_abs]; exact h1.le)]

private lemma monotoneOn_Iio_of_even_antitoneOn {g : ℝ → ℝ} (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) : MonotoneOn g (Iio 0) := fun u _ v hv huv ↦
  heven u ▸ heven v ▸ hanti (neg_pos.mpr hv) (neg_pos.mpr (huv.trans_lt hv)) (neg_le_neg huv)

private lemma eSignedMaximal1D_ne_top_of_even_antitoneOn {g : ℝ → ℝ} (hg_cont : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hanti : AntitoneOn g (Ioi 0)) (x : ℝ) :
    eSignedMaximal1D g x ≠ ⊤ :=
  eSignedMaximal1D_ne_top_of_unimodal hg_cont.locallyIntegrable hg_cont.continuousAt
    (monotoneOn_Iio_of_even_antitoneOn heven hanti) hanti x

private lemma exists_nonpos_attained_of_even_antitoneOn {g : ℝ → ℝ} (hg_cont : Continuous g)
    (heven : ∀ t : ℝ, g (-t) = g t) (hanti : AntitoneOn g (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ∃ a ∈ Icc (-x) 0, intervalAvg g a x = signedMaximal1D g x := by
  obtain ⟨a, ha_Icc, ha_max⟩ := (isCompact_Icc (a := -x) (b := 0)).exists_isMaxOn
    ⟨0, by linarith, le_rfl⟩ (f := fun y ↦ intervalAvg g y x) fun _ hy ↦
      (continuousAt_intervalAvg_left hg_cont.locallyIntegrable
        (hy.2.trans_lt hx).ne).continuousWithinAt
  have hfin := eSignedMaximal1D_ne_top_of_even_antitoneOn hg_cont heven hanti x
  refine ⟨a, ha_Icc, le_antisymm
    (intervalAvg_le_signedMaximal1D_of_ne hg_cont.locallyIntegrable (ha_Icc.2.trans_lt hx).ne hfin)
    (EReal.coe_le_coe_iff.mp ?_)⟩
  rw [coe_signedMaximal1D hfin,
    eSignedMaximal1D_eq_iSup_nonpos_of_antitoneOn hg_cont.locallyIntegrable hanti hx]
  refine iSup_le fun y ↦ iSup_le fun hy0 ↦ EReal.coe_le_coe_iff.mpr ?_
  by_cases hyx : -x ≤ y
  · exact ha_max ⟨hyx, hy0⟩
  · push Not at hyx
    have hanti_Ici := antitoneOn_Ici_of_continuous_antitoneOn_Ioi hg_cont hanti
    have hl := intervalAvg_le_const hyx.ne (hg_cont.intervalIntegrable y (-x)) fun t ht ↦ by
      rw [uIcc_of_le hyx.le] at ht; rw [← heven t]
      exact hanti_Ici (mem_Ici.mpr hx.le) (mem_Ici.mpr (by linarith [ht.2])) (by linarith [ht.2])
    have hr := const_le_intervalAvg (by linarith) (hg_cont.intervalIntegrable (-x) x) fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht; rw [← even_abs_apply heven t]
      exact hanti_Ici (abs_nonneg t) hx.le (abs_le.mpr ⟨ht.1, ht.2⟩)
    exact ((intervalAvg_le_max_split hyx (by linarith) (hg_cont.intervalIntegrable y (-x))
      (hg_cont.intervalIntegrable (-x) x)).trans (max_le (hl.trans hr) le_rfl)).trans
        (ha_max ⟨le_rfl, by linarith⟩)

private lemma signedMaximal1D_lt_of_pos_of_exists_dilation_gt {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hex : ∃ s₀ ∈ Ioo (0 : ℝ) y, g (s₀ * (x / y)) > g s₀) :
    signedMaximal1D g y < signedMaximal1D g x := by
  have hy : 0 < y := hx.trans hxy
  have hanti_Ici := antitoneOn_Ici_of_continuous_antitoneOn_Ioi hg_cont hanti
  obtain ⟨a, ha_Icc, ha_eq⟩ := exists_nonpos_attained_of_even_antitoneOn hg_cont heven hanti hy
  let lam : ℝ := x / y
  have hlam_pos : 0 < lam := div_pos hx hy; have hlam_lt : lam < 1 := (div_lt_one hy).mpr hxy
  rw [← ha_eq]; refine lt_of_lt_of_le ?_ (intervalAvg_le_signedMaximal1D (a := lam * a) (b := x)
    hg_cont.locallyIntegrable (by nlinarith [ha_Icc.2]) le_rfl (by nlinarith [ha_Icc.2])
    (eSignedMaximal1D_ne_top_of_even_antitoneOn hg_cont heven hanti x))
  rw [show intervalAvg g (lam * a) x = intervalAvg (fun s ↦ g (lam * s)) a y by
      rw [intervalAvg_comp_mul g hlam_pos.ne' a y, show lam * y = x from div_mul_cancel₀ x hy.ne'],
    intervalAvg_apply, intervalAvg_apply]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (by linarith [ha_Icc.2] : 0 < y - a))
  obtain ⟨s₀, hs₀_Ioo, hs₀_gt⟩ := hex
  have hint_pos := intervalIntegral.integral_pos (f := fun s ↦ g (lam * s) - g s)
    (by linarith [ha_Icc.2] : a < y)
    ((hg_cont.comp (continuous_const.mul continuous_id)).sub hg_cont).continuousOn
    (fun s _ ↦ sub_nonneg.mpr <| by
      rw [← even_abs_apply heven s, ← even_abs_apply heven (lam * s), abs_mul, abs_of_pos hlam_pos]
      exact hanti_Ici (mul_nonneg hlam_pos.le (abs_nonneg s)) (abs_nonneg s)
        (mul_le_of_le_one_left (abs_nonneg s) hlam_lt.le))
    ⟨s₀, ⟨by linarith [ha_Icc.2, hs₀_Ioo.1], hs₀_Ioo.2.le⟩, by dsimp [lam]; rw [mul_comm]; linarith⟩
  rw [intervalIntegral.integral_sub (f := fun s ↦ g (lam * s)) (g := g)
    ((hg_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable a y)
    (hg_cont.intervalIntegrable a y)] at hint_pos; linarith

/-- Strict decrease of `signedMaximal1D g` on $[1, \infty)$ for any nonzero continuous even bump
$g$ nonincreasing on $(0, \infty)$ and vanishing on $\{|t| \ge 1\}$. -/
theorem strictAntiOn_Ici_one_signedMaximal1D_of_even_antitoneOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (hg0 : 0 < g 0) : StrictAntiOn (signedMaximal1D g) (Ici 1) := fun x hx y _ hxy ↦ by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hy_gt1 : 1 < y := (mem_Ici.mp hx).trans_lt hxy
  refine signedMaximal1D_lt_of_pos_of_exists_dilation_gt hg_cont heven hanti hx_pos hxy ?_
  by_contra hnone; push Not at hnone
  have hlam_pos : 0 < x / y := div_pos hx_pos (zero_lt_one.trans hy_gt1)
  have hlam_lt : x / y < 1 := (div_lt_one (zero_lt_one.trans hy_gt1)).mpr hxy
  have hpow0 : ∀ k : ℕ, g ((x / y) ^ k) = 0 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact hsupp 1 (by norm_num)
    | succ k ih =>
      have hle_n := hnone ((x / y) ^ k)
        ⟨pow_pos hlam_pos k, (pow_le_one₀ hlam_pos.le hlam_lt.le).trans_lt hy_gt1⟩
      rw [← pow_succ, ih] at hle_n
      exact le_antisymm hle_n (nonneg_of_even_antitoneOn_supp hg_cont heven hanti hsupp _)
  linarith [tendsto_nhds_unique
    ((hg_cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt))
    (show Tendsto (fun k : ℕ ↦ g ((x / y) ^ k)) atTop (𝓝 (0 : ℝ)) by
      simpa only [hpow0] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)))]

/-- Symmetric strict increase of `signedMaximal1D g` on $(-\infty, -1]$. -/
theorem strictMonoOn_Iic_neg_one_signedMaximal1D_of_even_antitoneOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (hg0 : 0 < g 0) : StrictMonoOn (signedMaximal1D g) (Iic (-1)) := fun x hx y hy hxy ↦
  signedMaximal1D_even heven x ▸ signedMaximal1D_even heven y ▸
    strictAntiOn_Ici_one_signedMaximal1D_of_even_antitoneOn hg_cont heven hanti hsupp hg0
      (mem_Ici.mpr (by linarith [mem_Iic.mp hy]))
      (mem_Ici.mpr (by linarith [mem_Iic.mp hx])) (neg_lt_neg hxy)

/-- Strict decrease of `signedMaximal1D g` on $[0, \infty)$ when $g$ is strictly decreasing on
$[0, 1]$ and vanishes on $\{|t| \ge 1\}$. -/
theorem strictAntiOn_Ici_signedMaximal1D_of_even_strictAntiOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    StrictAntiOn (signedMaximal1D g) (Ici 0) := by
  have hanti := antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp
  have hmono := monotoneOn_Iio_of_even_antitoneOn heven hanti
  intro x hx y _ hxy
  let s₀ : ℝ := min y 1 / 2
  have hs₀_pos : 0 < s₀ := half_pos (lt_min ((mem_Ici.mp hx).trans_lt hxy) zero_lt_one)
  have hs₀_lt1 : s₀ < 1 := by dsimp [s₀]; linarith [min_le_right y 1]
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · obtain ⟨a, ha_Icc, ha_eq⟩ := exists_nonpos_attained_of_even_antitoneOn hg_cont heven hanti hxy
    rw [signedMaximal1D_zero_of_unimodal hg_cont.locallyIntegrable hg_cont.continuousAt hmono hanti,
      ← ha_eq, intervalAvg_apply]
    have hpos_int := intervalIntegral.integral_pos (f := fun t ↦ g 0 - g t)
      (by linarith [ha_Icc.2] : a < y) (continuous_const.sub hg_cont).continuousOn
      (fun t _ ↦ sub_nonneg.mpr (apply_le_zero_of_unimodal hg_cont.continuousAt hmono hanti t))
      ⟨s₀, ⟨by linarith [ha_Icc.2, hs₀_pos], by dsimp [s₀]; linarith [min_le_left y 1]⟩,
        sub_pos.mpr (hstrict ⟨le_rfl, zero_le_one⟩ ⟨hs₀_pos.le, hs₀_lt1.le⟩ hs₀_pos)⟩
    rw [intervalIntegral.integral_sub (f := fun _ ↦ g 0) (g := g)
      (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable a y),
      intervalIntegral.integral_const, smul_eq_mul] at hpos_int
    exact (inv_mul_lt_iff₀ (by linarith [ha_Icc.2] : 0 < y - a)).mpr (by linarith)
  · refine signedMaximal1D_lt_of_pos_of_exists_dilation_gt hg_cont heven hanti hx_pos hxy ?_
    have hlam_lt : x / y < 1 := (div_lt_one (hx_pos.trans hxy)).mpr hxy
    exact ⟨s₀, ⟨hs₀_pos, by dsimp [s₀]; linarith [min_le_left y 1]⟩, hstrict
      ⟨mul_nonneg hs₀_pos.le (div_pos hx_pos (hx_pos.trans hxy)).le,
        (mul_le_of_le_one_right hs₀_pos.le hlam_lt.le).trans hs₀_lt1.le⟩
      ⟨hs₀_pos.le, hs₀_lt1.le⟩ (mul_lt_of_lt_one_right hs₀_pos hlam_lt)⟩

/-- Symmetric strict increase of `signedMaximal1D g` on $(-\infty, 0]$. -/
theorem strictMonoOn_Iic_signedMaximal1D_of_even_strictAntiOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    StrictMonoOn (signedMaximal1D g) (Iic 0) := fun x hx y hy hxy ↦
  signedMaximal1D_even heven x ▸ signedMaximal1D_even heven y ▸
    strictAntiOn_Ici_signedMaximal1D_of_even_strictAntiOn hg_cont heven hstrict hsupp
      (mem_Ici.mpr (neg_nonneg.mpr hy)) (mem_Ici.mpr (neg_nonneg.mpr hx)) (neg_lt_neg hxy)

/-- Flat-top sharpness counterexample: a smooth even bump nonincreasing on $(0, \infty)$ with
support in $(-1, 1)$ and $g(0) > 0$ whose maximal function is constant on $(-1/2, 1/2)$ and
neither strictly increasing on $(-\infty, 0)$ nor strictly decreasing on $(0, \infty)$. -/
theorem exists_smooth_even_antitoneOn_bump_not_strictMonoOn_signedMaximal1D :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t : ℝ, g (-t) = g t) ∧ AntitoneOn g (Ioi 0) ∧
      tsupport g ⊆ Ioo (-1 : ℝ) 1 ∧ 0 < g 0 ∧
      (∃ c : ℝ, ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), signedMaximal1D g x = c) ∧
      ¬ StrictMonoOn (signedMaximal1D g) (Iio 0) ∧
      ¬ StrictAntiOn (signedMaximal1D g) (Ioi 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.smoothTransition (4 * ((1 / 2 : ℝ) - x ^ 2))
  have hg_cont : Continuous g := Real.smoothTransition.continuous.comp (by fun_prop)
  have hval : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), signedMaximal1D g x = 1 := fun x hx ↦ by
    have hub : eSignedMaximal1D g x ≤ (1 : EReal) := eSignedMaximal1D_le_of_forall_le
      hg_cont.locallyIntegrable (fun _ ↦ Real.smoothTransition.le_one _) x
    have havg1 : intervalAvg g (-1 / 2) (1 / 2) = 1 := by
      rw [intervalAvg_apply, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        exact Real.smoothTransition.one_of_one_le (by nlinarith [ht.1, ht.2]),
        intervalIntegral.integral_const, smul_eq_mul]; norm_num
    refine le_antisymm (by simpa [signedMaximal1D_def] using
        EReal.toReal_le_toReal hub (eSignedMaximal1D_ne_bot g x) (EReal.coe_ne_top 1))
      (havg1 ▸ intervalAvg_le_signedMaximal1D hg_cont.locallyIntegrable hx.1.le hx.2.le
        (by norm_num) (ne_top_of_le_ne_top (EReal.coe_ne_top 1) hub))
  refine ⟨g, Real.smoothTransition.contDiff.comp (by fun_prop), fun _ ↦ by dsimp [g]; ring_nf,
    fun _ hu _ _ _ ↦ Real.smoothTransition.monotone (by nlinarith [mem_Ioi.mp hu]),
    (closure_minimal (fun _ hx ↦ by_contra fun hnot ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hx (Real.smoothTransition.zero_of_nonpos (by rcases hnot with h | h <;> nlinarith)))
      (isClosed_Icc (a := -3 / 4) (b := 3 / 4))).trans
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    Real.smoothTransition.pos_of_pos (by norm_num),
    ⟨1, hval⟩,
    fun hsm ↦ lt_irrefl (1 : ℝ) <| by
      simpa only [hval (-1 / 3) (by norm_num), hval (-1 / 6) (by norm_num)] using
        hsm (by norm_num : (-1 / 3 : ℝ) ∈ Iio 0) (by norm_num : (-1 / 6 : ℝ) ∈ Iio 0) (by norm_num),
    fun hsa ↦ lt_irrefl (1 : ℝ) <| by
      simpa only [hval (1 / 3) (by norm_num), hval (1 / 6) (by norm_num)] using
        hsa (by norm_num : (1 / 6 : ℝ) ∈ Ioi 0) (by norm_num : (1 / 3 : ℝ) ∈ Ioi 0) (by norm_num)⟩

private lemma int_zero_on {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, f t = 0) :
    ∫ t in a..b, f t = 0 := intervalIntegral.integral_zero_ae <|
  Eventually.of_forall fun t ht ↦ h0 t (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc ht)

private lemma tail_avg_le_signedMaximal1D_of_one_lt {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    {x w : ℝ} (hx : 1 < x) (hw : w ≤ 0) :
    (∫ t in w..x, g t) = (∫ t in w..1, g t) ∧
      (x - w)⁻¹ * (∫ t in w..1, g t) ≤ signedMaximal1D g x := by
  have htail : (∫ t in w..x, g t) = ∫ t in w..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable w 1)
      (hg_cont.intervalIntegrable 1 x), int_zero_on hx.le fun t ht ↦
      hsupp t (le_abs.mpr (Or.inl ht.1)), add_zero]
  refine ⟨htail, ?_⟩
  simpa only [intervalAvg_apply, htail] using intervalAvg_le_signedMaximal1D
    hg_cont.locallyIntegrable (by linarith) le_rfl (by linarith : w < x)
    (eSignedMaximal1D_ne_top_of_even_antitoneOn hg_cont heven hanti x)

private lemma exists_attained_Icc_neg_one_zero_of_one_lt {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) {x : ℝ} (hx : 1 < x) :
    ∃ u ∈ Icc (-1 : ℝ) 0, signedMaximal1D g x = (x - u)⁻¹ * ∫ t in u..1, g t := by
  obtain ⟨b, hb_Icc, hb_eq⟩ :=
    exists_nonpos_attained_of_even_antitoneOn hg_cont heven hanti (zero_lt_one.trans hx)
  have htb := (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp hx hb_Icc.2).1
  rcases le_or_gt (-1 : ℝ) b with hb1 | hb1
  · exact ⟨b, ⟨hb1, hb_Icc.2⟩, by rw [← hb_eq, intervalAvg_apply, htb]⟩
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, le_antisymm ?_
      (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp hx (by norm_num)).2⟩
    rw [← hb_eq, intervalAvg_apply, htb, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable b (-1)) (hg_cont.intervalIntegrable (-1) 1), int_zero_on hb1.le
      fun t ht ↦ hsupp t (le_abs.mpr (Or.inr (by linarith [ht.2]))), zero_add]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
        nonneg_of_even_antitoneOn_supp hg_cont heven hanti hsupp t)

private lemma hasDerivAt_sub_inv {c w : ℝ} (h : c - w ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ (c - z)⁻¹) (((c - w) ^ 2)⁻¹) w := by
  convert (show HasDerivAt (fun z : ℝ ↦ c - z) (-1) w by
    simpa using (hasDerivAt_id w).const_sub c).inv h using 1; ring

private lemma exists_unique_crit_maximizer_of_one_lt {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    {x : ℝ} (hx : 1 < x) :
    ∃ u ∈ Ioo (-1 : ℝ) 0,
      signedMaximal1D g x = (x - u)⁻¹ * (∫ t in u..1, g t) ∧ (∫ t in u..1, g t) = (x - u) * g u ∧
      StrictAntiOn (fun w ↦ (∫ t in w..1, g t) - (x - w) * g w) (Icc (-1) 0) := by
  have hanti := antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp
  have hg0 : 0 < g 0 :=
    hsupp 1 (by norm_num) ▸ hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hsmono : StrictMonoOn g (Icc (-1) 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦
    heven u₁ ▸ heven u₂ ▸ hstrict ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
      ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩ (neg_lt_neg hlt)
  let N : ℝ → ℝ := fun w ↦ (∫ t in w..1, g t) - (x - w) * g w
  have hN_anti : StrictAntiOn N (Icc (-1) 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    have hdiff : N u₁ - N u₂ = (∫ t in u₁..u₂, (g t - g u₁)) + (x - u₂) * (g u₂ - g u₁) := by
      dsimp [N]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable u₁ u₂) (hg_cont.intervalIntegrable u₂ 1),
        intervalIntegral.integral_sub (hg_cont.intervalIntegrable u₁ u₂)
          (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have hint_nn := intervalIntegral.integral_nonneg (μ := volume) hlt.le fun t ht ↦
      sub_nonneg.mpr (hsmono.monotoneOn hu₁ ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩ ht.1)
    linarith [mul_pos (by linarith [hu₂.2] : 0 < x - u₂) (sub_pos.mpr (hsmono hu₁ hu₂ hlt))]
  obtain ⟨u, hu_Icc, hu_eq⟩ :=
    exists_attained_Icc_neg_one_zero_of_one_lt hg_cont heven hanti hsupp hx
  let Φ : ℝ → ℝ := fun w ↦ (x - w)⁻¹ * ∫ t in w..1, g t
  have hΦ_le : ∀ w ∈ Icc (-1 : ℝ) 0, Φ w ≤ Φ u := fun w hw ↦
    ((tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp hx hw.2).2).trans_eq hu_eq
  have hΦ_deriv : ∀ w ∈ Icc (-1 : ℝ) 0, HasDerivAt Φ (N w / (x - w) ^ 2) w := fun w hw ↦ by
    have hd_int : HasDerivAt (fun z : ℝ ↦ ∫ t in z..1, g t) (-g w) w := by
      rw [show (fun z : ℝ ↦ ∫ t in z..1, g t) = fun z ↦ -∫ t in (1 : ℝ)..z, g t from
        funext fun z ↦ intervalIntegral.integral_symm 1 z]
      exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 1 w)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 w)) hg_cont.continuousAt).neg
    refine ((hasDerivAt_sub_inv (by linarith [hw.2])).mul hd_int).congr_deriv ?_
    dsimp [N]; field_simp [(by linarith [hw.2] : x - w ≠ 0)]; ring
  have hN_neg1 : 0 < N (-1) := by
    dsimp [N]; rw [hsupp (-1) (by norm_num), mul_zero, sub_zero]
    exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hg_cont.continuousOn
      (fun t _ ↦ nonneg_of_even_antitoneOn_supp hg_cont heven hanti hsupp t)
      ⟨0, ⟨by norm_num, zero_le_one⟩, hg0⟩
  have hN_zero : N 0 < 0 := by
    have hi := intervalIntegral.integral_mono_on zero_le_one (hg_cont.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume) (c := g 0))
      fun t ht ↦ hstrict.antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hi; dsimp [N]; nlinarith
  have hu_gt : -1 < u := lt_of_le_of_ne hu_Icc.1 fun heq ↦ by
    have hle : N (-1) / (x - -1) ^ 2 ≤ 0 := le_of_tendsto
      (hΦ_deriv (-1) ⟨le_rfl, by norm_num⟩).tendsto_slope_zero_right <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        rw [smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.1.le)
          (sub_nonpos.mpr (heq ▸ hΦ_le (-1 + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩))
    linarith [div_pos hN_neg1 (sq_pos_of_pos (by linarith : 0 < x - -1))]
  have hu_lt : u < 0 := lt_of_le_of_ne hu_Icc.2 fun heq ↦ by
    have hge : 0 ≤ N 0 / (x - 0) ^ 2 := ge_of_tendsto
      (hΦ_deriv 0 ⟨by norm_num, le_rfl⟩).tendsto_slope_zero_left <| by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with h hh
        rw [smul_eq_mul]; exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le)
          (sub_nonpos.mpr (heq ▸ hΦ_le (0 + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩))
    linarith [div_neg_of_neg_of_pos hN_zero (sq_pos_of_pos (by linarith : 0 < x - 0))]
  have hd0 : N u = 0 := (div_eq_zero_iff.mp ((show IsLocalMax Φ u by
    filter_upwards [Icc_mem_nhds hu_gt hu_lt] with w hw using hΦ_le w hw).hasDerivAt_eq_zero
      (hΦ_deriv u hu_Icc))).resolve_right (sq_pos_of_pos (by linarith [hu_Icc.2])).ne'
  exact ⟨u, ⟨hu_gt, hu_lt⟩, hu_eq, sub_eq_zero.mp hd0, hN_anti⟩

private lemma hasDerivAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    {x₀ : ℝ} (hx₀ : 1 < x₀) :
    ∃ u₀ ∈ Ioo (-1 : ℝ) 0,
      HasDerivAt (signedMaximal1D g) (-signedMaximal1D g x₀ / (x₀ - u₀)) x₀ := by
  have hanti := antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp
  obtain ⟨u₀, hu₀_Ioo, hu₀_M, hu₀_crit, hN₀_anti⟩ :=
    exists_unique_crit_maximizer_of_one_lt hg_cont heven hstrict hsupp hx₀
  refine ⟨u₀, hu₀_Ioo, ?_⟩
  choose u_fn hu_fn using fun x : ℝ ↦ show ∃ u : ℝ, 1 < x →
      u ∈ Ioo (-1 : ℝ) 0 ∧ signedMaximal1D g x = (x - u)⁻¹ * (∫ t in u..1, g t) ∧
      (∫ t in u..1, g t) = (x - u) * g u ∧
      StrictAntiOn (fun w ↦ (∫ t in w..1, g t) - (x - w) * g w) (Icc (-1) 0) by
    by_cases hx : 1 < x
    · obtain ⟨u, h⟩ := exists_unique_crit_maximizer_of_one_lt hg_cont heven hstrict hsupp hx
      exact ⟨u, fun _ ↦ h⟩
    · exact ⟨u₀, fun h ↦ absurd h hx⟩
  have hu_tend : Tendsto u_fn (𝓝 x₀) (𝓝 u₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_lt, hδ1, hδ2⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ (u₀ + 1) / 2 ∧ δ ≤ (-u₀) / 2 :=
      ⟨min (ε / 2) (min ((u₀ + 1) / 2) ((-u₀) / 2)),
        lt_min (half_pos hε) (lt_min (half_pos (by linarith [hu₀_Ioo.1]))
          (half_pos (by linarith [hu₀_Ioo.2]))),
        (min_le_left _ _).trans_lt (half_lt_self hε),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hL_m : u₀ - δ ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hu₀_Ioo.1], by linarith [hu₀_Ioo.2]⟩
    have hR_m : u₀ + δ ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hu₀_Ioo.1], by linarith [hu₀_Ioo.2]⟩
    have hNL : 0 < (∫ t in (u₀ - δ)..1, g t) - (x₀ - (u₀ - δ)) * g (u₀ - δ) := by
      linarith [hN₀_anti hL_m ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩ (sub_lt_self u₀ hδ_pos), hu₀_crit]
    have hNR : (∫ t in (u₀ + δ)..1, g t) - (x₀ - (u₀ + δ)) * g (u₀ + δ) < 0 := by
      linarith [hN₀_anti ⟨hu₀_Ioo.1.le, hu₀_Ioo.2.le⟩ hR_m (lt_add_of_pos_right u₀ hδ_pos),
        hu₀_crit]
    have hc : ∀ w : ℝ, Continuous (fun x : ℝ ↦ (∫ t in w..1, g t) - (x - w) * g w) := fun _ ↦
      continuous_const.sub ((continuous_id.sub continuous_const).mul continuous_const)
    filter_upwards [Ioi_mem_nhds hx₀, ((hc (u₀ - δ)).tendsto x₀).eventually (Ioi_mem_nhds hNL),
      ((hc (u₀ + δ)).tendsto x₀).eventually (Iio_mem_nhds hNR)] with x hx hLx hRx
    obtain ⟨hux_Ioo, _, hux_crit, hNx_anti⟩ := hu_fn x hx
    have hgt_L : u₀ - δ < u_fn x := by_contra fun hle ↦ by
      linarith [hNx_anti.antitoneOn ⟨hux_Ioo.1.le, hux_Ioo.2.le⟩ hL_m (not_lt.mp hle),
        mem_Ioi.mp hLx, hux_crit]
    have hlt_R : u_fn x < u₀ + δ := by_contra fun hge ↦ by
      linarith [hNx_anti.antitoneOn hR_m ⟨hux_Ioo.1.le, hux_Ioo.2.le⟩ (not_lt.mp hge),
        mem_Iio.mp hRx, hux_crit]
    rw [Real.dist_eq]; exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hδ_lt
  let I : ℝ → ℝ := fun w ↦ ∫ t in w..1, g t
  have hI_cont : Continuous I := by
    rw [show I = fun w ↦ -∫ t in (1 : ℝ)..w, g t from
      funext fun w ↦ intervalIntegral.integral_symm 1 w]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 1).neg
  let d₀ : ℝ := -signedMaximal1D g x₀ / (x₀ - u₀)
  have hx₀u₀ : x₀ - u₀ ≠ 0 := by linarith [hx₀, hu₀_Ioo.2]
  have hd₀_eq : d₀ = -I u₀ / ((x₀ - u₀) * (x₀ - u₀)) := by
    dsimp only [d₀, I]; rw [hu₀_M]; field_simp [hx₀u₀]
  have hden : (x₀ - u₀) * (x₀ - u₀) ≠ 0 := mul_ne_zero hx₀u₀ hx₀u₀
  have htA : Tendsto (fun x ↦ -I u₀ / ((x - u₀) * (x₀ - u₀))) (𝓝 x₀) (𝓝 d₀) := hd₀_eq ▸
    tendsto_const_nhds.div
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mul tendsto_const_nhds) hden
  have htB : Tendsto (fun x ↦ -I (u_fn x) / ((x - u_fn x) * (x₀ - u_fn x))) (𝓝 x₀) (𝓝 d₀) :=
    hd₀_eq ▸ ((hI_cont.tendsto u₀).comp hu_tend).neg.div
      ((tendsto_id.sub hu_tend).mul (tendsto_const_nhds.sub hu_tend)) hden
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₀), self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((Metric.tendsto_nhds.mp htA) ε hε),
    nhdsWithin_le_nhds ((Metric.tendsto_nhds.mp htB) ε hε)] with x hx hne hA hB
  obtain ⟨hux_Ioo, hux_M, _, _⟩ := hu_fn x (mem_Ioi.mp hx)
  have hlo : (x - u₀)⁻¹ * I u₀ - (x₀ - u₀)⁻¹ * I u₀ ≤ signedMaximal1D g x - signedMaximal1D g x₀ :=
    hu₀_M ▸ sub_le_sub_right
      (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp (mem_Ioi.mp hx)
        hu₀_Ioo.2.le).2 _
  have hhi : signedMaximal1D g x - signedMaximal1D g x₀ ≤
      (x - u_fn x)⁻¹ * I (u_fn x) - (x₀ - u_fn x)⁻¹ * I (u_fn x) :=
    hux_M ▸ sub_le_sub_left
      (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp hx₀ hux_Ioo.2.le).2 _
  have hrat : ∀ w < (0 : ℝ),
      (x - x₀)⁻¹ * ((x - w)⁻¹ * I w - (x₀ - w)⁻¹ * I w) = -I w / ((x - w) * (x₀ - w)) :=
    fun w hw ↦ by
      field_simp [sub_ne_zero.mpr (mem_compl_singleton_iff.mp hne),
        (by linarith [mem_Ioi.mp hx, hw] : x - w ≠ 0), (by linarith [hx₀, hw] : x₀ - w ≠ 0)]; ring
  rw [Real.dist_eq] at hA hB ⊢; rw [slope_def_field, div_eq_inv_mul]
  rcases (mem_compl_singleton_iff.mp hne).lt_or_gt with hlt | hgt
  · have hi := (inv_lt_zero.mpr (sub_neg.mpr hlt)).le
    exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hB).1 (sub_le_sub_right
        ((hrat _ hux_Ioo.2).symm.trans_le (mul_le_mul_of_nonpos_left hhi hi)) d₀),
      lt_of_le_of_lt (sub_le_sub_right
        ((mul_le_mul_of_nonpos_left hlo hi).trans_eq (hrat u₀ hu₀_Ioo.2)) d₀) (abs_lt.mp hA).2⟩
  · have hi := (inv_pos.mpr (sub_pos.mpr hgt)).le
    exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hA).1 (sub_le_sub_right
        ((hrat u₀ hu₀_Ioo.2).symm.trans_le (mul_le_mul_of_nonneg_left hlo hi)) d₀),
      lt_of_le_of_lt (sub_le_sub_right
        ((mul_le_mul_of_nonneg_left hhi hi).trans_eq (hrat _ hux_Ioo.2)) d₀) (abs_lt.mp hB).2⟩

/-- Classical differentiability of `signedMaximal1D g` at every $x > 1$. -/
theorem differentiableAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    {x : ℝ} (hx : 1 < x) : DifferentiableAt ℝ (signedMaximal1D g) x :=
  (hasDerivAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn hg_cont heven hstrict hsupp
    hx).choose_spec.2.differentiableAt

/-- Strict negativity $(\mathrm{M} g)'(x) < 0$ at every $x > 1$. -/
theorem deriv_signedMaximal1D_neg_of_one_lt_of_even_strictAntiOn {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    {x : ℝ} (hx : 1 < x) : deriv (signedMaximal1D g) x < 0 := by
  obtain ⟨u₀, hu₀_Ioo, hd⟩ :=
    hasDerivAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn hg_cont heven hstrict hsupp hx
  rw [hd.deriv]; have hanti := antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp
  have hstep := strictAntiOn_Ici_signedMaximal1D_of_even_strictAntiOn hg_cont heven hstrict hsupp
    (mem_Ici.mpr (zero_lt_one.trans hx).le) (mem_Ici.mpr (by linarith : 0 ≤ x + 1)) (lt_add_one x)
  have hge0 : 0 ≤ signedMaximal1D g (x + 1) :=
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (intervalIntegral.integral_nonneg zero_le_one
      fun t _ ↦ nonneg_of_even_antitoneOn_supp hg_cont heven hanti hsupp t)).trans
      (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp (by linarith) le_rfl).2
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (by linarith [hu₀_Ioo.2])

/-- Oddness of $(\mathrm{M} g)'$ for any even function $g$. -/
theorem deriv_signedMaximal1D_neg_eq_neg {g : ℝ → ℝ} (heven : ∀ t : ℝ, g (-t) = g t) (x : ℝ) :
    deriv (signedMaximal1D g) (-x) = -deriv (signedMaximal1D g) x := by
  have hd := deriv_comp_neg (f := signedMaximal1D g) (x := x)
  rw [show (fun z : ℝ ↦ signedMaximal1D g (-z)) = signedMaximal1D g from
    funext (signedMaximal1D_even heven)] at hd; linarith

/-- Left-hand derivative of `signedMaximal1D (doubleBump g 2)` at $0$. -/
theorem hasDerivWithinAt_signedMaximal1D_doubleBump_two_Iic_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    HasDerivWithinAt (signedMaximal1D (doubleBump g 2))
      (deriv (signedMaximal1D g) 2) (Iic 0) 0 := by
  have hloc := fun x (hx : x ∈ Icc (-2 : ℝ) 0) ↦ signedMaximal1D_doubleBump_of_mem_Icc_neg_zero
    (by norm_num : (0 : ℝ) < 2) hg_cont.locallyIntegrable heven
    (antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp) (fun t ht ↦ hsupp t (by linarith)) hx
  have hd2 : HasDerivAt (signedMaximal1D g) (deriv (signedMaximal1D g) 2) ((0 : ℝ) + 2) := by
    rw [zero_add]; exact (differentiableAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn
      hg_cont heven hstrict hsupp one_lt_two).hasDerivAt
  refine ((HasDerivAt.comp (0 : ℝ) hd2 ((hasDerivAt_id (0 : ℝ)).add_const 2)).congr_deriv
    (mul_one _)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hloc 0 ⟨by norm_num, le_rfl⟩)
  filter_upwards [Icc_mem_nhdsLE (by norm_num : (-2 : ℝ) < 0)] with x hx using hloc x hx

/-- Right-hand derivative of `signedMaximal1D (doubleBump g 2)` at $0$. -/
theorem hasDerivWithinAt_signedMaximal1D_doubleBump_two_Ici_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hstrict : StrictAntiOn g (Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    HasDerivWithinAt (signedMaximal1D (doubleBump g 2))
      (deriv (signedMaximal1D g) (-2)) (Ici 0) 0 := by
  have hloc := fun x (hx : x ∈ Icc (0 : ℝ) 2) ↦ signedMaximal1D_doubleBump_of_mem_Icc_zero
    (by norm_num : (0 : ℝ) < 2) hg_cont.locallyIntegrable heven
    (antitoneOn_Ioi_of_strictAntiOn_Icc hstrict hsupp) (fun t ht ↦ hsupp t (by linarith)) hx
  have hd2 : HasDerivAt (signedMaximal1D g) (deriv (signedMaximal1D g) 2) (-(-2 : ℝ)) := by
    rw [neg_neg]; exact (differentiableAt_signedMaximal1D_of_one_lt_of_even_strictAntiOn
      hg_cont heven hstrict hsupp one_lt_two).hasDerivAt
  have hd_neg2 : HasDerivAt (signedMaximal1D g) (deriv (signedMaximal1D g) (-2)) ((0 : ℝ) - 2) := by
    rw [zero_sub, deriv_signedMaximal1D_neg_eq_neg heven 2]
    nth_rw 1 [← funext (signedMaximal1D_even heven)]
    exact (HasDerivAt.comp (-2 : ℝ) hd2 (hasDerivAt_id (-2 : ℝ)).neg).congr_deriv (mul_neg_one _)
  refine ((HasDerivAt.comp (0 : ℝ) hd_neg2 ((hasDerivAt_id (0 : ℝ)).sub_const 2)).congr_deriv
    (mul_one _)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hloc 0 ⟨le_rfl, by norm_num⟩)
  filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 2)] with x hx using hloc x hx

/-- Non-differentiability at $0$ of `signedMaximal1D (doubleBump g 2)`. -/
theorem not_differentiableAt_zero_signedMaximal1D_doubleBump_two {g : ℝ → ℝ}
    (hg_cont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) (hg0 : 0 < g 0) :
    ¬ DifferentiableAt ℝ (signedMaximal1D (doubleBump g 2)) 0 := by
  have hsupp2 : ∀ t : ℝ, 2 ≤ |t| → g t = 0 := fun t ht ↦ hsupp t (by linarith)
  obtain ⟨u₀, hu₀_Icc, hu₀_eq⟩ :=
    exists_attained_Icc_neg_one_zero_of_one_lt hg_cont heven hanti hsupp one_lt_two
  let I₀ : ℝ := ∫ t in u₀..1, g t
  have hI₀_pos : 0 < I₀ := intervalIntegral.integral_pos (by linarith [hu₀_Icc.2] : u₀ < 1)
    hg_cont.continuousOn (fun t _ ↦ nonneg_of_even_antitoneOn_supp hg_cont heven hanti hsupp t)
    ⟨0, ⟨hu₀_Icc.2, zero_le_one⟩, hg0⟩
  let ℓ : ℝ → ℝ := fun x ↦ ((2 - u₀) - x)⁻¹ * I₀
  have hℓ0 : ℓ 0 = signedMaximal1D (doubleBump g 2) 0 := by
    rw [signedMaximal1D_doubleBump_of_mem_Icc_neg_zero (by norm_num : (0 : ℝ) < 2)
      hg_cont.locallyIntegrable heven hanti hsupp2 ⟨by norm_num, le_rfl⟩, zero_add, hu₀_eq]
    dsimp [ℓ, I₀]; rw [sub_zero]
  have hℓ_le : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ℓ x ≤ signedMaximal1D (doubleBump g 2) x := fun x hx ↦ by
    rw [signedMaximal1D_doubleBump_of_mem_Icc_zero (by norm_num : (0 : ℝ) < 2)
      hg_cont.locallyIntegrable heven hanti hsupp2 ⟨hx.1.le, by linarith [hx.2]⟩,
      show x - 2 = -(2 - x) by ring, signedMaximal1D_even heven,
      show ℓ x = ((2 - x) - u₀)⁻¹ * I₀ by dsimp [ℓ]; ring]
    exact (tail_avg_le_signedMaximal1D_of_one_lt hg_cont heven hanti hsupp
      (by linarith [hx.2]) hu₀_Icc.2).2
  have hℓ_deriv : HasDerivAt ℓ (((2 - u₀) ^ 2)⁻¹ * I₀) 0 := by
    simpa [sub_zero] using
      (hasDerivAt_sub_inv (c := 2 - u₀) (w := 0) (by linarith [hu₀_Icc.2])).mul_const I₀
  intro hdiff
  have hd0 : deriv (signedMaximal1D (doubleBump g 2)) 0 = 0 := by
    have := deriv_signedMaximal1D_neg_eq_neg (doubleBump_even heven 2) 0; rw [neg_zero] at this
    linarith
  have hge : ((2 - u₀) ^ 2)⁻¹ * I₀ ≤ 0 := le_of_tendsto_of_tendsto
    hℓ_deriv.tendsto_slope_zero_right (hd0 ▸ hdiff.hasDerivAt).tendsto_slope_zero_right <| by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      simp only [zero_add, smul_eq_mul, hℓ0]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hℓ_le t ht) _) (inv_nonneg.mpr ht.1.le)
  linarith [mul_pos (inv_pos.mpr (sq_pos_of_pos (by linarith [hu₀_Icc.2] : 0 < 2 - u₀))) hI₀_pos]

private lemma contDiff_doubleBump {g : ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (s : ℝ) :
    ContDiff ℝ n (doubleBump g s) := by
  rw [show doubleBump g s = fun x ↦ g (x + s) + g (x - s) from funext (doubleBump_apply g s)]
  exact (hg.comp (contDiff_id.add contDiff_const)).add (hg.comp (contDiff_id.sub contDiff_const))

private lemma hasCompactSupport_doubleBump_two {g : ℝ → ℝ} (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    HasCompactSupport (doubleBump g 2) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -3) (b := 3)) fun t ht ↦ by
    by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot; apply ht
    rw [doubleBump_apply]; rcases hnot with h | h <;>
      [rw [hsupp (t + 2) (le_abs.mpr (Or.inr (by linarith))),
           hsupp (t - 2) (le_abs.mpr (Or.inr (by linarith))), add_zero];
       rw [hsupp (t + 2) (le_abs.mpr (Or.inl (by linarith))),
           hsupp (t - 2) (le_abs.mpr (Or.inl (by linarith))), add_zero]]

private lemma continuous_maximal_of_contDiff_one_compact {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    Continuous (signedMaximal1D f) ∧ Continuous (centeredSignedMaximal1D f) ∧
      (∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) := by
  obtain ⟨B₀, hB₀⟩ := hf_cs.exists_bound_of_continuous hf.continuous
  have hfin_u : ∀ x, eSignedMaximal1D f x ≠ ⊤ := eSignedMaximal1D_ne_top_of_bddAbove
    hf.continuous.locallyIntegrable ⟨B₀, by
      rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB₀ t)⟩
  have hfin_c : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top (hfin_u x) (eCenteredSignedMaximal1D_le_eSignedMaximal1D f x)
  have hweak := ((hf.contDiffOn.locallyLipschitzOn convex_univ : LocallyLipschitzOn
    (⊤ : TopologicalSpace.Opens ℝ) f).hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn 1
    |>.congr_ae_deriv (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
  obtain ⟨B, hB⟩ := hf_cs.deriv.exists_bound_of_continuous (hf.continuous_deriv le_rfl)
  have hba : IsBoundedUnder (· ≤ ·) (ae volume) (deriv f) := ⟨B, eventually_map.mpr
    (Eventually.of_forall fun t ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB t))⟩
  have hbb : IsBoundedUnder (· ≥ ·) (ae volume) (deriv f) := ⟨-B, eventually_map.mpr
    (Eventually.of_forall fun t ↦ neg_le.mp
      ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hB t)))⟩
  exact ⟨(lipschitzWith_signedMaximal1D hweak hba hbb hfin_u).continuous,
    (lipschitzWith_centeredSignedMaximal1D hweak hba hbb hfin_c).continuous, hfin_c⟩

/-- Interior kink for `centeredSignedMaximal1D (doubleBump g 2)` at its minimum in $(0, 1)$. -/
theorem exists_not_differentiableAt_centeredSignedMaximal1D_doubleBump_two {g : ℝ → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hsupp : ∀ t : ℝ, 1 / 8 ≤ |t| → g t = 0) (hg0 : 0 < g 0) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ¬ DifferentiableAt ℝ (centeredSignedMaximal1D (doubleBump g 2)) x := by
  let f : ℝ → ℝ := doubleBump g 2; let J : ℝ := ∫ t in (-1 / 8 : ℝ)..(1 / 8), g t
  have hf_cd1 := contDiff_doubleBump hg_diff 2; have hf_cont := hf_cd1.continuous
  have hsp := fun a b c ↦ intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) a b) (hf_cont.intervalIntegrable (μ := volume) b c)
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by
    dsimp [f]; rw [doubleBump_apply]; exact add_nonneg (hg_nn _) (hg_nn _)
  have hint_sub : ∀ {a b c d : ℝ}, c ≤ a → b ≤ d → ∫ t in a..b, f t ≤ ∫ t in c..d, f t :=
    fun {a b c d} hca hbd ↦ by
      rw [← hsp c a d, ← hsp a b d]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hca fun t _ ↦ hf_nn t,
        intervalIntegral.integral_nonneg (μ := volume) hbd fun t _ ↦ hf_nn t]
  have hf_mid : ∀ t ∈ Icc (-15 / 8 : ℝ) (15 / 8), f t = 0 := fun t ht ↦ by
    dsimp [f]; rw [doubleBump_apply,
      hsupp (t + 2) (le_abs.mpr (Or.inl (by linarith [ht.1]))),
      hsupp (t - 2) (le_abs.mpr (Or.inr (by linarith [ht.2]))), add_zero]
  have hf_out : ∀ t : ℝ, 17 / 8 ≤ |t| → f t = 0 := fun t ht ↦ by
    dsimp [f]; rw [doubleBump_apply]; rcases le_abs.mp ht with h | h <;>
      [rw [hsupp (t + 2) (le_abs.mpr (Or.inl (by linarith))),
           hsupp (t - 2) (le_abs.mpr (Or.inl (by linarith))), add_zero];
       rw [hsupp (t + 2) (le_abs.mpr (Or.inr (by linarith))),
           hsupp (t - 2) (le_abs.mpr (Or.inr (by linarith))), add_zero]]
  have hR : (∫ t in (15 / 8 : ℝ)..(17 / 8), f t) = J := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ g (t - 2)) fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; dsimp [f]
      rw [doubleBump_apply, hsupp (t + 2) (le_abs.mpr (Or.inl (by linarith [ht.1]))), zero_add],
      intervalIntegral.integral_comp_sub_right g 2]; norm_num [J]
  have hL : (∫ t in (-17 / 8 : ℝ)..(-15 / 8), f t) = J := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ g (t + 2)) fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; dsimp [f]
      rw [doubleBump_apply, hsupp (t - 2) (le_abs.mpr (Or.inr (by linarith [ht.2]))), add_zero],
      intervalIntegral.integral_comp_add_right g 2]; norm_num [J]
  have h0M := int_zero_on (by norm_num) hf_mid
  have h0R : ∀ {b : ℝ}, 17 / 8 ≤ b → ∫ t in (17 / 8 : ℝ)..b, f t = 0 := fun hb ↦
    int_zero_on hb fun t ht ↦ hf_out t (le_abs.mpr (Or.inl ht.1))
  have htwo_full : ∀ {a b : ℝ}, a ≤ -17 / 8 → 17 / 8 ≤ b → ∫ t in a..b, f t = 2 * J :=
    fun {a b} ha hb ↦ by
      have h0L := int_zero_on ha fun t ht ↦ hf_out t (le_abs.mpr (Or.inr (by linarith [ht.2])))
      rw [← hsp a (-17 / 8) b, ← hsp (-17 / 8) (-15 / 8) b, ← hsp (-15 / 8) (15 / 8) b,
        ← hsp (15 / 8) (17 / 8) b, h0L, hL, h0M, hR, h0R hb]; ring
  have hint_le_one : ∀ {a b : ℝ}, -15 / 8 ≤ a → ∫ t in a..b, f t ≤ J := fun {a b} ha ↦
    (hint_sub ha (le_max_left b (17 / 8))).trans_eq (by
      rw [← hsp (-15 / 8) (15 / 8) (max b (17 / 8)), ← hsp (15 / 8) (17 / 8) (max b (17 / 8)),
        h0M, hR, h0R (le_max_right b (17 / 8)), zero_add, add_zero])
  have hint_le_two : ∀ {a b : ℝ}, ∫ t in a..b, f t ≤ 2 * J := fun {a b} ↦
    (hint_sub (min_le_left a (-17 / 8)) (le_max_left b (17 / 8))).trans_eq
      (htwo_full (min_le_right _ _) (le_max_right _ _))
  obtain ⟨_, hMc_cont, hfin_f⟩ := continuous_maximal_of_contDiff_one_compact hf_cd1
    (hasCompactSupport_doubleBump_two fun t ht ↦ hsupp t (by linarith))
  have hJ_pos : 0 < J := intervalIntegral.integral_pos (by norm_num : (-1 / 8 : ℝ) < 1 / 8)
    hg_diff.continuous.continuousOn (fun t _ ↦ hg_nn t) ⟨0, ⟨by norm_num, by norm_num⟩, hg0⟩
  have havg_le : ∀ {x r : ℝ}, 0 < r → intervalAvg f (x - r) (x + r) ≤ centeredSignedMaximal1D f x :=
    fun {x r} hr ↦ EReal.coe_le_coe_iff.mp <|
      (coe_centeredSignedMaximal1D (hfin_f x)) ▸ intervalAvg_le_eCenteredSignedMaximal1D hr
  have htail_bd : ∀ {x r c : ℝ}, 0 < c → 0 < r → c⁻¹ ≤ r →
      intervalAvg f (x - r) (x + r) ≤ c * J := fun {x r c} hc hr hcr ↦ by
    rw [intervalAvg_apply, show x + r - (x - r) = 2 * r by ring]
    exact (mul_le_mul_of_nonneg_left hint_le_two (inv_nonneg.mpr (by linarith))).trans <|
      (show (2 * r)⁻¹ * (2 * J) = r⁻¹ * J by field_simp [hr.ne']).trans_le
        (mul_le_mul_of_nonneg_right (by rwa [inv_le_comm₀ hr hc]) hJ_pos.le)
  have hMc_mid : centeredSignedMaximal1D f (2 / 3) ≤ (12 / 29 : ℝ) * J := by
    refine EReal.coe_le_coe_iff.mp ?_
    rw [coe_centeredSignedMaximal1D (hfin_f (2 / 3)), eCenteredSignedMaximal1D_le_iff]
    intro r hr; rw [EReal.coe_le_coe_iff]
    rcases le_or_gt r (29 / 24) with hr1 | hr1
    · rw [intervalAvg_apply, int_zero_on (by linarith) fun t ht ↦
        hf_mid t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_zero]; positivity
    · rcases le_or_gt r (61 / 24) with hr2 | hr2
      · rw [intervalAvg_apply, show (2 / 3 + r) - (2 / 3 - r) = 2 * r by ring]
        exact (mul_le_mul_of_nonneg_left (hint_le_one (by linarith))
          (inv_nonneg.mpr (by linarith))).trans (mul_le_mul_of_nonneg_right
            (by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith) hJ_pos.le)
      · exact htail_bd (by norm_num) hr (by norm_num; linarith)
  have hMc_ge_left : ∀ x ∈ Icc (0 : ℝ) (1 / 8), (4 / 9 : ℝ) * J ≤ centeredSignedMaximal1D f x :=
    fun x hx ↦ by
      have h := havg_le (x := x) (r := 9 / 4) (by norm_num)
      rw [intervalAvg_apply, show x + 9 / 4 - (x - 9 / 4) = 9 / 2 by ring,
        htwo_full (by linarith [hx.2]) (by linarith [hx.1])] at h; linarith
  have hMc_ge_one : (4 / 9 : ℝ) * J ≤ centeredSignedMaximal1D f 1 := by
    have h := havg_le (x := 1) (r := 9 / 8) (by norm_num)
    rw [intervalAvg_apply, show (1 : ℝ) + 9 / 8 - (1 - 9 / 8) = 9 / 4 by ring,
      ← hsp (1 - 9 / 8) (15 / 8) (1 + 9 / 8), int_zero_on (by norm_num : (1 : ℝ) - 9 / 8 ≤ 15 / 8)
        (fun t ht ↦ hf_mid t ⟨by linarith [ht.1], ht.2⟩), zero_add,
      show (1 : ℝ) + 9 / 8 = 17 / 8 by norm_num, hR] at h; linarith
  obtain ⟨x₀, hx₀_Icc, hx₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    ⟨2 / 3, by norm_num, by norm_num⟩ hMc_cont.continuousOn
  have hx₀_le_mid := (hx₀_min (show (2 / 3 : ℝ) ∈ Icc 0 1 by norm_num)).trans hMc_mid
  have hx₀_gt_eps : 1 / 8 < x₀ :=
    by_contra fun h ↦ by linarith [hMc_ge_left x₀ ⟨hx₀_Icc.1, not_lt.mp h⟩, hJ_pos]
  have hx₀_lt_one : x₀ < 1 :=
    lt_of_le_of_ne hx₀_Icc.2 fun h1 ↦ by rw [h1] at hx₀_le_mid; linarith [hMc_ge_one, hJ_pos]
  refine ⟨x₀, ⟨by linarith, hx₀_lt_one⟩, fun hdiff ↦ ?_⟩
  have hd0 : deriv (centeredSignedMaximal1D f) x₀ = 0 :=
    (show IsLocalMin (centeredSignedMaximal1D f) x₀ by
      filter_upwards [Icc_mem_nhds (by linarith : (0 : ℝ) < x₀) hx₀_lt_one] with y hy using
        hx₀_min hy).hasDerivAt_eq_zero hdiff.hasDerivAt
  have h4_eq : intervalAvg f (x₀ - 4) (x₀ + 4) = (1 / 4 : ℝ) * J := by
    rw [intervalAvg_apply, show x₀ + 4 - (x₀ - 4) = 8 by ring,
      htwo_full (by linarith [hx₀_lt_one]) (by linarith [hx₀_gt_eps])]; ring
  have hMc_x₀_pos : 0 < centeredSignedMaximal1D f x₀ := by
    linarith [h4_eq ▸ havg_le (x := x₀) (r := 4) (by norm_num), hJ_pos]
  let A₀ : ℝ → ℝ := fun r ↦ intervalAvg f (x₀ - r) (x₀ + r)
  have hA₀_cont : ContinuousOn A₀ (Icc (1 / 2) 10) := fun r hr ↦ by
    rw [show A₀ = fun s ↦ (2 * s)⁻¹ *
        ((∫ t in (0 : ℝ)..(x₀ + s), f t) - ∫ t in (0 : ℝ)..(x₀ - s), f t) from funext fun s ↦ by
      dsimp [A₀]; rw [intervalAvg_apply, show x₀ + s - (x₀ - s) = 2 * s by ring,
        intervalIntegral.integral_interval_sub_left (hf_cont.intervalIntegrable 0 (x₀ + s))
          (hf_cont.intervalIntegrable 0 (x₀ - s))]]
    have hP := intervalIntegral.continuous_primitive
      (fun a b ↦ hf_cont.intervalIntegrable (μ := volume) a b) 0
    have h2r : (2 : ℝ) * r ≠ 0 := by linarith [hr.1]
    exact (((continuousAt_const.mul continuousAt_id).inv₀ h2r).mul
      (((hP.comp (continuous_const.add continuous_id)).sub
        (hP.comp (continuous_const.sub continuous_id))).continuousAt)).continuousWithinAt
  obtain ⟨r₀, hr₀_Icc, hr₀_max⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 10)).exists_isMaxOn
    ⟨4, by norm_num, by norm_num⟩ hA₀_cont
  have h4_le : (1 / 4 : ℝ) * J ≤ A₀ r₀ := h4_eq ▸ hr₀_max (by norm_num)
  have hr₀_pos : 0 < r₀ := by linarith [hr₀_Icc.1]
  have hr₀_eq : A₀ r₀ = centeredSignedMaximal1D f x₀ := by
    refine le_antisymm (havg_le hr₀_pos) (EReal.coe_le_coe_iff.mp ?_)
    rw [coe_centeredSignedMaximal1D (hfin_f x₀), eCenteredSignedMaximal1D_le_iff]
    intro r hr; rw [EReal.coe_le_coe_iff]
    rcases lt_or_ge r (1 / 2) with hr_s | hr_s
    · rw [intervalAvg_apply, int_zero_on (by linarith) fun t ht ↦
        hf_mid t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_zero]; linarith
    · rcases le_or_gt r 10 with hr_l | hr_l
      · exact hr₀_max ⟨hr_s, hr_l⟩
      · linarith [htail_bd (x := x₀) (c := 1 / 10) (by norm_num) hr (by norm_num; linarith), hJ_pos]
  let I₀ : ℝ := ∫ t in (x₀ - r₀)..(x₀ + r₀), f t
  have hI₀_eq : I₀ = 2 * r₀ * centeredSignedMaximal1D f x₀ := by
    rw [← hr₀_eq]; dsimp [A₀, I₀]; rw [intervalAvg_apply, show x₀ + r₀ - (x₀ - r₀) = 2 * r₀ by ring]
    field_simp [hr₀_pos.ne']
  have hshrink : ∀ {t : ℝ}, 0 < t → t < r₀ →
      (∫ s in (x₀ - r₀ + 2 * t)..(x₀ + r₀), f s = I₀ → t * (centeredSignedMaximal1D f x₀ / r₀) ≤
          centeredSignedMaximal1D f (x₀ + t) - centeredSignedMaximal1D f x₀) ∧
      (∫ s in (x₀ - r₀)..(x₀ + r₀ - 2 * t), f s = I₀ → t * (centeredSignedMaximal1D f x₀ / r₀) ≤
          centeredSignedMaximal1D f (x₀ - t) - centeredSignedMaximal1D f x₀) := fun {t} ht htr ↦ by
    have hstep := div_le_div_of_nonneg_left hMc_x₀_pos.le (by linarith : 0 < r₀ - t)
      (by linarith : r₀ - t ≤ r₀)
    have hfrac : (2 * (r₀ - t))⁻¹ * (2 * r₀ * centeredSignedMaximal1D f x₀) -
        centeredSignedMaximal1D f x₀ = t * (centeredSignedMaximal1D f x₀ / (r₀ - t)) := by
      field_simp [(by linarith : r₀ - t ≠ 0)]; ring
    refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
    · have h := havg_le (x := x₀ + t) (r := r₀ - t) (by linarith)
      rw [show x₀ + t - (r₀ - t) = x₀ - r₀ + 2 * t by ring, show x₀ + t + (r₀ - t) = x₀ + r₀ by
        ring, intervalAvg_apply, show x₀ + r₀ - (x₀ - r₀ + 2 * t) = 2 * (r₀ - t) by ring,
        hI, hI₀_eq] at h; nlinarith
    · have h := havg_le (x := x₀ - t) (r := r₀ - t) (by linarith)
      rw [show x₀ - t - (r₀ - t) = x₀ - r₀ by ring, show x₀ - t + (r₀ - t) = x₀ + r₀ - 2 * t by
        ring, intervalAvg_apply, show x₀ + r₀ - 2 * t - (x₀ - r₀) = 2 * (r₀ - t) by ring,
        hI, hI₀_eq] at h; nlinarith
  rcases lt_or_ge (-15 / 8 : ℝ) (x₀ - r₀) with hL_gt | hL_le
  · have hle0 : centeredSignedMaximal1D f x₀ / r₀ ≤ 0 :=
      ge_of_tendsto (hd0 ▸ hdiff.hasDerivAt).tendsto_slope_zero_right <| by
        filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr₀_pos)
          (by linarith [hr₀_pos, hx₀_lt_one] : 0 < (15 / 8 - (x₀ - r₀)) / 4))] with t ht
        have hI : ∫ s in (x₀ - r₀ + 2 * t)..(x₀ + r₀), f s = I₀ := by
          have := int_zero_on (by linarith [ht.1] : x₀ - r₀ ≤ x₀ - r₀ + 2 * t) fun s hs ↦
            hf_mid s ⟨by linarith [hs.1], by linarith [hs.2, ht.2.trans_le (min_le_right _ _)]⟩
          dsimp [I₀]; linarith [hsp (x₀ - r₀) (x₀ - r₀ + 2 * t) (x₀ + r₀)]
        rw [smul_eq_mul, le_inv_mul_iff₀ ht.1]
        exact (hshrink ht.1
          (ht.2.trans_le ((min_le_left _ _).trans (half_le_self hr₀_pos.le)))).1 hI
    linarith [div_pos hMc_x₀_pos hr₀_pos]
  · have hge0 : 0 ≤ -centeredSignedMaximal1D f x₀ / r₀ :=
      le_of_tendsto (hd0 ▸ hdiff.hasDerivAt).tendsto_slope_zero_left <| by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (lt_min (half_pos hr₀_pos)
          (by linarith [hx₀_gt_eps, hL_le] : 0 < (x₀ + r₀ - 17 / 8) / 4)))] with t ht
        have hI : ∫ s in (x₀ - r₀)..(x₀ + r₀ - 2 * (-t)), f s = I₀ := by
          have := int_zero_on (by linarith [ht.2] : x₀ + r₀ - 2 * (-t) ≤ x₀ + r₀) fun s hs ↦
            hf_out s (le_abs.mpr (Or.inl (by
              linarith [hs.1, ht.1, min_le_right (r₀ / 2) ((x₀ + r₀ - 17 / 8) / 4)])))
          dsimp [I₀]; linarith [hsp (x₀ - r₀) (x₀ + r₀ - 2 * (-t)) (x₀ + r₀)]
        have hdg := (hshrink (neg_pos.mpr ht.2) (by
          linarith [ht.1, (min_le_left (r₀ / 2) ((x₀ + r₀ - 17 / 8) / 4)).trans
            (half_le_self hr₀_pos.le)])).2 hI
        rw [sub_neg_eq_add] at hdg
        have := mul_le_mul_of_nonpos_left hdg (inv_lt_zero.mpr ht.2).le
        have : t⁻¹ * ((-t) * (centeredSignedMaximal1D f x₀ / r₀)) =
            -centeredSignedMaximal1D f x₀ / r₀ := by field_simp [ht.2.ne]
        rw [smul_eq_mul]; dsimp only [f]; linarith
    linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hMc_x₀_pos) hr₀_pos]

private lemma weakLineDeriv_ibp_Ioo {a b : ℝ} {u v ψ : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u v 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo a b) :
    ∫ x, u x * deriv ψ x = -∫ x, v x * ψ x := by
  have hcs := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Icc_self))
  have hpair := (TauCeti.hasWeakLineDerivOn_iff_testFunction.mp hweak).2.2.2 ⟨ψ, hψ, hcs, hψs⟩
  change ∫ x, lineDeriv ℝ ψ x 1 • u x = -∫ x, ψ x • v x at hpair
  rw [show (fun x ↦ u x * deriv ψ x) = fun x ↦ lineDeriv ℝ ψ x 1 • u x from funext fun x ↦ by
      rw [mul_comm, smul_eq_mul, (hψ.differentiable (by simp) x).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv], hpair]
  exact congrArg (-·)
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul, mul_comm]))

private lemma not_exists_memLp_secondDeriv_of_not_differentiableAt {F : ℝ → ℝ} {x₀ : ℝ}
    (hF_cont : Continuous F) (hnd : ¬ DifferentiableAt ℝ F x₀) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ ∃ w : ℝ → ℝ, MemLp w p volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, F x * iteratedDeriv 2 φ x = ∫ x, w x * φ x := by
  rintro ⟨w, hw_lp, hw_ibp⟩
  let a : ℝ := x₀ - 1; let b : ℝ := x₀ + 1
  have hab : a < b := by dsimp [a, b]; linarith
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hw_int : IntegrableOn w (Ioo a b) volume :=
    memLp_one_iff_integrable.mp ((hw_lp.restrict (Ioo a b)).mono_exponent hp)
  have hprim : ∀ {u : ℝ → ℝ}, IntegrableOn u (Icc a b) volume →
      ContinuousOn (fun t ↦ ∫ s in a..t, u s) (Icc a b) := fun {u} hu ↦ by
    simpa only [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval
      (a := a) (b := b) (f := u) (by rwa [uIcc_of_le hab.le])
  let W : ℝ → ℝ := fun t ↦ ∫ s in a..t, w s; let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, W s
  have hW_cont : ContinuousOn W (Icc a b) := hprim (hw_int.congr_set_ae Ioo_ae_eq_Icc.symm)
  have hP_cont : ContinuousOn P (Icc a b) := hprim (hW_cont.integrableOn_Icc (μ := volume))
  have hP_deriv : HasDerivAt P (W x₀) x₀ := intervalIntegral.integral_hasDerivAt_right
    ((hW_cont.mono (Icc_subset_Icc_right hx₀.2.le)).intervalIntegrable_of_Icc hx₀.1.le)
    ((hW_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x₀ hx₀)
    (hW_cont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2))
  have hcs : ∀ {χ : ℝ → ℝ}, tsupport χ ⊆ Ioo a b → HasCompactSupport χ := fun {χ} hs ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport χ).trans (hs.trans Ioo_subset_Icc_self))
  have hi_mul : ∀ {u χ : ℝ → ℝ}, ContinuousOn u (Icc a b) → Continuous χ →
      tsupport χ ⊆ Ioo a b → Integrable (fun x ↦ u x * χ x) volume := fun {u χ} hu hχ hs ↦
    (integrableOn_iff_integrable_of_support_subset fun _ hx ↦ Ioo_subset_Icc_self
      (hs (subset_tsupport χ fun h0 ↦ hx (by simp [h0])))).mp
      ((hu.mul hχ.continuousOn).integrableOn_compact isCompact_Icc)
  let H : ℝ → ℝ := fun x ↦ F x - P x
  have hH_cont : ContinuousOn H (Icc a b) := hF_cont.continuousOn.sub hP_cont
  have hH_orth : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
      ∫ x, H x * iteratedDeriv 2 φ x = 0 := fun φ hφ hφs ↦ by
    have hdd : iteratedDeriv 2 φ = deriv (deriv φ) :=
      funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hφ'd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv' (n := (∞ : WithTop ℕ∞))
    have h1 := weakLineDeriv_ibp_Ioo (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      ((hW_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self))
      hφ'd (tsupport_deriv_subset.trans hφs)
    have h2 := weakLineDeriv_ibp_Ioo (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw_int)
      hφ hφs
    have hds := hdd ▸ tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hφs)
    have hφ''c : Continuous (iteratedDeriv 2 φ) :=
      hdd ▸ (hφ'd.deriv' (n := (∞ : WithTop ℕ∞))).continuous
    rw [show (fun x ↦ H x * iteratedDeriv 2 φ x) =
        fun x ↦ F x * iteratedDeriv 2 φ x - P x * iteratedDeriv 2 φ x by ext; dsimp [H]; ring,
      integral_sub (hi_mul hF_cont.continuousOn hφ''c hds) (hi_mul hP_cont hφ''c hds),
      hw_ibp φ hφ (hcs hφs), hdd, h1, h2, neg_neg, sub_self]
  let β : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let η : ℝ → ℝ := β.normed volume; have hη_cd : ContDiff ℝ ∞ η := β.contDiff_normed
  have hη_s : tsupport η ⊆ Ioo a b := by
    rw [show tsupport η = Metric.closedBall ((a + b) / 2) ((b - a) / 4) from β.tsupport_normed_eq,
      Real.closedBall_eq_Icc]; exact Icc_subset_Ioo (by linarith) (by linarith)
  let c : ℝ := -∫ x, H x * deriv η x
  have hH_aff : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x • (H x - c * x) = 0 := fun ψ hψ hψs ↦ by
    obtain ⟨φ, hφ_cd, hφ_s, hφ_d⟩ := (hψ.sub (contDiff_const.mul hη_cd))
      |>.exists_contDiff_deriv_eq_of_integral_eq_zero
        ((tsupport_sub (f := ψ) (g := fun x ↦ (∫ t, ψ t) * η x)).trans
          (union_subset hψs ((tsupport_mul_subset_right (g := η)).trans hη_s)))
        (by rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport (hcs hψs))
              ((β.continuous_normed.integrable_of_hasCompactSupport
                β.hasCompactSupport_normed).const_mul _),
              integral_const_mul, β.integral_normed, mul_one, sub_self])
    have horth := hH_orth φ hφ_cd hφ_s
    rw [show iteratedDeriv 2 φ = fun x ↦ deriv ψ x - (∫ t, ψ t) * deriv η x from funext fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hφ_d]
      exact ((hψ.differentiable (by simp) x).hasDerivAt.sub
        (((hη_cd.differentiable (by simp) x).hasDerivAt).const_mul _)).deriv] at horth
    have h1 := hi_mul hH_cont (hψ.continuous_deriv (by simp)) (tsupport_deriv_subset.trans hψs)
    have h2 := hi_mul hH_cont (hη_cd.continuous_deriv (by simp)) (tsupport_deriv_subset.trans hη_s)
    have hsplit : ∫ x, H x * deriv ψ x = (∫ t, ψ t) * ∫ x, H x * deriv η x := by
      rw [show (fun x ↦ H x * (deriv ψ x - (∫ t, ψ t) * deriv η x)) =
          fun x ↦ H x * deriv ψ x - (∫ t, ψ t) * (H x * deriv η x) by ext; ring,
        integral_sub h1 (h2.const_mul _), integral_const_mul] at horth; linarith
    have hi_id : Integrable (fun x : ℝ ↦ x * deriv ψ x) volume :=
      hi_mul continuousOn_id (hψ.continuous_deriv (by simp)) (tsupport_deriv_subset.trans hψs)
    have hid_ibp : ∫ x, x * deriv ψ x = -∫ x, ψ x := by
      have hsub := weakLineDeriv_ibp_Ioo (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))) hψ hψs
      have h0 := weakLineDeriv_ibp_Ioo (TauCeti.hasWeakLineDerivOn_const
        (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (c := a)) hψ hψs
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul] at hsub
      simp only [zero_mul, integral_zero, neg_zero] at h0
      rw [show (fun x : ℝ ↦ (x - a) * deriv ψ x) = fun x ↦ x * deriv ψ x - a * deriv ψ x by
          ext; ring, integral_sub hi_id (hi_mul continuousOn_const (hψ.continuous_deriv (by simp))
          (tsupport_deriv_subset.trans hψs)), h0, sub_zero] at hsub; exact hsub
    rw [show (fun x ↦ deriv ψ x • (H x - c * x)) = fun x ↦ H x * deriv ψ x - c * (x * deriv ψ x) by
        ext; simp only [smul_eq_mul]; ring,
      integral_sub h1 (hi_id.const_mul c), integral_const_mul, hid_ibp, hsplit]; dsimp [c]; ring
  obtain ⟨d, hd⟩ := ((hH_cont.mono Ioo_subset_Icc_self).sub (continuousOn_const.mul
    continuousOn_id)).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hH_aff
  refine hnd ((((hP_deriv.differentiableAt.add (differentiableAt_id.const_mul c)).add
    (differentiableAt_const d))).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
  change F x = P x + c * x + d; have := hd hx; dsimp [H] at this; linarith

/-- Non-existence of an $L^p(\mathbb{R})$ ($1 \le p \le \infty$) distributional second derivative
for `signedMaximal1D (doubleBump g 2)`. -/
theorem not_exists_memLp_secondDeriv_signedMaximal1D_doubleBump_two {g : ℝ → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (heven : ∀ t : ℝ, g (-t) = g t)
    (hanti : AntitoneOn g (Ioi 0)) (hsupp : ∀ t : ℝ, 1 ≤ |t| → g t = 0) (hg0 : 0 < g 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ ∃ w : ℝ → ℝ, MemLp w p volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, signedMaximal1D (doubleBump g 2) x * iteratedDeriv 2 φ x = ∫ x, w x * φ x :=
  not_exists_memLp_secondDeriv_of_not_differentiableAt
    (continuous_maximal_of_contDiff_one_compact (contDiff_doubleBump hg_diff 2)
      (hasCompactSupport_doubleBump_two hsupp)).1
    (not_differentiableAt_zero_signedMaximal1D_doubleBump_two hg_diff.continuous heven hanti hsupp
      hg0) hp

/-- Refutation of global $L^p$ ($1 \le p \le \infty$) second-derivative bounds for
`signedMaximal1D`. -/
theorem not_exists_memLp_secondDeriv_signedMaximal1D_bound {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ¬ ∃ w : ℝ → ℝ, MemLp w p volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, signedMaximal1D f x * iteratedDeriv 2 φ x = ∫ x, w x * φ x := by
  have hsupp : ∀ t : ℝ, 1 ≤ |t| → (normalizedRadialBump : ℝ → ℝ) t = 0 := fun t ht ↦
    normalizedRadialBump_eq_zero_of_one_le_norm (by simpa [Real.norm_eq_abs] using ht)
  exact ⟨doubleBump normalizedRadialBump 2,
    contDiff_doubleBump (contDiff_normalizedRadialBump (n := (⊤ : ℕ∞))) 2,
    hasCompactSupport_doubleBump_two hsupp,
    not_exists_memLp_secondDeriv_signedMaximal1D_doubleBump_two
      (contDiff_normalizedRadialBump (n := (1 : ℕ∞))) normalizedRadialBump_neg
      (antitoneOn_Ioi_of_strictAntiOn_Icc strictAntiOn_Icc_zero_one_normalizedRadialBump hsupp)
      hsupp normalizedRadialBump_pos_at_zero hp⟩

/-- Refutation of global $L^p$ ($1 \le p \le \infty$) second-derivative bounds for
`centeredSignedMaximal1D`. -/
theorem not_exists_memLp_secondDeriv_centeredSignedMaximal1D_bound {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ¬ ∃ w : ℝ → ℝ, MemLp w p volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, centeredSignedMaximal1D f x * iteratedDeriv 2 φ x = ∫ x, w x * φ x := by
  let g : ℝ → ℝ := fun t ↦ normalizedRadialBump (8 * t)
  have hg_cd : ContDiff ℝ ∞ g :=
    (contDiff_normalizedRadialBump (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id)
  have hg_supp : ∀ t : ℝ, 1 / 8 ≤ |t| → g t = 0 := fun t ht ↦
    normalizedRadialBump_eq_zero_of_one_le_norm (by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
  have hf_cs := hasCompactSupport_doubleBump_two fun t ht ↦ hg_supp t (by linarith)
  obtain ⟨_, _, hx₀_nd⟩ := exists_not_differentiableAt_centeredSignedMaximal1D_doubleBump_two
    (hg_cd.of_le (by simp)) (fun _ ↦ normalizedRadialBump_nonneg _) hg_supp
    (by dsimp [g]; rw [mul_zero]; exact normalizedRadialBump_pos_at_zero)
  exact ⟨doubleBump g 2, contDiff_doubleBump hg_cd 2, hf_cs,
    not_exists_memLp_secondDeriv_of_not_differentiableAt
      (continuous_maximal_of_contDiff_one_compact (contDiff_doubleBump (hg_cd.of_le (by simp)) 2)
        hf_cs).2.1 hx₀_nd hp⟩

end BumpMonotonicityAndKinks

end PaperLib.MeasureTheory

end
